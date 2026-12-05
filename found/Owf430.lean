/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 430. found/Owf430 -- shortening the output of a one-way function
  (T332, Liu--Pass forward for general one-way functions, B6-f 13).

  For g with |g u| <= pe cg |u|, let Lk k = pe cg k + k and kk n = nOf Lk n (the largest k with
  Lk k <= n), and f x = g (tk (kk |x|) x).  Then |f x| <= |x| once pe cg 0 <= |x|, and f is
  strongly one-way when g is: an inverter A for f at length n = k + b (k = kk n) sees g r on
  every r ++ s, so its success is 2^b times its success on the r; the program B that reads
  <y, 1^n, adv'>, runs A with fuel pe eA n and keeps tk (kk |z|) z of the answer z inverts g
  wherever A inverts f (f z = g (tk (kk |z|) z)); n < Lk (k + 1) bounds the fuel by k.
    * Lk, kk, shr; kk_le, len_shr, shr_le;
    * PS, cf_S: the computed map of B;
    * shr_strong: StrongOWa g -> StrongOWa (shr g cg).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf429

namespace Found.Owf430

open Found.Pnp3 (PE pe pe_mono pe_comp comp)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits allBits_len)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf1 (count beqL invOut)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf212 (encN)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono sE sE_enc)
open Found.Owf125 (frun)
open Found.Owf170 (optL)

def Lk (cg : PE) (k : Nat) : Nat := pe (.add cg .x) k

def kk (cg : PE) (n : Nat) : Nat := nOf (Lk cg) n

def shr (g : List Bool -> List Bool) (cg : PE) (x : List Bool) : List Bool := g (tk (kk cg x.length) x)

theorem kk_le (cg : PE) (n : Nat) : kk cg n <= n := Found.Owf282.go_le_j (Lk cg) n n

theorem tk_len_le : forall (k : Nat) (x : List Bool), k <= x.length -> (tk k x).length = k := by
  intro k x h
  have ⟨b, hb⟩ := Found.Owf10.exists_add k x.length h
  exact Found.Owf37.len_tk k b x hb.symm

theorem len_shr (g : List Bool -> List Bool) (cg : PE) (Lg : Nat -> Nat)
    (hlg : forall n u, u.length = n -> (g u).length = Lg n) (n : Nat) (x : List Bool) (hx : x.length = n) :
    (shr g cg x).length = Lg (kk cg n) := by
  unfold shr
  rw [hx]
  exact hlg _ _ (tk_len_le _ _ (by rw [hx]; exact kk_le cg n))

theorem shr_le (cg : PE) (Lg : Nat -> Nat) (hLg : forall n, Lg n <= pe cg n) (n : Nat) (h0 : pe cg 0 <= n) :
    Lg (kk cg n) <= n :=
  Nat.le_trans (hLg _) (Nat.le_trans (Nat.le_add_right _ _)
    (Found.Owf48.nOf_le (Lk cg) n (Nat.le_trans (Nat.le_of_eq (Nat.add_zero _)) h0)))

theorem shr_bound (cg : PE) (Lg : Nat -> Nat) (hLg : forall n, Lg n <= pe cg n) (n : Nat) :
    Lg (kk cg n) <= pe cg n :=
  Nat.le_trans (hLg _) (pe_mono _ _ (kk_le cg n) cg)

theorem cf_kk (P : List Bool -> Prop) (cg : PE) : CompF P (fun o => tk (kk cg o.length) o) := by
  have c1 : CompF P (fun o => tr (kk cg o.length)) := by
    have h := cf_comp P Found.Owf220.IsU (fun o => tr o.length) (fun u => tr (nOf (Lk cg) u.length))
      (Found.Owf222.cf_len P) (Found.Owf282.cf_nOf (Lk cg) (Found.Owf220.cf_poly (.add cg .x)))
      (fun o _ => Exists.intro _ rfl)
    exact cf_ext P _ _ h (fun o _ => by show tr (kk cg o.length) = tr (nOf (Lk cg) (tr o.length).length); rw [tr_len]; rfl)
  exact Found.Owf275.cf_tk2 P _ _ c1 (Found.Owf219.cf_id P) (fun o => kk cg o.length) (fun _ _ => rfl)

section
variable (cg eA : PE)

def PS (z : List Bool) : Prop :=
  Exists fun y => Exists fun n => Exists fun adv => z = enc y (enc (tr n) adv) /\
    y.length <= pe cg n /\ adv.length <= pe eA n + 1

def Cs : PE := .add (.add (.add cg cg) (.c 2)) (.add eA (.c 1))

def FS (A : RMN.Prog) (z : List Bool) : List Bool :=
  (fun o => tk (kk cg o.length) o) (optL (frun (A.1 :: A.2) (pe eA (Found.Owf419.nz z)) (Found.Owf419.inA z)))

theorem ps_tup (z : List Bool) (h : PS cg eA z) : Found.Owf226.IsTupF 2 z := by
  have ⟨y, n, adv, e, _, _⟩ := h
  exact Exists.intro y (Exists.intro _ (And.intro e
    (Exists.intro (tr n) (Exists.intro adv (And.intro rfl True.intro)))))

theorem cf_S (A : RMN.Prog) : CompF (PS cg eA) (FS cg eA A) := by
  have c0 : CompF (PS cg eA) (Found.Owf272.pk 0) := cf_mono _ _ _ (Found.Owf226.cf_proj 0) (fun z h => by
    have ⟨y, n, adv, e, _, _⟩ := h
    rw [e]
    exact Exists.intro y (Exists.intro _ (And.intro rfl True.intro)))
  have c1 : CompF (PS cg eA) (Found.Owf272.pk 1) := cf_mono _ _ _ (Found.Owf226.cf_proj 1) (ps_tup cg eA)
  have c2 : CompF (PS cg eA) (fun z => sE (sE z)) := cf_mono _ _ _ (Found.Owf226.cf_sEk 2) (ps_tup cg eA)
  have cu : CompF (PS cg eA) Found.Owf419.inA := Found.Owf274.cf_cons2 _ _ _ c0 c2
  have cR := Found.Owf311.cf_runS (A.1 :: A.2) eA (Cs cg eA) (PS cg eA) (Found.Owf272.pk 1) Found.Owf419.inA c1 cu
    Found.Owf419.nz
    (fun z h => by
      have ⟨y, n, adv, e, _, _⟩ := h
      unfold Found.Owf419.nz
      rw [e, Found.Owf325.pkS, Found.Owf325.pk0, tr_len]) (fun z h => by
      have ⟨y, n, adv, e, hy, ha⟩ := h
      rw [e]
      show (enc (Found.Owf272.pk 0 (enc y (enc (tr n) adv))) (sE (sE (enc y (enc (tr n) adv))))).length <=
        pe (Cs cg eA) (Found.Owf272.pk 1 (enc y (enc (tr n) adv))).length
      rw [Found.Owf325.pk0, sE_enc, sE_enc, Found.Owf325.pkS, Found.Owf325.pk0, tr_len, Found.Owf140.enc_len]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hy hy) 2) ha)
  exact cf_comp (PS cg eA) (fun _ => True) (fun z => optL (frun (A.1 :: A.2) (pe eA (Found.Owf419.nz z)) (Found.Owf419.inA z)))
    (fun o => tk (kk cg o.length) o) cR (cf_kk _ cg) (fun _ _ => True.intro)

end

theorem count_const (c : Bool) (b : Nat) : count (fun _ => c) (allBits b) = Found.Owf2.bv c * pow2 b := by
  cases c with
  | true => rw [Found.Owf8.len_allBits]; exact (Nat.one_mul _).symm
  | false =>
    rw [Found.Owf292.count_false (fun _ => false) (fun _ => rfl) (allBits b)]
    exact (Nat.zero_mul _).symm

def Ub (cg : PE) : PE := comp (.add cg .x) (.add .x (.c 1))

def Lzs (cg eA : PE) : PE := .add (.add (.add cg cg) (.c 2)) (.add (.add (.add .x .x) (.c 2)) (.add eA (.c 1)))

theorem shr_strong (g : List Bool -> List Bool) (Lg : Nat -> Nat)
    (hlg : forall n u, u.length = n -> (g u).length = Lg n) (cg : PE) (hLg : forall n, Lg n <= pe cg n)
    (hw : Found.Owf27.StrongOWa RMN encN g) : Found.Owf27.StrongOWa RMN encN (shr g cg) := by
  intro A eA
  have ⟨B, b, hB⟩ := Found.Owf310.comp_runP (PS cg eA) (FS cg eA A) (cf_S cg eA A)
  have ⟨n0, h0⟩ := hw B (.add (comp eA (Ub cg)) (comp b (comp (Lzs cg eA) (Ub cg))))
  refine Exists.intro (Lk cg n0 + n0) (fun n hn adv => ?_)
  have hk0 : n0 <= kk cg n :=
    Found.Owf48.nOf_ge (Lk cg) n n0 (Nat.le_trans (Nat.le_add_right _ _) hn) (Nat.le_trans (Nat.le_add_left _ _) hn)
  have hnU : n <= pe (Ub cg) (kk cg n) := by
    unfold Ub
    rw [pe_comp]
    exact Nat.le_of_lt (Found.Owf48.nOf_max (Lk cg) (fun m => Nat.le_add_left m _) n)
  have ⟨b', hb'⟩ := Found.Owf10.exists_add (kk cg n) n (kk_le cg n)
  generalize hk : kk cg n = k at hk0 hnU hb'
  have hB0 := h0 k hk0 (enc (tr n) (Found.Owf141.tk (pe eA n + 1) adv))
  -- pointwise
  have hpt : forall r : List Bool, r.length = k ->
      count (fun s => invOut (shr g cg) (r ++ s) (RMN.run A (pe eA n) (encN adv (shr g cg (r ++ s))))) (allBits b') <=
      Found.Owf2.bv (invOut g r (RMN.run B (pe (.add (comp eA (Ub cg)) (comp b (comp (Lzs cg eA) (Ub cg)))) k)
        (encN (enc (tr n) (Found.Owf141.tk (pe eA n + 1) adv)) (g r)))) * pow2 b' := by
    intro r hr
    rw [<- count_const]
    refine Found.Owf18.count_mono_len b' _ _ (fun s hs hg => ?_)
    have hrs : (r ++ s).length = n := by rw [Found.Owf140.lenB_app, hr, hs]; exact hb'
    have hsh : shr g cg (r ++ s) = g r := by
      unfold shr
      rw [hrs, hk, Found.Owf44.tk_app' k r s hr]
    have hz : PS cg eA (enc (g r) (enc (tr n) (Found.Owf141.tk (pe eA n + 1) adv))) :=
      Exists.intro (g r) (Exists.intro n (Exists.intro _ (And.intro rfl (And.intro
        (Nat.le_trans (Nat.le_of_eq (hlg k r hr)) (Nat.le_trans (hLg k)
          (pe_mono _ _ (by rw [<- hb']; exact Nat.le_add_right k b') cg)))
        (Found.Owf143.tk_len _ _)))))
    have hlz : (enc (g r) (enc (tr n) (Found.Owf141.tk (pe eA n + 1) adv))).length <= pe (Lzs cg eA) n := by
      rw [Found.Owf140.enc_len, Found.Owf140.enc_len, tr_len, hlg k r hr]
      have hgk : Lg k <= pe cg n := Nat.le_trans (hLg k) (pe_mono _ _ (by rw [<- hb']; exact Nat.le_add_right k b') cg)
      show _ <= pe cg n + pe cg n + 2 + (n + n + 2 + (pe eA n + 1))
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hgk hgk) 2)
        (Nat.add_le_add_left (Found.Owf143.tk_len _ _) _)
    have hfu : pe b (enc (g r) (enc (tr n) (Found.Owf141.tk (pe eA n + 1) adv))).length <=
        pe (.add (comp eA (Ub cg)) (comp b (comp (Lzs cg eA) (Ub cg)))) k := by
      show _ <= pe (comp eA (Ub cg)) k + pe (comp b (comp (Lzs cg eA) (Ub cg))) k
      rw [pe_comp, pe_comp, pe_comp]
      exact Nat.le_trans (pe_mono _ _ (Nat.le_trans hlz (pe_mono _ _ hnU _)) b) (Nat.le_add_left _ _)
    have hrun := RMN.fuel_mono B _ _ _ _ (hB _ hz) hfu
    show invOut g r (RMN.run B _ (enc (g r) (enc (tr n) (Found.Owf141.tk (pe eA n + 1) adv)))) = true
    rw [hrun]
    have hFS : FS cg eA A (enc (g r) (enc (tr n) (Found.Owf141.tk (pe eA n + 1) adv))) =
        (fun o => tk (kk cg o.length) o) (optL (RMN.run A (pe eA n) (enc (g r) adv))) := by
      unfold FS Found.Owf419.nz Found.Owf419.inA
      rw [Found.Owf325.pkS, Found.Owf325.pk0, tr_len, Found.Owf325.pk0, sE_enc, sE_enc]
      exact congrArg (fun o => tk (kk cg (optL o).length) (optL o))
        (Found.Owf419.cut_run A _ _ (Nat.le_refl _) (g r) adv)
    rw [hFS]
    have hg' : invOut (shr g cg) (r ++ s) (RMN.run A (pe eA n) (enc (g r) adv)) = true := by
      have := hg
      rw [hsh] at this
      exact this
    cases e : RMN.run A (pe eA n) (enc (g r) adv) with
    | none => rw [e] at hg'; exact absurd hg' (fun h => Bool.noConfusion h)
    | some w =>
      rw [e] at hg'
      have h2 : beqL (shr g cg w) (shr g cg (r ++ s)) = true := hg'
      rw [hsh] at h2
      exact h2
  have hsplit : count (fun x => invOut (shr g cg) x (RMN.run A (pe eA n) (encN adv (shr g cg x)))) (allBits n) <=
      count (fun x => invOut g x (RMN.run B (pe (.add (comp eA (Ub cg)) (comp b (comp (Lzs cg eA) (Ub cg)))) k)
        (encN (enc (tr n) (Found.Owf141.tk (pe eA n + 1) adv)) (g x)))) (allBits k) * pow2 b' := by
    rw [show allBits n = allBits (k + b') from congrArg allBits hb'.symm, Found.Owf8.count_split b' k]
    refine Nat.le_trans (Found.Owf296.sumL_le _ _ _ (fun r hr => hpt r (allBits_len _ _ hr))) (Nat.le_of_eq ?_)
    rw [Found.Owf9.sumL_mulR, Found.Owf10.sumL_bv]
  have hfuel : pe eA n + 2 <= pe (.add (comp eA (Ub cg)) (comp b (comp (Lzs cg eA) (Ub cg)))) k + 2 := by
    show pe eA n + 2 <= pe (comp eA (Ub cg)) k + pe (comp b (comp (Lzs cg eA) (Ub cg))) k + 2
    rw [pe_comp]
    exact Nat.add_le_add_right (Nat.le_trans (pe_mono _ _ hnU eA) (Nat.le_add_right _ _)) 2
  refine Nat.le_trans (Nat.mul_le_mul hsplit hfuel) ?_
  have hp : pow2 n = pow2 k * pow2 b' := by rw [<- hb', Found.Owf5.pow2_add]
  rw [hp, Found.Owf10.mul_assoc', Found.Owf10.mul_comm' (pow2 b'), <- Found.Owf10.mul_assoc']
  exact Nat.mul_le_mul_right _ hB0

end Found.Owf430

#print axioms Found.Owf430.kk_le
#print axioms Found.Owf430.tk_len_le
#print axioms Found.Owf430.len_shr
#print axioms Found.Owf430.shr_le
#print axioms Found.Owf430.shr_bound
#print axioms Found.Owf430.cf_kk
#print axioms Found.Owf430.ps_tup
#print axioms Found.Owf430.cf_S
#print axioms Found.Owf430.count_const
#print axioms Found.Owf430.shr_strong
