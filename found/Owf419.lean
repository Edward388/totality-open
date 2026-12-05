/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 419. found/Owf419 -- dropping a fixed prefix keeps a function strongly one-way
  (T332, Liu--Pass forward for general one-way functions, B6-f 2).

  For f' x = f (dp c x): an inverter A for f' at length c + n1 with advice adv reads at most
  pe eA (n1 + c) + 1 bits, so it acts the same on the cut advice tk K adv.  The program B that
  reads <y, 1^n1, adv'>, runs A on <y, adv'> with fuel pe eA (n1 + c) and drops c bits of the
  answer inverts f on every x1 where A inverts f' on some r ++ x1; so the success of A is at
  most 2^c times that of B, and the bound for f gives the bound for f'.
    * PB, cf_B: the computed map of B;
    * cut_run: the run on the cut advice;
    * drop_strong: StrongOWa f -> StrongOWa (fun x => f (dp c x)).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf418

namespace Found.Owf419

open Found.Pnp3 (PE pe pe_mono pe_comp comp)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits allBits_len)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf1 (count beqL invOut)
open Found.Owf37 (dp)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf212 (encN)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono sE sE_enc)
open Found.Owf125 (frun)
open Found.Owf170 (optL)

section
variable (cf eA : PE) (c : Nat)

def PB (z : List Bool) : Prop :=
  Exists fun y => Exists fun n => Exists fun adv => z = enc y (enc (tr n) adv) /\
    y.length <= pe cf n /\ adv.length <= pe eA (n + c) + 1

def eF : PE := comp eA (.add .x (.c c))

def Cb : PE := .add (.add (.add cf cf) (.c 2)) (.add (eF eA c) (.c 1))

def inA (z : List Bool) : List Bool := enc (Found.Owf272.pk 0 z) (sE (sE z))

def nz (z : List Bool) : Nat := (Found.Owf272.pk 1 z).length

def FB (A : RMN.Prog) (z : List Bool) : List Bool :=
  dp c (optL (frun (A.1 :: A.2) (pe (eF eA c) (nz z)) (inA z)))

theorem cfc (P : List Bool -> Prop) (k : Nat) : CompF P (fun _ => tr k) := by
  have h := cf_comp P Found.Owf220.IsU (fun z => tr z.length) (fun z => tr (pe (.c k) z.length))
    (Found.Owf222.cf_len P) (Found.Owf220.cf_poly (.c k)) (fun z _ => Exists.intro _ rfl)
  exact cf_ext P _ _ h (fun _ _ => rfl)

theorem pb_tup (z : List Bool) (h : PB cf eA c z) : Found.Owf226.IsTupF 2 z := by
  have ⟨y, n, adv, e, _, _⟩ := h
  exact Exists.intro y (Exists.intro _ (And.intro e
    (Exists.intro (tr n) (Exists.intro adv (And.intro rfl True.intro)))))

theorem cf_B (A : RMN.Prog) : CompF (PB cf eA c) (FB eA c A) := by
  have c0 : CompF (PB cf eA c) (Found.Owf272.pk 0) := cf_mono _ _ _ (Found.Owf226.cf_proj 0) (fun z h => by
    have ⟨y, n, adv, e, _, _⟩ := h
    rw [e]
    exact Exists.intro y (Exists.intro _ (And.intro rfl True.intro)))
  have c1 : CompF (PB cf eA c) (Found.Owf272.pk 1) := cf_mono _ _ _ (Found.Owf226.cf_proj 1) (pb_tup cf eA c)
  have c2 : CompF (PB cf eA c) (fun z => sE (sE z)) :=
    cf_mono _ _ _ (Found.Owf226.cf_sEk 2) (pb_tup cf eA c)
  have cu : CompF (PB cf eA c) (inA) := Found.Owf274.cf_cons2 _ _ _ c0 c2
  have cR := Found.Owf311.cf_runS (A.1 :: A.2) (eF eA c) (Cb cf eA c) (PB cf eA c) (Found.Owf272.pk 1) inA c1 cu nz
    (fun z h => by
      have ⟨y, n, adv, e, _, _⟩ := h
      unfold nz
      rw [e, Found.Owf325.pkS, Found.Owf325.pk0, tr_len]) (fun z h => by
      have ⟨y, n, adv, e, hy, ha⟩ := h
      rw [e]
      show (enc (Found.Owf272.pk 0 (enc y (enc (tr n) adv))) (sE (sE (enc y (enc (tr n) adv))))).length <=
        pe (Cb cf eA c) (Found.Owf272.pk 1 (enc y (enc (tr n) adv))).length
      rw [Found.Owf325.pk0, sE_enc, sE_enc, Found.Owf325.pkS, Found.Owf325.pk0, tr_len, Found.Owf140.enc_len]
      show _ <= pe cf n + pe cf n + 2 + (pe (comp eA (.add .x (.c c))) n + 1)
      rw [pe_comp]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hy hy) 2) ha)
  exact Found.Owf275.cf_dp2 _ _ _ (cfc _ c) cR (fun _ => c) (fun _ _ => rfl)

end

theorem cut_run (A : RMN.Prog) (t K : Nat) (hK : t + 1 <= K) (y adv : List Bool) :
    RMN.run A t (enc y (Found.Owf141.tk K adv)) = RMN.run A t (enc y adv) :=
  Found.Owf141.frun_local A.1 A.2 t _ _
    ((Found.Owf158.tk_eq _ _).trans ((Found.Owf343.enc_cut (t + 1) K y adv hK).trans
      (Found.Owf158.tk_eq _ _).symm))

def Lz (cf eA : PE) (c : Nat) : PE :=
  .add (.add (.add cf cf) (.c 2)) (.add (.add (.add .x .x) (.c 2)) (.add (eF eA c) (.c 1)))

theorem drop_strong (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n) (c : Nat)
    (hw : Found.Owf27.StrongOWa RMN encN f) : Found.Owf27.StrongOWa RMN encN (fun x => f (dp c x)) := by
  intro A eA
  have ⟨B, b, hB⟩ := Found.Owf310.comp_runP (PB cf eA c) (FB eA c A) (cf_B cf eA c A)
  have ⟨n0, h0⟩ := hw B (.add (eF eA c) (comp b (Lz cf eA c)))
  refine Exists.intro (n0 + c) (fun n hn adv => ?_)
  have ⟨k, hk⟩ := Found.Owf10.exists_add (n0 + c) n hn
  have hn1 : (n0 + k) + c = n := by
    rw [<- hk]
    generalize n0 = a
    generalize k = d
    lib_nat
  have hle : n0 <= n0 + k := Nat.le_add_right n0 k
  generalize n0 + k = n1 at hn1 hle
  subst hn1
  have hB0 := h0 n1 hle (enc (tr n1) (Found.Owf141.tk (pe eA (n1 + c) + 1) adv))
  -- pointwise comparison
  have hpt : forall r : List Bool, r.length = c ->
      count (fun s => invOut (fun x => f (dp c x)) (r ++ s)
        (RMN.run A (pe eA (n1 + c)) (encN adv (f (dp c (r ++ s)))))) (allBits n1) <=
      count (fun x => invOut f x (RMN.run B (pe (.add (eF eA c) (comp b (Lz cf eA c))) n1)
        (encN (enc (tr n1) (Found.Owf141.tk (pe eA (n1 + c) + 1) adv)) (f x)))) (allBits n1) := by
    intro r hr
    refine Found.Owf18.count_mono_len n1 _ _ (fun s hs hg => ?_)
    have hz : PB cf eA c (enc (f s) (enc (tr n1) (Found.Owf141.tk (pe eA (n1 + c) + 1) adv))) :=
      Exists.intro (f s) (Exists.intro n1 (Exists.intro _ (And.intro rfl (And.intro
        (Nat.le_trans (Nat.le_of_eq (hlf n1 s hs)) (hLf n1)) (Found.Owf143.tk_len _ _)))))
    have hlz : (enc (f s) (enc (tr n1) (Found.Owf141.tk (pe eA (n1 + c) + 1) adv))).length <= pe (Lz cf eA c) n1 := by
      rw [Found.Owf140.enc_len, Found.Owf140.enc_len, tr_len, hlf n1 s hs]
      show _ <= pe cf n1 + pe cf n1 + 2 + (n1 + n1 + 2 + (pe (eF eA c) n1 + 1))
      unfold eF
      rw [pe_comp]
      exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (hLf n1) (hLf n1)) 2)
        (Nat.add_le_add_left (Nat.add_le_add_right (Found.Owf143.tk_len _ _) 0) _)
    have hrun := RMN.fuel_mono B _ _ _ _ (hB _ hz)
      (Nat.le_trans (Nat.le_trans (pe_mono _ _ hlz b) (Nat.le_of_eq (pe_comp _ n1 b).symm))
        (Nat.le_add_left _ (pe (eF eA c) n1)))
    show invOut f s (RMN.run B (pe (eF eA c) n1 + pe (comp b (Lz cf eA c)) n1)
      (enc (f s) (enc (tr n1) (Found.Owf141.tk (pe eA (n1 + c) + 1) adv)))) = true
    rw [hrun]
    have hd : dp c (r ++ s) = s := Found.Owf44.dp_app' c r s hr
    have hFB : FB eA c A (enc (f s) (enc (tr n1) (Found.Owf141.tk (pe eA (n1 + c) + 1) adv))) =
        dp c (optL (RMN.run A (pe eA (n1 + c)) (enc (f s) adv))) := by
      unfold FB nz inA
      rw [Found.Owf325.pkS, Found.Owf325.pk0, tr_len, Found.Owf325.pk0, sE_enc, sE_enc]
      unfold eF
      rw [pe_comp]
      exact congrArg (fun o => dp c (optL o)) (cut_run A _ _ (Nat.le_refl _) (f s) adv)
    rw [hFB]
    have hg' : invOut (fun x => f (dp c x)) (r ++ s) (RMN.run A (pe eA (n1 + c)) (enc (f s) adv)) = true := by
      have := hg
      rw [hd] at this
      exact this
    cases e : RMN.run A (pe eA (n1 + c)) (enc (f s) adv) with
    | none => rw [e] at hg'; exact absurd hg' (fun h => Bool.noConfusion h)
    | some w =>
      rw [e] at hg'
      show beqL (f (dp c w)) (f s) = true
      have h2 : beqL (f (dp c w)) (f (dp c (r ++ s))) = true := hg'
      rw [hd] at h2
      exact h2
  -- sum over the dropped prefix
  have hsplit : count (fun x => invOut (fun x => f (dp c x)) x (RMN.run A (pe eA (n1 + c)) (encN adv (f (dp c x)))))
      (allBits (n1 + c)) <= pow2 c *
      count (fun x => invOut f x (RMN.run B (pe (.add (eF eA c) (comp b (Lz cf eA c))) n1)
        (encN (enc (tr n1) (Found.Owf141.tk (pe eA (n1 + c) + 1) adv)) (f x)))) (allBits n1) := by
    rw [show allBits (n1 + c) = allBits (c + n1) from congrArg allBits (Nat.add_comm n1 c), Found.Owf8.count_split]
    refine Nat.le_trans (Found.Owf296.sumL_le _ _ _ (fun r hr => hpt r (allBits_len _ _ hr))) (Nat.le_of_eq ?_)
    rw [Found.Owf20.sumL_const_eq, Found.Owf8.len_allBits]
  have hfuel : pe eA (n1 + c) + 2 <= pe (.add (eF eA c) (comp b (Lz cf eA c))) n1 + 2 := by
    show pe eA (n1 + c) + 2 <= pe (comp eA (.add .x (.c c))) n1 + pe (comp b (Lz cf eA c)) n1 + 2
    rw [pe_comp]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) 2
  refine Nat.le_trans (Nat.mul_le_mul hsplit hfuel) ?_
  rw [Found.Owf10.mul_assoc', Found.Owf5.pow2_add, Found.Owf10.mul_comm' (pow2 n1)]
  exact Nat.mul_le_mul_left _ hB0


end Found.Owf419

#print axioms Found.Owf419.cfc
#print axioms Found.Owf419.pb_tup
#print axioms Found.Owf419.cf_B
#print axioms Found.Owf419.cut_run
#print axioms Found.Owf419.drop_strong
