/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 355. found/Owf355 -- a one-way permutation makes the description threshold hard
  on average (T332, the forward direction of Liu--Pass in average form, 15).

  For f computed, length preserving, injective, a permutation (PermF) and strongly one-way in
  RMN: the decoder of Owf353 prints the padded generator Gp f from descriptions of length N.
  A decider D with polynomial advice gives the test T (its answer has length at most N,
  Owf354.testT) and a program D' computing T on <u, w, 1^m, adv> (Owf354.dist_prog).  The
  generator fools D' (Owf348.hc_owp); summing over the last seed bit (Owf350.pad_test) the
  padded generator fools T, so D errs on at least 2^N / 6 strings of length N + 1
  (Owf351.fwd_coreT) and on more than 2^m / (12 m + 13) of them (Owf347.m_level).
    * dp_tr: dp N (1^k) = [] exactly when k <= N;
    * din_len, din_bound: the input length of D' is at most 30 h + 40 + 2 b(6 h + 4);
    * hlen_ge: 2 n0 + 1 <= N gives n0 <= hlen N;
    * err_eq: errK is errB of the answers of D;
    * owp_kt: Exists I Q, KtAvgHardB I Q (12 x + 12).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf354

namespace Found.Owf355

open Found.Pnp3 (PE pe pe_mono comp pe_comp)
open Found.Pnp4 (enc)
open Found.Pnp8 (allBits allBits_len)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Owf1 (count beqL)
open Found.Owf3 (acc count_ext_len)
open Found.Owf37 (dp)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf170 (optL)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)
open Found.Owf28 (Ggl PermF)
open Found.Owf29 (Gp hlen rlen hlen_rlen rlen_le)
open Found.Owf36 (InjOn)
open Found.Owf292 (kOf)
open Found.Owf300 (spl spl_inv)
open Found.Owf301 (Rdec)
open Found.Owf313 (zIn)
open Found.Owf342 (okB errB)
open Found.Owf343 (KtAvgHardB)
open Found.Owf354 (dIn testT dist_prog)

theorem dp_tr : forall (N k : Nat), beqL (dp N (tr k)) [] = Nat.ble k N
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | N + 1, k + 1 => by
    show beqL (dp N (tr k)) [] = Nat.ble k N
    exact dp_tr N k

theorem din_len (u w : List Bool) (m : Nat) (adv : List Bool) :
    (dIn u w m adv).length =
      (u.length + u.length + 2) + ((w.length + w.length + 2) + ((m + m + 2) + ((adv.length + adv.length + 2) + 0))) := by
  unfold dIn
  rw [enc_len, enc_len, enc_len, enc_len, tr_len]
  rfl

def Bd (b : PE) : PE := .add (.add (.mul (.c 30) .x) (.c 40)) (.mul (.c 2) (comp b (.add (.mul (.c 6) .x) (.c 4))))

theorem bd_atom (h A U W M V : Nat) (hU : U = h + h + 1) (hW : W <= 1) (hM : M <= 6 * h + 4) (hV : V <= A + 1) :
    (U + U + 2) + ((W + W + 2) + ((M + M + 2) + ((V + V + 2) + 0))) <= (30 * h + 40) + 2 * A := by
  rw [hU]
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hW hW) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hM hM) 2)
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hV hV) 2) 0))) _) ?_
  refine Nat.le.intro (k := 14 * h + 18) ?_
  lib_nat

theorem din_bound (b : PE) (h : Nat) (u w : List Bool) (m : Nat) (adv : List Bool) (hu : u.length = h + h + 1)
    (hw : w.length <= 1) (hm : m <= 6 * h + 4) (ha : adv.length <= pe b m + 1) :
    (dIn u w m adv).length <= pe (Bd b) h := by
  rw [din_len]
  show _ <= (30 * h + 40) + 2 * pe (comp b (.add (.mul (.c 6) .x) (.c 4))) h
  rw [pe_comp]
  exact bd_atom h _ _ _ _ _ hu hw hm (Nat.le_trans ha (Nat.add_le_add_right (pe_mono _ _ hm b) 1))

theorem hlen_ge (n0 N : Nat) (h : n0 + n0 + 1 <= N) : n0 <= hlen N := by
  cases Found.Owf339.lor n0 (hlen N) with
  | inl hle => exact hle
  | inr hgt =>
    have e := hlen_rlen N
    have h1 : N <= hlen N + hlen N + 1 := Nat.le_trans (Nat.le_of_eq e.symm) (Nat.add_le_add_left (rlen_le N) _)
    have h2 : hlen N + hlen N + 1 + 1 <= n0 + n0 := by
      refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.add_le_add hgt hgt)
      generalize hlen N = H
      lib_nat
    have h3 : n0 + n0 + 1 + 1 <= n0 + n0 := Nat.le_trans (Nat.succ_le_succ (Nat.le_trans h h1)) h2
    exact absurd (Nat.le_trans (Nat.le_succ _) h3) (Found.Owf293.not_succ_le _)

section
variable (I : List Ins) (Q : PE) (D : RMN.Prog) (b : PE) (m : Nat) (adv : List Bool)

def outD (x : List Bool) : Option (List Bool) := RMN.run D (pe b (zIn x m adv).length) (zIn x m adv)

theorem err_eq (x : List Bool) :
    Found.Owf317.errK I Q D b m adv x = errB (kOf (Rdec I Q m) (spl m).2) (outD D b m adv) x := by
  unfold Found.Owf317.errK errB okB outD
  cases RMN.run D (pe b (zIn x m adv).length) (zIn x m adv) <;> rfl

theorem t_ok (kv : List Bool -> Nat) (x : List Bool) (h : okB kv (outD D b m adv) x = true) :
    testT D b m adv x = Nat.ble (kv x) (spl m).2 := by
  have h' : (match RMN.run D (pe b (zIn x m adv).length) (zIn x m adv) with
      | some y => beqL y (tr (kv x))
      | none => false) = true := h
  show beqL (dp (spl m).2 (optL (RMN.run D (pe b (zIn x m adv).length) (zIn x m adv)))) [] = _
  cases e : RMN.run D (pe b (zIn x m adv).length) (zIn x m adv) with
  | none =>
    rw [e] at h'
    cases h'
  | some y =>
    rw [e] at h'
    rw [Found.Owf2.beqL_eq y _ h']
    exact dp_tr _ _

end

def qK : PE := .add (.mul (.c 12) .x) (.c 12)

theorem owp_kt (f : List Bool -> List Bool) (hf : forall u, (f u).length = u.length) (hp : PermF f)
    (hi : forall n, InjOn f n) (hw : Found.Owf27.StrongOWa RMN encN f) (hc : Comp f) :
    Exists fun I : List Ins => Exists fun Q : PE => KtAvgHardB I Q qK := by
  have ⟨I, Q, hI⟩ := Found.Owf353.dec_gp f hc
  refine Exists.intro I (Exists.intro Q (fun D b => ?_))
  have ⟨D', b1, hD'⟩ := dist_prog D b
  let b' : PE := comp b1 (Bd b)
  have ⟨Fs, cf, hF⟩ := hc
  have ⟨n0, hn0⟩ := Found.Owf348.hc_owp f hp hf hw Fs cf hF D' b' (.c 2)
  refine Exists.intro (3 * (n0 + n0 + 1) + 1) (fun m hm adv => ?_)
  let adv' := Found.Owf141.tk (pe b m + 1) adv
  let N := (spl m).2
  let R := Rdec I Q m
  let T := testT D b m adv'
  have hN : n0 + n0 + 1 <= N := Found.Owf345.N_big m _ hm
  have hh : n0 <= hlen N := hlen_ge n0 N hN
  have hmN : m <= 3 * N + 1 := Found.Owf345.m_le_3N m
  have hNh : N <= hlen N + hlen N + 1 :=
    Nat.le_trans (Nat.le_of_eq (hlen_rlen N).symm) (Nat.add_le_add_left (rlen_le N) _)
  have hm6 : m <= 6 * hlen N + 4 := by
    refine Nat.le_trans hmN (Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hNh) 1) (Nat.le_of_eq ?_))
    generalize hlen N = H
    lib_nat
  have hadv : adv'.length <= pe b m + 1 := Found.Owf143.tk_len _ _
  -- the program computes the test on every input of the right length
  have hacc : forall (w u : List Bool), w.length <= 1 -> u.length = hlen N + hlen N + 1 ->
      acc RMN D' (pe b' (hlen N)) (encN (enc w (enc (tr m) (enc adv' []))) u) = T (u ++ w) := by
    intro w u hwl hul
    refine hD' u w m adv' _ ?_
    show pe b1 (dIn u w m adv').length <= pe (comp b1 (Bd b)) (hlen N)
    rw [pe_comp]
    exact pe_mono _ _ (din_bound b (hlen N) u w m adv' hul hwl hm6 hadv) b1
  -- fooling for each value of the copied seed bits
  have hwT : forall w : List Bool, w.length = rlen N ->
      count (fun s => T (Ggl f (hlen N) s ++ w)) (allBits (hlen N + hlen N)) * 2 * (2 + 2) <=
        count (fun u => T (u ++ w)) (allBits (hlen N + hlen N + 1)) * (2 + 2) + pow2 (hlen N + hlen N + 1) := by
    intro w hwl
    have hw1 : w.length <= 1 := Nat.le_trans (Nat.le_of_eq hwl) (rlen_le N)
    have hF0 := hn0 (hlen N) hh (enc w (enc (tr m) (enc adv' [])))
    have eG : count (fun s => acc RMN D' (pe b' (hlen N)) (encN (enc w (enc (tr m) (enc adv' [])))
        (Ggl f (hlen N) s))) (allBits (hlen N + hlen N)) =
        count (fun s => T (Ggl f (hlen N) s ++ w)) (allBits (hlen N + hlen N)) :=
      count_ext_len _ _ _ (fun s hs => hacc w _ hw1
        ((Found.Owf349.ggl_len f hf (hlen N) s hs).trans (Nat.add_assoc _ _ _).symm))
    have eU : count (fun u => acc RMN D' (pe b' (hlen N)) (encN (enc w (enc (tr m) (enc adv' []))) u))
        (allBits (hlen N + hlen N + 1)) = count (fun u => T (u ++ w)) (allBits (hlen N + hlen N + 1)) :=
      count_ext_len _ _ _ (fun u hu => hacc w u hw1 hu)
    rw [eG, eU] at hF0
    exact hF0
  have hpad := Found.Owf350.pad_test f T (hlen N) (rlen N) (2 + 2) (rlen_le N) hwT
  rw [hlen_rlen N] at hpad
  have hcore := Found.Owf351.fwd_coreT R N (Gp f) (outD D b m adv') T
    (fun x hx => t_ok D b m adv' (kOf R N) x hx)
    (fun x d hx hd hh' => Found.Owf353.dec_hR f hf I Q hI m x d hx hd hh')
    (fun s hs => Found.Owf353.dec_hG f I Q hI m s hs)
    (fun s hs => (Found.Owf29.len_Gp f hf s).trans (congrArg (· + 1) hs))
    (Found.Owf349.gp_inj f hf hi N) hpad
  have eE : count (errB (kOf R N) (outD D b m adv')) (allBits (N + 1)) =
      count (Found.Owf317.errK I Q D b m adv') (allBits (N + 1)) :=
    Found.Owf3.count_ext _ _ (fun x => (err_eq I Q D b m adv' x).symm) _
  rw [eE] at hcore
  refine Exists.intro (N + 1) (Found.Owf347.m_level m _ (pe qK m) hcore ?_)
  show 12 * (N + 1) <= 12 * m + 12
  exact Nat.le_trans (Nat.le_of_eq (Nat.mul_succ 12 N)) (Nat.add_le_add_right (Nat.mul_le_mul_left 12 (Found.Owf353.N_le m)) 12)

end Found.Owf355

#print axioms Found.Owf355.dp_tr
#print axioms Found.Owf355.din_len
#print axioms Found.Owf355.bd_atom
#print axioms Found.Owf355.din_bound
#print axioms Found.Owf355.hlen_ge
#print axioms Found.Owf355.err_eq
#print axioms Found.Owf355.t_ok
#print axioms Found.Owf355.owp_kt
