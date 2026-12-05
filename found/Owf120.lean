/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 120. found/Owf120 -- one good candidate for the guessed-index block.  The candidate
  index m2 (length of the second hash) is fixed by the real mean alone (Good: the quotient q of
  t a by R P0 decides m2 = 0 when q < c' + 2 ee and c' + 2 ee + m2 = q otherwise), so it does not
  depend on the distinguisher.  For a strong one-way f with the laws, every advice distinguisher
  D, b, e has n0 such that for n >= n0, t + 1 = L G blocks, 2 L G <= d d, L G <= Lr R, part
  density 2^n <= #sgI Dl and (2 c + Lr + 4 ee + 3 + G d + j L) Dl <= L G
  (c = (n + n)(G d + j L)), every good m2 and m1 = K0 + 1 - m2 satisfy the normalized bound of
  piece 118 (advantage <= 2 / 2^ee + 6 / 2^(j+1) + (t + 1) / E).
    * pow2_pow, bl_mul: pow2 k = 2^k, bl K t = K t;
    * Good, exists_good, choose_T2: the candidate index and the window bounds;
    * cand_good: the bound for the good candidate.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf119

namespace Found.Owf120

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf27 (StrongOWa GLLaw)
open Found.Owf28 (PredLaw)
open Found.Owf37 (tk)
open Found.Owf40 (CopyLaw)
open Found.Owf43 (HashLaw)
open Found.Owf57 (InvLaw)
open Found.Owf59 (RegLaw)
open Found.Owf81 (kI)
open Found.Owf83 (bl)
open Found.Owf91 (FG)
open Found.Owf93 (sgI)
open Found.Owf94 (pcB)
open Found.Owf100 (RBu)
open Found.Owf101 (gRh)
open Found.Owf110 (kfG)
open Found.Owf111 (LFG)
open Found.Owf115 (exists_div)
open Found.Owf118 (realS unifS)
open Found.Owf5 (pow2_add)

theorem pow2_pow : forall k, pow2 k = 2 ^ k
  | 0 => rfl
  | k + 1 => by
    show pow2 k + pow2 k = 2 ^ k * 2
    rw [pow2_pow k]
    generalize 2 ^ k = x
    lib_nat

theorem bl_mul (K : Nat) : forall t, bl K t = K * t
  | 0 => rfl
  | t + 1 => by
    show K + bl K t = K * t + K
    rw [bl_mul K t, Nat.add_comm]

/-- The candidate index, fixed by the real mean. -/
def Good (t a R P0 c' ee m2 : Nat) : Prop :=
  Exists fun q => Exists fun r => t * a = q * (R * P0) + r /\ r < R * P0 /\
    ((q < c' + 2 * ee /\ m2 = 0) \/ c' + 2 * ee + m2 = q)

theorem exists_good (t a R P0 c' ee : Nat) (hM : 1 <= R * P0) : Exists fun m2 => Good t a R P0 c' ee m2 := by
  have ⟨q, r, hq, hr⟩ := exists_div (R * P0) hM (t * a)
  cases Nat.lt_or_ge q (c' + 2 * ee) with
  | inl h => exact Exists.intro 0 (Exists.intro q (Exists.intro r (And.intro hq (And.intro hr (Or.inl (And.intro h rfl))))))
  | inr h =>
    have ⟨m2, hm2⟩ := Found.Owf10.exists_add _ _ h
    exact Exists.intro m2 (Exists.intro q (Exists.intro r (And.intro hq (And.intro hr (Or.inr hm2)))))

theorem choose_T2 (t a R P0 E c c' ee B0 m2 : Nat) (hR : 1 <= R) (hP : 1 <= P0)
    (hE : E <= c * R) (hE' : t + E <= c' * R) (ha : t * a <= R * B0 * P0) (hg : Good t a R P0 c' ee m2) :
    Exists fun T => t * a + E * P0 <= R * T * P0 /\ m2 <= B0 /\
      ((m2 = 0 /\ T <= c + c' + 2 * ee) \/
       (Exists fun Lam => m2 + 2 * ee = Lam /\ (R * Lam + t + E) * P0 <= t * a /\ T <= Lam + c + c' + 1)) := by
  have hM : 1 <= R * P0 := Found.Owf116.one_le_mul _ _ hR hP
  have ⟨q, r, hq, hr, hcase⟩ := hg
  refine Exists.intro (q + 1 + c) (And.intro ?_ ?_)
  · have h1 : t * a <= q * (R * P0) + R * P0 := by rw [hq]; exact Nat.add_le_add_left (Nat.le_of_lt hr) _
    have h2 : E * P0 <= c * R * P0 := Nat.mul_le_mul_right _ hE
    have e : R * (q + 1 + c) * P0 = q * (R * P0) + R * P0 + c * R * P0 := by lib_nat
    rw [e]
    exact Nat.add_le_add h1 h2
  · have hqB : q <= B0 := by
      cases Nat.lt_or_ge B0 q with
      | inr h => exact h
      | inl h =>
        exfalso
        have h3 : (B0 + 1) * (R * P0) <= q * (R * P0) := Nat.mul_le_mul_right _ h
        have h4 : q * (R * P0) <= t * a := by rw [hq]; exact Nat.le_add_right _ _
        have h5 : R * B0 * P0 + R * P0 = (B0 + 1) * (R * P0) := by lib_nat
        have h6 : R * B0 * P0 < R * B0 * P0 + R * P0 := Nat.lt_add_of_pos_right hM
        rw [h5] at h6
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h6 (Nat.le_trans h3 (Nat.le_trans h4 ha)))
    cases hcase with
    | inl hs =>
      have ⟨hsmall, h0⟩ := hs
      refine And.intro (by rw [h0]; exact Nat.zero_le _) (Or.inl (And.intro h0 ?_))
      have h1 : q + 1 <= c' + 2 * ee := hsmall
      have e : q + 1 + c = c + (q + 1) := Nat.add_comm _ _
      rw [e, Nat.add_assoc]
      exact Nat.add_le_add_left h1 c
    | inr hm2 =>
      refine And.intro ?_ (Or.inr (Exists.intro (m2 + 2 * ee) (And.intro rfl (And.intro ?_ ?_))))
      · exact Nat.le_trans (Nat.le_trans (Nat.le_add_left m2 (c' + 2 * ee)) (Nat.le_of_eq hm2)) hqB
      · have h1 : (R * (m2 + 2 * ee) + t + E) * P0 <= (R * (m2 + 2 * ee) + c' * R) * P0 := by
          rw [Nat.add_assoc]
          exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hE' _)
        have h2 : (R * (m2 + 2 * ee) + c' * R) * P0 = q * (R * P0) := by
          rw [← hm2]
          lib_nat
        have h3 : q * (R * P0) <= t * a := by rw [hq]; exact Nat.le_add_right _ _
        exact Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq h2) h3)
      · rw [← hm2]
        have e : c' + 2 * ee + m2 + 1 + c = m2 + 2 * ee + c + c' + 1 := by lib_nat
        rw [e]
        exact Nat.le_refl _

theorem eight_le (j : Nat) (hj : 2 <= j) : 8 <= pow2 (j + 1) :=
  Found.Owf95.pow2_le 3 (j + 1) (Nat.succ_le_succ hj)

/-- The bound for the good candidate. -/
theorem cand_good (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSV : List Bool -> List Bool -> List Bool -> List Bool) (encR : List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (lg : Nat -> Nat)
    (encPQ : List Bool -> List Bool -> List Bool -> List Bool) (encS : Nat -> List Bool -> List Bool -> List Bool)
    (hw : StrongOWa M encA f) (hil : InvLaw M encA encSV) (hrl : RegLaw M encA encR kI)
    (hgl : GLLaw M encA (FG (kfG lg) f)) (hl : PredLaw M encA) (hcl : CopyLaw M encA encPQ)
    (hhl : HashLaw M encA encS) (D : M.Prog) (b e : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t L G d j ee R Lr Dl m1 m2 : Nat),
      1 <= n -> 1 <= R -> 1 <= d -> 2 <= j -> t + 1 = L * G -> 2 * L * G <= d * d -> L * G <= Lr * R ->
      pow2 n <= count (sgI f (kfG lg) n) (allBits n) * Dl ->
      (2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3 + G * d + j * L) * Dl <= L * G ->
      Good (L * G) (sumL (gRh (pcB (RBu (FG (kfG lg) f) n) (n + n)) R) (allBits (n + n))) R (pow2 (n + n))
        ((n + n) * (G * d + j * L) + Lr) ee m2 ->
      m1 + m2 = bl (n + n) (t + 1) + 1 ->
      realS M encA (FG (kfG lg) f) (LFG (kfG lg) f) D b n a t m1 m2 * 2 * (pe e n + 2) * pow2 ee * pow2 (j + 1) <=
        unifS M encA (LFG (kfG lg) f) D b n a t m1 m2 * (pe e n + 2) * pow2 ee * pow2 (j + 1) +
        pow2 (m2 * bl (n + n) (t + 1)) * pow2 m2 * pow2 (m1 * ((t + 1) * (LFG (kfG lg) f n + (n + 1)))) * pow2 m1 *
          ((pe e n + 2) * 2 * pow2 (j + 1) + (pe e n + 2) * 6 * pow2 ee + (t + 1) * pow2 ee * pow2 (j + 1)) := by
  have ⟨na, ha0⟩ := Found.Owf118.cand_norm M encA (FG (kfG lg) f) (LFG (kfG lg) f) (sgI f (kfG lg)) D b e
    (Found.Owf111.gen_FG M encA encSV encR f Lf hlf lg encPQ encS hw hil hrl hgl hl hcl hhl D b e)
  have ⟨nb, hb0⟩ := Found.Owf119.cand_norm0 M encA (FG (kfG lg) f) (LFG (kfG lg) f) (sgI f (kfG lg)) D b e
    (Found.Owf119.gen_FG0 M encA encSV encR f Lf hlf lg encPQ encS hw hil hrl hgl hl hcl hhl D b e)
  refine Exists.intro (na + nb) (fun n hn a t L G d j ee R Lr Dl m1 m2 hN hR hd hj ht hdd hLr hden hP hgood hm => ?_)
  have hna : na <= n := Nat.le_trans (Nat.le_add_right na nb) hn
  have hnb : nb <= n := Nat.le_trans (Nat.le_add_left nb na) hn
  have hP0 : 1 <= pow2 (n + n) := Found.Owf1.pow2_pos _
  have hDl : 1 <= Dl := by
    cases Dl with
    | zero =>
      exfalso
      have h0 := Nat.le_trans (Found.Owf1.pow2_pos n) hden
      rw [Nat.mul_zero] at h0
      exact Nat.not_succ_le_zero 0 h0
    | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
  -- the window bounds
  have hE : G * (R * (n + n) * d) + j * L * (R * (n + n)) <= (n + n) * (G * d + j * L) * R :=
    Nat.le_of_eq (by lib_nat)
  have hE' : L * G + (G * (R * (n + n) * d) + j * L * (R * (n + n))) <= ((n + n) * (G * d + j * L) + Lr) * R := by
    have e : ((n + n) * (G * d + j * L) + Lr) * R = (G * (R * (n + n) * d) + j * L * (R * (n + n))) + Lr * R := by lib_nat
    rw [e, Nat.add_comm (L * G)]
    exact Nat.add_le_add_left hLr _
  have hsum : sumL (gRh (pcB (RBu (FG (kfG lg) f) n) (n + n)) R) (allBits (n + n)) <= R * (n + n) * pow2 (n + n) :=
    Found.Owf115.sum_le_const _ _ _ (Found.Owf116.gr_le (FG (kfG lg) f) n R)
  have ha : L * G * sumL (gRh (pcB (RBu (FG (kfG lg) f) n) (n + n)) R) (allBits (n + n)) <=
      R * bl (n + n) (t + 1) * pow2 (n + n) := by
    rw [ht, bl_mul]
    refine Nat.le_trans (Nat.mul_le_mul_left _ hsum) (Nat.le_of_eq ?_)
    generalize pow2 (n + n) = P0
    lib_nat
  have ⟨T, hU, hmB, hcase⟩ := choose_T2 (L * G) _ R (pow2 (n + n)) _ _ _ ee _ m2 hR hP0 hE hE' ha hgood
  -- the part bound and the length budget
  have hSP : (2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3 + G * d + j * L) * pow2 (n + (n + 1)) <=
      L * G * sumL (fun u => bv (sgI f (kfG lg) n (tk n u))) (allBits (n + (n + 1))) := by
    rw [Found.Owf109.mean_P]
    refine Found.Owf10.mul_cancel_le Dl _ _ hDl ?_
    have e1 : Dl * ((2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3 + G * d + j * L) * pow2 (n + (n + 1))) =
        ((2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3 + G * d + j * L) * Dl) * pow2 (n + (n + 1)) := by
      generalize pow2 (n + (n + 1)) = P1
      generalize 2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3 + G * d + j * L = X
      lib_nat
    rw [e1]
    refine Nat.le_trans (Nat.mul_le_mul_right _ hP) ?_
    rw [pow2_add n (n + 1)]
    have e2 : Dl * (L * G * (pow2 (n + 1) * count (sgI f (kfG lg) n) (allBits n))) =
        L * G * pow2 (n + 1) * (count (sgI f (kfG lg) n) (allBits n) * Dl) := by
      generalize count (sgI f (kfG lg) n) (allBits n) = C
      generalize pow2 (n + 1) = Q
      lib_nat
    rw [e2]
    have e3 : L * G * (pow2 n * pow2 (n + 1)) = L * G * pow2 (n + 1) * pow2 n := by
      generalize pow2 n = A
      generalize pow2 (n + 1) = Q
      lib_nat
    rw [e3]
    exact Nat.mul_le_mul_left _ hden
  have hSle : 2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3 <= (t + 1) + T := by
    rw [ht]
    refine Nat.le_trans ?_ (Nat.le_add_right _ T)
    refine Nat.le_trans (Nat.le_add_right _ (G * d + j * L)) ?_
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.le_trans (Nat.mul_le_mul_left _ hDl) hP))
    rw [Nat.add_assoc _ (G * d)]
  have ⟨T', hT'⟩ := Found.Owf10.exists_add _ _ hSle
  -- the pseudo window mass
  have hpm := Found.Owf116.pwin_norm (FG (kfG lg) f) n (sgI f (kfG lg) n) R T
    (2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3) L G d j hN hR hd hdd
    hU hSP
  rw [← ht, ← pow2_pow] at hpm
  have hoP : count (fun W => !(Found.Owf101.pwin (FG (kfG lg) f) n (sgI f (kfG lg) n) R T
      (2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3) (t + 1) W)) (allBits (bl (n + (n + 1)) (t + 1))) * pow2 (j + 1) <=
      4 * pow2 (bl (n + (n + 1)) (t + 1)) := by
    refine Nat.le_trans hpm (Nat.le_of_eq ?_)
    generalize pow2 (bl (n + (n + 1)) (t + 1)) = X
    lib_nat
  have hout : count (fun W => !(Found.Owf101.pwin (FG (kfG lg) f) n (sgI f (kfG lg) n) R T
      (2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3) (t + 1) W)) (allBits (bl (n + (n + 1)) (t + 1))) * 2 <=
      pow2 (bl (n + (n + 1)) (t + 1)) := by
    refine Found.Owf10.mul_cancel_le 4 _ _ (Nat.le_add_left 1 3) ?_
    refine Nat.le_trans ?_ hoP
    generalize count (fun W => !(Found.Owf101.pwin (FG (kfG lg) f) n (sgI f (kfG lg) n) R T
      (2 * ((n + n) * (G * d + j * L)) + Lr + 4 * ee + 3) (t + 1) W)) (allBits (bl (n + (n + 1)) (t + 1))) = C
    have e : 4 * (C * 2) = C * 8 := by lib_nat
    rw [e]
    exact Nat.mul_le_mul_left C (eight_le j hj)
  have hK1 : bl (n + (n + 1)) (t + 1) = bl (n + n) (t + 1) + (t + 1) := Found.Owf118.bl_succ (n + n) (t + 1)
  have hfit : m1 + 2 * ee + T' + 1 <= bl (n + (n + 1)) (t + 1) := by
    rw [hK1]
    refine Found.Owf117.fit (t + 1) T _ T' m1 m2 ((n + n) * (G * d + j * L)) ((n + n) * (G * d + j * L) + Lr) ee
      (bl (n + n) (t + 1)) (Nat.le_of_eq (by lib_nat)) hT' hm ?_
    cases hcase with
    | inl h => exact Or.inl h
    | inr h =>
      have ⟨Lam, hL, _, hTL⟩ := h
      exact Or.inr (Exists.intro Lam (And.intro hL hTL))
  have hbig := Found.Owf117.hbig_of _ m1 ee T' _ hfit hout
  cases hcase with
  | inl h =>
    have ⟨h0, _⟩ := h
    subst h0
    exact hb0 n hnb a t m1 ee R T _ T' j hR hT' hbig ((Nat.add_zero m1).symm.trans hm) hoP
  | inr h =>
    have ⟨Lam, hL, hLw, _⟩ := h
    have hLam : pow2 m2 * pow2 (2 * ee) <= pow2 Lam := by
      rw [← hL, pow2_add]
      exact Nat.le_refl _
    have hrm := Found.Owf116.rwin_norm (FG (kfG lg) f) n R Lam L G d j hN hR hd hdd
      (by rw [← Nat.add_assoc] at hLw; exact hLw)
    rw [← ht, ← pow2_pow] at hrm
    exact ha0 n hna a t m1 m2 ee R T _ T' Lam j hR hT' hbig hLam hm hoP hrm

end Found.Owf120

#print axioms Found.Owf120.pow2_pow
#print axioms Found.Owf120.bl_mul
#print axioms Found.Owf120.exists_good
#print axioms Found.Owf120.choose_T2
#print axioms Found.Owf120.eight_le
#print axioms Found.Owf120.cand_good
