/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 118. found/Owf118 -- the generator inequality of piece 111 in normalized form for one
  candidate.  With K0 = bl (n + n) (t + 1), K1 = bl (n + (n + 1)) (t + 1) = K0 + (t + 1), one bit
  of stretch m1 + m2 = K0 + 1, and window masses
      #(outside pwin) 2^(j+1) <= 4 2^K1,   #(outside rwin) 2^(j+1) <= 2 2^K0,
  the acceptances on generator outputs (realS, over 2^(in) seeds) and on uniform strings (unifS,
  over Z = 2^(in + 1) strings) satisfy
      realS 2 E 2^ee 2^(j+1) <= unifS E 2^ee 2^(j+1) + Z (2 E 2^(j+1) + 6 E 2^ee + (t + 1) 2^ee 2^(j+1)),
  i.e. advantage <= 2 / 2^ee + 6 / 2^(j+1) + (t + 1) / E.
    * bl_succ, pow2_K1, pow2_W: length and power identities;
    * norm_core: the arithmetic with atoms;
    * realS, unifS: the two acceptance sums;
    * cand_norm: the normalized inequality from GenIneq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf117

namespace Found.Owf118

open Found.Pnp3 (OM PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf3 (acc)
open Found.Owf8 (sumL)
open Found.Owf20 (rT)
open Found.Owf83 (bl)
open Found.Owf94 (Gt)
open Found.Owf100 (RBu)
open Found.Owf101 (pwin)
open Found.Owf102 (rwin)
open Found.Owf111 (GenIneq)
open Found.Owf5 (pow2_add)

theorem bl_succ (K : Nat) : forall m, bl (K + 1) m = bl K m + m
  | 0 => rfl
  | m + 1 => by
    show (K + 1) + bl (K + 1) m = (K + bl K m) + (m + 1)
    rw [bl_succ K m]
    generalize bl K m = x
    lib_nat

theorem pow2_K1 (n t : Nat) :
    pow2 (bl (n + (n + 1)) (t + 1)) = pow2 (bl (n + n) (t + 1)) * pow2 (t + 1) := by
  show pow2 (bl ((n + n) + 1) (t + 1)) = _
  rw [bl_succ, pow2_add]

theorem pow2_Wg (K : Nat) : forall t, Nat.pow (2 * pow2 K) t * (pow2 K + pow2 K) = pow2 (t + 1) * pow2 (bl K (t + 1))
  | 0 => by
    show 1 * (pow2 K + pow2 K) = (1 + 1) * pow2 K
    generalize pow2 K = x
    lib_nat
  | t + 1 => by
    have e : pow2 (t + 1 + 1) * pow2 (bl K (t + 1 + 1)) = (pow2 (t + 1) * pow2 (bl K (t + 1))) * (2 * pow2 K) := by
      show (pow2 (t + 1) + pow2 (t + 1)) * pow2 (K + bl K (t + 1)) = _
      rw [pow2_add K (bl K (t + 1))]
      generalize pow2 (t + 1) = x
      generalize pow2 K = y
      generalize pow2 (bl K (t + 1)) = z
      lib_nat
    rw [e, ← pow2_Wg K t]
    show Nat.pow (2 * pow2 K) t * (2 * pow2 K) * (pow2 K + pow2 K) = Nat.pow (2 * pow2 K) t * (pow2 K + pow2 K) * (2 * pow2 K)
    generalize Nat.pow (2 * pow2 K) t = A
    generalize pow2 K = x
    lib_nat

theorem pow2_W (n t : Nat) :
    Nat.pow (2 * (pow2 n * pow2 n)) t * (pow2 n * pow2 n + pow2 n * pow2 n) = pow2 (t + 1) * pow2 (bl (n + n) (t + 1)) := by
  rw [← pow2_add]
  exact pow2_Wg (n + n) t

/-- The arithmetic with atoms. -/
theorem norm_core (Rl U E pe1 pj pt pK0 pm1 pm2 pmK pLs oP oR t : Nat)
    (hpos : 1 <= pt * pK0 * pe1) (hm : pm1 * pm2 = 2 * pK0)
    (hoP : oP * pj <= 4 * (pK0 * pt)) (hoR : oR * pj <= 2 * pK0)
    (hG : Rl * pt * pm1 * pm2 * E * pe1 * pe1 <=
      U * (pK0 * pt) * E * pe1 * pe1 +
      ((pmK * pm2) * (pLs * pm1 * (pK0 * pt)) + (pmK * pm2) * (oP * pLs * pm1 * pe1)) * E * pe1 +
      (pmK * pm2) * (pLs * ((t + 1) * (pt * pK0))) * pm1 * pe1 * pe1 +
      (pLs * (pmK * pm2 * pK0) + pLs * (oR * pmK * pm2 * pe1)) * pt * E * pm1 * pe1) :
    Rl * 2 * E * pe1 * pj <=
      U * E * pe1 * pj + pmK * pm2 * pLs * pm1 * (E * 2 * pj + E * 6 * pe1 + (t + 1) * pe1 * pj) := by
  refine Found.Owf10.mul_cancel_le (pt * pK0 * pe1) _ _ hpos ?_
  -- left side
  have e1 : pt * pK0 * pe1 * (Rl * 2 * E * pe1 * pj) = (Rl * pt * pm1 * pm2 * E * pe1 * pe1) * pj := by
    have a1 : (Rl * pt * pm1 * pm2 * E * pe1 * pe1) * pj = (pm1 * pm2) * (Rl * pt * E * pe1 * pe1 * pj) := by lib_nat
    rw [a1, hm]
    lib_nat
  rw [e1]
  refine Nat.le_trans (Nat.mul_le_mul_right pj hG) ?_
  -- right side, term by term
  have e2 : (U * (pK0 * pt) * E * pe1 * pe1 +
      ((pmK * pm2) * (pLs * pm1 * (pK0 * pt)) + (pmK * pm2) * (oP * pLs * pm1 * pe1)) * E * pe1 +
      (pmK * pm2) * (pLs * ((t + 1) * (pt * pK0))) * pm1 * pe1 * pe1 +
      (pLs * (pmK * pm2 * pK0) + pLs * (oR * pmK * pm2 * pe1)) * pt * E * pm1 * pe1) * pj =
      pt * pK0 * pe1 * (U * E * pe1 * pj) + pt * pK0 * pe1 * (pmK * pm2 * pLs * pm1 * (E * 2 * pj)) +
      ((oP * pj) * (pmK * pm2 * pLs * pm1 * pe1 * pe1 * E) + (oR * pj) * (pmK * pm2 * pLs * pm1 * pe1 * pe1 * pt * E)) +
      pt * pK0 * pe1 * (pmK * pm2 * pLs * pm1 * ((t + 1) * pe1 * pj)) := by lib_nat
  rw [e2]
  have c1 : (oP * pj) * (pmK * pm2 * pLs * pm1 * pe1 * pe1 * E) + (oR * pj) * (pmK * pm2 * pLs * pm1 * pe1 * pe1 * pt * E) <=
      pt * pK0 * pe1 * (pmK * pm2 * pLs * pm1 * (E * 6 * pe1)) := by
    refine Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ hoP) (Nat.mul_le_mul_right _ hoR)) (Nat.le_of_eq ?_)
    lib_nat
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left c1 _) _) (Nat.le_of_eq ?_)
  lib_nat

section
variable (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool) (LF : Nat -> Nat)

/-- Acceptances on generator outputs. -/
def realS (D : M.Prog) (b : PE) (n : Nat) (a : List Bool) (t m1 m2 : Nat) : Nat :=
  sumL (fun s1 => sumL (fun W => sumL (fun s => bv (acc M D (pe b n) (encA a
      ((s1 ++ rT m1 (Gt (RBu F n) (n + n) (t + 1) W) s1) ++ (s ++ rT m2 W s)))))
      (allBits (m2 * bl (n + n) (t + 1)))) (allBits (bl (n + n) (t + 1))))
    (allBits (m1 * ((t + 1) * (LF n + (n + 1)))))

/-- Acceptances on uniform strings of the output length. -/
def unifS (D : M.Prog) (b : PE) (n : Nat) (a : List Bool) (t m1 m2 : Nat) : Nat :=
  sumL (fun q => sumL (fun s1 => sumL (fun y => bv (acc M D (pe b n) (encA a ((s1 ++ y) ++ q))))
      (allBits m1)) (allBits (m1 * ((t + 1) * (LF n + (n + 1)))))) (allBits (m2 * bl (n + n) (t + 1) + m2))

/-- The normalized inequality for one candidate. -/
theorem cand_norm (sg : Nat -> List Bool -> Bool) (D : M.Prog) (b e : PE)
    (hG : GenIneq M encA F LF sg D b e) :
    Exists fun n0 => forall n, n0 <= n -> forall (a : List Bool) (t m1 m2 ee R T S T' Lam j : Nat),
      1 <= R -> S + T' = (t + 1) + T ->
      pow2 m1 * pow2 (2 * ee) * pow2 T' <= count (pwin F n (sg n) R T S (t + 1)) (allBits (bl (n + (n + 1)) (t + 1))) ->
      pow2 m2 * pow2 (2 * ee) <= pow2 Lam ->
      m1 + m2 = bl (n + n) (t + 1) + 1 ->
      count (fun W => !(pwin F n (sg n) R T S (t + 1) W)) (allBits (bl (n + (n + 1)) (t + 1))) * pow2 (j + 1) <=
        4 * pow2 (bl (n + (n + 1)) (t + 1)) ->
      count (fun W => !(rwin (RBu F n) (n + n) R Lam (t + 1) W)) (allBits (bl (n + n) (t + 1))) * pow2 (j + 1) <=
        2 * pow2 (bl (n + n) (t + 1)) ->
      realS M encA F LF D b n a t m1 m2 * 2 * (pe e n + 2) * pow2 ee * pow2 (j + 1) <=
        unifS M encA LF D b n a t m1 m2 * (pe e n + 2) * pow2 ee * pow2 (j + 1) +
        pow2 (m2 * bl (n + n) (t + 1)) * pow2 m2 * pow2 (m1 * ((t + 1) * (LF n + (n + 1)))) * pow2 m1 *
          ((pe e n + 2) * 2 * pow2 (j + 1) + (pe e n + 2) * 6 * pow2 ee + (t + 1) * pow2 ee * pow2 (j + 1)) := by
  have ⟨n0, h0⟩ := hG
  refine Exists.intro n0 (fun n hn a t m1 m2 ee R T S T' Lam j hR hS hbig hLam hm hoP hoR => ?_)
  have h := h0 n hn a t m1 m2 ee R T S T' Lam hR hS hbig hLam
  rw [pow2_add (m2 * bl (n + n) (t + 1)) m2, pow2_K1, pow2_W] at h
  rw [pow2_K1] at hoP
  have hpos : 1 <= pow2 (t + 1) * pow2 (bl (n + n) (t + 1)) * pow2 ee :=
    Found.Owf116.one_le_mul _ _ (Found.Owf116.one_le_mul _ _ (Found.Owf1.pow2_pos _) (Found.Owf1.pow2_pos _))
      (Found.Owf1.pow2_pos _)
  have hm' : pow2 m1 * pow2 m2 = 2 * pow2 (bl (n + n) (t + 1)) := by
    rw [← pow2_add, hm, pow2_add, Nat.mul_comm]
    rfl
  exact norm_core _ _ _ _ _ _ _ _ _ _ _ _ _ t hpos hm' hoP hoR h
end

end Found.Owf118

#print axioms Found.Owf118.bl_succ
#print axioms Found.Owf118.pow2_K1
#print axioms Found.Owf118.pow2_Wg
#print axioms Found.Owf118.pow2_W
#print axioms Found.Owf118.norm_core
#print axioms Found.Owf118.cand_norm
