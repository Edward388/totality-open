/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 379. found/Owf379 -- the one-bit generator of the general forward direction
  (T332, Liu--Pass forward for general one-way functions, C2e (e) 1).

  On N-bit inputs, with n = nOf (Nl kI) N as for FG, w = x ++ s, s = hc ++ rest, K the guess
  read from s (kfG lgC), g = the next lgC n bits and s2 the rest after them:
      Gf w = s ++ (rT K x s ++ rT (n + 1 - K) (f x) (padTo ((n + 1) |f x|) s2)).
  The first hash compresses x inside its fibre, the second compresses f x; together n + 1 bits,
  so Gf stretches by one bit.  FG w shows s, f x and the first hash, so a distinguisher for Gf
  becomes a distinguisher for FG.
    * sub_ok: K <= M -> K + (M - K) = M (by hand);
    * padTo_ge: m <= |padTo m l|;
    * Gf, len_Gf: |Gf w| = |w| + 1;
    * Gf_at: Gf on x ++ (hc ++ (g ++ s2)) with the guess cl (valB g) (n + 1).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf378

namespace Found.Owf379

open Found.Owf37 (tk dp len_app len_tk len_dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf48 (nOf)
open Found.Owf58 (Nl)
open Found.Owf81 (padTo kI)
open Found.Owf20 (rT)
open Found.Owf99 (cl valB cl_le)
open Found.Owf110 (kfG kfG_le)
open Found.Owf123 (lgC)

theorem ss (M : Nat) : forall K : Nat, (M + 1) - (K + 1) = M - K
  | 0 => rfl
  | K + 1 => congrArg Nat.pred (ss M K)

theorem sub_le' (M : Nat) : forall K : Nat, M - K <= M
  | 0 => Nat.le_refl M
  | K + 1 => Nat.le_trans (Nat.pred_le (M - K)) (sub_le' M K)

theorem sub_ok : forall K M : Nat, K <= M -> K + (M - K) = M
  | 0, M, _ => Nat.zero_add M
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | K + 1, M + 1, h => by
    rw [ss M K, Nat.succ_add, sub_ok K M (Nat.le_of_succ_le_succ h)]

theorem padTo_ge : forall (m : Nat) (l : List Bool), m <= (padTo m l).length
  | 0, _ => Nat.zero_le _
  | m + 1, [] => Nat.succ_le_succ (padTo_ge m [])
  | m + 1, _ :: l => Nat.succ_le_succ (padTo_ge m l)

def Gf (f : List Bool -> List Bool) (w : List Bool) : List Bool :=
  dp (nOf (Nl kI) w.length) w ++
    (rT (kfG lgC (nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w)) (tk (nOf (Nl kI) w.length) w)
        (dp (nOf (Nl kI) w.length) w) ++
      rT (nOf (Nl kI) w.length + 1 - kfG lgC (nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w))
        (f (tk (nOf (Nl kI) w.length) w))
        (padTo ((nOf (Nl kI) w.length + 1) * (f (tk (nOf (Nl kI) w.length) w)).length)
          (dp (lgC (nOf (Nl kI) w.length)) (dp ((nOf (Nl kI) w.length + 1) * nOf (Nl kI) w.length)
            (dp (nOf (Nl kI) w.length) w)))))

theorem len_Gf (f : List Bool -> List Bool) (w : List Bool) : (Gf f w).length = w.length + 1 := by
  have ⟨r, hr⟩ := Found.Owf111.decomp w.length
  generalize hn : nOf (Nl kI) w.length = n at hr
  unfold Gf
  rw [hn]
  have hs : (dp n w).length = (n + 1) * n + r := len_dp n _ w hr
  have hx : (tk n w).length = n := len_tk n _ w hr
  have hK := kfG_le lgC n (dp n w)
  generalize kfG lgC n (dp n w) = K at hK
  have h1 : (rT K (tk n w) (dp n w)).length = K := by
    refine Found.Owf58.len_rT_ge K _ _ ?_
    rw [hx, hs]
    exact Nat.le_trans (Nat.mul_le_mul_right n hK) (Nat.le_add_right _ _)
  generalize hy : f (tk n w) = y
  have h2 : (rT (n + 1 - K) y (padTo ((n + 1) * y.length) (dp (lgC n) (dp ((n + 1) * n) (dp n w))))).length
      = n + 1 - K := by
    refine Found.Owf58.len_rT_ge _ _ _ (Nat.le_trans ?_ (padTo_ge _ _))
    exact Nat.mul_le_mul_right _ (sub_le' (n + 1) K)
  rw [len_app, len_app, h1, h2, sub_ok K (n + 1) hK, hs, hr]
  show (n + 1) * n + r + (n + 1) = n + ((n + 1) * n + r) + 1
  rw [Nat.add_comm n ((n + 1) * n + r)]
  rfl

theorem Gf_at (f : List Bool -> List Bool) (n r1 : Nat) (x hc g s2 : List Bool)
    (hx : x.length = n) (hhc : hc.length = (n + 1) * n) (hg : g.length = lgC n) (hs2 : s2.length = r1)
    (hn : nOf (Nl kI) (Nl kI n + (lgC n + r1)) = n) :
    Gf f (x ++ (hc ++ (g ++ s2))) =
      (hc ++ (g ++ s2)) ++
        (rT (cl (valB g) (n + 1)) x hc ++
          rT (n + 1 - cl (valB g) (n + 1)) (f x) (padTo ((n + 1) * (f x).length) s2)) := by
  have hl : (x ++ (hc ++ (g ++ s2))).length = Nl kI n + (lgC n + r1) := by
    rw [len_app, len_app, len_app, hx, hhc, hg, hs2]
    show n + ((n + 1) * n + (lgC n + r1)) = n + (n + 1) * n + (lgC n + r1)
    exact (Nat.add_assoc _ _ _).symm
  unfold Gf
  rw [hl, hn, tk_app' n x _ hx, dp_app' n x _ hx, dp_app' _ hc _ hhc, dp_app' _ g _ hg,
    Found.Owf370.kfG_at n hc (g ++ s2) hhc, tk_app' _ g _ hg]
  rw [Found.Owf81.rT_app_le _ x hc (g ++ s2) (by
    rw [hx, hhc]
    exact Nat.mul_le_mul_right n (cl_le _ _))]

end Found.Owf379

#print axioms Found.Owf379.ss
#print axioms Found.Owf379.sub_le'
#print axioms Found.Owf379.sub_ok
#print axioms Found.Owf379.padTo_ge
#print axioms Found.Owf379.len_Gf
#print axioms Found.Owf379.Gf_at
