/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 440. found/Owf440 -- the fuel bound of the hybrid step for the closing theorem
  (T332, Liu--Pass forward for general one-way functions, B6-f 23).

  The input of the step distinguisher is encN (adv n S Lf H L mG pw U W) u (Owf393); its length
  is 2 (sum of the ten parts) + 20, so it is at most 20 X + 20 when every part is at most X.
  For the closing theorem X(N') = 3 N' + cg(N') + 2 B(M) + 2 bD(M) + 40, M = 12 N' + 19, bounds
  every part, the advice word W = <g0, 1^d, Wv bD m w adv> included (m <= M):
    * len_adv, fuel_le, Mx, Xp, bF, len_W, fuel_ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf439

namespace Found.Owf440

open Found.Pnp3 (PE pe pe_mono comp pe_comp)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf123 (lgC)
open Found.Owf147 (tr_len)
open Found.Owf140 (enc_len)
open Found.Owf212 (encN)
open Found.Owf393 (adv)

theorem len_adv (n S Lf H L mG pw : Nat) (U W u : List Bool) :
    (encN (adv n S Lf H L mG pw U W) u).length =
      u.length + u.length + 2 + (n + n + 2 + (S + S + 2 + (Lf + Lf + 2 + (H + H + 2 + (L + L + 2 +
        (mG + mG + 2 + (pw + pw + 2 + (U.length + U.length + 2 + (W.length + W.length + 2 + 0))))))))) := by
  unfold encN adv
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, enc_len, enc_len,
    tr_len, tr_len, tr_len, tr_len, tr_len, tr_len, tr_len]
  rfl

theorem two (a X : Nat) (h : a <= X) : a + a + 2 <= X + X + 2 := Nat.add_le_add_right (Nat.add_le_add h h) 2

theorem fuel_le (X n S Lf H L mG pw : Nat) (U W u : List Bool) (h1 : u.length <= X) (h2 : n <= X) (h3 : S <= X)
    (h4 : Lf <= X) (h5 : H <= X) (h6 : L <= X) (h7 : mG <= X) (h8 : pw <= X) (h9 : U.length <= X)
    (h10 : W.length <= X) : (encN (adv n S Lf H L mG pw U W) u).length <= 20 * X + 20 := by
  rw [len_adv]
  refine Nat.le_trans (Nat.add_le_add (two _ _ h1) (Nat.add_le_add (two _ _ h2) (Nat.add_le_add (two _ _ h3)
    (Nat.add_le_add (two _ _ h4) (Nat.add_le_add (two _ _ h5) (Nat.add_le_add (two _ _ h6) (Nat.add_le_add (two _ _ h7)
    (Nat.add_le_add (two _ _ h8) (Nat.add_le_add (two _ _ h9) (Nat.add_le_add (two _ _ h10) (Nat.le_refl 0))))))))))) ?_
  exact Nat.le_of_eq (by lib_nat)

def Mx : PE := .add (.mul (.c 12) .x) (.c 19)

def Xp (cg bD : PE) : PE :=
  .add (.add (.add (.mul (.c 3) .x) cg) (.add (.mul (.c 2) (comp (Found.Owf438.Bp bD) Mx)) (.mul (.c 2) (comp bD Mx))))
    (.c 40)

def bF (b0 cg bD : PE) : PE := comp b0 (.add (.mul (.c 20) (Xp cg bD)) (.c 20))

theorem len_W (bD : PE) (m d : Nat) (g0 w adv' : List Bool) (hw : w.length = Found.Owf438.eN m)
    (ha : adv'.length <= pe bD m + 1) :
    (Found.Owf391.t3 g0 (tr d) (Found.Owf438.Wv bD m w adv')).length <=
      g0.length + g0.length + 2 + (d + d + 2 + (2 * (pe (Found.Owf438.Bp bD) m + (pe bD m + 1)) + 2 + 0)) := by
  unfold Found.Owf391.t3
  rw [enc_len, enc_len, enc_len, tr_len, Found.Owf438.len_Wv bD m w adv' hw]
  refine Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right ?_ 2) 0) _) _
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left ha _) (Nat.add_le_add_left ha _)) (Nat.le_of_eq ?_)
  generalize pe (Found.Owf438.Bp bD) m = A
  generalize pe bD m + 1 = B
  lib_nat

theorem fuel_ok (b0 cg bD : PE) (n S N' Lf mG m d : Nat) (U g0 w adv' u : List Bool)
    (hN : N' = n + S) (hnS : (n + 1) * n <= S) (hlS : lgC n <= S) (hLf : Lf <= pe cg N') (hmG : mG <= n + 1)
    (hU : U.length = 26 + lgC n) (hu : u.length = n + (S + (Lf + ((n + 1) + (N' + 1))) + 1))
    (hm : m <= 12 * N' + 19) (hd : d <= n + 1) (hg0 : g0.length = lgC n)
    (hw : w.length = Found.Owf438.eN m) (ha : adv'.length <= pe bD m + 1) :
    pe b0 (encN (adv n S Lf ((n + 1) * n) (lgC n) mG (Found.Pnp9.pow2 (lgC n)) U
      (Found.Owf391.t3 g0 (tr d) (Found.Owf438.Wv bD m w adv'))) u).length <= pe (bF b0 cg bD) N' := by
  have eX : pe (Xp cg bD) N' = (N' + N' + N' + pe cg N' + 40) +
      (2 * pe (Found.Owf438.Bp bD) (pe Mx N') + 2 * pe bD (pe Mx N')) := by
    show 3 * N' + pe cg N' + (2 * pe (comp (Found.Owf438.Bp bD) Mx) N' + 2 * pe (comp bD Mx) N') + 40 = _
    rw [pe_comp, pe_comp]
    generalize pe (Found.Owf438.Bp bD) (pe Mx N') = A
    generalize pe bD (pe Mx N') = B
    generalize pe cg N' = C
    lib_nat
  have hY : forall a, a <= N' + N' + N' + 40 -> a <= pe (Xp cg bD) N' := fun a h => by
    rw [eX]
    exact Nat.le_trans h (Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ _) 40) (Nat.le_add_right _ _))
  have hnN : n <= N' := by rw [hN]; exact Nat.le_add_right n S
  have h2n : n + n <= N' := by
    rw [hN]
    refine Nat.add_le_add_left (Nat.le_trans ?_ hnS) n
    exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul n).symm) (Nat.mul_le_mul_right n (Nat.le_add_left 1 n))
  have hSN : S <= N' := by rw [hN]; exact Nat.le_add_left S n
  have hlg := Found.Owf123.lgC_le n
  have hpw : Found.Pnp9.pow2 (lgC n) <= 2 * (n + 2) := by
    have h := Found.Owf123.dl_le n
    refine Found.Pnp101.cancel_r (Nat.le_succ 1) (Nat.le_trans (Nat.le_of_eq (Nat.mul_comm _ 2)) (Nat.le_trans h ?_))
    exact Nat.le_of_eq (by generalize n + 2 = a; lib_nat)
  have lN : forall a, a <= N' -> a <= N' + N' + N' + 40 := fun a h =>
    Nat.le_trans h (Nat.le_trans (Nat.le_add_left N' (N' + N')) (Nat.le_add_right _ 40))
  have l2 : forall a k, a <= (n + n) + k -> k <= 40 -> a <= N' + N' + N' + 40 := fun a k h hk => by
    refine Nat.le_trans h (Nat.le_trans (Nat.add_le_add h2n hk) ?_)
    exact Nat.add_le_add_right (Nat.le_add_left N' (N' + N')) 40
  have cu : u.length <= pe (Xp cg bD) N' := by
    rw [eX, hu]
    have e1 : n + (S + (Lf + ((n + 1) + (N' + 1))) + 1) = (n + S) + n + N' + Lf + 3 := by lib_nat
    rw [e1, <- hN]
    have r1 : N' + n + N' + Lf + 3 <= N' + N' + N' + pe cg N' + 40 :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_left hnN N') N') hLf) (Nat.le_add_left 3 37)
    exact Nat.le_trans r1 (Nat.le_add_right _ _)
  have cW : (Found.Owf391.t3 g0 (tr d) (Found.Owf438.Wv bD m w adv')).length <= pe (Xp cg bD) N' := by
    refine Nat.le_trans (len_W bD m d g0 w adv' hw ha) ?_
    rw [hg0, eX]
    have hmM : m <= pe Mx N' := hm
    have hB := pe_mono _ _ hmM (Found.Owf438.Bp bD)
    have hb := pe_mono _ _ hmM bD
    have q1 : lgC n + lgC n + 2 + (d + d + 2 + (2 * (pe (Found.Owf438.Bp bD) m + (pe bD m + 1)) + 2 + 0)) =
        (lgC n + lgC n + d + d + 8) + (2 * pe (Found.Owf438.Bp bD) m + 2 * pe bD m) := by
      generalize pe (Found.Owf438.Bp bD) m = A
      generalize pe bD m = B
      lib_nat
    rw [q1]
    have q2 : lgC n + lgC n + d + d + 8 <= N' + N' + N' + pe cg N' + 40 := by
      have r1 : lgC n + lgC n + d + d + 8 <= (n + n + 2) + (n + n + 2) + (n + 1) + (n + 1) + 8 :=
        Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hlg hlg) hd) hd) 8
      have r2 : (n + n + 2) + (n + n + 2) + (n + 1) + (n + 1) + 8 = (n + n) + (n + n) + (n + n) + 14 := by lib_nat
      have r3 : (n + n) + (n + n) + (n + n) + 14 <= N' + N' + N' + pe cg N' + 40 :=
        Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h2n h2n) h2n) (Nat.le_add_left 14 26))
          (Nat.add_le_add_right (Nat.le_add_right _ _) 40)
      exact Nat.le_trans r1 (Nat.le_trans (Nat.le_of_eq r2) r3)
    exact Nat.add_le_add q2 (Nat.add_le_add (Nat.mul_le_mul_left 2 hB) (Nat.mul_le_mul_left 2 hb))
  have hlen := fuel_le (pe (Xp cg bD) N') n S Lf ((n + 1) * n) (lgC n) mG (Found.Pnp9.pow2 (lgC n)) U
    (Found.Owf391.t3 g0 (tr d) (Found.Owf438.Wv bD m w adv')) u cu
    (hY _ (lN _ hnN)) (hY _ (lN _ hSN))
    (by rw [eX]; exact Nat.le_trans hLf (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ (N' + N' + N'))
      (Nat.le_add_right _ 40)) (Nat.le_add_right _ _)))
    (hY _ (lN _ (Nat.le_trans hnS hSN))) (hY _ (lN _ (Nat.le_trans hlS hSN)))
    (hY _ (l2 _ 1 (Nat.le_trans hmG (Nat.add_le_add_right (Nat.le_add_left n n) 1)) (Nat.le_add_left 1 39)))
    (hY _ (l2 _ 4 (Nat.le_trans hpw (Nat.le_of_eq (by lib_nat))) (Nat.le_add_left 4 36)))
    (hY _ (l2 _ 28 (by rw [hU]; exact Nat.le_trans (Nat.add_le_add_left hlg 26) (Nat.le_of_eq (by lib_nat)))
      (Nat.le_add_left 28 12)))
    cW
  unfold bF
  rw [pe_comp]
  exact pe_mono _ _ hlen b0

end Found.Owf440

#print axioms Found.Owf440.len_adv
#print axioms Found.Owf440.two
#print axioms Found.Owf440.fuel_le
#print axioms Found.Owf440.len_W
#print axioms Found.Owf440.fuel_ok
