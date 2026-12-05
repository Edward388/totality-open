/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 420. found/Owf420 -- the generator with the second hash seed in the unused tail
  of the first hash seed (T332, Liu--Pass forward for general one-way functions, B6-f 3).

  With n = nOf (Nl kI) N the seed tail after x has fewer than 2 n + 3 bits beyond the
  (n+1) n bits of hc, so the hash of f x cannot take its (n+1) |f x| seed bits there (the
  padding in Owf379.Gf makes the family non-uniform).  The first hash reads only the first
  K n bits h of hc; the rest z has (n + 1 - K) n bits, enough for the hash of f x when
  |f x| <= n.  So
      Gz w = s ++ (rT K x s ++ rT (n + 1 - K) (f x) (dp (K n) s)),  s = dp n w
  (the seed padded to (n + 1 - K) |f x| bits, so the length is right for every f).
    * Gz, len_Gz: |Gz w| = |w| + 1;
    * Gz_at: Gz on x ++ ((h ++ z) ++ (gW ++ s2)) with valB gW = K <= n + 1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf419

namespace Found.Owf420

open Found.Owf37 (tk dp len_app len_tk len_dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf48 (nOf)
open Found.Owf58 (Nl)
open Found.Owf81 (kI padTo)
open Found.Owf20 (rT)
open Found.Owf99 (cl valB cl_le)
open Found.Owf110 (kfG kfG_le)
open Found.Owf123 (lgC)

def Gz (f : List Bool -> List Bool) (w : List Bool) : List Bool :=
  dp (nOf (Nl kI) w.length) w ++
    (rT (kfG lgC (nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w)) (tk (nOf (Nl kI) w.length) w)
        (dp (nOf (Nl kI) w.length) w) ++
      rT (nOf (Nl kI) w.length + 1 - kfG lgC (nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w))
        (f (tk (nOf (Nl kI) w.length) w))
        (padTo ((nOf (Nl kI) w.length + 1 - kfG lgC (nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w)) *
            (f (tk (nOf (Nl kI) w.length) w)).length)
          (dp (kfG lgC (nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w) * nOf (Nl kI) w.length)
            (dp (nOf (Nl kI) w.length) w))))

theorem len_Gz (f : List Bool -> List Bool) (w : List Bool) :
    (Gz f w).length = w.length + 1 := by
  have ⟨r, hr⟩ := Found.Owf111.decomp w.length
  generalize hn : nOf (Nl kI) w.length = n at hr
  unfold Gz
  rw [hn]
  have hs : (dp n w).length = (n + 1) * n + r := len_dp n _ w hr
  have hx : (tk n w).length = n := len_tk n _ w hr
  have hK := kfG_le lgC n (dp n w)
  generalize kfG lgC n (dp n w) = K at hK
  have h1 : (rT K (tk n w) (dp n w)).length = K := by
    refine Found.Owf58.len_rT_ge K _ _ ?_
    rw [hx, hs]
    exact Nat.le_trans (Nat.mul_le_mul_right n hK) (Nat.le_add_right _ _)
  have h2 : (rT (n + 1 - K) (f (tk n w))
      (padTo ((n + 1 - K) * (f (tk n w)).length) (dp (K * n) (dp n w)))).length = n + 1 - K :=
    Found.Owf58.len_rT_ge _ _ _ (Found.Owf379.padTo_ge _ _)
  rw [len_app, len_app, h1, h2, Found.Owf379.sub_ok K (n + 1) hK, hs, hr]
  show (n + 1) * n + r + (n + 1) = n + ((n + 1) * n + r) + 1
  rw [Nat.add_comm n ((n + 1) * n + r)]
  rfl

theorem Gz_at (f : List Bool -> List Bool) (n r1 K : Nat) (x h z gW s2 : List Bool)
    (hx : x.length = n) (hh : h.length = K * n) (hz : z.length = (n + 1 - K) * n) (hg : gW.length = lgC n)
    (hs2 : s2.length = r1) (hK : valB gW = K) (hKn : K <= n + 1) (hfx : (f x).length <= n)
    (hn : nOf (Nl kI) (Nl kI n + (lgC n + r1)) = n) :
    Gz f (x ++ ((h ++ z) ++ (gW ++ s2))) =
      ((h ++ z) ++ (gW ++ s2)) ++ (rT K x h ++ rT (n + 1 - K) (f x) z) := by
  have hhc : (h ++ z).length = (n + 1) * n := by
    rw [Found.Owf140.lenB_app, hh, hz, <- Found.Owf3.add_mul', Found.Owf379.sub_ok K (n + 1) hKn]
  have hl : (x ++ ((h ++ z) ++ (gW ++ s2))).length = Nl kI n + (lgC n + r1) := by
    rw [len_app, len_app, hhc, len_app, hx, hg, hs2]
    show n + ((n + 1) * n + (lgC n + r1)) = n + (n + 1) * n + (lgC n + r1)
    exact (Nat.add_assoc _ _ _).symm
  unfold Gz
  rw [hl, hn, tk_app' n x _ hx, dp_app' n x _ hx, Found.Owf370.kfG_at n (h ++ z) (gW ++ s2) hhc,
    tk_app' _ gW _ hg, hK, Found.Owf99.cl_eq _ _ hKn]
  rw [Found.Owf81.rT_app_le _ x (h ++ z) (gW ++ s2) (by
    rw [hx, hhc]
    exact Nat.mul_le_mul_right n hKn), Found.Owf77.rT_app K x h z (by rw [hh, hx])]
  rw [Found.Owf140.app_assoc' h z (gW ++ s2), dp_app' _ h _ hh,
    Found.Owf395.padTo_long _ (z ++ (gW ++ s2)) (by
      rw [Found.Owf140.lenB_app, hz]
      exact Nat.le_trans (Nat.mul_le_mul_left _ hfx) (Nat.le_add_right _ _)),
    Found.Owf81.rT_app_le _ (f x) z (gW ++ s2) (by rw [hz]; exact Nat.mul_le_mul_left _ hfx)]

end Found.Owf420

#print axioms Found.Owf420.len_Gz
#print axioms Found.Owf420.Gz_at
