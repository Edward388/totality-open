/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 106. found/Owf106 -- the generator assembly, step B (statistical, first hash): on the
  pseudo source Z = Gt PBu (t blocks of N + (N + 1) bits, output length Lo = t (LF + N + 1)) the
  first hash rT m1 (Z W') s1 can be replaced by a uniform y.  For any test Tq(s1, y), with
  B1 = bl (N + (N + 1)) t, Hs = 2^(m1 Lo) and out = #(outside the pseudo window),
      (sum_{s1,W'} [Tq(s1, h1(Z W'))]) * 2^m1 * 2^e
        <= (sum_{s1,y} [Tq(s1, y)]) * 2^B1 * 2^e + Hs 2^m1 2^B1 + out Hs 2^m1 2^e
  under the window hypotheses of piece 101 (inside: h1_lhl and the bucket form of piece 42;
  outside: the trivial bound).  stepB adds this over an outer list of advice values q.
    * win_bucket: the windowed sum as a bucket sum;
    * stepB1, stepB.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf105

namespace Found.Owf106

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count)
open Found.Owf2 (bv)
open Found.Owf8 (sumL len_allBits)
open Found.Owf9 (sumL_mono sumL_add sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr mul_assoc')
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT sumL_const_eq)
open Found.Owf36 (img InL_img)
open Found.Owf41 (sumL_img)
open Found.Owf42 (bucket)
open Found.Owf55 (filt sumL_filt InL_filt)
open Found.Owf83 (bl)
open Found.Owf94 (Gt len_Gt)
open Found.Owf100 (PBu)
open Found.Owf101 (pwin h1_lhl)
open Found.Owf105 (split_w count_le_all bv_mul_le sum_lin)

section stepB
variable (F : List Bool -> List Bool) (N LF : Nat) (hF : forall w, w.length = N -> (F w).length = LF)
  (P : List Bool -> Bool)
  (huniq : forall w w', w.length = N -> w'.length = N -> P w = true -> F w' = F w -> w' = w)
  (m1 e R T S T' t : Nat) (hR : 1 <= R) (hT : S + T' = t + T)
  (hbig : pow2 m1 * pow2 (2 * e) * pow2 T' <= count (pwin F N P R T S t) (allBits (bl (N + (N + 1)) t)))

include hF in
theorem lenZ : forall W, W.length = bl (N + (N + 1)) t ->
    (Gt (PBu F P N) (N + (N + 1)) t W).length = t * (LF + (N + 1)) := by
  have hG : forall u, u.length = N + (N + 1) -> (PBu F P N u).length = LF + (N + 1) := by
    intro u hu
    unfold PBu Found.Owf93.PB
    rw [Found.Owf37.len_app, Found.Owf37.len_app, hF _ (Found.Owf37.len_tk N (N + 1) u hu),
      Found.Owf37.len_tk N 1 (Found.Owf37.dp N u) (Found.Owf37.len_dp N (N + 1) u hu)]
    rfl
  exact fun W hW => len_Gt _ _ _ hG t W hW

include hF in
theorem win_bucket (Tq : List Bool -> List Bool -> Bool) (s1 : List Bool) (hs : s1.length = m1 * (t * (LF + (N + 1)))) :
    sumL (fun W => bv (pwin F N P R T S t W) * bv (Tq s1 (rT m1 (Gt (PBu F P N) (N + (N + 1)) t W) s1)))
        (allBits (bl (N + (N + 1)) t)) =
      sumL (fun y => bv (Tq s1 y) * Found.Owf33.N m1 (img (Gt (PBu F P N) (N + (N + 1)) t)
        (filt (pwin F N P R T S t) (allBits (bl (N + (N + 1)) t)))) s1 y) (allBits m1) := by
  rw [← sumL_filt, ← sumL_img (fun v => bv (Tq s1 (rT m1 v s1)))]
  refine bucket m1 (t * (LF + (N + 1))) _ (fun x hx => ?_) s1 hs (Tq s1)
  have ⟨u, hu, ex⟩ := InL_img _ x _ hx
  rw [ex]
  exact lenZ F N LF hF P t u (allBits_len _ u (InL_filt _ u _ hu))

include hF huniq hR hT hbig in
theorem stepB1 (Tq : List Bool -> List Bool -> Bool) :
    sumL (fun s1 => sumL (fun W => bv (Tq s1 (rT m1 (Gt (PBu F P N) (N + (N + 1)) t W) s1)))
        (allBits (bl (N + (N + 1)) t))) (allBits (m1 * (t * (LF + (N + 1))))) * pow2 m1 * pow2 e <=
      sumL (fun s1 => sumL (fun y => bv (Tq s1 y)) (allBits m1)) (allBits (m1 * (t * (LF + (N + 1))))) *
          pow2 (bl (N + (N + 1)) t) * pow2 e +
        pow2 (m1 * (t * (LF + (N + 1)))) * pow2 m1 * pow2 (bl (N + (N + 1)) t) +
        count (fun W => !(pwin F N P R T S t W)) (allBits (bl (N + (N + 1)) t)) *
          pow2 (m1 * (t * (LF + (N + 1)))) * pow2 m1 * pow2 e := by
  have h1 := h1_lhl F N LF hF P huniq m1 e R T S T' t hR hT hbig Tq
  -- split every inner sum along the window
  have hsp : sumL (fun s1 => sumL (fun W => bv (Tq s1 (rT m1 (Gt (PBu F P N) (N + (N + 1)) t W) s1)))
        (allBits (bl (N + (N + 1)) t))) (allBits (m1 * (t * (LF + (N + 1))))) =
      sumL (fun s1 => sumL (fun W => bv (pwin F N P R T S t W) *
          bv (Tq s1 (rT m1 (Gt (PBu F P N) (N + (N + 1)) t W) s1))) (allBits (bl (N + (N + 1)) t)))
        (allBits (m1 * (t * (LF + (N + 1))))) +
      sumL (fun s1 => sumL (fun W => bv (!(pwin F N P R T S t W)) *
          bv (Tq s1 (rT m1 (Gt (PBu F P N) (N + (N + 1)) t W) s1))) (allBits (bl (N + (N + 1)) t)))
        (allBits (m1 * (t * (LF + (N + 1))))) := by
    rw [← sumL_add]
    exact sumL_congr _ _ (fun s1 => split_w _ _ _) _
  -- inside: the bucket form
  have hin : sumL (fun s1 => sumL (fun W => bv (pwin F N P R T S t W) *
          bv (Tq s1 (rT m1 (Gt (PBu F P N) (N + (N + 1)) t W) s1))) (allBits (bl (N + (N + 1)) t)))
        (allBits (m1 * (t * (LF + (N + 1))))) * pow2 m1 =
      sumL (fun s => sumL (fun y => bv (Tq s y) * (Found.Owf33.N m1 (img (Gt (PBu F P N) (N + (N + 1)) t)
        (filt (pwin F N P R T S t) (allBits (bl (N + (N + 1)) t)))) s y * pow2 m1)) (allBits m1))
        (allBits (m1 * (t * (LF + (N + 1))))) := by
    rw [← sumL_mulR]
    refine sumL_congr_mem _ _ _ (fun s1 hs1 => ?_)
    rw [win_bucket F N LF hF P m1 R T S t Tq s1 (allBits_len _ s1 hs1), ← sumL_mulR]
    exact sumL_congr _ _ (fun y => mul_assoc' _ _ _) _
  -- the uniform side
  have hun : sumL (fun s => sumL (fun y => bv (Tq s y) * count (pwin F N P R T S t) (allBits (bl (N + (N + 1)) t)))
        (allBits m1)) (allBits (m1 * (t * (LF + (N + 1))))) <=
      sumL (fun s1 => sumL (fun y => bv (Tq s1 y)) (allBits m1)) (allBits (m1 * (t * (LF + (N + 1))))) *
        pow2 (bl (N + (N + 1)) t) := by
    rw [← sumL_mulR]
    refine sumL_mono _ _ _ (fun s _ => ?_)
    rw [← sumL_mulR]
    exact sumL_mono _ _ _ (fun y _ => Nat.mul_le_mul_left _ (count_le_all _ _))
  -- outside: trivial
  have hout : sumL (fun s1 => sumL (fun W => bv (!(pwin F N P R T S t W)) *
          bv (Tq s1 (rT m1 (Gt (PBu F P N) (N + (N + 1)) t W) s1))) (allBits (bl (N + (N + 1)) t)))
        (allBits (m1 * (t * (LF + (N + 1))))) <=
      count (fun W => !(pwin F N P R T S t W)) (allBits (bl (N + (N + 1)) t)) * pow2 (m1 * (t * (LF + (N + 1)))) := by
    refine Nat.le_trans ?_ (Nat.le_of_eq (Nat.mul_comm (pow2 (m1 * (t * (LF + (N + 1))))) _))
    rw [← len_allBits (m1 * (t * (LF + (N + 1)))), ← sumL_const_eq]
    refine sumL_mono _ _ _ (fun s1 _ => ?_)
    rw [← sumL_bv]
    exact sumL_mono _ _ _ (fun W _ => Nat.le_trans (Nat.mul_le_mul_left _ (Found.Owf105.bv_le_one _))
      (Nat.le_of_eq (Nat.mul_one _)))
  have hcp := count_le_all (pwin F N P R T S t) (bl (N + (N + 1)) t)
  rw [hsp]
  rw [← hin] at h1
  revert h1 hun hout hcp
  generalize sumL (fun s1 => sumL (fun W => bv (pwin F N P R T S t W) *
    bv (Tq s1 (rT m1 (Gt (PBu F P N) (N + (N + 1)) t W) s1))) (allBits (bl (N + (N + 1)) t)))
    (allBits (m1 * (t * (LF + (N + 1))))) = I1
  generalize sumL (fun s1 => sumL (fun W => bv (!(pwin F N P R T S t W)) *
    bv (Tq s1 (rT m1 (Gt (PBu F P N) (N + (N + 1)) t W) s1))) (allBits (bl (N + (N + 1)) t)))
    (allBits (m1 * (t * (LF + (N + 1))))) = O1
  generalize sumL (fun s => sumL (fun y => bv (Tq s y) * count (pwin F N P R T S t) (allBits (bl (N + (N + 1)) t)))
    (allBits m1)) (allBits (m1 * (t * (LF + (N + 1))))) = Uw
  generalize sumL (fun s1 => sumL (fun y => bv (Tq s1 y)) (allBits m1)) (allBits (m1 * (t * (LF + (N + 1))))) = U
  generalize count (pwin F N P R T S t) (allBits (bl (N + (N + 1)) t)) = cp
  generalize count (fun W => !(pwin F N P R T S t W)) (allBits (bl (N + (N + 1)) t)) = co
  generalize pow2 (m1 * (t * (LF + (N + 1)))) = Hs
  generalize pow2 m1 = M
  generalize pow2 e = E
  generalize pow2 (bl (N + (N + 1)) t) = Bp
  intro h1 hun hout hcp
  have a1 : I1 * M * E <= U * Bp * E + Hs * M * Bp :=
    Nat.le_trans h1 (Nat.add_le_add (Nat.mul_le_mul_right _ hun) (Nat.mul_le_mul_left _ hcp))
  have a2 : O1 * M * E <= co * Hs * M * E := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hout)
  have e1 : (I1 + O1) * M * E = I1 * M * E + O1 * M * E := by lib_nat
  rw [e1]
  exact Nat.add_le_add a1 a2

include hF huniq hR hT hbig in
/-- Step B summed over an outer list of advice values. -/
theorem stepB (Q : List (List Bool)) (Dq : List Bool -> List Bool -> List Bool -> Bool) :
    sumL (fun q => sumL (fun s1 => sumL (fun W => bv (Dq q s1 (rT m1 (Gt (PBu F P N) (N + (N + 1)) t W) s1)))
        (allBits (bl (N + (N + 1)) t))) (allBits (m1 * (t * (LF + (N + 1)))))) Q * pow2 m1 * pow2 e <=
      sumL (fun q => sumL (fun s1 => sumL (fun y => bv (Dq q s1 y)) (allBits m1))
          (allBits (m1 * (t * (LF + (N + 1))))) * pow2 (bl (N + (N + 1)) t)) Q * pow2 e +
        count (fun _ => true) Q * (pow2 (m1 * (t * (LF + (N + 1)))) * pow2 m1 * pow2 (bl (N + (N + 1)) t)) +
        count (fun _ => true) Q * (count (fun W => !(pwin F N P R T S t W)) (allBits (bl (N + (N + 1)) t)) *
          pow2 (m1 * (t * (LF + (N + 1)))) * pow2 m1 * pow2 e) :=
  sum_lin _ _ _ _ _ _ (fun q => stepB1 F N LF hF P huniq m1 e R T S T' t hR hT hbig (Dq q)) Q

end stepB

end Found.Owf106

#print axioms Found.Owf106.lenZ
#print axioms Found.Owf106.win_bucket
#print axioms Found.Owf106.stepB1
#print axioms Found.Owf106.stepB
