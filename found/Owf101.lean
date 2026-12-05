/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 101. found/Owf101 -- the first hash h1 on the windowed pseudo source.  The window of
  piece 95 is restated for any positive block weight h (here the real count gS read off a pseudo
  block).  On the pseudo inputs W whose rounded surprise sum is at most R T and which have at
  least S blocks in P, piece 100 gives
      2^S * #{W' : PBu^t W' = PBu^t W} <= 2^t * 2^T,
  so with S + T' = t + T every such W has at most 2^T' pseudo preimages, and the hash of the
  windowed pseudo source to m bits is 2^(-e)-close to uniform once 2^m 2^(2e) 2^T' <= #window
  (piece 98).
    * gRh, up_win_h, lo_win_h: the window for a positive weight h;
    * pwin: the pseudo window (surprise sum and the number of P blocks);
    * pseudo_win: the preimage bound on the window;
    * h1_lhl: the extractor inequality for h1.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf100

namespace Found.Owf101

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf36 (img)
open Found.Owf37 (tk dp len_tk len_dp)
open Found.Owf73 (clog clog_up clog_dn)
open Found.Owf83 (bl bsum bprod ble_le)
open Found.Owf94 (Gt len_Gt)
open Found.Owf95 (pow_root pow2_mul pow2_le one_le_pow bprod_pow bprod_mono bprod_mono_len pow2_bsum bprod_two)
open Found.Owf55 (filt)
open Found.Owf98 (lhl_win)
open Found.Owf100 (PBu gS pseudo_prod)

/-- The rounded surprise of a positive weight. -/
def gRh (h : List Bool -> Nat) (R : Nat) (u : List Bool) : Nat := clog ((h u) ^ R)

theorem up_win_h (K R T t : Nat) (h : List Bool -> Nat) (w : List Bool) (hR : 1 <= R)
    (hs : bsum K (gRh h R) t w <= R * T) : bprod K h t w <= pow2 T := by
  refine pow_root _ _ R hR ?_
  rw [bprod_pow, ← pow2_mul]
  refine Nat.le_trans (bprod_mono K _ (fun u => pow2 (gRh h R u)) (fun u => clog_up _) t w) ?_
  rw [← pow2_bsum]
  exact pow2_le _ _ hs

theorem lo_win_h (K R T t : Nat) (h : List Bool -> Nat) (hpos : forall u, u.length = K -> 1 <= h u)
    (w : List Bool) (hw : w.length = bl K t) (hR : 1 <= R)
    (hs : R * T + t <= bsum K (gRh h R) t w) : pow2 T <= bprod K h t w := by
  refine pow_root _ _ R hR ?_
  have h1 : pow2 (R * T + t) <= pow2 t * bprod K h t w ^ R := by
    refine Nat.le_trans (pow2_le _ _ hs) ?_
    rw [pow2_bsum, bprod_pow, ← bprod_two]
    refine bprod_mono_len K _ _ (fun u hu => ?_) t w hw
    have hp := one_le_pow _ (hpos u hu) R
    refine Nat.le_trans (clog_dn _ hp) (Nat.le_of_eq ?_)
    generalize h u ^ R = c
    lib_nat
  rw [Found.Owf5.pow2_add, pow2_mul, Nat.mul_comm (pow2 T ^ R) (pow2 t)] at h1
  exact Found.Owf10.mul_cancel_le (pow2 t) _ _ (Found.Owf1.pow2_pos t) h1

section pseudo
variable (F : List Bool -> List Bool) (N LF : Nat) (hF : forall w, w.length = N -> (F w).length = LF)
  (P : List Bool -> Bool)
  (huniq : forall w w', w.length = N -> w'.length = N -> P w = true -> F w' = F w -> w' = w)

/-- The pseudo window. -/
def pwin (R T S t : Nat) (W : List Bool) : Bool :=
  Nat.ble (bsum (N + (N + 1)) (gRh (gS F N) R) t W) (R * T) &&
    Nat.ble S (bsum (N + (N + 1)) (fun u => bv (P (tk N u))) t W)

theorem and_parts (a b : Bool) (h : (a && b) = true) : a = true /\ b = true := by
  cases a with
  | false => exact Bool.noConfusion h
  | true => exact And.intro rfl h

include hF huniq in
/-- The preimage bound on the pseudo window. -/
theorem pseudo_win (R T S T' t : Nat) (hR : 1 <= R) (hT : S + T' = t + T) (W : List Bool)
    (hW : W.length = bl (N + (N + 1)) t) (hg : pwin F N P R T S t W = true) :
    count (fun W' => beqL (Gt (PBu F P N) (N + (N + 1)) t W') (Gt (PBu F P N) (N + (N + 1)) t W))
      (allBits (bl (N + (N + 1)) t)) <= pow2 T' := by
  have ⟨h1, h2⟩ := and_parts _ _ hg
  have hs := ble_le _ _ h1
  have hS := ble_le _ _ h2
  have hp := pseudo_prod F N LF hF P huniq t W hW
  have hup := up_win_h (N + (N + 1)) R T t (gS F N) W hR hs
  generalize count (fun W' => beqL (Gt (PBu F P N) (N + (N + 1)) t W') (Gt (PBu F P N) (N + (N + 1)) t W))
      (allBits (bl (N + (N + 1)) t)) = c at hp
  generalize bsum (N + (N + 1)) (fun u => bv (P (tk N u))) t W = B at hp hS
  have h3 : pow2 S * c <= pow2 S * pow2 T' := by
    have hBS := pow2_le S B hS
    have a1 : pow2 S * c <= pow2 B * c := Nat.mul_le_mul_right c hBS
    have a2 : pow2 B * c <= pow2 t * pow2 T := by
      rw [hp]
      exact Nat.mul_le_mul_left _ hup
    have a3 : pow2 t * pow2 T = pow2 S * pow2 T' := by
      rw [← Found.Owf5.pow2_add, ← Found.Owf5.pow2_add, hT]
    exact Nat.le_trans a1 (Nat.le_trans a2 (Nat.le_of_eq a3))
  exact Found.Owf10.mul_cancel_le (pow2 S) _ _ (Found.Owf1.pow2_pos S) h3

include hF huniq in
/-- The first hash on the windowed pseudo source. -/
theorem h1_lhl (m e R T S T' t : Nat) (hR : 1 <= R) (hT : S + T' = t + T)
    (hbig : pow2 m * pow2 (2 * e) * pow2 T' <= count (pwin F N P R T S t) (allBits (bl (N + (N + 1)) t)))
    (Tst : List Bool -> List Bool -> Bool) :
    sumL (fun s => sumL (fun y => bv (Tst s y) *
        (Found.Owf33.N m (img (Gt (PBu F P N) (N + (N + 1)) t) (filt (pwin F N P R T S t) (allBits (bl (N + (N + 1)) t)))) s y *
          pow2 m)) (allBits m)) (allBits (m * (t * (LF + (N + 1))))) * pow2 e <=
      sumL (fun s => sumL (fun y => bv (Tst s y) * count (pwin F N P R T S t) (allBits (bl (N + (N + 1)) t)))
          (allBits m)) (allBits (m * (t * (LF + (N + 1))))) * pow2 e +
        pow2 (m * (t * (LF + (N + 1)))) * pow2 m * count (pwin F N P R T S t) (allBits (bl (N + (N + 1)) t)) := by
  have hG : forall u, u.length = N + (N + 1) -> (PBu F P N u).length = LF + (N + 1) := by
    intro u hu
    unfold PBu Found.Owf93.PB
    rw [Found.Owf37.len_app, Found.Owf37.len_app, hF _ (len_tk N (N + 1) u hu),
      len_tk N 1 (dp N u) (len_dp N (N + 1) u hu)]
    rfl
  refine lhl_win m (t * (LF + (N + 1))) e (bl (N + (N + 1)) t) T' (Gt (PBu F P N) (N + (N + 1)) t)
    (pwin F N P R T S t) (fun u hu => len_Gt _ _ _ hG t u hu) ?_ hbig Tst
  intro W hW hg
  exact pseudo_win F N LF hF P huniq R T S T' t hR hT W hW hg

end pseudo

end Found.Owf101

#print axioms Found.Owf101.up_win_h
#print axioms Found.Owf101.lo_win_h
#print axioms Found.Owf101.and_parts
#print axioms Found.Owf101.pseudo_win
#print axioms Found.Owf101.h1_lhl
