/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 100. found/Owf100 -- the t-fold pseudo source as a map on strings: the real block
  RBu (input w ++ r) and the pseudo block PBu (input w ++ r ++ [c]) are maps of single strings
  whose block preimage counts (piece 94) are the counts wR, wP of piece 93.  With the real count
  gS read off a pseudo block, piece 93 gives pcB PBu = gS on P and 2 gS off P, so over t blocks
      2^(#blocks in P) * #{W' : PBu^t W' = PBu^t W} = 2^t * prod_i gS(W_i),
  the exact pseudo/real relation of the flattening argument (no entropy inequality).
    * hb, RBu, PBu, gS: the single-string maps and the real count of a pseudo block;
    * count_one, split3: one-bit counts and the decomposition of a pseudo block;
    * pcB_RBu, pcB_PBu: the block counts are wR and wP;
    * pcB_sig: pcB PBu = gS + [not P] gS;
    * bprod_sig: the product rule with a doubling off a part;
    * pseudo_prod: the t-fold relation.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf99

namespace Found.Owf100

open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL count_split)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf37 (tk dp len_tk len_dp len_app)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf83 (bl bsum bprod)
open Found.Owf93 (RB PB wR wP wR_on wP_on wP_off)
open Found.Owf94 (Gt pcB prod_pc)

def hb : List Bool -> Bool
  | [] => false
  | b :: _ => b

def RBu (F : List Bool -> List Bool) (N : Nat) (u : List Bool) : List Bool := RB F (tk N u) (dp N u)

def PBu (F : List Bool -> List Bool) (P : List Bool -> Bool) (N : Nat) (u : List Bool) : List Bool :=
  PB F P (tk N u) (tk N (dp N u)) (hb (dp N (dp N u)))

def gS (F : List Bool -> List Bool) (N : Nat) (u : List Bool) : Nat := wR F N (tk N u) (tk N (dp N u))

theorem count_one (h : List Bool -> Bool) : count h (allBits 1) = bv (h [false]) + bv (h [true]) := by
  show 0 + bv (h [true]) + bv (h [false]) = bv (h [false]) + bv (h [true])
  rw [Nat.zero_add, Nat.add_comm]

theorem one_list : forall l : List Bool, l.length = 1 -> l = [hb l]
  | [], h => Nat.noConfusion h
  | [_], _ => rfl
  | _ :: _ :: _, h => Nat.noConfusion (Nat.succ.inj h)

theorem split3 (N : Nat) (u : List Bool) (hu : u.length = N + (N + 1)) :
    u = tk N u ++ (tk N (dp N u) ++ [hb (dp N (dp N u))]) := by
  have h1 := len_dp N (N + 1) u hu
  have h2 := len_dp N 1 (dp N u) h1
  have e2 := one_list _ h2
  have e1 := Found.Owf37.tk_dp N (dp N u)
  have e0 := Found.Owf37.tk_dp N u
  rw [← e2, e1, e0]

section blocks
variable (F : List Bool -> List Bool) (N LF : Nat) (hF : forall w, w.length = N -> (F w).length = LF)

include hF in
theorem hlenF : forall w w', w.length = N -> w'.length = N -> (F w').length = (F w).length :=
  fun w w' hw hw' => (hF w' hw').trans (hF w hw).symm

theorem pcB_RBu (w r : List Bool) (hw : w.length = N) (_hr : r.length = N) :
    pcB (RBu F N) (N + N) (w ++ r) = wR F N w r := by
  unfold pcB
  rw [count_split N N]
  show sumL (fun w' => count (fun s => beqL (RBu F N (w' ++ s)) (RBu F N (w ++ r))) (allBits N)) (allBits N) =
    sumL (fun w' => sumL (fun r' => bv (beqL (RB F w' r') (RB F w r))) (allBits N)) (allBits N)
  have ex : RBu F N (w ++ r) = RB F w r := by
    unfold RBu
    rw [tk_app' N w r hw, dp_app' N w r hw]
  rw [ex]
  refine sumL_congr_mem _ _ _ (fun w' hw'm => ?_)
  have hw' := allBits_len N w' hw'm
  refine Eq.trans (sumL_bv _ _).symm ?_
  refine sumL_congr_mem _ _ _ (fun r' _ => ?_)
  show bv (beqL (RB F (tk N (w' ++ r')) (dp N (w' ++ r'))) (RB F w r)) = bv (beqL (RB F w' r') (RB F w r))
  rw [tk_app' N w' r' hw', dp_app' N w' r' hw']

theorem pcB_PBu (P : List Bool -> Bool) (w r : List Bool) (c : Bool) (hw : w.length = N) (hr : r.length = N) :
    pcB (PBu F P N) (N + (N + 1)) (w ++ (r ++ [c])) = wP F P N w r c := by
  unfold pcB
  rw [count_split (N + 1) N]
  have dec : forall w' r' : List Bool, forall c' : Bool, w'.length = N -> r'.length = N ->
      PBu F P N (w' ++ (r' ++ [c'])) = PB F P w' r' c' := by
    intro w' r' c' hw' hr'
    unfold PBu
    rw [dp_app' N w' _ hw', tk_app' N w' _ hw', tk_app' N r' _ hr', dp_app' N r' _ hr']
    rfl
  rw [dec w r c hw hr]
  unfold wP
  refine sumL_congr_mem _ _ _ (fun w' hw'm => ?_)
  have hw' := allBits_len N w' hw'm
  refine (count_split 1 N _).trans ?_
  refine sumL_congr_mem _ _ _ (fun r' hr'm => ?_)
  have hr' := allBits_len N r' hr'm
  refine (count_one _).trans ?_
  show bv (beqL (PBu F P N (w' ++ (r' ++ [false]))) (PB F P w r c)) +
      bv (beqL (PBu F P N (w' ++ (r' ++ [true]))) (PB F P w r c)) =
    bv (beqL (PB F P w' r' false) (PB F P w r c)) + bv (beqL (PB F P w' r' true) (PB F P w r c))
  rw [dec w' r' false hw' hr', dec w' r' true hw' hr']

include hF in
theorem pcB_sig (P : List Bool -> Bool)
    (huniq : forall w w', w.length = N -> w'.length = N -> P w = true -> F w' = F w -> w' = w)
    (u : List Bool) (hu : u.length = N + (N + 1)) :
    pcB (PBu F P N) (N + (N + 1)) u = gS F N u + bv (!(P (tk N u))) * gS F N u := by
  have hw := len_tk N (N + 1) u hu
  have hr := len_tk N 1 (dp N u) (len_dp N (N + 1) u hu)
  have hs := split3 N u hu
  have hl := hlenF F N LF hF
  rw [hs, pcB_PBu F N P _ _ _ hw hr]
  have eg : gS F N (tk N u ++ (tk N (dp N u) ++ [hb (dp N (dp N u))])) = wR F N (tk N u) (tk N (dp N u)) := by
    unfold gS
    rw [tk_app' N _ _ hw, dp_app' N _ _ hw, tk_app' N _ _ hr]
  rw [eg, tk_app' N _ _ hw]
  cases e : P (tk N u) with
  | true =>
    rw [wP_on F P N hl huniq _ _ _ hw hr e, wR_on F P N hl huniq _ _ hw hr e]
    rfl
  | false =>
    rw [wP_off F P N hl huniq _ _ _ hw e]
    show _ = _ + 1 * _
    rw [Nat.one_mul]

end blocks

/-- The product rule with a doubling off a part. -/
theorem bprod_sig (K : Nat) (b : List Bool -> Bool) (h h' : List Bool -> Nat)
    (hh : forall u, u.length = K -> h u = h' u + bv (!(b u)) * h' u) :
    forall t w, w.length = bl K t ->
      pow2 (bsum K (fun u => bv (b u)) t w) * bprod K h t w = pow2 t * bprod K h' t w
  | 0, _, _ => rfl
  | t + 1, w, hw => by
    show pow2 (bv (b (tk K w)) + bsum K (fun u => bv (b u)) t (dp K w)) * (h (tk K w) * bprod K h t (dp K w)) =
      pow2 (t + 1) * (h' (tk K w) * bprod K h' t (dp K w))
    have ih := bprod_sig K b h h' hh t (dp K w) (len_dp K (bl K t) w hw)
    rw [hh _ (len_tk K (bl K t) w hw), Found.Owf5.pow2_add, Found.Owf5.pow2_add t 1]
    have e1 : pow2 1 = 2 := rfl
    rw [e1]
    revert ih
    generalize pow2 (bsum K (fun u => bv (b u)) t (dp K w)) = S
    generalize bprod K h t (dp K w) = A
    generalize bprod K h' t (dp K w) = B
    generalize pow2 t = T
    generalize h' (tk K w) = x
    intro ih
    cases b (tk K w) with
    | true =>
      show 2 * S * ((x + 0 * x) * A) = T * 2 * (x * B)
      have ez : x + 0 * x = x := by rw [Nat.zero_mul, Nat.add_zero]
      rw [ez]
      have l : 2 * S * (x * A) = 2 * x * (S * A) := by lib_nat
      have r : T * 2 * (x * B) = 2 * x * (T * B) := by lib_nat
      rw [l, r, ih]
    | false =>
      show 1 * S * ((x + 1 * x) * A) = T * 2 * (x * B)
      have l : 1 * S * ((x + 1 * x) * A) = 2 * x * (S * A) := by lib_nat
      have r : T * 2 * (x * B) = 2 * x * (T * B) := by lib_nat
      rw [l, r, ih]

/-- The t-fold pseudo source: 2^(#P blocks) * (pseudo preimage count) = 2^t * prod gS. -/
theorem pseudo_prod (F : List Bool -> List Bool) (N LF : Nat) (hF : forall w, w.length = N -> (F w).length = LF)
    (P : List Bool -> Bool)
    (huniq : forall w w', w.length = N -> w'.length = N -> P w = true -> F w' = F w -> w' = w)
    (t : Nat) (W : List Bool) (hW : W.length = bl (N + (N + 1)) t) :
    pow2 (bsum (N + (N + 1)) (fun u => bv (P (tk N u))) t W) *
      count (fun W' => beqL (Gt (PBu F P N) (N + (N + 1)) t W') (Gt (PBu F P N) (N + (N + 1)) t W))
        (allBits (bl (N + (N + 1)) t)) =
      pow2 t * bprod (N + (N + 1)) (gS F N) t W := by
  have hG : forall u, u.length = N + (N + 1) -> (PBu F P N u).length = LF + (N + 1) := by
    intro u hu
    unfold PBu PB
    rw [len_app, len_app, hF _ (len_tk N (N + 1) u hu), len_tk N 1 (dp N u) (len_dp N (N + 1) u hu)]
    rfl
  rw [prod_pc (PBu F P N) (N + (N + 1)) (LF + (N + 1)) hG t W hW]
  exact bprod_sig (N + (N + 1)) (fun u => P (tk N u)) _ _ (pcB_sig F N LF hF P huniq) t W hW

end Found.Owf100

#print axioms Found.Owf100.count_one
#print axioms Found.Owf100.one_list
#print axioms Found.Owf100.split3
#print axioms Found.Owf100.hlenF
#print axioms Found.Owf100.pcB_RBu
#print axioms Found.Owf100.pcB_PBu
#print axioms Found.Owf100.pcB_sig
#print axioms Found.Owf100.bprod_sig
#print axioms Found.Owf100.pseudo_prod
