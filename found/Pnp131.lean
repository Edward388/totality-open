/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 131. found/Pnp131 -- a size lower bound for tree-like cutting planes refutations
  of the clique-colouring formulas (proof complexity ladder, step 2).

  A cutting planes refutation p of CC n k c compiles to a monotone real circuit (Pnp114) whose
  output is the interpolant; on graphs with a k-clique it outputs 1 and on c-colourable graphs
  0 (Pnp112). Restricting its input gates to off-diagonal edge variables (Pnp123.restrict)
  keeps both: a transversal clique only has off-diagonal edges, so masking does not change it,
  and masking only lowers a colouring graph (monotonicity, Pnp113.outV_mono). With the
  parameters of Pnp130 (n = (b + 1) b, k = b + 1, c = b, b = D^(2(2t) + t), D = 2 (2t)^2):
      D^(t t) <= 2 (2 m + 1) size(p),   m = mCC n k c (the number of variables).
  Proved: anyI_none, offE_pv, xpos_off, circ_pos, circ_neg, cp_lower.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp130

namespace Found.Pnp131

open Found.Pnp65 (anyI var_inj)
open Found.Pnp96 (anyI_ex)
open Found.Pnp99 (mul_le_l' pow_pos')
open Found.Pnp102 (CPProof falseLine)
open Found.Pnp103 (linesOf)
open Found.Pnp104 (pv mCC CC lin_lt)
open Found.Pnp105 (zle zle_trans)
open Found.Pnp109 (out LeA)
open Found.Pnp110 (isAt)
open Found.Pnp111 (Qc Rc)
open Found.Pnp112 (separate_clique separate_colour)
open Found.Pnp113 (Gate outV outV_mono)
open Found.Pnp114 (compile compile_val compile_len)
open Found.Pnp115 (beq_eq and_true_l and_true_r)
open Found.Pnp120 (zle_out out_zle)
open Found.Pnp123 (offE restrict restrict_eval restrict_inp restrict_len maskX)
open Found.Pnp124 (allSeq allSeq_rng)
open Found.Pnp125 (blt_of_lt)
open Found.Pnp127 (xneg neg_colouring)
open Found.Pnp128 (xpos pos_clique vtx_lt)
open Found.Pnp130 (DP bP mrc_lower)

theorem anyI_none (g : Nat -> Bool) : forall k, (forall j, j < k -> g j = false) -> anyI g k = false
  | 0, _ => rfl
  | k + 1, h => by
    have e1 := anyI_none g k (fun j hj => h j (Nat.lt_trans hj (Nat.lt_succ_self k)))
    have e2 := h k (Nat.lt_succ_self k)
    show (anyI g k || g k) = false
    calc (anyI g k || g k) = (false || false) := by rw [e1, e2]
      _ = false := rfl

theorem offE_pv (n i j : Nat) (hi : i < n) (hj : j < n) (hij : Not (i = j)) : offE n (pv n i j) = true := by
  have a : Nat.blt (pv n i j) (n * n) = true := blt_of_lt _ _ (lin_lt i j n n hi hj)
  have b : anyI (fun i' => Nat.beq (pv n i j) (pv n i' i')) n = false := anyI_none _ n (fun i' hi' => by
    cases e : Nat.beq (pv n i j) (pv n i' i') with
    | false => rfl
    | true =>
      have w := var_inj n i i' j i' hj hi' (beq_eq _ _ e)
      exact absurd (w.1.trans w.2.symm) hij)
  show (Nat.blt (pv n i j) (n * n) && !(anyI (fun i' => Nat.beq (pv n i j) (pv n i' i')) n)) = true
  calc (Nat.blt (pv n i j) (n * n) && !(anyI (fun i' => Nat.beq (pv n i j) (pv n i' i')) n)) = (true && !false) := by rw [a, b]
    _ = true := rfl

/-- Every edge of a transversal clique is off-diagonal, so masking keeps the clique. -/
theorem xpos_off (b k : Nat) (sg : Nat -> Nat) (hs : sg ∈ allSeq b k) :
    LeA (xpos (k * b) b k sg) (maskX (k * b) (xpos (k * b) b k sg)) := by
  intro v hv
  have rg := allSeq_rng b k sg hs
  cases anyI_ex _ k hv with
  | intro l hl =>
    cases anyI_ex _ k hl.2 with
    | intro l' hl' =>
      have ev : v = pv (k * b) (l * b + sg l) (l' * b + sg l') := beq_eq _ _ (and_true_l hl'.2)
      have nl : Not (l = l') := fun e => by
        have t := and_true_r hl'.2
        rw [e, Found.Pnp115.beq_self] at t
        exact Bool.noConfusion t
      have off : offE (k * b) v = true := by
        rw [ev]
        refine offE_pv _ _ _ (vtx_lt b k l _ hl.1 (rg l hl.1)) (vtx_lt b k l' _ hl'.1 (rg l' hl'.1)) (fun e => ?_)
        exact nl (var_inj b l l' _ _ (rg l hl.1) (rg l' hl'.1) e).1
      show (offE (k * b) v && xpos (k * b) b k sg v) = true
      calc (offE (k * b) v && xpos (k * b) b k sg v) = (true && true) := by rw [off, hv]
        _ = true := rfl

/-- The restricted interpolant circuit of a refutation. -/
def circ (n k c : Nat) (p : CPProof (mCC n k c) (linesOf (CC n k c)) falseLine) : List Gate :=
  restrict n (compile (mCC n k c) (linesOf (CC n k c)) (Qc n k) (isAt (mCC n k c) (Qc n k) (Rc n k)) p)

theorem circ_pos (b k c : Nat) (hc : 1 <= c) (p : CPProof (mCC (k * b) k c) (linesOf (CC (k * b) k c)) falseLine)
    (sg : Nat -> Nat) (hs : sg ∈ allSeq b k) : out (outV (xpos (k * b) b k sg) (circ (k * b) k c p)) = true := by
  let x := xpos (k * b) b k sg
  let C0 := compile (mCC (k * b) k c) (linesOf (CC (k * b) k c)) (Qc (k * b) k)
    (isAt (mCC (k * b) k c) (Qc (k * b) k) (Rc (k * b) k)) p
  have h1 : out (outV x C0) = true := by
    rw [compile_val]
    exact separate_clique (k * b) k c hc p x (fun l => l * b + sg l) (pos_clique b k sg hs)
  have mono := outV_mono x (maskX (k * b) x) (xpos_off b k sg hs) C0
  show out (Found.Pnp113.nthV (Found.Pnp113.evalR x (restrict (k * b) C0)) 0) = true
  rw [restrict_eval]
  exact zle_out _ (zle_trans _ _ _ (out_zle _ h1) mono)

theorem circ_neg (n k c : Nat) (hc : 1 <= c) (p : CPProof (mCC n k c) (linesOf (CC n k c)) falseLine)
    (col : Nat -> Nat) (hcol : col ∈ allSeq c n) : out (outV (xneg n col) (circ n k c p)) = false := by
  let x := xneg n col
  let C0 := compile (mCC n k c) (linesOf (CC n k c)) (Qc n k) (isAt (mCC n k c) (Qc n k) (Rc n k)) p
  have h1 : out (outV x C0) = false := by
    rw [compile_val]
    exact separate_colour n k c hc p x col (neg_colouring n c col hcol)
  have mono := outV_mono (maskX n x) x (fun v hv => and_true_r hv) C0
  show out (Found.Pnp113.nthV (Found.Pnp113.evalR x (restrict n C0)) 0) = false
  rw [restrict_eval]
  cases e : out (Found.Pnp113.nthV (Found.Pnp113.evalR (maskX n x) C0) 0) with
  | false => rfl
  | true =>
    have t := zle_out _ (zle_trans _ _ _ (out_zle _ e) mono)
    rw [h1] at t
    exact Bool.noConfusion t

/-- Tree-like cutting planes refutations of clique-colouring formulas are large. -/
theorem cp_lower (t : Nat) (ht : 1 <= t)
    (p : CPProof (mCC ((bP t + 1) * bP t) (bP t + 1) (bP t)) (linesOf (CC ((bP t + 1) * bP t) (bP t + 1) (bP t))) falseLine) :
    DP t ^ (t * t) <= 2 * ((2 * mCC ((bP t + 1) * bP t) (bP t + 1) (bP t) + 1) * p.size) := by
  have hc : 1 <= bP t := pow_pos' (Found.Pnp130.one_le_D t ht) _
  have lo := mrc_lower t ht (circ ((bP t + 1) * bP t) (bP t + 1) (bP t) p)
    (restrict_inp _ _)
    (fun sg hs => circ_pos (bP t) (bP t + 1) (bP t) hc p sg hs)
    (fun col hcol => circ_neg _ _ (bP t) hc p col hcol)
  refine Nat.le_trans lo (mul_le_l' ?_ 2)
  show (restrict _ _).length <= _
  rw [restrict_len]
  exact compile_len _ _ _ _ _ p

end Found.Pnp131

#print axioms Found.Pnp131.anyI_none
#print axioms Found.Pnp131.offE_pv
#print axioms Found.Pnp131.xpos_off
#print axioms Found.Pnp131.circ_pos
#print axioms Found.Pnp131.circ_neg
#print axioms Found.Pnp131.cp_lower
