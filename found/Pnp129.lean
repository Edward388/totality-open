/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 129. found/Pnp129 -- the clique-colouring count plugged into the criterion
  (proof complexity ladder, step 2: monotone real circuits on clique-colouring test inputs).

  Let n = k b. A monotone real circuit C whose input gates read only off-diagonal edge
  variables (InpOK (offE n) C), which outputs 1 on every transversal clique xpos sigma
  (sigma in allSeq b k) and 0 on every colouring graph xneg col (col in allSeq c n), satisfies,
  for 2 <= s, r and any f, g with  s <= (2F)^2 -> f <= F  and  r <= V^2 -> g <= V:
      c^f <= |C| (2r)^s   or   b^2 b^g <= s b^g + |C| (2s)^r b^2.
  Proved:
    * hit_le: a set q is hit at most as often as the sum of its single variables;
    * combine: the arithmetic of the positive side, with atoms only;
    * neg_side, pos_side: the two branches of Pnp122.criterion_count with Pnp127.neg_bound and
      Pnp128.pos_cover / pos_one;
    * mrc_bound: the bound above.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp128

namespace Found.Pnp129

open Found.Pnp65 (bv)
open Found.Pnp98 (mul_le_r add_mul')
open Found.Pnp99 (mul_le_l' pow_pos' mul_assoc')
open Found.Pnp101 (cancel_r)
open Found.Pnp115 (anyL lsum lsum_le lsum_const_le)
open Found.Pnp116 (allL)
open Found.Pnp120 (mapL apx nthA allKL allKR)
open Found.Pnp121 (circuit_sizes out_clauses)
open Found.Pnp122 (missB criterion_count lsum_swap)
open Found.Pnp123 (InpOK offE allKL_vars allKR_vars out_vars allKL_distinct allKR_distinct)
open Found.Pnp124 (allSeq allSeq_len lsum_mapL lsum_mul_r len_mapL)
open Found.Pnp127 (xneg neg_bound mem_mapL_inv)
open Found.Pnp128 (xpos pos_cover pos_one pow_le_exp)
open Found.Pnp113 (Gate outV)
open Found.Pnp109 (out)

theorem hit_le (x : Nat -> Bool) : forall q : List Nat, bv (anyL x q) <= lsum (fun v => bv (x v)) q
  | [] => Nat.le_refl 0
  | v :: q => by
    show bv (x v || anyL x q) <= bv (x v) + lsum (fun v => bv (x v)) q
    cases x v with
    | true => exact Nat.le_add_right 1 _
    | false => exact Nat.le_trans (hit_le x q) (Nat.le_of_eq (Nat.zero_add _).symm)

theorem swap23 (a x y : Nat) : (a * x) * y = (a * y) * x := by
  rw [mul_assoc' a x y, mul_assoc' a y x, Nat.mul_comm x y]

/-- The arithmetic of the positive side. -/
theorem combine (P H S s M bb G : Nat) (hpos : 1 <= P) (hP : P <= H + S) (hH : H * bb <= s * P)
    (hS : S * G <= M * P) : bb * G <= s * G + M * bb := by
  have e1 : H * (bb * G) <= (s * G) * P :=
    calc H * (bb * G) = (H * bb) * G := (mul_assoc' H bb G).symm
      _ <= (s * P) * G := mul_le_r hH G
      _ = (s * G) * P := swap23 s P G
  have e2 : S * (bb * G) <= (M * bb) * P :=
    calc S * (bb * G) = S * (G * bb) := congrArg (S * ·) (Nat.mul_comm bb G)
      _ = (S * G) * bb := (mul_assoc' S G bb).symm
      _ <= (M * P) * bb := mul_le_r hS bb
      _ = (M * bb) * P := swap23 M P bb
  refine cancel_r hpos ?_
  calc (bb * G) * P = P * (bb * G) := Nat.mul_comm _ _
    _ <= (H + S) * (bb * G) := mul_le_r hP _
    _ = H * (bb * G) + S * (bb * G) := add_mul' _ _ _
    _ <= (s * G) * P + (M * bb) * P := Nat.add_le_add e1 e2
    _ = (s * G + M * bb) * P := (add_mul' _ _ _).symm

/-- The negative branch: every colouring misses some correction set. -/
theorem neg_side (n c s r f : Nat) (hc : 1 <= c) (hs : 2 <= s) (hr : 2 <= r) (C : List Gate)
    (hC : InpOK (offE n) C) (X : List (Nat -> Bool))
    (hf : forall F, s <= (2 * F) * (2 * F) -> f <= F)
    (h : (mapL (xneg n) (allSeq c n)).length <=
      lsum (fun T => lsum (fun x => bv (missB x T)) (mapL (xneg n) (allSeq c n))) (allKL (apx s r X C))) :
    c ^ f <= C.length * (2 * r) ^ s := by
  have cs := circuit_sizes s r hs hr X C
  rw [len_mapL, allSeq_len] at h
  have hT : forall T, T ∈ allKL (apx s r X C) ->
      lsum (fun x => bv (missB x T)) (mapL (xneg n) (allSeq c n)) * c ^ f <= c ^ n := by
    intro T hT
    rw [lsum_mapL]
    cases neg_bound n c T (allKL_vars (offE n) s r X C hC T hT) (allKL_distinct s r X C T hT) with
    | intro F hF =>
      have fF : f <= F := hf F (Nat.le_trans (Nat.le_of_eq (cs.2.2.1 T hT).symm) hF.1)
      exact Nat.le_trans (mul_le_l' (pow_le_exp c hc f F fF) _) hF.2
  have t1 := lsum_const_le (fun T => lsum (fun x => bv (missB x T)) (mapL (xneg n) (allSeq c n)) * c ^ f)
    (c ^ n) (allKL (apx s r X C)) hT
  have t2 : c ^ n * c ^ f <= (C.length * (2 * r) ^ s) * c ^ n :=
    Nat.le_trans (mul_le_r h (c ^ f))
      (Nat.le_trans (Nat.le_of_eq (lsum_mul_r (fun T => lsum (fun x => bv (missB x T)) (mapL (xneg n) (allSeq c n)))
        (c ^ f) (allKL (apx s r X C))).symm) (Nat.le_trans t1 (mul_le_r cs.1 _)))
  rw [Nat.mul_comm] at t2
  exact cancel_r (pow_pos' hc n) t2

/-- The positive branch: every transversal clique hits q or covers some correction set. -/
theorem pos_side (b k s r g : Nat) (hb : 1 <= b) (hs : 2 <= s) (hr : 2 <= r) (C : List Gate)
    (hC : InpOK (offE (k * b)) C) (X : List (Nat -> Bool))
    (hg : forall V, r <= V * V -> g <= V)
    (q : List Nat) (hq : q ∈ (nthA (apx s r X C) 0).L (0, 0))
    (h : (mapL (xpos (k * b) b k) (allSeq b k)).length <=
      lsum (fun x => bv (anyL x q)) (mapL (xpos (k * b) b k) (allSeq b k)) +
      lsum (fun T => lsum (fun x => bv (allL x T)) (mapL (xpos (k * b) b k) (allSeq b k))) (allKR (apx s r X C))) :
    (b * b) * b ^ g <= s * b ^ g + (C.length * (2 * s) ^ r) * (b * b) := by
  have cs := circuit_sizes s r hs hr X C
  rw [len_mapL, allSeq_len] at h
  have hH : lsum (fun x => bv (anyL x q)) (mapL (xpos (k * b) b k) (allSeq b k)) * (b * b) <= s * b ^ k := by
    rw [lsum_mapL]
    have a1 : lsum (fun sg => bv (anyL (xpos (k * b) b k sg) q)) (allSeq b k) <=
        lsum (fun v => lsum (fun sg => bv (xpos (k * b) b k sg v)) (allSeq b k)) q :=
      Nat.le_trans
        (lsum_le (fun sg => bv (anyL (xpos (k * b) b k sg) q))
          (fun sg => lsum (fun v => bv (xpos (k * b) b k sg v)) q) (allSeq b k)
          (fun sg _ => hit_le (xpos (k * b) b k sg) q))
        (Nat.le_of_eq (lsum_swap (fun sg v => bv (xpos (k * b) b k sg v)) q (allSeq b k)))
    refine Nat.le_trans (mul_le_r a1 (b * b)) ?_
    refine Nat.le_trans (Nat.le_of_eq (lsum_mul_r (fun v => lsum (fun sg => bv (xpos (k * b) b k sg v)) (allSeq b k))
      (b * b) q).symm) ?_
    refine Nat.le_trans (lsum_const_le (fun v => lsum (fun sg => bv (xpos (k * b) b k sg v)) (allSeq b k) * (b * b))
      (b ^ k) q (fun v hv => pos_one b k hb v (out_vars (offE (k * b)) s r X C hC q hq v hv))) ?_
    exact mul_le_r (Nat.le_trans (Nat.le_succ _) (out_clauses s r hs hr X C q hq)) _
  have hS : lsum (fun T => lsum (fun x => bv (allL x T)) (mapL (xpos (k * b) b k) (allSeq b k))) (allKR (apx s r X C)) * b ^ g
      <= (C.length * (2 * s) ^ r) * b ^ k := by
    refine Nat.le_trans (Nat.le_of_eq (lsum_mul_r (fun T => lsum (fun x => bv (allL x T)) (mapL (xpos (k * b) b k) (allSeq b k)))
      (b ^ g) (allKR (apx s r X C))).symm) ?_
    refine Nat.le_trans (lsum_const_le (fun T => lsum (fun x => bv (allL x T)) (mapL (xpos (k * b) b k) (allSeq b k)) * b ^ g)
      (b ^ k) (allKR (apx s r X C)) (fun T hT => ?_)) (mul_le_r cs.2.1 _)
    show lsum (fun x => bv (allL x T)) (mapL (xpos (k * b) b k) (allSeq b k)) * b ^ g <= b ^ k
    rw [lsum_mapL]
    have pc := pos_cover b k hb T (allKR_vars (offE (k * b)) s r X C hC T hT) (allKR_distinct s r X C T hT)
    have gV := hg _ (Nat.le_trans (Nat.le_of_eq (cs.2.2.2 T hT).symm) pc.1)
    exact Nat.le_trans (mul_le_l' (pow_le_exp b hb _ _ gV) _) pc.2
  exact combine (b ^ k) _ _ s _ (b * b) (b ^ g) (pow_pos' hb k) h hH hS

/-- Monotone real circuits on clique-colouring test inputs. -/
theorem mrc_bound (k b c s r f g : Nat) (hb : 1 <= b) (hc : 1 <= c) (hs : 2 <= s) (hr : 2 <= r)
    (C : List Gate) (hC : InpOK (offE (k * b)) C)
    (hP : forall sg, sg ∈ allSeq b k -> out (outV (xpos (k * b) b k sg) C) = true)
    (hN : forall col, col ∈ allSeq c (k * b) -> out (outV (xneg (k * b) col) C) = false)
    (hf : forall F, s <= (2 * F) * (2 * F) -> f <= F)
    (hg : forall V, r <= V * V -> g <= V) :
    c ^ f <= C.length * (2 * r) ^ s \/
      (b * b) * b ^ g <= s * b ^ g + (C.length * (2 * s) ^ r) * (b * b) := by
  have hP' : forall x, x ∈ mapL (xpos (k * b) b k) (allSeq b k) -> out (outV x C) = true := by
    intro x hx
    cases mem_mapL_inv _ x _ hx with
    | intro sg hsg => rw [hsg.2]; exact hP sg hsg.1
  have hN' : forall x, x ∈ mapL (xneg (k * b)) (allSeq c (k * b)) -> out (outV x C) = false := by
    intro x hx
    cases mem_mapL_inv _ x _ hx with
    | intro col hcol => rw [hcol.2]; exact hN col hcol.1
  cases criterion_count s r C _ _ hP' hN' with
  | inl h => exact Or.inl (neg_side (k * b) c s r f hc hs hr C hC _ hf h)
  | inr h =>
    cases h with
    | intro q hq => exact Or.inr (pos_side b k s r g hb hs hr C hC _ hg q hq.1 hq.2)

end Found.Pnp129

#print axioms Found.Pnp129.hit_le
#print axioms Found.Pnp129.swap23
#print axioms Found.Pnp129.combine
#print axioms Found.Pnp129.neg_side
#print axioms Found.Pnp129.pos_side
#print axioms Found.Pnp129.mrc_bound
