/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 176. found/Pnp176 -- general (dag-like) cutting planes proofs, their interpolant
  circuit, and the size lower bound for clique-colouring (proof complexity ladder, step 2;
  Pudlak 1997, without the tree-like restriction).

  A dag proof is a list of steps, newest first; a step is an axiom, x_i >= 0, x_i <= 1, the sum
  of two earlier lines, a multiple or a floor division of an earlier line, where "earlier line
  a" is entry a of the lines of the tail (lines, nthL). Valid checks that every reference is in
  range, axioms are in F and divisions are correct. Every line of a valid dag proof has a
  tree proof (Pnp102) whose interpolant (Pnp108) is read off one circuit circD S built with
  2 m + 1 gates per step: an A-axiom is the linear chain of Pnp114, other steps one gate
  padded with constants, and a reference to line a is a reference to gate (2 m + 1) a of the
  tail circuit (tree_ex). So the circuit has (2 m + 1) |S| gates (circD_len) and computes the
  interpolant of the refutation (dag_tree). With Pnp112, Pnp123 and Pnp130 as in Pnp131:
      D^(t t) <= 2 (2 m + 1) |S|        for every dag cutting planes refutation S of CC
  (cp_lower_dag), where |S| is the number of lines.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp131

namespace Found.Pnp176

open Found.Pnp65 (bv)
open Found.Pnp95 (sumI)
open Found.Pnp97 (sumI_ext)
open Found.Pnp98 (mul_add')
open Found.Pnp99 (mul_le_l' mul_assoc' pow_pos')
open Found.Pnp102 (nth0 unitL Line CPProof falseLine addLine mulLine DivOK)
open Found.Pnp103 (linesOf)
open Found.Pnp104 (mCC CC)
open Found.Pnp105 (zdiv zle_trans)
open Found.Pnp107 (vS)
open Found.Pnp108 (interp selP nQ)
open Found.Pnp109 (out)
open Found.Pnp110 (isAt)
open Found.Pnp111 (Qc Rc)
open Found.Pnp112 (separate_clique separate_colour)
open Found.Pnp113 (Gate nthV gval evalR outV outV_mono)
open Found.Pnp114 (WFc evalR_len nthV_app_lt nthV_app_len evalR_app addf addf_mono mulf mulf_mono
  divf divf_mono linG linG_len linG_wf linG_val len_app mul_one' selC kap)
open Found.Pnp115 (and_true_r)
open Found.Pnp120 (zle_out out_zle)
open Found.Pnp123 (restrict restrict_eval restrict_inp restrict_len maskX)
open Found.Pnp124 (allSeq)
open Found.Pnp127 (xneg neg_colouring)
open Found.Pnp128 (xpos pos_clique)
open Found.Pnp130 (DP bP mrc_lower)
open Found.Pnp131 (xpos_off)

/-- Entry j of a line list (newest first), the false line past the end. -/
def nthL : List Line -> Nat -> Line
  | [], _ => falseLine
  | L :: _, 0 => L
  | _ :: l, j + 1 => nthL l j

inductive St where
  | ax (L : Line) : St
  | nonneg (i : Nat) : St
  | le1 (i : Nat) : St
  | add (a b : Nat) : St
  | mul (k a : Nat) : St
  | div (c a : Nat) (B : Line) : St

/-- The line derived by a step on top of the lines ls of the tail. -/
def lineSt (ls : List Line) : St -> Line
  | .ax L => L
  | .nonneg i => Line.mk (unitL i) [] 0 0
  | .le1 i => Line.mk [] (unitL i) 1 0
  | .add a b => addLine (nthL ls a) (nthL ls b)
  | .mul k a => mulLine k (nthL ls a)
  | .div _ _ B => B

def lines : List St -> List Line
  | [] => []
  | s :: S => lineSt (lines S) s :: lines S

def VSt (F : List Line) (ls : List Line) : St -> Prop
  | .ax L => L ∈ F
  | .nonneg _ => True
  | .le1 _ => True
  | .add a b => a < ls.length /\ b < ls.length
  | .mul _ a => a < ls.length
  | .div c a B => a < ls.length /\ DivOK c (nthL ls a) B

def Valid (F : List Line) : List St -> Prop
  | [] => True
  | s :: S => VSt F (lines S) s /\ Valid F S

theorem lines_len : forall S : List St, (lines S).length = S.length
  | [] => rfl
  | _ :: S => congrArg (· + 1) (lines_len S)

/-- n constant gates. -/
def pad : Nat -> List Gate
  | 0 => []
  | n + 1 => Gate.cst (0, 0) :: pad n

theorem pad_len : forall n, (pad n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (pad_len n)

theorem pad_wf : forall n, WFc (pad n)
  | 0 => True.intro
  | n + 1 => And.intro True.intro (pad_wf n)

section
variable (m : Nat) (Q : Nat -> Bool) (isA : Line -> Bool)

/-- The gate of line a of the tail, seen from the top gate of a block. -/
def rf (a : Nat) : Nat := 2 * m + (2 * m + 1) * a

def blk : St -> List Gate
  | .ax L => selC (isA L) (linG (kap Q L.P) L.d L.e m) (Gate.cst (0, 0) :: pad (2 * m))
  | .nonneg _ => Gate.cst (0, 0) :: pad (2 * m)
  | .le1 i => Gate.cst (selP (Q i) (1, 0) (0, 0)) :: pad (2 * m)
  | .add a b => Gate.op addf addf_mono (rf m a) (rf m b) :: pad (2 * m)
  | .mul k a => Gate.op (mulf k) (mulf_mono k) (rf m a) (rf m a) :: pad (2 * m)
  | .div c a _ => Gate.op (divf (c - 1)) (divf_mono (c - 1)) (rf m a) (rf m a) :: pad (2 * m)

def circD : List St -> List Gate
  | [] => []
  | s :: S => blk m Q isA s ++ circD S

theorem blk_len (s : St) : (blk m Q isA s).length = 2 * m + 1 := by
  cases s with
  | ax L =>
    show (selC (isA L) _ _).length = _
    cases isA L with
    | true => exact linG_len _ _ _ m
    | false => exact congrArg (· + 1) (pad_len _)
  | nonneg _ => exact congrArg (· + 1) (pad_len _)
  | le1 _ => exact congrArg (· + 1) (pad_len _)
  | add _ _ => exact congrArg (· + 1) (pad_len _)
  | mul _ _ => exact congrArg (· + 1) (pad_len _)
  | div _ _ _ => exact congrArg (· + 1) (pad_len _)

theorem circD_len : forall S : List St, (circD m Q isA S).length = (2 * m + 1) * S.length
  | [] => rfl
  | s :: S => by
    show (blk m Q isA s ++ circD m Q isA S).length = (2 * m + 1) * (S.length + 1)
    rw [len_app, blk_len, circD_len S, mul_add', mul_one', Nat.add_comm]

/-- A one-gate block on top of the padding and a tail circuit. -/
theorem one_eval (x : Nat -> Bool) (g : Gate) (C : List Gate) :
    evalR x ((g :: pad (2 * m)) ++ C) =
      (gval x (evalR x (pad (2 * m)) ++ evalR x C) g :: evalR x (pad (2 * m))) ++ evalR x C := by
  show gval x (evalR x (pad (2 * m) ++ C)) g :: evalR x (pad (2 * m) ++ C) = _
  rw [evalR_app x C _ (pad_wf _)]
  rfl

theorem pad_ref (x : Nat -> Bool) (C : List Gate) (a : Nat) :
    nthV (evalR x (pad (2 * m)) ++ evalR x C) (rf m a) = nthV (evalR x C) ((2 * m + 1) * a) := by
  have t := nthV_app_len (evalR x (pad (2 * m))) (evalR x C) ((2 * m + 1) * a)
  rw [evalR_len, pad_len] at t
  exact t

theorem blk_eval (x : Nat -> Bool) (s : St) (C : List Gate) :
    exists V : List (Nat × Nat), evalR x (blk m Q isA s ++ C) = V ++ evalR x C /\ V.length = 2 * m + 1 := by
  have one : forall g : Gate, exists V : List (Nat × Nat),
      evalR x ((g :: pad (2 * m)) ++ C) = V ++ evalR x C /\ V.length = 2 * m + 1 := fun g =>
    Exists.intro _ (And.intro (one_eval m x g C)
      (by show (evalR x (pad (2 * m))).length + 1 = _; rw [evalR_len, pad_len]))
  cases s with
  | ax L =>
    show exists V, evalR x (selC (isA L) _ _ ++ C) = _ /\ _
    cases isA L with
    | true =>
      exact Exists.intro _ (And.intro (evalR_app x C _ (linG_wf _ _ _ m))
        (by rw [evalR_len]; exact linG_len _ _ _ m))
    | false => exact one _
  | nonneg _ => exact one _
  | le1 _ => exact one _
  | add _ _ => exact one _
  | mul _ _ => exact one _
  | div _ _ _ => exact one _

theorem w_succ (j : Nat) : (2 * m + 1) * (j + 1) = 2 * m + 1 + (2 * m + 1) * j := by
  rw [mul_add', mul_one', Nat.add_comm]

theorem tail_val (x : Nat -> Bool) (s : St) (S : List St) (j : Nat) :
    nthV (evalR x (circD m Q isA (s :: S))) ((2 * m + 1) * (j + 1)) =
      nthV (evalR x (circD m Q isA S)) ((2 * m + 1) * j) := by
  have ⟨V, hV, hl⟩ := blk_eval m Q isA x s (circD m Q isA S)
  show nthV (evalR x (blk m Q isA s ++ circD m Q isA S)) _ = _
  rw [hV, w_succ, ← hl]
  exact nthV_app_len V _ _

theorem tree_ex (F : List Line) :
    forall S : List St, Valid F S -> forall j, j < S.length ->
      exists p : CPProof m F (nthL (lines S) j),
        forall x, interp m F Q isA x p = nthV (evalR x (circD m Q isA S)) ((2 * m + 1) * j)
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | s :: S, hv, j, hj => by
    have ih := tree_ex F S hv.2
    cases j with
    | succ j =>
      have ⟨p, hp⟩ := ih j (Nat.lt_of_succ_lt_succ hj)
      exact Exists.intro p (fun x => Eq.trans (hp x) (tail_val m Q isA x s S j).symm)
    | zero =>
      have hs := hv.1
      have hd : forall g : Gate, forall x,
          nthV (evalR x ((g :: pad (2 * m)) ++ circD m Q isA S)) ((2 * m + 1) * 0) =
            gval x (evalR x (pad (2 * m)) ++ evalR x (circD m Q isA S)) g := fun g x => by
        rw [one_eval]
        rfl
      cases s with
      | ax L =>
        have hs : L ∈ F := hs
        refine Exists.intro (CPProof.ax L hs) (fun x => ?_)
        show _ = nthV (evalR x (selC (isA L) _ _ ++ circD m Q isA S)) ((2 * m + 1) * 0)
        cases eA : isA L with
        | true =>
          have ei : interp m F Q isA x (CPProof.ax L hs) = (vS m (nQ Q) L.P x + L.d, L.e) := by
            show selP (isA L) _ _ = _
            rw [eA]; rfl
          have es : sumI (fun t => kap Q L.P t * bv (x t)) m = vS m (nQ Q) L.P x :=
            sumI_ext _ _ (fun t => mul_assoc' _ _ _) m
          show _ = nthV (evalR x (linG (kap Q L.P) L.d L.e m ++ circD m Q isA S)) 0
          refine Eq.trans ei ?_
          rw [evalR_app x _ _ (linG_wf _ _ _ m),
            nthV_app_lt _ _ 0 (by rw [evalR_len, linG_len]; exact Nat.succ_pos _), linG_val, es,
            Nat.add_comm L.d]
        | false =>
          have ei : interp m F Q isA x (CPProof.ax L hs) = (0, 0) := by
            show selP (isA L) _ _ = _
            rw [eA]; rfl
          show _ = nthV (evalR x ((Gate.cst (0, 0) :: pad (2 * m)) ++ circD m Q isA S)) ((2 * m + 1) * 0)
          refine Eq.trans ei ?_
          rw [hd]
          rfl
      | nonneg i =>
        exact Exists.intro (CPProof.nonneg i) (fun x => (hd (Gate.cst (0, 0)) x).symm)
      | le1 i =>
        exact Exists.intro (CPProof.le1 i) (fun x => (hd (Gate.cst (selP (Q i) (1, 0) (0, 0))) x).symm)
      | add a b =>
        have ha : a < S.length := by rw [← lines_len]; exact hs.1
        have hb : b < S.length := by rw [← lines_len]; exact hs.2
        have ⟨pa, hpa⟩ := ih a ha
        have ⟨pb, hpb⟩ := ih b hb
        refine Exists.intro (CPProof.add _ _ pa pb) (fun x => ?_)
        show _ = nthV (evalR x ((Gate.op addf addf_mono (rf m a) (rf m b) :: pad (2 * m)) ++ circD m Q isA S))
          ((2 * m + 1) * 0)
        rw [hd]
        show _ = addf (nthV (evalR x (pad (2 * m)) ++ evalR x (circD m Q isA S)) (rf m a))
          (nthV (evalR x (pad (2 * m)) ++ evalR x (circD m Q isA S)) (rf m b))
        rw [pad_ref, pad_ref, ← hpa x, ← hpb x]
        rfl
      | mul k a =>
        have ha : a < S.length := by rw [← lines_len]; exact hs
        have ⟨pa, hpa⟩ := ih a ha
        refine Exists.intro (CPProof.mul k _ pa) (fun x => ?_)
        show _ = nthV (evalR x ((Gate.op (mulf k) (mulf_mono k) (rf m a) (rf m a) :: pad (2 * m)) ++
          circD m Q isA S)) ((2 * m + 1) * 0)
        rw [hd]
        show _ = mulf k (nthV (evalR x (pad (2 * m)) ++ evalR x (circD m Q isA S)) (rf m a))
          (nthV (evalR x (pad (2 * m)) ++ evalR x (circD m Q isA S)) (rf m a))
        rw [pad_ref, ← hpa x]
        rfl
      | div c a B =>
        have ha : a < S.length := by rw [← lines_len]; exact hs.1
        have ⟨pa, hpa⟩ := ih a ha
        refine Exists.intro (CPProof.div c _ B pa hs.2) (fun x => ?_)
        show _ = nthV (evalR x ((Gate.op (divf (c - 1)) (divf_mono (c - 1)) (rf m a) (rf m a) :: pad (2 * m)) ++
          circD m Q isA S)) ((2 * m + 1) * 0)
        rw [hd]
        show _ = divf (c - 1) (nthV (evalR x (pad (2 * m)) ++ evalR x (circD m Q isA S)) (rf m a))
          (nthV (evalR x (pad (2 * m)) ++ evalR x (circD m Q isA S)) (rf m a))
        rw [pad_ref, ← hpa x]
        rfl

theorem interp_cast (F : List Line) {L L' : Line} (h : L = L') (p : CPProof m F L) (x : Nat -> Bool) :
    interp m F Q isA x (h ▸ p) = interp m F Q isA x p := by
  cases h
  rfl

/-- A valid dag refutation has a tree refutation whose interpolant the dag circuit computes. -/
theorem dag_tree (F : List Line) (S : List St) (hv : Valid F S) (hS : 0 < S.length)
    (hf : nthL (lines S) 0 = falseLine) :
    exists p : CPProof m F falseLine, forall x, interp m F Q isA x p = outV x (circD m Q isA S) := by
  have ⟨p, hp⟩ := tree_ex m Q isA F S hv 0 hS
  exact Exists.intro (hf ▸ p) (fun x => by rw [interp_cast]; exact hp x)

end

/-- The restricted dag interpolant circuit. -/
def circG (n k c : Nat) (S : List St) : List Gate :=
  restrict n (circD (mCC n k c) (Qc n k) (isAt (mCC n k c) (Qc n k) (Rc n k)) S)

theorem circG_pos (b k c : Nat) (hc : 1 <= c) (S : List St) (hv : Valid (linesOf (CC (k * b) k c)) S)
    (hS : 0 < S.length) (hf : nthL (lines S) 0 = falseLine)
    (sg : Nat -> Nat) (hs : sg ∈ allSeq b k) : out (outV (xpos (k * b) b k sg) (circG (k * b) k c S)) = true := by
  let x := xpos (k * b) b k sg
  let C0 := circD (mCC (k * b) k c) (Qc (k * b) k) (isAt (mCC (k * b) k c) (Qc (k * b) k) (Rc (k * b) k)) S
  have ⟨p, hp⟩ := dag_tree (mCC (k * b) k c) (Qc (k * b) k) (isAt (mCC (k * b) k c) (Qc (k * b) k) (Rc (k * b) k))
    _ S hv hS hf
  have h1 : out (outV x C0) = true := by
    rw [← hp x]
    exact separate_clique (k * b) k c hc p x (fun l => l * b + sg l) (pos_clique b k sg hs)
  have mono := outV_mono x (maskX (k * b) x) (xpos_off b k sg hs) C0
  show out (nthV (evalR x (restrict (k * b) C0)) 0) = true
  rw [restrict_eval]
  exact zle_out _ (zle_trans _ _ _ (out_zle _ h1) mono)

theorem circG_neg (n k c : Nat) (hc : 1 <= c) (S : List St) (hv : Valid (linesOf (CC n k c)) S)
    (hS : 0 < S.length) (hf : nthL (lines S) 0 = falseLine)
    (col : Nat -> Nat) (hcol : col ∈ allSeq c n) : out (outV (xneg n col) (circG n k c S)) = false := by
  let x := xneg n col
  let C0 := circD (mCC n k c) (Qc n k) (isAt (mCC n k c) (Qc n k) (Rc n k)) S
  have ⟨p, hp⟩ := dag_tree (mCC n k c) (Qc n k) (isAt (mCC n k c) (Qc n k) (Rc n k)) _ S hv hS hf
  have h1 : out (outV x C0) = false := by
    rw [← hp x]
    exact separate_colour n k c hc p x col (neg_colouring n c col hcol)
  have mono := outV_mono (maskX n x) x (fun v hv => and_true_r hv) C0
  show out (nthV (evalR x (restrict n C0)) 0) = false
  rw [restrict_eval]
  cases e : out (nthV (evalR (maskX n x) C0) 0) with
  | false => rfl
  | true =>
    have t := zle_out _ (zle_trans _ _ _ (out_zle _ e) mono)
    rw [h1] at t
    exact Bool.noConfusion t

/-- Dag-like cutting planes refutations of clique-colouring formulas have many lines. -/
theorem cp_lower_dag (t : Nat) (ht : 1 <= t) (S : List St)
    (hv : Valid (linesOf (CC ((bP t + 1) * bP t) (bP t + 1) (bP t))) S)
    (hS : 0 < S.length) (hf : nthL (lines S) 0 = falseLine) :
    DP t ^ (t * t) <= 2 * ((2 * mCC ((bP t + 1) * bP t) (bP t + 1) (bP t) + 1) * S.length) := by
  have hc : 1 <= bP t := pow_pos' (Found.Pnp130.one_le_D t ht) _
  have lo := mrc_lower t ht (circG ((bP t + 1) * bP t) (bP t + 1) (bP t) S)
    (restrict_inp _ _)
    (fun sg hs => circG_pos (bP t) (bP t + 1) (bP t) hc S hv hS hf sg hs)
    (fun col hcol => circG_neg _ _ (bP t) hc S hv hS hf col hcol)
  refine Nat.le_trans lo (mul_le_l' ?_ 2)
  show (restrict _ _).length <= _
  rw [restrict_len, circD_len]
  exact Nat.le_refl _

end Found.Pnp176

#print axioms Found.Pnp176.lines_len
#print axioms Found.Pnp176.pad_len
#print axioms Found.Pnp176.pad_wf
#print axioms Found.Pnp176.blk_len
#print axioms Found.Pnp176.circD_len
#print axioms Found.Pnp176.one_eval
#print axioms Found.Pnp176.pad_ref
#print axioms Found.Pnp176.blk_eval
#print axioms Found.Pnp176.w_succ
#print axioms Found.Pnp176.tail_val
#print axioms Found.Pnp176.tree_ex
#print axioms Found.Pnp176.interp_cast
#print axioms Found.Pnp176.dag_tree
#print axioms Found.Pnp176.circG_pos
#print axioms Found.Pnp176.circG_neg
#print axioms Found.Pnp176.cp_lower_dag
