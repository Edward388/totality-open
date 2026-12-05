/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 102. found/Pnp102 -- cutting planes proofs and their soundness (proof complexity
  ladder, step 2: cutting planes).

  A line is an integer linear inequality over 0/1 variables x_0 .. x_(m-1), kept on two sides
  with natural numbers: sum P_i x_i + d >= sum N_i x_i + e (P, N dense coefficient lists), so
  the net coefficient of x_i is P_i - N_i and no integer library is needed. Rules:
    * axioms of the formula, x_i >= 0, x_i <= 1;
    * addition of two lines; multiplication by a natural number;
    * division by c >= 1 with rounding: from (P, N, d, e) to (P', N', d', e') when every net
      coefficient is c times the new one (P_i + c N'_i = N_i + c P'_i) and the new constant is
      at most the rounded quotient (c e' + d + 1 <= c d' + e + c).
  A refutation derives 0 >= 1. Proved:
    * val_add, val_mul, val_unit_le: values of lines;
    * sound: every derived line holds under an assignment satisfying the formula;
    * refute_unsat: a formula with a refutation has no satisfying assignment.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp101

namespace Found.Pnp102

open Found.Pnp65 (bv)
open Found.Pnp95 (sumI)
open Found.Pnp96 (sumI_le)
open Found.Pnp97 (sumI_add sumI_ext sumI_zero)
open Found.Pnp98 (mul_add' add_mul' mul_le_r)
open Found.Pnp99 (add_cancel_r' mul_le_l' mul_assoc')
open Found.Pnp101 (add_cancel_l')

def nth0 : List Nat -> Nat -> Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i + 1 => nth0 l i

def addL : List Nat -> List Nat -> List Nat
  | [], m => m
  | a :: l, [] => a :: l
  | a :: l, b :: m => (a + b) :: addL l m

def mulL (k : Nat) : List Nat -> List Nat
  | [] => []
  | a :: l => (k * a) :: mulL k l

/-- The list with 1 at place i and 0 before it. -/
def unitL : Nat -> List Nat
  | 0 => [1]
  | i + 1 => 0 :: unitL i

structure Line where
  P : List Nat
  N : List Nat
  d : Nat
  e : Nat

def val (m : Nat) (l : List Nat) (a : Nat -> Bool) : Nat := sumI (fun i => nth0 l i * bv (a i)) m

/-- The line holds under a. -/
def Holds (m : Nat) (a : Nat -> Bool) (L : Line) : Prop := val m L.N a + L.e <= val m L.P a + L.d

def addLine (A B : Line) : Line := Line.mk (addL A.P B.P) (addL A.N B.N) (A.d + B.d) (A.e + B.e)
def mulLine (k : Nat) (A : Line) : Line := Line.mk (mulL k A.P) (mulL k A.N) (k * A.d) (k * A.e)

/-- Division: B is A divided by c, rounded. -/
structure DivOK (c : Nat) (A B : Line) : Prop where
  pos : 1 <= c
  coef : forall i, nth0 A.P i + c * nth0 B.N i = nth0 A.N i + c * nth0 B.P i
  cst : c * B.e + A.d + 1 <= c * B.d + A.e + c

inductive CPProof (m : Nat) (F : List Line) : Line -> Type where
  | ax (L : Line) (h : L ∈ F) : CPProof m F L
  | nonneg (i : Nat) : CPProof m F (Line.mk (unitL i) [] 0 0)
  | le1 (i : Nat) : CPProof m F (Line.mk [] (unitL i) 1 0)
  | add (A B : Line) (p : CPProof m F A) (q : CPProof m F B) : CPProof m F (addLine A B)
  | mul (k : Nat) (A : Line) (p : CPProof m F A) : CPProof m F (mulLine k A)
  | div (c : Nat) (A B : Line) (p : CPProof m F A) (h : DivOK c A B) : CPProof m F B

def CPProof.size {m : Nat} {F : List Line} : {L : Line} -> CPProof m F L -> Nat
  | _, .ax _ _ => 1
  | _, .nonneg _ => 1
  | _, .le1 _ => 1
  | _, .add _ _ p q => p.size + q.size + 1
  | _, .mul _ _ p => p.size + 1
  | _, .div _ _ _ p _ => p.size + 1

/-- The contradiction 0 >= 1. -/
def falseLine : Line := Line.mk [] [] 0 1

theorem nth0_addL : forall (l m : List Nat) (i : Nat), nth0 (addL l m) i = nth0 l i + nth0 m i
  | [], _, _ => (Nat.zero_add _).symm
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, 0 => rfl
  | _ :: l, _ :: m, i + 1 => nth0_addL l m i

theorem nth0_mulL (k : Nat) : forall (l : List Nat) (i : Nat), nth0 (mulL k l) i = k * nth0 l i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => nth0_mulL k l i

theorem mul_sumI (c : Nat) (h : Nat -> Nat) : forall k, c * sumI h k = sumI (fun i => c * h i) k
  | 0 => rfl
  | k + 1 => by
    show c * (sumI h k + h k) = sumI (fun i => c * h i) k + c * h k
    rw [mul_add', mul_sumI c h k]

theorem val_add (m : Nat) (l l' : List Nat) (a : Nat -> Bool) : val m (addL l l') a = val m l a + val m l' a := by
  show sumI (fun i => nth0 (addL l l') i * bv (a i)) m = sumI _ m + sumI _ m
  rw [<- sumI_add]
  refine sumI_ext _ _ ?_ m
  intro i
  show nth0 (addL l l') i * bv (a i) = nth0 l i * bv (a i) + nth0 l' i * bv (a i)
  rw [nth0_addL, add_mul']

theorem val_mul (m k : Nat) (l : List Nat) (a : Nat -> Bool) : val m (mulL k l) a = k * val m l a := by
  show sumI (fun i => nth0 (mulL k l) i * bv (a i)) m = k * sumI _ m
  rw [mul_sumI]
  refine sumI_ext _ _ ?_ m
  intro i
  show nth0 (mulL k l) i * bv (a i) = k * (nth0 l i * bv (a i))
  rw [nth0_mulL, mul_assoc']

theorem nth0_unit : forall i j : Nat, nth0 (unitL i) j = bv (Nat.beq j i)
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | i + 1, j + 1 => nth0_unit i j

theorem sumI_le_one (h : Nat -> Nat) (i : Nat) (h1 : h i <= 1) (h0 : forall j, Nat.beq j i = false -> h j = 0) :
    forall k, sumI h k <= 1
  | 0 => Nat.zero_le 1
  | k + 1 => by
    show sumI h k + h k <= 1
    cases e : Nat.beq k i with
    | false =>
      rw [h0 k e]
      exact sumI_le_one h i h1 h0 k
    | true =>
      have ki : k = i := Found.Pnp2.beq_eq k i e
      have z : sumI h k = 0 := by
        have t : forall k', k' <= k -> sumI h k' = 0 := by
          intro k'
          induction k' with
          | zero => intro _; rfl
          | succ k' ih =>
            intro hk
            show sumI h k' + h k' = 0
            rw [ih (Nat.le_of_succ_le hk), h0 k' (Found.Pnp2.beq_false_of_ne k' i (fun e' => by
              rw [e', <- ki] at hk; exact Nat.lt_irrefl k hk))]
        exact t k (Nat.le_refl k)
      rw [z, Nat.zero_add, ki]
      exact h1

theorem val_unit_le (m i : Nat) (a : Nat -> Bool) : val m (unitL i) a <= 1 := by
  refine sumI_le_one _ i ?_ ?_ m
  · show nth0 (unitL i) i * bv (a i) <= 1
    rw [nth0_unit, Found.Pnp62.beq_refl]
    show 1 * bv (a i) <= 1
    rw [Nat.one_mul]
    cases a i <;> first | exact Nat.zero_le 1 | exact Nat.le_refl 1
  · intro j hj
    show nth0 (unitL i) j * bv (a j) = 0
    rw [nth0_unit, hj]
    exact Found.Pnp97.zero_mul' _

theorem val_nil (m : Nat) (a : Nat -> Bool) : val m [] a = 0 := by
  show sumI (fun i => 0 * bv (a i)) m = 0
  rw [sumI_ext _ (fun _ => 0) (fun i => Found.Pnp97.zero_mul' _) m]
  exact sumI_zero m

theorem coef_val (m c : Nat) (A B : Line) (a : Nat -> Bool)
    (h : forall i, nth0 A.P i + c * nth0 B.N i = nth0 A.N i + c * nth0 B.P i) :
    val m A.P a + c * val m B.N a = val m A.N a + c * val m B.P a := by
  rw [<- val_mul, <- val_mul, <- val_add, <- val_add]
  refine sumI_ext _ _ ?_ m
  intro i
  show nth0 (addL A.P (mulL c B.N)) i * bv (a i) = nth0 (addL A.N (mulL c B.P)) i * bv (a i)
  rw [nth0_addL, nth0_addL, nth0_mulL, nth0_mulL, h i]

theorem div_arith (c X Y U V d e d' e' : Nat) (cv : U + c * Y = V + c * X) (hA : V + e <= U + d)
    (cst : c * e' + d + 1 <= c * d' + e + c) : Y + e' <= X + d' := by
  cases Nat.lt_or_ge (X + d') (Y + e') with
  | inr r => exact r
  | inl l =>
    have eB1 : c * (X + d' + 1) = c * X + (c * d' + c) := by
      rw [mul_add', mul_add', Nat.mul_one, Nat.add_assoc]
    have S1 : c * X + (c * d' + c) <= c * Y + c * e' := by
      rw [<- eB1, <- mul_add']
      exact mul_le_l' l c
    have S2 := Nat.add_le_add S1 hA
    have perm1 : (c * Y + c * e') + (U + d) = (V + c * X) + (c * e' + d) := by
      rw [Found.Pnp93.add4 (c * Y) (c * e') U d, Nat.add_comm (c * Y) U, cv]
    have perm2 : (c * X + (c * d' + c)) + (V + e) = (V + c * X) + (c * d' + e + c) := by
      rw [Found.Pnp93.add4 (c * X) (c * d' + c) V e, Nat.add_comm (c * X) V, Nat.add_right_comm (c * d') c e]
    rw [perm1, perm2] at S2
    have S3 : (V + c * X) + (c * e' + d) + 1 <= (V + c * X) + (c * d' + e + c) := Nat.add_le_add_left cst (V + c * X)
    exact absurd (Nat.le_trans S3 S2) (Nat.not_succ_le_self _)

theorem div_sound (m c : Nat) (A B : Line) (a : Nat -> Bool) (h : DivOK c A B) (hA : Holds m a A) : Holds m a B :=
  div_arith c (val m B.P a) (val m B.N a) (val m A.P a) (val m A.N a) A.d A.e B.d B.e
    (coef_val m c A B a h.coef) hA h.cst

theorem sound (m : Nat) (F : List Line) (a : Nat -> Bool) (hF : forall L, L ∈ F -> Holds m a L) :
    forall (L : Line), CPProof m F L -> Holds m a L := by
  intro L p
  induction p with
  | ax L h => exact hF L h
  | nonneg i =>
    show val m [] a + 0 <= val m (unitL i) a + 0
    rw [val_nil]; exact Nat.zero_le _
  | le1 i =>
    show val m (unitL i) a + 0 <= val m [] a + 1
    rw [val_nil]; exact val_unit_le m i a
  | add A B p q ihp ihq =>
    show val m (addL A.N B.N) a + (A.e + B.e) <= val m (addL A.P B.P) a + (A.d + B.d)
    rw [val_add, val_add, Found.Pnp93.add4, Found.Pnp93.add4 (val m A.P a)]
    exact Nat.add_le_add ihp ihq
  | mul k A p ih =>
    show val m (mulL k A.N) a + k * A.e <= val m (mulL k A.P) a + k * A.d
    rw [val_mul, val_mul, <- mul_add', <- mul_add']
    exact mul_le_l' ih k
  | div c A B p h ih => exact div_sound m c A B a h ih

theorem refute_unsat (m : Nat) (F : List Line) (p : CPProof m F falseLine) (a : Nat -> Bool)
    (hF : forall L, L ∈ F -> Holds m a L) : False := by
  have t := sound m F a hF falseLine p
  have t' : val m [] a + 1 <= val m [] a + 0 := t
  rw [val_nil] at t'
  exact Nat.not_succ_le_zero 0 t'

end Found.Pnp102

#print axioms Found.Pnp102.nth0_addL
#print axioms Found.Pnp102.nth0_mulL
#print axioms Found.Pnp102.mul_sumI
#print axioms Found.Pnp102.val_add
#print axioms Found.Pnp102.val_mul
#print axioms Found.Pnp102.nth0_unit
#print axioms Found.Pnp102.sumI_le_one
#print axioms Found.Pnp102.val_unit_le
#print axioms Found.Pnp102.val_nil
#print axioms Found.Pnp102.coef_val
#print axioms Found.Pnp102.div_arith
#print axioms Found.Pnp102.div_sound
#print axioms Found.Pnp102.sound
#print axioms Found.Pnp102.refute_unsat
