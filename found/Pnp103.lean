/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 103. found/Pnp103 -- clauses as cutting planes lines (proof complexity ladder,
  step 2: cutting planes).

  A clause l_1 v ... v l_s becomes the line sum_{x positive} x + sum_{x negative} (1 - x) >= 1,
  kept on two sides: P has a 1 at every positive variable, N a 1 at every negative variable,
  d counts the negative literals and e = 1. Proved:
    * val_unit: the value of the unit list at v < m is x_v;
    * line_base: every clause line satisfies N <= P + d under any assignment;
    * line_holds: a true clause gives a line that holds;
    * cnf_refute_unsat: a cutting planes refutation of the lines of a CNF (variables below m)
      shows that the CNF has no satisfying assignment.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp102

namespace Found.Pnp103

open Found.RootComp (Lit Clause CNF evalLit evalClause evalCNF)
open Found.Pnp65 (bv)
open Found.Pnp95 (sumI)
open Found.Pnp102 (nth0 addL unitL Line val Holds CPProof falseLine val_add val_nil nth0_unit refute_unsat)

def lineOf : Clause -> Line
  | [] => Line.mk [] [] 0 1
  | (true, v) :: C => Line.mk (addL (unitL v) (lineOf C).P) (lineOf C).N (lineOf C).d (lineOf C).e
  | (false, v) :: C => Line.mk (lineOf C).P (addL (unitL v) (lineOf C).N) ((lineOf C).d + 1) (lineOf C).e

def linesOf : CNF -> List Line
  | [] => []
  | C :: F => lineOf C :: linesOf F

/-- All variables of a clause are below m. -/
def VarsBelow (m : Nat) : Clause -> Prop
  | [] => True
  | l :: C => l.2 < m /\ VarsBelow m C

theorem val_unit (a : Nat -> Bool) (v : Nat) : forall m, v < m -> val m (unitL v) a = bv (a v)
  | 0, h => absurd h (Nat.not_lt_zero v)
  | m + 1, h => by
    show sumI (fun i => nth0 (unitL v) i * bv (a i)) m + nth0 (unitL v) m * bv (a m) = bv (a v)
    rw [nth0_unit]
    cases Nat.lt_or_ge v m with
    | inl l =>
      have ih := val_unit a v m l
      have e : Nat.beq m v = false := Found.Pnp2.beq_false_of_ne m v (fun x => by rw [x] at l; exact Nat.lt_irrefl v l)
      rw [e]
      show val m (unitL v) a + 0 * bv (a m) = bv (a v)
      rw [ih, Found.Pnp97.zero_mul']
      rfl
    | inr r =>
      have ev : v = m := Nat.le_antisymm (Nat.le_of_lt_succ h) r
      rw [ev, Found.Pnp62.beq_refl]
      have z : sumI (fun i => nth0 (unitL m) i * bv (a i)) m = 0 := by
        have t : forall k, k <= m -> sumI (fun i => nth0 (unitL m) i * bv (a i)) k = 0 := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk
            show sumI _ k + nth0 (unitL m) k * bv (a k) = 0
            rw [ih (Nat.le_of_succ_le hk), nth0_unit,
              Found.Pnp2.beq_false_of_ne k m (fun x => by rw [x] at hk; exact Nat.lt_irrefl m hk)]
            show 0 + 0 * bv (a k) = 0
            rw [Found.Pnp97.zero_mul']
            try rfl
        exact t m (Nat.le_refl m)
      rw [z]
      show 0 + 1 * bv (a m) = bv (a m)
      rw [Nat.one_mul, Nat.zero_add]

theorem bv_le1 (b : Bool) : bv b <= 1 := by cases b <;> first | exact Nat.zero_le 1 | exact Nat.le_refl 1

theorem line_base (m : Nat) (a : Nat -> Bool) : forall C : Clause, VarsBelow m C ->
    val m (lineOf C).N a <= val m (lineOf C).P a + (lineOf C).d
  | [], _ => by show val m [] a <= val m [] a + 0; exact Nat.le_refl _
  | (true, v) :: C, h => by
    show val m (lineOf C).N a <= val m (addL (unitL v) (lineOf C).P) a + (lineOf C).d
    rw [val_add]
    refine Nat.le_trans (line_base m a C h.2) ?_
    rw [Nat.add_assoc]
    exact Nat.le_add_left _ _
  | (false, v) :: C, h => by
    show val m (addL (unitL v) (lineOf C).N) a <= val m (lineOf C).P a + ((lineOf C).d + 1)
    rw [val_add, val_unit a v m h.1, Nat.add_comm (bv (a v)), <- Nat.add_assoc]
    exact Nat.add_le_add (line_base m a C h.2) (bv_le1 _)

theorem line_holds (m : Nat) (a : Nat -> Bool) : forall C : Clause, VarsBelow m C -> evalClause a C = true ->
    Holds m a (lineOf C)
  | [], _, h => Bool.noConfusion h
  | (true, v) :: C, hv, h => by
    show val m (lineOf C).N a + (lineOf C).e <= val m (addL (unitL v) (lineOf C).P) a + (lineOf C).d
    have e1 : (lineOf C).e = 1 := lineOf_e C
    rw [e1, val_add, val_unit a v m hv.1]
    have h' : (a v || evalClause a C) = true := h
    cases ea : a v with
    | true =>
      show val m (lineOf C).N a + 1 <= 1 + val m (lineOf C).P a + (lineOf C).d
      rw [Nat.add_assoc, Nat.add_comm 1]
      exact Nat.add_le_add_right (line_base m a C hv.2) 1
    | false =>
      rw [ea] at h'
      have t : Holds m a (lineOf C) := line_holds m a C hv.2 h'
      have t' : val m (lineOf C).N a + (lineOf C).e <= val m (lineOf C).P a + (lineOf C).d := t
      rw [e1] at t'
      show val m (lineOf C).N a + 1 <= 0 + val m (lineOf C).P a + (lineOf C).d
      rw [Nat.zero_add]
      exact t'
  | (false, v) :: C, hv, h => by
    show val m (addL (unitL v) (lineOf C).N) a + (lineOf C).e <= val m (lineOf C).P a + ((lineOf C).d + 1)
    have e1 : (lineOf C).e = 1 := lineOf_e C
    rw [e1, val_add, val_unit a v m hv.1]
    have h' : ((!a v) || evalClause a C) = true := h
    cases ea : a v with
    | false =>
      show 0 + val m (lineOf C).N a + 1 <= val m (lineOf C).P a + ((lineOf C).d + 1)
      rw [Nat.zero_add, <- Nat.add_assoc]
      exact Nat.add_le_add_right (line_base m a C hv.2) 1
    | true =>
      rw [ea] at h'
      have t : Holds m a (lineOf C) := line_holds m a C hv.2 h'
      have t' : val m (lineOf C).N a + (lineOf C).e <= val m (lineOf C).P a + (lineOf C).d := t
      rw [e1] at t'
      show 1 + val m (lineOf C).N a + 1 <= val m (lineOf C).P a + ((lineOf C).d + 1)
      rw [Nat.add_comm 1 (val m (lineOf C).N a), <- Nat.add_assoc]
      exact Nat.add_le_add_right t' 1
where
  lineOf_e : forall C : Clause, (lineOf C).e = 1
    | [] => rfl
    | (true, _) :: C => lineOf_e C
    | (false, _) :: C => lineOf_e C

theorem mem_linesOf : forall (F : CNF) (L : Line), L ∈ linesOf F -> Exists fun C => C ∈ F /\ L = lineOf C
  | [], _, h => by cases h
  | C :: F, L, h => by
    cases h with
    | head => exact Exists.intro C (And.intro (List.Mem.head _) rfl)
    | tail _ h' =>
      cases mem_linesOf F L h' with
      | intro D hD => exact Exists.intro D (And.intro (List.Mem.tail _ hD.1) hD.2)

theorem cnf_mem_true (a : Nat -> Bool) : forall (F : CNF) (C : Clause), evalCNF a F = true -> C ∈ F -> evalClause a C = true
  | [], _, _, h => by cases h
  | D :: F, C, hF, h => by
    have hF' : (evalClause a D && evalCNF a F) = true := hF
    cases h with
    | head => exact Found.Pnp62.and_l hF'
    | tail _ h' => exact cnf_mem_true a F C (Found.Pnp62.and_r hF') h'

theorem cnf_refute_unsat (m : Nat) (F : CNF) (hv : forall C, C ∈ F -> VarsBelow m C)
    (p : CPProof m (linesOf F) falseLine) (a : Nat -> Bool) (ha : evalCNF a F = true) : False := by
  refine refute_unsat m (linesOf F) p a ?_
  intro L hL
  cases mem_linesOf F L hL with
  | intro C hC =>
    rw [hC.2]
    exact line_holds m a C (hv C hC.1) (cnf_mem_true a F C ha hC.1)

end Found.Pnp103

#print axioms Found.Pnp103.val_unit
#print axioms Found.Pnp103.bv_le1
#print axioms Found.Pnp103.line_base
#print axioms Found.Pnp103.line_holds
#print axioms Found.Pnp103.mem_linesOf
#print axioms Found.Pnp103.cnf_mem_true
#print axioms Found.Pnp103.cnf_refute_unsat
