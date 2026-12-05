/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 181. found/Pnp181 -- the Ben-Sasson--Wigderson tree-like size-width relation:
  a tree-like resolution refutation of F with at most 2^k nodes gives a refutation of F of
  width at most w(F) + k.

    * pw2: powers of two; size_pos: every proof has at least one node;
    * split_small: if S1 + S2 + 1 <= 2^(k+1), one of S1, S2 is at most 2^k;
    * width_aux: the induction (on a size bound, splitting at the root and combining);
    * bsw_tree: the relation.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp180

namespace Found.Pnp181

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (RProof memC)
open Found.Pnp177 (wd wF wF_rest)
open Found.Pnp178 (root_split)
open Found.Pnp180 (combine)

def pw2 : Nat -> Nat
  | 0 => 1
  | n + 1 => pw2 n + pw2 n

theorem size_pos {F : CNF} {C : Clause} (p : RProof F C) : 1 <= p.size := by
  cases p with
  | ax _ _ => exact Nat.le_refl 1
  | res _ _ _ _ _ _ _ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem split_small (S1 S2 P : Nat) (h : S1 + S2 + 1 <= P + P) (h1 : Not (S1 <= P)) : S2 <= P := by
  cases Nat.decLe S2 P with
  | isTrue h2 => exact h2
  | isFalse h2 =>
    have a1 : P + 1 <= S1 := Nat.lt_of_not_le h1
    have a2 : P + 1 <= S2 := Nat.lt_of_not_le h2
    have a3 : P + 1 + (P + 1) <= P + P :=
      Nat.le_trans (Nat.add_le_add a1 a2) (Nat.le_trans (Nat.le_succ _) h)
    have e : P + 1 + (P + 1) = P + P + 1 + 1 := congrArg Nat.succ (Nat.succ_add P P)
    rw [e] at a3
    exact absurd (Nat.le_trans (Nat.le_succ _) a3) (Nat.lt_irrefl (P + P))

theorem width_aux : forall (N k : Nat) (F : CNF) (p : RProof F []), p.size <= N -> p.size <= pw2 k ->
    Exists fun q : RProof F [] => wd q <= wF F + k := by
  intro N
  induction N with
  | zero =>
    intro k F p hN _
    exact absurd (Nat.le_trans (size_pos p) hN) (Nat.not_succ_le_zero 0)
  | succ N ih =>
    intro k F p hN hk
    cases root_split F p with
    | inl h => exact Exists.intro (RProof.ax [] h) (Nat.zero_le _)
    | inr h =>
      obtain ⟨u, S1, S2, hs, ⟨q1, hq1⟩, ⟨q2, hq2⟩⟩ := h
      have hsN : S1 + S2 + 1 <= N + 1 := Nat.le_trans hs hN
      have n1 : q1.size <= N :=
        Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.le_trans hq1 (Nat.le_add_right S1 S2))) hsN)
      have n2 : q2.size <= N :=
        Nat.le_of_succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.le_trans hq2 (Nat.le_add_left S2 S1))) hsN)
      have hsk : S1 + S2 + 1 <= pw2 k := Nat.le_trans hs hk
      cases k with
      | zero =>
        have t : 1 + 1 <= S1 + S2 + 1 :=
          Nat.succ_le_succ (Nat.le_trans (Nat.le_trans (size_pos q1) hq1) (Nat.le_add_right S1 S2))
        exact absurd (Nat.le_of_succ_le_succ (Nat.le_trans t hsk)) (Nat.not_succ_le_zero 0)
      | succ k =>
        have m1 : q1.size <= pw2 (k + 1) := Nat.le_trans hq1 (Nat.le_trans (Nat.le_add_right S1 S2) (Nat.le_trans (Nat.le_succ _) hsk))
        have m2 : q2.size <= pw2 (k + 1) := Nat.le_trans hq2 (Nat.le_trans (Nat.le_add_left S2 S1) (Nat.le_trans (Nat.le_succ _) hsk))
        have hF : wF F <= wF F + (k + 1) := Nat.le_add_right _ _
        cases Nat.decLe S1 (pw2 k) with
        | isTrue h1 =>
          obtain ⟨r1, hr1⟩ := ih k _ q1 n1 (Nat.le_trans hq1 h1)
          obtain ⟨r2, hr2⟩ := ih (k + 1) _ q2 n2 m2
          exact combine F u false (wF F + (k + 1)) r1
            (Nat.succ_le_succ (Nat.le_trans hr1 (Nat.add_le_add_right (wF_rest u false F) k)))
            r2 (Nat.le_trans hr2 (Nat.add_le_add_right (wF_rest u true F) (k + 1))) hF
        | isFalse h1 =>
          have h2 : S2 <= pw2 k := split_small S1 S2 (pw2 k) hsk h1
          obtain ⟨r2, hr2⟩ := ih k _ q2 n2 (Nat.le_trans hq2 h2)
          obtain ⟨r1, hr1⟩ := ih (k + 1) _ q1 n1 m1
          exact combine F u true (wF F + (k + 1)) r2
            (Nat.succ_le_succ (Nat.le_trans hr2 (Nat.add_le_add_right (wF_rest u true F) k)))
            r1 (Nat.le_trans hr1 (Nat.add_le_add_right (wF_rest u false F) (k + 1))) hF

/-- Ben-Sasson--Wigderson, tree-like form: size at most 2^k gives width at most w(F) + k. -/
theorem bsw_tree (F : CNF) (k : Nat) (p : RProof F []) (h : p.size <= pw2 k) :
    Exists fun q : RProof F [] => wd q <= wF F + k :=
  width_aux p.size k F p (Nat.le_refl _) h

end Found.Pnp181

#print axioms Found.Pnp181.size_pos
#print axioms Found.Pnp181.split_small
#print axioms Found.Pnp181.width_aux
#print axioms Found.Pnp181.bsw_tree
