/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 48. found/Pnp48 -- one pop from a register on two tracks (CL3c, 6).

  The register of Pnp47 (Lay t a v p xs) is popped at its end cell: the head sweeps right
  over the present cells, turns at the first absent cell, steps back and erases the last
  present cell, reading its value. Proved, for any machine M:
    * len_snoc: |ys ++ [b]| = |ys| + 1 (by induction, no library lemma);
    * lay_last: Lay of ys ++ [b] has track a true and value b at cell p + |ys|;
    * lay_unsnoc: erasing track a at the end cell of ys ++ [b] (nothing else changed on the
      tracks a, v) lays ys;
    * ceq_trans: agreement of configurations is transitive;
    * pop_lay: if the machine in state q keeps itself and moves right on present cells,
      turns left into state q1 at the first absent cell (writing it back), and in state q1
      erases track a, then after |ys| + 3 steps the tape lays ys, the head is at the end cell
      and the state is the next state of q1 on a symbol whose value bit is b.
  So a pop costs |ys| + 3 steps. It relativizes (a tool; PNP_MAP.md).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp47

namespace Found.Pnp48

open Found.Pnp7 (nthd)
open Found.Pnp12 (sel selN)
open Found.Pnp43
open Found.Pnp44
open Found.Pnp45
open Found.Pnp46
open Found.Pnp47

theorem len_snoc (b : Bool) : forall ys : List Bool, (ys ++ [b]).length = ys.length + 1 := by
  intro ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    show (ys ++ [b]).length + 1 = ys.length + 1 + 1
    rw [ih]

theorem lay_last (t : Tape) (a v : Nat) (b : Bool) : forall (ys : List Bool) p,
    Lay t a v p (ys ++ [b]) -> t (p + ys.length) a = true /\ t (p + ys.length) v = b := by
  intro ys
  induction ys with
  | nil => intro p h; exact And.intro h.1 h.2.1
  | cons y ys ih =>
    intro p h
    have r := ih (p + 1) h.2.2
    have e : p + 1 + ys.length = p + (y :: ys).length := shift p ys.length
    rw [e] at r
    exact r

/-- p <= j and j different from p give p + 1 <= j (by cases on <=). -/
theorem succ_le_of_le_ne {p j : Nat} (h : p <= j) (hn : j = p -> False) : p + 1 <= j := by
  cases h with
  | refl => exact False.elim (hn rfl)
  | step h' => exact Nat.succ_le_succ h'

/-- Erasing track a at the end cell of ys ++ [b] lays ys. -/
theorem lay_unsnoc (t u : Tape) (a v : Nat) (b : Bool) : forall (ys : List Bool) p,
    Lay t a v p (ys ++ [b]) ->
    (forall j, (j = p + ys.length -> False) -> u j a = t j a /\ u j v = t j v) ->
    u (p + ys.length) a = false -> Lay u a v p ys := by
  intro ys
  induction ys with
  | nil =>
    intro p h hu h0 j hj
    cases ej : Nat.beq j p with
    | true =>
      have e : j = p := Found.Pnp2.beq_eq j p ej
      rw [e]; exact h0
    | false =>
      have hn : j = p -> False := fun e => by
        rw [e, Found.Pnp10.beq_refl] at ej; exact Bool.noConfusion ej
      have hn0 : j = p + 0 -> False := hn
      rw [(hu j hn0).1]
      exact h.2.2 j (succ_le_of_le_ne hj hn)
  | cons y ys ih =>
    intro p h hu h0
    have e : p + 1 + ys.length = p + (y :: ys).length := shift p ys.length
    have hne : p = p + (y :: ys).length -> False := ne_of_lt' (lt_self_succ p ys.length)
    refine And.intro ?_ (And.intro ?_ ?_)
    · rw [(hu p hne).1]; exact h.1
    · rw [(hu p hne).2]; exact h.2.1
    · refine ih (p + 1) h.2.2 ?_ ?_
      · intro j hj; rw [e] at hj; exact hu j hj
      · rw [e]; exact h0

theorem ceq_trans (M : TMk) (c d e : TCk) (h1 : CEq M c d) (h2 : CEq M d e) : CEq M c e :=
  And.intro (teq_trans M _ _ _ h1.1 h2.1) (And.intro (h1.2.1.trans h2.2.1) (h1.2.2.trans h2.2.2))

/-- Turning left into q1, writing the cell back. -/
structure Turn (M : TMk) (q q1 : List Bool) (s : List Bool) : Prop where
  nx : M.next q s = q1
  wr : M.write q s = s
  rt : M.right q s = false

/-- One pop: |ys| + 3 steps. -/
theorem pop_lay (M : TMk) (t0 : Tape) (a v p : Nat) (q q1 : List Bool) (b : Bool) (ys : List Bool)
    (ha : a < M.k + 1) (hv : v < M.k + 1) (hl : Lay t0 a v p (ys ++ [b]))
    (hkeep : forall s, nthd s a = true -> Keep M q s true)
    (hturn : Turn M q q1 (symAt M t0 (p + (ys ++ [b]).length)))
    (herase : nthd (M.write q1 (symAt M t0 (p + ys.length))) a = false) :
    Lay (tmRun M ((ys ++ [b]).length + 1 + 1) (TCk.mk t0 p q)).tape a v p ys /\
    (tmRun M ((ys ++ [b]).length + 1 + 1) (TCk.mk t0 p q)).pos =
      selN (M.right q1 (symAt M t0 (p + ys.length))) (p + ys.length + 1) (p + ys.length - 1) /\
    (tmRun M ((ys ++ [b]).length + 1 + 1) (TCk.mk t0 p q)).q = M.next q1 (symAt M t0 (p + ys.length)) /\
    nthd (symAt M t0 (p + ys.length)) v = b := by
  have hk : forall d, d < (ys ++ [b]).length -> Keep M q (symAt M t0 (p + d)) true := by
    intro d hd
    apply hkeep
    rw [nthd_sym M t0 (p + d) a ha]
    exact lay_present t0 a v (ys ++ [b]) p hl d hd
  have h1 := sweep_step M t0 p (ys ++ [b]).length q hk
  -- the turning step: back at cell p + |ys| in state q1, tape as at the start
  have h2 : CEq M (tmStep M (TCk.mk t0 (p + (ys ++ [b]).length) q)) (TCk.mk t0 (p + ys.length) q1) := by
    refine And.intro ?_ (And.intro ?_ ?_)
    · exact tapeN_keep M t0 (p + (ys ++ [b]).length) q hturn.wr
    · show selN (M.right q (symAt M t0 (p + (ys ++ [b]).length))) _ _ = p + ys.length
      rw [hturn.rt]
      show p + (ys ++ [b]).length - 1 = p + ys.length
      rw [len_snoc b ys]
      rfl
    · exact hturn.nx
  have h3 := step_ext M _ _ (ceq_trans M _ _ _ h1 h2)
  have hu : Lay (tapeN M t0 (p + ys.length) q1) a v p ys := by
    refine lay_unsnoc t0 (tapeN M t0 (p + ys.length) q1) a v b ys p hl ?_ ?_
    · intro j hj
      have e : Nat.beq j (p + ys.length) = false := beq_false_of_ne j (p + ys.length) hj
      refine And.intro ?_ ?_
      · show sel (Nat.beq j (p + ys.length)) _ (t0 j a) = t0 j a
        rw [e]; rfl
      · show sel (Nat.beq j (p + ys.length)) _ (t0 j v) = t0 j v
        rw [e]; rfl
    · show sel (Nat.beq (p + ys.length) (p + ys.length)) _ _ = false
      rw [Found.Pnp10.beq_refl]; exact herase
  refine And.intro (lay_teq M _ _ a v h3.1 ha hv ys p hu) (And.intro h3.2.1 (And.intro h3.2.2 ?_))
  rw [nthd_sym M t0 (p + ys.length) v hv]
  exact (lay_last t0 a v b ys p hl).2

end Found.Pnp48

#print axioms Found.Pnp48.len_snoc
#print axioms Found.Pnp48.lay_last
#print axioms Found.Pnp48.succ_le_of_le_ne
#print axioms Found.Pnp48.lay_unsnoc
#print axioms Found.Pnp48.ceq_trans
#print axioms Found.Pnp48.pop_lay
