/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 50. found/Pnp50 -- pops that return the head (CL3c, 8).

  The pop instruction of the register machine (Pnp20) jumps on what it finds: empty, 0 or
  1. On the two-track register of Pnp47 starting at cell pos + 1, for any machine M:
    * pop_empty: if the register is empty, one step that turns left from cell pos + 1 into
      a state e (writing the cell back) leaves the head at pos in state e, the register
      still empty: 1 step;
    * pop_ret: if the register holds ys ++ [b], the pop of Pnp48 whose erasing step moves
      left, followed by the return of Pnp49 in the state r1 the erasing step chose (which
      may depend on b): after |ys ++ [b]| + 2 + |ys| steps the tape lays ys from pos + 1,
      the head is at pos, the state is r1, and b is the value read.
  So one pop instruction, head back home, costs at most 2 |ys| + 3 steps.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp49

namespace Found.Pnp50

open Found.Pnp7 (nthd)
open Found.Pnp12 (selN)
open Found.Pnp43
open Found.Pnp44
open Found.Pnp45
open Found.Pnp46
open Found.Pnp47
open Found.Pnp48
open Found.Pnp49

/-- Pop on an empty register: 1 step. -/
theorem pop_empty (M : TMk) (t0 : Tape) (a v pos : Nat) (q e : List Bool)
    (ha : a < M.k + 1) (hv : v < M.k + 1) (hl : Lay t0 a v (pos + 1) [])
    (hturn : Turn M q e (symAt M t0 (pos + 1))) :
    Lay (tmRun M 1 (TCk.mk t0 (pos + 1) q)).tape a v (pos + 1) [] /\
    (tmRun M 1 (TCk.mk t0 (pos + 1) q)).pos = pos /\
    (tmRun M 1 (TCk.mk t0 (pos + 1) q)).q = e := by
  have h : CEq M (tmStep M (TCk.mk t0 (pos + 1) q)) (TCk.mk t0 pos e) := by
    refine And.intro ?_ (And.intro ?_ ?_)
    · exact tapeN_keep M t0 (pos + 1) q hturn.wr
    · show selN (M.right q (symAt M t0 (pos + 1))) _ _ = pos
      rw [hturn.rt]
      rfl
    · exact hturn.nx
  exact And.intro (lay_teq M _ _ a v h.1 ha hv [] (pos + 1) hl) (And.intro h.2.1 h.2.2)

/-- Pop of ys ++ [b] with the head back at pos. -/
theorem pop_ret (M : TMk) (t0 : Tape) (a v pos : Nat) (q q1 : List Bool) (b : Bool) (ys : List Bool)
    (ha : a < M.k + 1) (hv : v < M.k + 1) (hl : Lay t0 a v (pos + 1) (ys ++ [b]))
    (hkeep : forall s, nthd s a = true -> Keep M q s true)
    (hturn : Turn M q q1 (symAt M t0 (pos + 1 + (ys ++ [b]).length)))
    (herase : nthd (M.write q1 (symAt M t0 (pos + 1 + ys.length))) a = false)
    (hrt : M.right q1 (symAt M t0 (pos + 1 + ys.length)) = false)
    (hkr : forall s, nthd s a = true -> Keep M (M.next q1 (symAt M t0 (pos + 1 + ys.length))) s false) :
    Lay (tmRun M ((ys ++ [b]).length + 1 + 1 + ys.length) (TCk.mk t0 (pos + 1) q)).tape a v (pos + 1) ys /\
    (tmRun M ((ys ++ [b]).length + 1 + 1 + ys.length) (TCk.mk t0 (pos + 1) q)).pos = pos /\
    (tmRun M ((ys ++ [b]).length + 1 + 1 + ys.length) (TCk.mk t0 (pos + 1) q)).q =
      M.next q1 (symAt M t0 (pos + 1 + ys.length)) /\
    nthd (symAt M t0 (pos + 1 + ys.length)) v = b := by
  have h := pop_lay M t0 a v (pos + 1) q q1 b ys ha hv hl hkeep hturn herase
  have hpos : (tmRun M ((ys ++ [b]).length + 1 + 1) (TCk.mk t0 (pos + 1) q)).pos = pos + ys.length := by
    rw [h.2.1, hrt]
    show pos + 1 + ys.length - 1 = pos + ys.length
    rw [Nat.add_right_comm pos 1 ys.length]
    rfl
  have hd1 : CEq M (tmRun M ((ys ++ [b]).length + 1 + 1) (TCk.mk t0 (pos + 1) q))
      (TCk.mk (tmRun M ((ys ++ [b]).length + 1 + 1) (TCk.mk t0 (pos + 1) q)).tape (pos + ys.length)
        (M.next q1 (symAt M t0 (pos + 1 + ys.length)))) :=
    And.intro (fun _ _ _ => rfl) (And.intro hpos h.2.2.1)
  have hp : forall d, d < ys.length ->
      (tmRun M ((ys ++ [b]).length + 1 + 1) (TCk.mk t0 (pos + 1) q)).tape (pos + 1 + d) a = true :=
    fun d hd => lay_present _ a v ys (pos + 1) h.1 d hd
  have h2 := ret M _ a pos ys.length _ ha hp hkr
  have h3 := ceq_trans M _ _ _ (run_ext M _ _ hd1 ys.length) h2
  rw [(run_add M ((ys ++ [b]).length + 1 + 1) (TCk.mk t0 (pos + 1) q) ys.length).symm]
  exact And.intro (lay_teq M _ _ a v h3.1 ha hv ys (pos + 1) h.1)
    (And.intro h3.2.1 (And.intro h3.2.2 h.2.2.2))

end Found.Pnp50

#print axioms Found.Pnp50.pop_empty
#print axioms Found.Pnp50.pop_ret
