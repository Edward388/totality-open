/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 49. found/Pnp49 -- a push that returns the head (CL3c, 7).

  The register of Pnp47 starts at cell pos + 1, so the head can come back to cell pos after
  an instruction. Proved, for any machine M:
    * ret: in a state r that keeps itself and moves left on present cells, a head at
      pos + n over n present cells pos + 1 .. pos + n comes back to pos in n steps, the
      tape agreeing with the start;
    * push_ret: a push as in Pnp47 whose writing step moves left into r, followed by the
      return: after 2 |xs| + 1 steps the tape lays xs ++ [b] from pos + 1, the head is at
      pos and the state is r.
  So one push instruction, head back home, costs 2 |xs| + 1 steps.
  It relativizes (a tool; PNP_MAP.md). Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp48

namespace Found.Pnp49

open Found.Pnp7 (nthd)
open Found.Pnp12 (selN)
open Found.Pnp43
open Found.Pnp44
open Found.Pnp45
open Found.Pnp46
open Found.Pnp47
open Found.Pnp48

/-- The return: n steps left over n present cells. -/
theorem ret (M : TMk) (t : Tape) (a pos n : Nat) (r : List Bool) (ha : a < M.k + 1)
    (hp : forall d, d < n -> t (pos + 1 + d) a = true)
    (hkr : forall s, nthd s a = true -> Keep M r s false) :
    CEq M (tmRun M n (TCk.mk t (pos + n) r)) (TCk.mk t pos r) := by
  have h := sweepL M n t pos r (fun d hd => by
    apply hkr
    rw [nthd_sym M t (pos + 1 + d) a ha]
    exact hp d hd)
  exact h

/-- A push with the head back at pos: 2 |xs| + 1 steps. -/
theorem push_ret (M : TMk) (t0 : Tape) (a v pos : Nat) (q r : List Bool) (b : Bool) (xs : List Bool)
    (ha : a < M.k + 1) (hv : v < M.k + 1) (hl : Lay t0 a v (pos + 1) xs)
    (hkeep : forall s, nthd s a = true -> Keep M q s true)
    (hwa : nthd (M.write q (symAt M t0 (pos + 1 + xs.length))) a = true)
    (hwv : nthd (M.write q (symAt M t0 (pos + 1 + xs.length))) v = b)
    (hrt : M.right q (symAt M t0 (pos + 1 + xs.length)) = false)
    (hnx : M.next q (symAt M t0 (pos + 1 + xs.length)) = r)
    (hkr : forall s, nthd s a = true -> Keep M r s false) :
    Lay (tmRun M (xs.length + 1 + xs.length) (TCk.mk t0 (pos + 1) q)).tape a v (pos + 1) (xs ++ [b]) /\
    (tmRun M (xs.length + 1 + xs.length) (TCk.mk t0 (pos + 1) q)).pos = pos /\
    (tmRun M (xs.length + 1 + xs.length) (TCk.mk t0 (pos + 1) q)).q = r := by
  have hl1 := push_lay M t0 a v (pos + 1) q b xs ha hv hl hkeep hwa hwv
  have hk : forall d, d < xs.length -> Keep M q (symAt M t0 (pos + 1 + d)) true := by
    intro d hd
    apply hkeep
    rw [nthd_sym M t0 (pos + 1 + d) a ha]
    exact lay_present t0 a v xs (pos + 1) hl d hd
  have hc := sweep_step M t0 (pos + 1) xs.length q hk
  -- d1: the configuration after the push
  have hpos : (tmRun M (xs.length + 1) (TCk.mk t0 (pos + 1) q)).pos = pos + xs.length := by
    rw [hc.2.1]
    show selN (M.right q (symAt M t0 (pos + 1 + xs.length))) _ _ = pos + xs.length
    rw [hrt]
    show pos + 1 + xs.length - 1 = pos + xs.length
    rw [Nat.add_right_comm pos 1 xs.length]
    rfl
  have hq : (tmRun M (xs.length + 1) (TCk.mk t0 (pos + 1) q)).q = r := by
    rw [hc.2.2]; exact hnx
  have hd1 : CEq M (tmRun M (xs.length + 1) (TCk.mk t0 (pos + 1) q))
      (TCk.mk (tmRun M (xs.length + 1) (TCk.mk t0 (pos + 1) q)).tape (pos + xs.length) r) :=
    And.intro (fun _ _ _ => rfl) (And.intro hpos hq)
  have hp : forall d, d < xs.length ->
      (tmRun M (xs.length + 1) (TCk.mk t0 (pos + 1) q)).tape (pos + 1 + d) a = true := by
    intro d hd
    have hd' : d < (xs ++ [b]).length := by
      rw [len_snoc b xs]; exact Nat.lt_succ_of_lt hd
    exact lay_present _ a v (xs ++ [b]) (pos + 1) hl1 d hd'
  have h2 := ret M (tmRun M (xs.length + 1) (TCk.mk t0 (pos + 1) q)).tape a pos xs.length r ha hp hkr
  have h3 := ceq_trans M _ _ _ (run_ext M _ _ hd1 xs.length) h2
  rw [(run_add M (xs.length + 1) (TCk.mk t0 (pos + 1) q) xs.length).symm]
  refine And.intro ?_ (And.intro h3.2.1 h3.2.2)
  exact lay_teq M _ _ a v h3.1 ha hv (xs ++ [b]) (pos + 1) hl1

end Found.Pnp49

#print axioms Found.Pnp49.ret
#print axioms Found.Pnp49.push_ret
