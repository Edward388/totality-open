/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  Example of a contribution file (GETTING_STARTED.md, step 7). A real one lives in
  Contrib/<your GitHub name>/<File>.lean, with a `Target:` line saying what it works toward.
  Map step: none
  Target: practice (an example, not an open entry)
  It imports a natural number theorem of the chain (FTAChain.nadd_comm, hand-proved, no axioms)
  and proves a short lemma with it.
-/
import FTAChain

namespace ContribExample

/-- Swapping the first two summands of a + b + c, from the chain's commutativity of addition. -/
theorem add_swap12 (a b c : Nat) : a + b + c = b + a + c :=
  congrArg (fun x => x + c) (FTAChain.nadd_comm a b)

end ContribExample
