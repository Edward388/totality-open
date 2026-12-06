/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  Warm-up (practice only): 1 + 1 = 2 for the natural numbers of the chain, the semiring
  LibSemi.natS of lib/Semi.lean. Replace the placeholder by a proof, build this file alone and
  open a pull request (see GETTING_STARTED.md). The check builds it, compares the statement with the main
  branch and requires `#print axioms` to report no axioms; a passing pull request is closed
  with a comment, not merged.
-/
import lib.Semi

namespace Warmup

theorem one_plus_one : LibSemi.natS.add LibSemi.natS.one LibSemi.natS.one = 2 := by
  sorry

end Warmup
