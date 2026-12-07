/-
  Test of the contribution flow (check, automatic merge, record); removed after the test.
  Map step: PNP/O1
-/
import FTAChain

namespace FlowTest

/-- Swapping the first two summands of a + b + c, from the chain's commutativity of addition. -/
theorem add_swap12 (a b c : Nat) : a + b + c = b + a + c :=
  congrArg (fun x => x + c) (FTAChain.nadd_comm a b)

end FlowTest
