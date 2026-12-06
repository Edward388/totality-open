/-
  lang/ZetaRec — T43, cycle 184: the Frobenius traces s_N = 2 Re π^N satisfy s_{N+2} = a_p s_{N+1} − p s_N.

  π = a + bi (resp. x + y√−3): π² = 2a π − p, so
    gpow_rec    Re π^(N+2) = 2a Re π^(N+1) − (a² + b²) Re π^N            (ℤ[i])
    epow_rec    Re π^(N+2) = 2x Re π^(N+1) − (x² + 3y²) Re π^N           (ℤ[√−3])
  With FinPow/SplitAll/FinPow3 this is the recurrence a(𝔽_{p^(N+2)}) = a_p a(𝔽_{p^(N+1)}) − p a(𝔽_{p^N}): the local zeta function is
  (1 − a_p T + pT²)/((1 − T)(1 − pT)).

  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import W1.lang.GaussPow
import W1.lang.EisenPow

namespace ZetaRec

open FTAChain LibInt GaussInt GaussFactor EisenFactor

theorem gpow_rec (a b : Int) (N : Nat) :
    (gpow ⟨a, b⟩ (N + 2)).re = 2 * a * (gpow ⟨a, b⟩ (N + 1)).re - (a * a + b * b) * (gpow ⟨a, b⟩ N).re := by
  show ((gpow ⟨a, b⟩ N).re * a - (gpow ⟨a, b⟩ N).im * b) * a - ((gpow ⟨a, b⟩ N).re * b + (gpow ⟨a, b⟩ N).im * a) * b
    = 2 * a * ((gpow ⟨a, b⟩ N).re * a - (gpow ⟨a, b⟩ N).im * b) - (a * a + b * b) * (gpow ⟨a, b⟩ N).re
  lib_int

theorem epow_rec (x y : Int) (N : Nat) :
    (epow ⟨x, y⟩ (N + 2)).re = 2 * x * (epow ⟨x, y⟩ (N + 1)).re - (x * x + 3 * (y * y)) * (epow ⟨x, y⟩ N).re := by
  show ((epow ⟨x, y⟩ N).re * x - 3 * ((epow ⟨x, y⟩ N).im * y)) * x - 3 * (((epow ⟨x, y⟩ N).re * y + (epow ⟨x, y⟩ N).im * x) * y)
    = 2 * x * ((epow ⟨x, y⟩ N).re * x - 3 * ((epow ⟨x, y⟩ N).im * y)) - (x * x + 3 * (y * y)) * (epow ⟨x, y⟩ N).re
  lib_int

/-- the traces: s_{N+2} = a_p s_{N+1} − p s_N with s_N = 2 Re π^N, a_p = 2a. -/
theorem trace_rec (a b : Int) (N : Nat) :
    2 * (gpow ⟨a, b⟩ (N + 2)).re = (2 * a) * (2 * (gpow ⟨a, b⟩ (N + 1)).re) - (a * a + b * b) * (2 * (gpow ⟨a, b⟩ N).re) := by
  rw [gpow_rec]; lib_int

theorem trace_rec3 (x y : Int) (N : Nat) :
    2 * (epow ⟨x, y⟩ (N + 2)).re = (2 * x) * (2 * (epow ⟨x, y⟩ (N + 1)).re) - (x * x + 3 * (y * y)) * (2 * (epow ⟨x, y⟩ N).re) := by
  rw [epow_rec]; lib_int

end ZetaRec

#print axioms ZetaRec.gpow_rec
#print axioms ZetaRec.epow_rec
#print axioms ZetaRec.trace_rec
#print axioms ZetaRec.trace_rec3
