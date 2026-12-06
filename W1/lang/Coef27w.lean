/-
  lang/Coef27w — T47, cycle 827 (27a weight-one factor): **the coefficient of q^(n+1) in η(6z)η(18z), re-indexed over j, k ∈ ℤ**:
    [q^(n+1)] = Σ_{j ∈ zl(2M)} (−1)^|j| [shift 6G(j)] Σ_{k ∈ zl(2M)} (−1)^|k| [shift 18G(k)] 1,   G = Gj g36,
  i.e. Eta27wC.eta27w_coef with QBinom.gzg applied to the outer and to the inner pentagonal sum (as All36.eta36_sum).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.Eta27wC
import W1.lang.GzGen
import W1.lang.Ap36
import W1.lib.RingTac
import W1.lib.IntRing

namespace Trunc

open GLnLocal

variable {R : Type} (K : DetChain.CRing R) (M : Nat)

/-- the inner pentagonal sum at index i, re-indexed. -/
def in27 (i : Nat) : R :=
  QBinom.Bg K (fun e => shn K (18 * e) (nth K M (TR K M).one) i) Hecke36.g36 (2 * M)

theorem in27_eq (i : Nat) :
    QBinom.es K (fun m' => shn K (18 * (2 * QBinom.Ta (2 * M) m' + QBinom.Tb (2 * M) m')) (nth K M (TR K M).one) i)
      (K.neg K.one) (2 * (2 * M) + 1) = in27 K M i := by
  show QBinom.es K (fun m' => (fun e => shn K (18 * e) (nth K M (TR K M).one) i) (Hecke36.g36 (2 * M) m'))
      (K.neg K.one) (2 * (2 * M) + 1) = _
  rw [QBinom.gzg K (fun e => shn K (18 * e) (nth K M (TR K M).one) i) Hecke36.g36 Hecke36.g36_shift (2 * M),
    QBinom.pm_even K M]
  show K.mul K.one (in27 K M i) = in27 K M i
  lib_ring

/-- **[q^(n+1)] η(6z)η(18z) as a double sum over j, k ∈ zl(2M).** -/
theorem coef27w (n : Nat) (hn : n + 1 < M) :
    nth K M ((TR K M).mul (qe K M) ((TR K M).mul (QBinom.pp (TR K M) (Frobenius.pw (TR K M) (qe K M) 6) M)
      (QBinom.pp (TR K M) (Frobenius.pw (TR K M) (qe K M) 18) M))) (n + 1) =
    QBinom.Bg K (fun e => shn K (6 * e) (in27 K M) n) Hecke36.g36 (2 * M) := by
  rw [eta27w_coef K M n hn]
  calc QBinom.es K (fun m => shn K (6 * (2 * QBinom.Ta (2 * M) m + QBinom.Tb (2 * M) m))
        (fun i => QBinom.es K (fun m' => shn K (18 * (2 * QBinom.Ta (2 * M) m' + QBinom.Tb (2 * M) m')) (nth K M (TR K M).one) i)
          (K.neg K.one) (2 * (2 * M) + 1)) n) (K.neg K.one) (2 * (2 * M) + 1)
      = QBinom.es K (fun m => (fun e => shn K (6 * e) (in27 K M) n) (Hecke36.g36 (2 * M) m)) (K.neg K.one) (2 * (2 * M) + 1) := by
        apply QBinom.es_congr
        intro m
        apply shn_congr K _ _ _ n
        intro i _
        exact in27_eq K M i
    _ = K.mul (Frobenius.pw K (K.neg K.one) (2 * M)) (QBinom.Bg K (fun e => shn K (6 * e) (in27 K M) n) Hecke36.g36 (2 * M)) :=
        QBinom.gzg K (fun e => shn K (6 * e) (in27 K M) n) Hecke36.g36 Hecke36.g36_shift (2 * M)
    _ = _ := by rw [QBinom.pm_even K M]; lib_ring

/-- **the exponent in pentagonal coordinates**: 1 + 6G(j) + 18G(k) = 1 + 9j² + 3j + 27k² + 9k (Hecke36.e2G). -/
theorem exp27 (j k : Int) :
    1 + Int.ofNat (6 * QBinom.Gj Hecke36.g36 j + 18 * QBinom.Gj Hecke36.g36 k) =
      1 + 9 * (j * j) + 3 * j + 27 * (k * k) + 9 * k := by
  have e : Int.ofNat (6 * QBinom.Gj Hecke36.g36 j + 18 * QBinom.Gj Hecke36.g36 k) =
      3 * (2 * Int.ofNat (QBinom.Gj Hecke36.g36 j)) + 9 * (2 * Int.ofNat (QBinom.Gj Hecke36.g36 k)) := by
    show 6 * Int.ofNat (QBinom.Gj Hecke36.g36 j) + 18 * Int.ofNat (QBinom.Gj Hecke36.g36 k) = _
    lib_int
  rw [e, Hecke36.e2G j, Hecke36.e2G k]
  lib_int

end Trunc

#print axioms Trunc.in27_eq
#print axioms Trunc.coef27w
#print axioms Trunc.exp27
