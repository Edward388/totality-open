/-
  lang/EtaSq — T51 / G4 (b2), step (E1a-0f): **f(q²) = g(q)²** for f = q (q; q)²(q¹¹; q¹¹)² = η(z)²η(11z)² and
  g = q (q²; q²)(q²²; q²²) = η(2z)η(22z), as truncated power series (Trunc, any commutative ring, any length M):
    fM, gM        the truncated f (length M) and g (length 2M), all products to depth n
    dl_f          dl (fM) = gM²
    coef_sq       [q^(2k)] gM² = [q^k] fM for 2k < 2M
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.DilP
import W1.lang.EtaBr
import W1.lib.RingTac

namespace EtaSq

open GLnLocal Trunc DilQ DilT DilP

variable {R : Type} (K : DetChain.CRing R) (M : Nat)

/-- q (q; q)²_n (q¹¹; q¹¹)²_n in R[q]/(q^M). -/
def fM (n : Nat) : Tup R M :=
  (TR K M).mul (qe K M) ((TR K M).mul ((TR K M).mul (QBinom.pp (TR K M) (qe K M) n) (QBinom.pp (TR K M) (qe K M) n))
    ((TR K M).mul (QBinom.pp (TR K M) (Frobenius.pw (TR K M) (qe K M) 11) n) (QBinom.pp (TR K M) (Frobenius.pw (TR K M) (qe K M) 11) n)))

/-- q (q²; q²)_n (q²²; q²²)_n in R[q]/(q^(2M)). -/
def gM (n : Nat) : Tup R (2 * M) :=
  (TR K (2 * M)).mul (qe K (2 * M)) ((TR K (2 * M)).mul (QBinom.pp (TR K (2 * M)) (Frobenius.pw (TR K (2 * M)) (qe K (2 * M)) 2) n)
    (QBinom.pp (TR K (2 * M)) (Frobenius.pw (TR K (2 * M)) (qe K (2 * M)) 22) n))

theorem sq_form {T : Type} (E : DetChain.CRing T) (q A B : T) :
    E.mul (Frobenius.pw E q 2) (E.mul (E.mul A A) (E.mul B B)) = E.mul (E.mul q (E.mul A B)) (E.mul q (E.mul A B)) := by
  show E.mul (E.mul (E.mul E.one q) q) (E.mul (E.mul A A) (E.mul B B)) = _
  lib_ring

/-- **f(q²) = g(q)².** -/
theorem dl_f (n : Nat) : dl K M (fM K M n) = (TR K (2 * M)).mul (gM K M n) (gM K M n) := by
  unfold fM gM
  rw [dl_mul K M, dl_qe K M, dl_mul K M, dl_mul K M, dl_mul K M, dl_pp K M, dl_pp K M, dl_pw K M, dl_qe K M,
    EtaBr.pw_pw (TR K (2 * M)) (qe K (2 * M)) 2 11]
  exact sq_form (TR K (2 * M)) (qe K (2 * M)) _ _

/-- **[q^(2k)] g² = [q^k] f.** -/
theorem coef_sq (n k : Nat) (hk : 2 * k < 2 * M) :
    conv K (nth K (2 * M) (gM K M n)) (nth K (2 * M) (gM K M n)) (2 * k) = nth K M (fM K M n) k := by
  rw [← nth_mul K (2 * M) _ _ (2 * k) hk, ← dl_f K M n, nth_dl K M _ (2 * k) hk, dil_even K k]

end EtaSq

#print axioms EtaSq.fM
#print axioms EtaSq.gM
#print axioms EtaSq.sq_form
#print axioms EtaSq.dl_f
#print axioms EtaSq.coef_sq
