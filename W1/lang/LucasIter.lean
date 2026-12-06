/-
  lang/LucasIter — T43, cycle 170: Lucas' theorem for N equal digits.

  rep a N = a + a p + … + a p^(N−1) (rep a 0 = 0, rep a (N+1) = a + rep a N · p). For b, d < p in characteristic p:
    lucas_rep     C(rep b N, rep d N)·1 = (C(b, d)·1)^N
  So the Hasse invariant over 𝔽_{p^N} (h = rep ((p−1)/2) N) is the N-th power of the one over 𝔽_p, for every N — the
  ordinarity input at every level, not only N = 2, 3.

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.Lucas
import W1.lang.CubeHasse

namespace LucasIter

open FTAChain Frobenius

variable {R : Type} (K : DetChain.CRing R)

def rep (P a : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => a + rep P a N * P

theorem lucas_rep (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hp : nsm K (j + 1 + 1) K.one = K.zero)
    (b d : Nat) (hb : b < j + 1 + 1) (hd : d < j + 1 + 1) : ∀ N,
    nsm K (C (rep (j + 1 + 1) b N) (rep (j + 1 + 1) d N)) K.one = pw K (nsm K (C b d) K.one) N
  | 0 => by show nsm K 1 K.one = K.one; show K.add K.zero K.one = K.one; exact K.zero_add _
  | N + 1 => by
    show nsm K (C (b + rep (j + 1 + 1) b N * (j + 1 + 1)) (d + rep (j + 1 + 1) d N * (j + 1 + 1))) K.one = _
    rw [Nat.add_comm d, Lucas.lucas K j hpr hp b d hb hd, CubeHasse.nsm_prod, lucas_rep j hpr hp b d hb hd N]
    rfl

end LucasIter

#print axioms LucasIter.rep
#print axioms LucasIter.lucas_rep
