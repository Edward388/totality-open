/-
  lang/QBinom — T47, cycle 543: Gaussian binomials and Cauchy's q-binomial theorem in coefficient form, in any commutative ring.

    gb q n k     [n; k]_q by Pascal: [n+1; k+1] = [n; k+1] + q^(n−k)[n; k], [n; 0] = 1, [0; k+1] = 0
    gb_big       [n; k] = 0 for k > n
    ec q n k     the coefficient of x^k in ∏_{j<n} (1 + x q^j):  e(n+1, k+1) = e(n, k+1) + q^n e(n, k)
    tri          k(k−1)/2 by recursion
    qbinom       e(n, k) = q^(tri k)·[n; k]_q
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.PSer
import W1.lang.HasseCM
import W1.lang.ChebAll
import W1.lib.IntRing

namespace QBinom

open FTAChain

variable {R : Type} (K : DetChain.CRing R) (q : R)

def gb : Nat → Nat → R
  | _, 0 => K.one
  | 0, _ + 1 => K.zero
  | n + 1, k + 1 => K.add (gb n (k + 1)) (K.mul (Frobenius.pw K q (n - k)) (gb n k))

def ec : Nat → Nat → R
  | 0, 0 => K.one
  | 0, _ + 1 => K.zero
  | _ + 1, 0 => K.one
  | n + 1, k + 1 => K.add (ec n (k + 1)) (K.mul (Frobenius.pw K q n) (ec n k))

def tri : Nat → Nat
  | 0 => 0
  | k + 1 => tri k + k

theorem gb_big : ∀ n k, n < k → gb K q n k = K.zero
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, k + 1, _ => rfl
  | n + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, k + 1, h => by
    show K.add (gb K q n (k + 1)) (K.mul (Frobenius.pw K q (n - k)) (gb K q n k)) = K.zero
    rw [gb_big n (k + 1) (Nat.lt_trans (Nat.lt_succ_self n) h), gb_big n k (Nat.lt_of_succ_lt_succ h)]
    lib_ring

theorem qbinom : ∀ n k, ec K q n k = K.mul (Frobenius.pw K q (tri k)) (gb K q n k)
  | 0, 0 => by show K.one = K.mul K.one K.one; lib_ring
  | 0, k + 1 => by show K.zero = K.mul _ K.zero; lib_ring
  | n + 1, 0 => by show K.one = K.mul K.one K.one; lib_ring
  | n + 1, k + 1 => by
    show K.add (ec K q n (k + 1)) (K.mul (Frobenius.pw K q n) (ec K q n k)) =
      K.mul (Frobenius.pw K q (tri k + k)) (K.add (gb K q n (k + 1)) (K.mul (Frobenius.pw K q (n - k)) (gb K q n k)))
    rw [qbinom n (k + 1), qbinom n k]
    show K.add (K.mul (Frobenius.pw K q (tri k + k)) (gb K q n (k + 1))) (K.mul (Frobenius.pw K q n) (K.mul (Frobenius.pw K q (tri k)) (gb K q n k))) = _
    cases Nat.lt_or_ge n k with
    | inl h =>
      rw [gb_big K q n k h]; lib_ring
    | inr h =>
      obtain ⟨d, hd⟩ := Cheb.le_dest2 k n h
      have hs : d + k - k = d := by
        have h' := LibInt.nsub_add_add d 0 k
        rw [Nat.zero_add] at h'; exact h'
      rw [← hd, hs]
      rw [HasseCM.pw_add', HasseCM.pw_add']
      generalize Frobenius.pw K q (tri k) = A
      generalize Frobenius.pw K q k = B
      generalize Frobenius.pw K q d = C
      lib_ring

end QBinom

#print axioms QBinom.gb_big
#print axioms QBinom.qbinom
