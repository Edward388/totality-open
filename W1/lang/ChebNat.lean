/-
  lang/ChebNat — T43, cycle 404: C_k(n), f_d(n) and −f_d(−n) as natural numbers, without subtraction.

  For n = t + 2: c₀ = 2, δ₀ = t, c_{k+1} = c_k + δ_k, δ_{k+1} = t·c_{k+1} + δ_k  (δ_k = c_{k+1} − c_k ≥ 0), so that
  c_{k+2} + c_k = n·c_{k+1}, i.e. c_k = C_k(n).
    emb, emb_add, emb_mul        ℕ → R (any commutative ring)
    cd, rec2                     the pair (c_k, δ_k);  c_{k+2} + c_k = (t + 2)·c_{k+1}
    C_emb                        C_k(emb n) = emb c_k
    Npos, fd_pos                 f_d(emb n) = emb N⁺,  N⁺ = 1 + c₁ + … + c_d
    C_neg, pw_m1                 C_k(−s) = (−1)^k C_k(s),  (−1)^(2e+1) = −1
    Nneg, fd_neg                 f_{2e+1}(−emb n) = −emb N⁻,  N⁻ = (t + 1) + δ₂ + δ₄ + … + δ_{2e}
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.Cheb
import W1.lib.Semi

namespace Cheb

open FTAChain

variable {R : Type} (K : DetChain.CRing R)

def emb : Nat → R
  | 0 => K.zero
  | n + 1 => K.add (emb n) K.one

theorem emb_add (a : Nat) : ∀ b, emb K (a + b) = K.add (emb K a) (emb K b)
  | 0 => by show emb K a = K.add (emb K a) K.zero; lib_ring
  | b + 1 => by
    show K.add (emb K (a + b)) K.one = K.add (emb K a) (K.add (emb K b) K.one)
    rw [emb_add a b]; lib_ring

theorem emb_mul (a : Nat) : ∀ b, emb K (a * b) = K.mul (emb K a) (emb K b)
  | 0 => by show K.zero = K.mul (emb K a) K.zero; lib_ring
  | b + 1 => by
    show emb K (a * b + a) = K.mul (emb K a) (K.add (emb K b) K.one)
    rw [emb_add, emb_mul a b]; lib_ring

def cd (t : Nat) : Nat → Nat × Nat
  | 0 => (2, t)
  | k + 1 => ((cd t k).1 + (cd t k).2, t * ((cd t k).1 + (cd t k).2) + (cd t k).2)

theorem rec2 (t k : Nat) : (cd t (k + 1 + 1)).1 + (cd t k).1 = (t + 2) * (cd t (k + 1)).1 := by
  show ((cd t k).1 + (cd t k).2) + (t * ((cd t k).1 + (cd t k).2) + (cd t k).2) + (cd t k).1 = (t + 2) * ((cd t k).1 + (cd t k).2)
  generalize (cd t k).1 = a
  generalize (cd t k).2 = b
  lib_nat

theorem C_emb2 (t : Nat) : ∀ k, C K (emb K (t + 2)) k = emb K (cd t k).1 ∧ C K (emb K (t + 2)) (k + 1) = emb K (cd t (k + 1)).1
  | 0 => ⟨by show K.add K.one K.one = K.add (K.add K.zero K.one) K.one; lib_ring,
      by show emb K (t + 2) = emb K (2 + t); rw [Nat.add_comm]⟩
  | k + 1 => by
    obtain ⟨h0, h1⟩ := C_emb2 t k
    refine ⟨h1, ?_⟩
    show K.add (K.mul (emb K (t + 2)) (C K (emb K (t + 2)) (k + 1))) (K.neg (C K (emb K (t + 2)) k)) = _
    rw [h1, h0, ← emb_mul, ← rec2, emb_add]
    lib_ring

theorem C_emb (t k : Nat) : C K (emb K (t + 2)) k = emb K (cd t k).1 := (C_emb2 K t k).1

def Npos (t : Nat) : Nat → Nat
  | 0 => 1
  | d + 1 => Npos t d + (cd t (d + 1)).1

theorem fd_pos (t : Nat) : ∀ d, fd K (emb K (t + 2)) d = emb K (Npos t d)
  | 0 => by show K.one = K.add K.zero K.one; lib_ring
  | d + 1 => by
    show K.add (fd K (emb K (t + 2)) d) (C K (emb K (t + 2)) (d + 1)) = emb K (Npos t d + (cd t (d + 1)).1)
    rw [fd_pos t d, C_emb, emb_add]

theorem C_neg2 (s : R) : ∀ k,
    C K (K.neg s) k = K.mul (Frobenius.pw K (K.neg K.one) k) (C K s k) ∧
    C K (K.neg s) (k + 1) = K.mul (Frobenius.pw K (K.neg K.one) (k + 1)) (C K s (k + 1))
  | 0 => ⟨by show K.add K.one K.one = K.mul K.one (K.add K.one K.one); lib_ring,
      by show K.neg s = K.mul (K.mul K.one (K.neg K.one)) s; lib_ring⟩
  | k + 1 => by
    obtain ⟨h0, h1⟩ := C_neg2 s k
    refine ⟨h1, ?_⟩
    show K.add (K.mul (K.neg s) (C K (K.neg s) (k + 1))) (K.neg (C K (K.neg s) k)) =
      K.mul (K.mul (K.mul (Frobenius.pw K (K.neg K.one) k) (K.neg K.one)) (K.neg K.one))
        (K.add (K.mul s (C K s (k + 1))) (K.neg (C K s k)))
    rw [h1, h0]
    show K.add (K.mul (K.neg s) (K.mul (K.mul (Frobenius.pw K (K.neg K.one) k) (K.neg K.one)) (C K s (k + 1))))
      (K.neg (K.mul (Frobenius.pw K (K.neg K.one) k) (C K s k))) = _
    lib_ring

theorem pw_m1 : ∀ e, Frobenius.pw K (K.neg K.one) (2 * e + 1) = K.neg K.one
  | 0 => by show K.mul K.one (K.neg K.one) = K.neg K.one; lib_ring
  | e + 1 => by
    rw [show 2 * (e + 1) + 1 = 2 * e + 1 + 1 + 1 by lib_nat]
    show K.mul (K.mul (Frobenius.pw K (K.neg K.one) (2 * e + 1)) (K.neg K.one)) (K.neg K.one) = _
    rw [pw_m1 e]; lib_ring

def Nneg (t : Nat) : Nat → Nat
  | 0 => t + 1
  | e + 1 => Nneg t e + (cd t (2 * e + 1 + 1)).2

theorem fd_neg (t : Nat) : ∀ e, fd K (K.neg (emb K (t + 2))) (2 * e + 1) = K.neg (emb K (Nneg t e))
  | 0 => by
    show K.add K.one (K.neg (K.add (emb K (t + 1)) K.one)) = K.neg (emb K (t + 1))
    lib_ring
  | e + 1 => by
    rw [show 2 * (e + 1) + 1 = 2 * e + 1 + 1 + 1 by lib_nat]
    show K.add (K.add (fd K (K.neg (emb K (t + 2))) (2 * e + 1)) (C K (K.neg (emb K (t + 2))) (2 * e + 1 + 1)))
      (C K (K.neg (emb K (t + 2))) (2 * e + 1 + 1 + 1)) = K.neg (emb K (Nneg t e + (cd t (2 * e + 1 + 1)).2))
    rw [fd_neg t e, (C_neg2 K _ (2 * e + 1 + 1)).1, (C_neg2 K _ (2 * e + 1 + 1)).2, C_emb, C_emb]
    show K.add (K.add (K.neg (emb K (Nneg t e))) (K.mul (K.mul (Frobenius.pw K (K.neg K.one) (2 * e + 1)) (K.neg K.one)) (emb K (cd t (2 * e + 1 + 1)).1)))
      (K.mul (K.mul (K.mul (Frobenius.pw K (K.neg K.one) (2 * e + 1)) (K.neg K.one)) (K.neg K.one))
        (emb K ((cd t (2 * e + 1 + 1)).1 + (cd t (2 * e + 1 + 1)).2))) = _
    rw [pw_m1, emb_add, emb_add]
    lib_ring

end Cheb

#print axioms Cheb.emb_add
#print axioms Cheb.emb_mul
#print axioms Cheb.rec2
#print axioms Cheb.C_emb2
#print axioms Cheb.C_emb
#print axioms Cheb.fd_pos
#print axioms Cheb.C_neg2
#print axioms Cheb.pw_m1
#print axioms Cheb.fd_neg
