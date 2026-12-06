/-
  lang/ChebCong — T43, cycle 405: f_d(0) = ±1 and n | N₀ + 1.

    Cz2, fz4      C_{k+2}(0) = −C_k(0), so f_{d+4}(0) = f_d(0)
    fz            f_{4i+1}(0) = 1, f_{4i+2}(0) = f_{4i+3}(0) = −1
    emb_mk        emb k = mk k in ℤ/(m + 1);  emb_self: emb (m + 1) = 0 there
    pos_cong      f_d(0) = −1  ⟹  n | N⁺ + 1   (n = t + 2, N⁺ = f_d(n) ∈ ℕ)
    neg_cong      f_{2e+1}(0) = 1  ⟹  n | N⁻ + 1   (N⁻ = −f_{2e+1}(−n) ∈ ℕ)
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.ChebNat
import W1.lang.TwoPower

namespace Cheb

open FTAChain ZMod

variable {R : Type} (K : DetChain.CRing R)

theorem Cz2 (k : Nat) : C K K.zero (k + 2) = K.neg (C K K.zero k) := by
  show K.add (K.mul K.zero (C K K.zero (k + 1))) (K.neg (C K K.zero k)) = _
  lib_ring

theorem fz4 (d : Nat) : fd K K.zero (d + 4) = fd K K.zero d := by
  show K.add (K.add (K.add (K.add (fd K K.zero d) (C K K.zero (d + 1))) (C K K.zero (d + 1 + 1))) (C K K.zero (d + 1 + 1 + 1)))
    (C K K.zero (d + 1 + 1 + 1 + 1)) = _
  rw [Cz2 K (d + 1 + 1), Cz2 K (d + 1)]
  lib_ring

theorem fz_per (r : Nat) : ∀ i, fd K K.zero (4 * i + r) = fd K K.zero r
  | 0 => by rw [Nat.mul_zero, Nat.zero_add]
  | i + 1 => by
    rw [show 4 * (i + 1) + r = (4 * i + r) + 4 by lib_nat, fz4, fz_per r i]

theorem fz1 : fd K K.zero 1 = K.one := by
  show K.add K.one K.zero = K.one; lib_ring

theorem fz2 : fd K K.zero 2 = K.neg K.one := by
  show K.add (K.add K.one K.zero) (K.add (K.mul K.zero K.zero) (K.neg (K.add K.one K.one))) = _; lib_ring

theorem fz3 : fd K K.zero 3 = K.neg K.one := by
  show K.add (fd K K.zero 2) (K.add (K.mul K.zero (C K K.zero 2)) (K.neg K.zero)) = _
  rw [fz2]; lib_ring

theorem emb_mk (m : Nat) : ∀ k, emb (ring m) k = mk m k
  | 0 => rfl
  | k + 1 => by
    show (ring m).add (emb (ring m) k) (ring m).one = _
    rw [emb_mk m k, TwoPower.mk_add_one]

theorem emb_self (m : Nat) : emb (ring m) (m + 1) = (ring m).zero := by
  rw [emb_mk]
  exact Subtype.ext (by show md m (m + 1) = md m 0; rw [md_self]; rfl)

theorem dv_of_emb (m N : Nat) (h : emb (ring m) N = (ring m).zero) : Dv (m + 1) N := by
  rw [emb_mk, show (ring m).zero = mk m 0 from rfl] at h
  unfold mk at h
  exact md_zero_dv m N (Subtype.mk.inj h)

theorem pos_cong (t d : Nat) (hd : fd (ring (t + 1)) (ring (t + 1)).zero d = (ring (t + 1)).neg (ring (t + 1)).one) :
    Dv (t + 2) (Npos t d + 1) := by
  have h := fd_pos (ring (t + 1)) t d
  rw [emb_self, hd] at h
  apply dv_of_emb
  show (ring (t + 1)).add (emb (ring (t + 1)) (Npos t d)) (ring (t + 1)).one = _
  rw [← h]; lib_ring

theorem neg_cong (t e : Nat) (hd : fd (ring (t + 1)) (ring (t + 1)).zero (2 * e + 1) = (ring (t + 1)).one) :
    Dv (t + 2) (Nneg t e + 1) := by
  have h := fd_neg (ring (t + 1)) t e
  rw [emb_self, show (ring (t + 1)).neg (ring (t + 1)).zero = (ring (t + 1)).zero by lib_ring, hd] at h
  apply dv_of_emb
  show (ring (t + 1)).add (emb (ring (t + 1)) (Nneg t e)) (ring (t + 1)).one = _
  rw [h]; lib_ring

end Cheb

#print axioms Cheb.Cz2
#print axioms Cheb.fz4
#print axioms Cheb.fz_per
#print axioms Cheb.fz1
#print axioms Cheb.fz2
#print axioms Cheb.fz3
#print axioms Cheb.emb_mk
#print axioms Cheb.emb_self
#print axioms Cheb.dv_of_emb
#print axioms Cheb.pos_cong
#print axioms Cheb.neg_cong
