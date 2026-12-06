/-
  lang/CubicSign — T43, cycle 59: y² = x³ + 1 at p ≡ 1 (mod 3): Σ_x χ(x³ + 1) ≡ 1 (mod 3).

  p = J + 2, g of order p − 1 = 3N. For G : 𝔽_p → ℤ, x ↦ G(x³) takes each value three times on 𝔽_p^×:
    sumR, sumR_pows    Σ_{s ∈ pows n} F(s) = Σ_{k < n} F(g^k)
    sumR_add           Σ_{k < a + n} H(k) = Σ_{k < a} H(k) + Σ_{k < n} H(a + k)
    sumR_triple        H(k + N) = H(k) ⇒ Σ_{k < 3N} H(k) = 3 Σ_{k < N} H(k)
    cube_sum           Σ_x G(x³) = G(0) + 3 Σ_{k < N} G(g^(3k))
  For G(y) = χ(y + 1): Σ_x χ(x³ + 1) = 1 + 3T, so a_p(y² = x³ + 1) ≡ 2 (mod 3) — the 3-torsion point (0, 1) — which fixes
  the sign of a_p = ±2u (CubicTrace): a_p = 2a with a ≡ 1 (mod 3), p = a² + 3b² (next).

  Lean 4 core only, proofs by hand (lib_nat, lib_int, lib_ring), no axioms.
-/
import W1.lang.CubicClass
import W1.lang.CubicTrace
import W1.lang.GaussInt

namespace CubicSign

open FTAChain ZMod YMChain FiniteRecChain DLog OrdMul

def sumR (H : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => H n + sumR H n

theorem sumR_add (H : Nat → Int) (a : Nat) : ∀ n, sumR H (a + n) = sumR H a + sumR (fun k => H (a + k)) n
  | 0 => by show sumR H a = sumR H a + 0; lib_int
  | n + 1 => by
    show H (a + n) + sumR H (a + n) = sumR H a + (H (a + n) + sumR (fun k => H (a + k)) n)
    rw [sumR_add H a n]; lib_int

theorem sumR_ext (H K : Nat → Int) (h : ∀ k, H k = K k) : ∀ n, sumR H n = sumR K n
  | 0 => rfl
  | n + 1 => by show H n + sumR H n = K n + sumR K n; rw [h n, sumR_ext H K h n]

theorem sumR_triple (H : Nat → Int) (N : Nat) (hp : ∀ k, H (k + N) = H k) : sumR H (3 * N) = 3 * sumR H N := by
  have h1 : ∀ k, H (N + k) = H k := fun k => by rw [Nat.add_comm]; exact hp k
  have h2 : ∀ k, H (N + N + k) = H k := fun k => by rw [show N + N + k = (k + N) + N by lib_nat, hp, hp]
  rw [show 3 * N = (N + N) + N by lib_nat, sumR_add, show N + N = N + N from rfl, sumR_add,
    sumR_ext _ _ h1, sumR_ext _ _ h2]
  lib_int

variable (J : Nat)

theorem sumR_pows (g : Zp (J + 1)) (F : Zp (J + 1) → Int) : ∀ n,
    sumK LibInt.intR F (pows J g n) = sumR (fun k => F (Frobenius.pw (ring (J + 1)) g k)) n
  | 0 => rfl
  | n + 1 => by
    show F (Frobenius.pw (ring (J + 1)) g n) + sumK LibInt.intR F (pows J g n) = _
    rw [sumR_pows g F n]; rfl

theorem cube_sum (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (g : Zp (J + 1)) (hg : Ord (ring (J + 1)) g (J + 1))
    (N : Nat) (hN : J + 1 = 3 * N) (G : Zp (J + 1) → Int) :
    sumK LibInt.intR (fun x => G (CubicClass.cb J x)) (CMInert.allZ (J + 1) (J + 1 + 1))
      = G (ring (J + 1)).zero + 3 * sumR (fun k => G (CubicClass.cb J (Frobenius.pw (ring (J + 1)) g k))) N := by
  rw [sum_split J LibInt.intR hpr g hg, sumR_pows, congrArg (sumR _) hN, sumR_triple]
  · have : CubicClass.cb J (ring (J + 1)).zero = (ring (J + 1)).zero := by unfold CubicClass.cb; rw [DetChain.zero_mul']
    rw [this]; rfl
  · intro k
    show G (CubicClass.cb J (Frobenius.pw (ring (J + 1)) g (k + N))) = G (CubicClass.cb J (Frobenius.pw (ring (J + 1)) g k))
    have : CubicClass.cb J (Frobenius.pw (ring (J + 1)) g (k + N)) = CubicClass.cb J (Frobenius.pw (ring (J + 1)) g k) := by
      unfold CubicClass.cb
      rw [HasseCM.pw_add']
      have h3 : (ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) g N) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) g N) (Frobenius.pw (ring (J + 1)) g N)) = (ring (J + 1)).one := by
        have this : Frobenius.pw (ring (J + 1)) g (3 * N) = (ring (J + 1)).one := (congrArg (Frobenius.pw (ring (J + 1)) g) hN).symm.trans hg.1
        rw [show 3 * N = N * 3 by lib_nat, ← TwoPower.pwpow] at this
        rw [← this]
        show _ = (ring (J + 1)).mul ((ring (J + 1)).mul ((ring (J + 1)).mul (ring (J + 1)).one (Frobenius.pw (ring (J + 1)) g N)) (Frobenius.pw (ring (J + 1)) g N)) (Frobenius.pw (ring (J + 1)) g N)
        lib_ring
      have e : (ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) g k) (Frobenius.pw (ring (J + 1)) g N))
          ((ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) g k) (Frobenius.pw (ring (J + 1)) g N)) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) g k) (Frobenius.pw (ring (J + 1)) g N)))
          = (ring (J + 1)).mul ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) g k) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) g k) (Frobenius.pw (ring (J + 1)) g k)))
            ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) g N) ((ring (J + 1)).mul (Frobenius.pw (ring (J + 1)) g N) (Frobenius.pw (ring (J + 1)) g N))) := by lib_ring
      rw [e, h3, (ring (J + 1)).mul_comm, (ring (J + 1)).one_mul]
    rw [this]

section Exact
open QChar ConicSum JacobMoment CubicJacob

variable (m : Nat)

theorem psi_one_mod3 (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (N : Nat)
    (hN : 2 * m + 1 + 1 = 3 * N) : ∃ T : Int, psi m (ring (2 * m + 1 + 1)).one = 1 + 3 * T := by
  match PrimRoot.primitive_root (2 * m + 1) hpr with
  | ⟨g, hg⟩ =>
    refine ⟨sumR (fun k => chi m ((ring (2 * m + 1 + 1)).add (CubicClass.cb (2 * m + 1) (Frobenius.pw (ring (2 * m + 1 + 1)) g k)) (ring (2 * m + 1 + 1)).one)) N, ?_⟩
    have h := cube_sum (2 * m + 1) hpr g hg N hN (fun y => chi m ((ring (2 * m + 1 + 1)).add y (ring (2 * m + 1 + 1)).one))
    show sumK Z (fun x => chi m ((ring (2 * m + 1 + 1)).add (cube m x) (ring (2 * m + 1 + 1)).one)) (L m) = _
    rw [show (fun x => chi m ((ring (2 * m + 1 + 1)).add (cube m x) (ring (2 * m + 1 + 1)).one)) = (fun x => chi m ((ring (2 * m + 1 + 1)).add (CubicClass.cb (2 * m + 1) x) (ring (2 * m + 1 + 1)).one)) from rfl]
    rw [show L m = CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1) from rfl, h, (ring (2 * m + 1 + 1)).zero_add, chi_one]

/-- **a_p(y² = x³ + 1) = 2a with p = a² + 3b², a ≡ 1 (mod 3)** (exact sign). -/
theorem cubic_exact (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (N : Nat)
    (hN : 2 * m + 1 + 1 = 3 * N) :
    ∃ a b : Int, a * a + 3 * (b * b) = Int.ofNat (2 * m + 1 + 1 + 1) ∧ LibGcd.IDv 3 (a - 1) ∧ -psi m (ring (2 * m + 1 + 1)).one = 2 * a := by
  match CubicTrace.cubic_trace m hpr N hN, psi_one_mod3 m hpr N hN with
  | ⟨u, w, huw, hs⟩, ⟨T, hT⟩ =>
    have hs' : psi m (ring (2 * m + 1 + 1)).one = 2 * Int.ofNat u ∨ psi m (ring (2 * m + 1 + 1)).one = 2 * -Int.ofNat u := by
      cases hs with
      | inl e => left; rw [e]; rfl
      | inr e => right; rw [e]; show -(2 * Int.ofNat u) = 2 * -Int.ofNat u; lib_int
    -- 1 + T is even
    have hev : ∃ s, 1 + T = 2 * s := by
      match GaussInt.int_even_odd (1 + T) with
      | Or.inl h => exact h
      | Or.inr ⟨s0, h0⟩ =>
        exfalso
        have hodd : psi m (ring (2 * m + 1 + 1)).one = 2 * (s0 + T) + 1 := by
          rw [hT]
          calc 1 + 3 * T = (1 + T) + 2 * T := by lib_int
            _ = 2 * (s0 + T) + 1 := by rw [h0]; lib_int
        cases hs' with
        | inl e => exact GaussInt.int_odd_ne_even (s0 + T) (Int.ofNat u) (hodd.symm.trans e)
        | inr e => exact GaussInt.int_odd_ne_even (s0 + T) (-Int.ofNat u) (hodd.symm.trans e)
    match hev with
    | ⟨s0, hs2⟩ =>
      have hTs : T = 2 * s0 + -1 := by
        calc T = (1 + T) + -1 := by lib_int
          _ = 2 * s0 + -1 := by rw [hs2]
      have hpsi : psi m (ring (2 * m + 1 + 1)).one = 2 * (3 * s0 + -1) := by rw [hT, hTs]; lib_int
      have hu : 3 * s0 + -1 = Int.ofNat u ∨ 3 * s0 + -1 = -Int.ofNat u := by
        cases hs' with
        | inl e => left; exact CubicTrace.cancel_N 2 (fun e => Nat.noConfusion e) _ _ (hpsi.symm.trans e)
        | inr e => right; exact CubicTrace.cancel_N 2 (fun e => Nat.noConfusion e) _ _ (hpsi.symm.trans e)
      refine ⟨1 + -3 * s0, Int.ofNat w, ?_, ⟨-s0, by lib_int⟩, ?_⟩
      · have hsq : (1 + -3 * s0) * (1 + -3 * s0) = Int.ofNat u * Int.ofNat u := by
          cases hu with
          | inl e => rw [← e]; lib_int
          | inr e =>
            have : Int.ofNat u = -(3 * s0 + -1) := by rw [e]; lib_int
            rw [this]; lib_int
        rw [hsq]
        show Int.ofNat (u * u + 3 * (w * w)) = _
        rw [huw]
      · rw [hpsi]; lib_int

end Exact

end CubicSign

#print axioms CubicSign.sumR_add
#print axioms CubicSign.sumR_ext
#print axioms CubicSign.sumR_triple
#print axioms CubicSign.sumR_pows
#print axioms CubicSign.cube_sum
#print axioms CubicSign.psi_one_mod3
#print axioms CubicSign.cubic_exact
