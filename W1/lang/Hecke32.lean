/-
  lang/Hecke32 — T47, cycle 565: **η(4z)²η(8z)² = Σ_n Re(c_n) qⁿ at every n**: the coefficient of qⁿ in the eta product of 32a
  (computed in ℤ[q]/(q^(n+1))) equals the real part of the ℚ(i) Hecke coefficient c_n = Σ_{α primary, N(α) = n} α (HeckeMult.c).

    shn_add, shn_smul, shn_zero, shn_shn, shn_delta1, shn_delta0     shifts are linear, compose, and pick one index
    pw_neg_one, emb_int, sq_natAbs, gn_phi_nat                        bookkeeping in ℤ
    term, inner                                                       one e at a time
    eta32_hecke
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Re32
import W1.lang.Eta32C

namespace Hecke32

open DetChain YMChain HeckeMult GaussEuclid GaussUnique

theorem shn_add : ∀ E (f g : Nat → Int) k, Trunc.shn Z E (fun i => Z.add (f i) (g i)) k = Z.add (Trunc.shn Z E f k) (Trunc.shn Z E g k)
  | 0, _, _, _ => rfl
  | _ + 1, _, _, 0 => by show Z.zero = Z.add Z.zero Z.zero; lib_ring
  | E + 1, f, g, k + 1 => shn_add E f g k

theorem shn_smul (c : Int) : ∀ E (g : Nat → Int) k, Trunc.shn Z E (fun i => Z.mul c (g i)) k = Z.mul c (Trunc.shn Z E g k)
  | 0, _, _ => rfl
  | _ + 1, _, 0 => by show Z.zero = Z.mul c Z.zero; lib_ring
  | E + 1, g, k + 1 => shn_smul c E g k

theorem shn_zero : ∀ E k, Trunc.shn Z E (fun _ => Z.zero) k = Z.zero
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | E + 1, k + 1 => shn_zero E k

theorem shn_shn (b : Nat) (f : Nat → Int) : ∀ a k, Trunc.shn Z a (Trunc.shn Z b f) k = Trunc.shn Z (b + a) f k
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | a + 1, k + 1 => shn_shn b f a k

theorem shn_delta1 (D : Nat) : Trunc.shn Z D (GLnLocal.delta Z) D = Z.one := Trunc.shn_ge Z D _ 0

theorem shn_delta0 (D n : Nat) (h : ¬ D = n) : Trunc.shn Z D (GLnLocal.delta Z) n = Z.zero := by
  cases Nat.lt_or_ge n D with
  | inl hl => exact Trunc.shn_lt Z D _ n hl
  | inr hg =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 D n hg
    rw [← ht, Nat.add_comm, Trunc.shn_ge]
    cases t with
    | zero => exact absurd (show D = 0 + D by lib_nat) (fun e => h (e.trans ht))
    | succ t => rfl

theorem pw_neg_one : ∀ k, Frobenius.pw Z (Z.neg Z.one) k = sg2 k
  | 0 => rfl
  | k + 1 => by
    show Frobenius.pw Z (Z.neg Z.one) k * (-1) = -sg2 k
    rw [pw_neg_one k]; lib_int

theorem emb_int : ∀ m, Cheb.emb Z m = Int.ofNat m
  | 0 => rfl
  | m + 1 => by show Cheb.emb Z m + 1 = Int.ofNat m + 1; rw [emb_int m]

theorem sq_natAbs (e : Int) : e * e = Int.ofNat (Int.natAbs e) * Int.ofNat (Int.natAbs e) := by
  cases e with
  | ofNat k => rfl
  | negSucc k => show (-(Int.ofNat k + 1)) * (-(Int.ofNat k + 1)) = (Int.ofNat k + 1) * (Int.ofNat k + 1); lib_int

theorem gn_phi_nat (e : Int) (j : Nat) :
    gn (phi e j) = Int.ofNat (4 * (Int.natAbs e * Int.natAbs e) + 1 + 4 * (j * j + j)) := by
  rw [phi_norm, sq_natAbs]
  show _ = 4 * (Int.ofNat (Int.natAbs e) * Int.ofNat (Int.natAbs e)) + 1 + 4 * (Int.ofNat j * Int.ofNat j + Int.ofNat j)
  lib_int

theorem term (n : Nat) (e : Int) (J : Nat) :
    Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs e)) (Z.mul (Frobenius.pw Z (Z.neg Z.one) J) (Z.mul (Cheb.emb Z (2 * J + 1))
      (Trunc.shn Z (4 * (Int.natAbs e * Int.natAbs e) + 1 + 4 * (J * J + J)) (GLnLocal.delta Z) n))) = F n (phi e J) := by
  rw [pw_neg_one, pw_neg_one, emb_int]
  by_cases hD : 4 * (Int.natAbs e * Int.natAbs e) + 1 + 4 * (J * J + J) = n
  · have hp : PD n (phi e J) := ⟨by rw [gn_phi_nat, hD], phi_prim e J⟩
    rw [F_pos n _ hp, hD, shn_delta1]
    show sg2 (Int.natAbs e) * (sg2 J * ((2 * Int.ofNat J + 1) * 1)) = sg2 (Int.natAbs e + J) * (2 * Int.ofNat J + 1)
    rw [sg2_add]; lib_int
  · have hp : ¬ PD n (phi e J) := fun h => hD (Int.ofNat.inj (by rw [← gn_phi_nat]; exact h.1))
    rw [F_neg n _ hp, shn_delta0 _ n hD]; lib_ring

theorem inner (n : Nat) (e : Int) : ∀ J,
    Z.mul (Frobenius.pw Z (Z.neg Z.one) (Int.natAbs e)) (Trunc.shn Z (4 * (Int.natAbs e * Int.natAbs e) + 1) (Trunc.tc Z J) n) =
      sumK Z (fun j => F n (phi e j)) (jl J)
  | 0 => by
    show Z.mul _ (Trunc.shn Z _ (fun _ => Z.zero) n) = Z.zero
    rw [shn_zero]; lib_ring
  | J + 1 => by
    rw [show jl (J + 1) = jl J ++ [J] from rfl, sumK_append, ← inner n e J]
    show _ = Z.add _ (Z.add (F n (phi e J)) Z.zero)
    rw [← term n e J]
    show Z.mul _ (Trunc.shn Z _ (fun i => Z.add (Trunc.tc Z J i) (Z.mul (Frobenius.pw Z (Z.neg Z.one) J)
      (Z.mul (Cheb.emb Z (2 * J + 1)) (Trunc.shn Z (4 * (J * J + J)) (GLnLocal.delta Z) i)))) n) = _
    rw [shn_add, shn_smul, shn_smul, shn_shn, show 4 * (J * J + J) + (4 * (Int.natAbs e * Int.natAbs e) + 1) =
      4 * (Int.natAbs e * Int.natAbs e) + 1 + 4 * (J * J + J) by lib_nat]
    lib_ring

/-- **The 32a eta product is the ℚ(i) Hecke theta series at every coefficient.** -/
theorem eta32_hecke (n : Nat) :
    Trunc.nth Z (n + 1) ((Trunc.TR Z (n + 1)).mul (Trunc.qe Z (n + 1)) ((Trunc.TR Z (n + 1)).mul
      ((Trunc.TR Z (n + 1)).mul (QBinom.pp (Trunc.TR Z (n + 1)) (Frobenius.pw (Trunc.TR Z (n + 1)) (Trunc.qe Z (n + 1)) 4) (n + 1))
        (QBinom.pp (Trunc.TR Z (n + 1)) (Frobenius.pw (Trunc.TR Z (n + 1)) (Trunc.qe Z (n + 1)) 4) (n + 1)))
      ((Trunc.TR Z (n + 1)).mul
        (QBinom.pp (Trunc.TR Z (n + 1)) ((Trunc.TR Z (n + 1)).mul (Frobenius.pw (Trunc.TR Z (n + 1)) (Trunc.qe Z (n + 1)) 4)
          (Frobenius.pw (Trunc.TR Z (n + 1)) (Trunc.qe Z (n + 1)) 4)) (n + 1))
        (QBinom.pp (Trunc.TR Z (n + 1)) ((Trunc.TR Z (n + 1)).mul (Frobenius.pw (Trunc.TR Z (n + 1)) (Trunc.qe Z (n + 1)) 4)
          (Frobenius.pw (Trunc.TR Z (n + 1)) (Trunc.qe Z (n + 1)) 4)) (n + 1))))) n = (c n).1 := by
  rw [Trunc.eta32_coef Z (n + 1) n (Nat.lt_succ_self n),
    re_c n (2 * (n + 1)) (2 * (n + 1) + 2) (Nat.le_trans (Nat.le_add_right n (n + 2)) (Nat.le_of_eq (by lib_nat)))
      (Nat.le_trans (Nat.le_add_right n (n + 4)) (Nat.le_of_eq (by lib_nat)))]
  exact sumK_ext Z _ _ (fun e => inner n e _) _

end Hecke32

#print axioms Hecke32.shn_add
#print axioms Hecke32.shn_smul
#print axioms Hecke32.shn_zero
#print axioms Hecke32.shn_shn
#print axioms Hecke32.shn_delta1
#print axioms Hecke32.shn_delta0
#print axioms Hecke32.pw_neg_one
#print axioms Hecke32.emb_int
#print axioms Hecke32.sq_natAbs
#print axioms Hecke32.gn_phi_nat
#print axioms Hecke32.term
#print axioms Hecke32.inner
#print axioms Hecke32.eta32_hecke
