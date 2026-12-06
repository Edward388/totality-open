/-
  lang/Coef36 — T47, cycle 575: [q^(n+1)]η(6z)⁴ as a double sum of integers over lists:
    [q^(n+1)] = Σ_{m < 4M+1} Σ_{i < 2M+2} (−1)^m (−1)^i (2i+1) · δ(6E(m) + 3(i² + i), n),   E(m) = (2Ta + Tb)(2M, m),
  and the exponent identity 4(6E(m) + 3(i² + i) + 1) = (6j + 1)² + 3(2i + 1)², j = m − 2M.

    es_jl, tcd_jl, shn_dsum       sums as lists (Hecke32.jl), shifted indicators as FiniteRecChain.delta
    tr2_two, e_two                2·tr2 k = k² + k, 2E(m) = 3j² + j
    coef36
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Eta36C
import W1.lang.Hecke32
import W1.lang.Rep36

namespace Hecke36

open DetChain YMChain FiniteRecChain Hecke32

theorem es_jl (f : Nat → Int) : ∀ L, QBinom.es Z f (Z.neg Z.one) L = sumK Z (fun m => Z.mul (f m) (Frobenius.pw Z (Z.neg Z.one) m)) (jl L)
  | 0 => rfl
  | L + 1 => by
    rw [show jl (L + 1) = jl L ++ [L] from rfl, sumK_append, ← es_jl f L]
    show Z.add (QBinom.es Z f (Z.neg Z.one) L) (Z.mul (f L) (Frobenius.pw Z (Z.neg Z.one) L)) =
      Z.add (QBinom.es Z f (Z.neg Z.one) L) (Z.add (Z.mul (f L) (Frobenius.pw Z (Z.neg Z.one) L)) Z.zero)
    lib_ring

theorem shn_delta (D n : Nat) : Trunc.shn Z D (GLnLocal.delta Z) n = delta Z D n := by
  by_cases h : D = n
  · rw [h, shn_delta1]; unfold delta; rw [ite_pos' _ _ rfl]
  · rw [shn_delta0 D n h]; unfold delta; rw [ite_neg' _ _ h]

theorem tcd_jl (d D n : Nat) : ∀ J, Trunc.shn Z D (Trunc.tcd Z d J) n =
    sumK Z (fun i => Z.mul (Frobenius.pw Z (Z.neg Z.one) i) (Z.mul (Cheb.emb Z (2 * i + 1)) (delta Z (D + d * (i * i + i)) n))) (jl J)
  | 0 => shn_zero D n
  | J + 1 => by
    rw [show jl (J + 1) = jl J ++ [J] from rfl, sumK_append, ← tcd_jl d D n J]
    show Trunc.shn Z D (fun i => Z.add (Trunc.tcd Z d J i) (Z.mul (Frobenius.pw Z (Z.neg Z.one) J) (Z.mul (Cheb.emb Z (2 * J + 1))
      (Trunc.shn Z (d * (J * J + J)) (GLnLocal.delta Z) i)))) n = _
    rw [shn_add, shn_smul, shn_smul, shn_shn, shn_delta, show d * (J * J + J) + D = D + d * (J * J + J) by lib_nat]
    show Z.add (Trunc.shn Z D (Trunc.tcd Z d J) n) (Z.mul (Frobenius.pw Z (Z.neg Z.one) J) (Z.mul (Cheb.emb Z (2 * J + 1)) (delta Z (D + d * (J * J + J)) n))) =
      Z.add (Trunc.shn Z D (Trunc.tcd Z d J) n) (Z.add (Z.mul (Frobenius.pw Z (Z.neg Z.one) J) (Z.mul (Cheb.emb Z (2 * J + 1)) (delta Z (D + d * (J * J + J)) n))) Z.zero)
    lib_ring

theorem tr2_two : ∀ k, 2 * QBinom.tr2 k = k * k + k
  | 0 => rfl
  | k + 1 => by rw [QBinom.tr2_succ, Nat.mul_add, tr2_two k]; lib_nat

/-- 2·(2Ta + Tb) = 3j² + j with j = m − N. -/
theorem e_two (N m : Nat) : Int.ofNat (2 * (2 * QBinom.Ta N m + QBinom.Tb N m)) =
    3 * ((Int.ofNat m - Int.ofNat N) * (Int.ofNat m - Int.ofNat N)) + (Int.ofNat m - Int.ofNat N) := by
  cases Nat.lt_or_ge m N with
  | inl h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 (m + 1) N h
    rw [QBinom.ta_eq_dn N m t (by rw [← ht]; lib_nat), QBinom.tb_eq_dn N m (t + 1) (by rw [← ht]; lib_nat), ← ht]
    have h1 := tr2_two t
    have h2 := tr2_two (t + 1)
    have e : 2 * (2 * QBinom.tr2 t + QBinom.tr2 (t + 1)) = 2 * (t * t + t) + ((t + 1) * (t + 1) + (t + 1)) := by
      rw [← h1, ← h2]; lib_nat
    rw [e]
    show Int.ofNat (2 * (t * t + t) + ((t + 1) * (t + 1) + (t + 1))) = _
    show 2 * (Int.ofNat t * Int.ofNat t + Int.ofNat t) + ((Int.ofNat t + 1) * (Int.ofNat t + 1) + (Int.ofNat t + 1)) =
      3 * ((Int.ofNat m - (Int.ofNat t + (Int.ofNat m + 1))) * (Int.ofNat m - (Int.ofNat t + (Int.ofNat m + 1)))) + (Int.ofNat m - (Int.ofNat t + (Int.ofNat m + 1)))
    lib_int
  | inr h =>
    obtain ⟨t, ht⟩ := Cheb.le_dest2 N m h
    rw [QBinom.ta_eq_up N m t (by rw [← ht]; lib_nat), ← ht]
    cases t with
    | zero =>
      rw [QBinom.tb_eq_dn N (0 + N) 0 (by lib_nat)]
      show (0 : Int) = 3 * ((0 + Int.ofNat N - Int.ofNat N) * (0 + Int.ofNat N - Int.ofNat N)) + (0 + Int.ofNat N - Int.ofNat N)
      lib_int
    | succ s =>
      rw [QBinom.tb_eq_up N (s + 1 + N) s (by lib_nat)]
      have h1 := tr2_two (s + 1)
      have h2 := tr2_two s
      have e : 2 * (2 * QBinom.tr2 (s + 1) + QBinom.tr2 s) = 2 * ((s + 1) * (s + 1) + (s + 1)) + (s * s + s) := by
        rw [← h1, ← h2]; lib_nat
      rw [e]
      show 2 * ((Int.ofNat s + 1) * (Int.ofNat s + 1) + (Int.ofNat s + 1)) + (Int.ofNat s * Int.ofNat s + Int.ofNat s) =
        3 * ((Int.ofNat s + 1 + Int.ofNat N - Int.ofNat N) * (Int.ofNat s + 1 + Int.ofNat N - Int.ofNat N)) + (Int.ofNat s + 1 + Int.ofNat N - Int.ofNat N)
      lib_int

/-- **The coefficient of q^(n+1) in η(6z)⁴ as a double sum.** -/
theorem coef36 (M n : Nat) (hn : n + 1 < M) :
    Trunc.nth Z M ((Trunc.TR Z M).mul (Trunc.qe Z M) ((Trunc.TR Z M).mul
      ((Trunc.TR Z M).mul (QBinom.pp (Trunc.TR Z M) (Frobenius.pw (Trunc.TR Z M) (Trunc.qe Z M) 6) M) (QBinom.pp (Trunc.TR Z M) (Frobenius.pw (Trunc.TR Z M) (Trunc.qe Z M) 6) M))
      ((Trunc.TR Z M).mul (QBinom.pp (Trunc.TR Z M) (Frobenius.pw (Trunc.TR Z M) (Trunc.qe Z M) 6) M) (QBinom.pp (Trunc.TR Z M) (Frobenius.pw (Trunc.TR Z M) (Trunc.qe Z M) 6) M)))) (n + 1) =
    sumK Z (fun m => Z.mul (sumK Z (fun i => Z.mul (Frobenius.pw Z (Z.neg Z.one) i) (Z.mul (Cheb.emb Z (2 * i + 1))
      (delta Z (6 * (2 * QBinom.Ta (2 * M) m + QBinom.Tb (2 * M) m) + 3 * (i * i + i)) n))) (jl (2 * M + 2)))
      (Frobenius.pw Z (Z.neg Z.one) m)) (jl (2 * (2 * M) + 1)) := by
  rw [Trunc.eta36_coef Z M n hn, es_jl]
  exact sumK_ext Z _ _ (fun m => by rw [tcd_jl]) _

end Hecke36

#print axioms Hecke36.es_jl
#print axioms Hecke36.shn_delta
#print axioms Hecke36.tcd_jl
#print axioms Hecke36.tr2_two
#print axioms Hecke36.e_two
#print axioms Hecke36.coef36
