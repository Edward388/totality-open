/-
  lang/Re32 — T47, cycle 564: the real part of the ℚ(i) Hecke coefficient c_n (HeckeMult.c) as a sum over the parameters (e, j):
    Re c_n = Σ_{e ∈ zl N} Σ_{j < J} F_n(φ(e, j)),   F_n(z) = Re(I_n(z)·z)  (= Re z if z is primary of norm n, else 0),
  for all N, J ≥ n (delta counting: every primary of norm n is φ(e, j) for exactly one (e, j) in range).

    jl, jl_zero, count_jl     the list [0, …, J − 1] and its delta count
    F, F_pos, F_neg, fst_sumK
    delta_phi, natAbs_two, count_phi
    re_c
  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.Prim32

namespace Hecke32

open DetChain YMChain FiniteRecChain HeckeMult GaussEuclid GaussUnique

abbrev Z := LibInt.intR

def jl : Nat → List Nat
  | 0 => []
  | J + 1 => jl J ++ [J]

theorem jl_zero (j0 : Nat) : ∀ J, J ≤ j0 → sumK Z (fun j => delta Z j j0) (jl J) = Z.zero
  | 0, _ => rfl
  | J + 1, h => by
    rw [show jl (J + 1) = jl J ++ [J] from rfl, sumK_append, jl_zero j0 J (Nat.le_of_succ_le h)]
    have hne : ¬ J = j0 := fun e => by rw [e] at h; exact Nat.lt_irrefl _ h
    show Z.add Z.zero (Z.add (delta Z J j0) Z.zero) = Z.zero
    unfold delta; rw [ite_neg' _ _ hne]; lib_ring

theorem count_jl (j0 : Nat) : ∀ J, j0 < J → sumK Z (fun j => delta Z j j0) (jl J) = Z.one
  | 0, h => absurd h (Nat.not_lt_zero _)
  | J + 1, h => by
    rw [show jl (J + 1) = jl J ++ [J] from rfl, sumK_append]
    show Z.add _ (Z.add (delta Z J j0) Z.zero) = Z.one
    cases Nat.lt_or_ge j0 J with
    | inl hl =>
      rw [count_jl j0 J hl]
      have hne : ¬ J = j0 := fun e => by rw [e] at hl; exact Nat.lt_irrefl _ hl
      unfold delta; rw [ite_neg' _ _ hne]; lib_ring
    | inr hg =>
      have e : j0 = J := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [jl_zero j0 J (Nat.le_of_eq e.symm), e]
      unfold delta; rw [ite_pos' _ _ rfl]; lib_ring

def F (n : Nat) (z : Int × Int) : Int := ((Cyclo4.cyc4 Z).mul (I n z) z).1

theorem F_pos (n : Nat) (z : Int × Int) (h : PD n z) : F n z = z.1 := by
  unfold F; rw [I_pos n z h]
  show Z.add (Z.mul Z.one z.1) (Z.neg (Z.mul Z.zero z.2)) = z.1; lib_ring

theorem F_neg (n : Nat) (z : Int × Int) (h : ¬ PD n z) : F n z = Z.zero := by
  unfold F; rw [I_neg n z h]
  show Z.add (Z.mul Z.zero z.1) (Z.neg (Z.mul Z.zero z.2)) = Z.zero; lib_ring

theorem fst_sumK {A : Type} (f : A → Int × Int) : ∀ l : List A, (sumK (Cyclo4.cyc4 Z) f l).1 = sumK Z (fun a => (f a).1) l
  | [] => rfl
  | a :: l => by
    show Z.add (f a).1 (sumK (Cyclo4.cyc4 Z) f l).1 = Z.add (f a).1 (sumK Z (fun a => (f a).1) l)
    rw [fst_sumK f l]

theorem delta_phi (e0 e : Int) (j0 j : Nat) : delta Z (phi e0 j0) (phi e j) = Z.mul (delta Z e e0) (delta Z j j0) := by
  by_cases he : e = e0
  · by_cases hj : j = j0
    · rw [he, hj]; unfold delta; rw [ite_pos' _ _ rfl, ite_pos' _ _ rfl, ite_pos' _ _ rfl]; lib_ring
    · have hne : ¬ phi e0 j0 = phi e j := fun h => hj ((phi_inj _ _ _ _ h).2.symm)
      unfold delta; rw [ite_neg' _ _ hne, ite_neg' _ _ hj]; lib_ring
  · have hne : ¬ phi e0 j0 = phi e j := fun h => he ((phi_inj _ _ _ _ h).1.symm)
    unfold delta; rw [ite_neg' _ _ hne, ite_neg' _ _ he]; lib_ring

theorem natAbs_two (e : Int) : Int.natAbs (2 * e) = 2 * Int.natAbs e := by
  cases e with
  | ofNat k => rfl
  | negSucc k => rfl

theorem count_phi (n N J : Nat) (hN : n ≤ N) (hJ : n ≤ J) (z : Int × Int) (h : PD n z) :
    sumK Z (fun e => sumK Z (fun j => delta Z z (phi e j)) (jl J)) (zl N) = Z.one := by
  obtain ⟨e0, j0, hz⟩ := prim_param z.1 z.2 h.2
  have hz' : z = phi e0 j0 := hz.symm
  have hb := abs_le z n h.1
  have h2 : Int.natAbs e0 ≤ N := by
    have : Int.natAbs z.2 = 2 * Int.natAbs e0 := by rw [hz']; exact natAbs_two e0
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_left _ (Int.natAbs e0)) (Nat.le_of_eq (by rw [this]; lib_nat))) (Nat.le_trans hb.2 hN)
  have h1 : j0 < J := by
    have : Int.natAbs z.1 = 2 * j0 + 1 := by rw [hz']; exact natAbs_sg2 _ j0
    exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_left j0 j0) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq (by rw [this]; lib_nat)))) (Nat.le_trans hb.1 hJ)
  rw [hz']
  rw [sumK_ext Z _ (fun e => Z.mul (delta Z e e0) (sumK Z (fun j => delta Z j j0) (jl J))) (fun e => by
    rw [mul_sumK]; exact sumK_ext Z _ _ (fun j => delta_phi e0 e j0 j) _)]
  rw [sumK_ext Z _ (fun e => Z.mul (delta Z e e0) Z.one) (fun e => by rw [count_jl j0 J h1]), ← sumK_mul, count_zl Z e0 N h2]
  lib_ring

/-- **Re c_n as a sum over (e, j).** -/
theorem re_c (n N J : Nat) (hN : n ≤ N) (hJ : n ≤ J) :
    (c n).1 = sumK Z (fun e => sumK Z (fun j => F n (phi e j)) (jl J)) (zl N) := by
  have h1 : (c n).1 = sumK Z (F n) (box n) := fst_sumK _ _
  have hpt : ∀ z, F n z = sumK Z (fun e => sumK Z (fun j => Z.mul (delta Z z (phi e j)) (F n z)) (jl J)) (zl N) := by
    intro z
    rw [sumK_ext Z _ (fun e => Z.mul (sumK Z (fun j => delta Z z (phi e j)) (jl J)) (F n z)) (fun e => (sumK_mul Z _ _ _).symm),
      ← sumK_mul]
    by_cases hp : PD n z
    · rw [count_phi n N J hN hJ z hp]; lib_ring
    · rw [F_neg n z hp]; lib_ring
  rw [h1, sumK_ext Z _ _ hpt, sumK_swap]
  apply sumK_ext
  intro e
  rw [sumK_swap]
  apply sumK_ext
  intro j
  rw [delta_sum]
  by_cases hp : PD n (phi e j)
  · have hb := abs_le _ n hp.1
    rw [count_box Z _ n hb.1 hb.2]; lib_ring
  · rw [F_neg n _ hp]; lib_ring

end Hecke32

#print axioms Hecke32.jl_zero
#print axioms Hecke32.count_jl
#print axioms Hecke32.F_pos
#print axioms Hecke32.F_neg
#print axioms Hecke32.fst_sumK
#print axioms Hecke32.delta_phi
#print axioms Hecke32.natAbs_two
#print axioms Hecke32.count_phi
#print axioms Hecke32.re_c
