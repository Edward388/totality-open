/-
  lang/HeckeInert — G3 (T43): the Hecke coefficients of ℚ(i) at an inert prime q = 4r + 3: c_{q^{2j}} = (−q)^j, c_{q^{2j+1}} = 0.

    cast_zero         castZ x = 0 in 𝔽_q ⇒ q | x
    inert_div         q | a² + b² ⇒ q | a and q | b            (−1 is not a square mod q, GaussSplit.inert_three_mod_four)
    inert_all         z primary with N(z) = q^k ⇒ k = 2j and z = (−q)^j
    c_inert_even, c_inert_odd, c_inert_rec    c_{q^{2j}} = (−q)^j, c_{q^{2j+1}} = 0, c_{q^{k+2}} = −q c_{q^k}
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.HeckePrime
import W1.lang.GaussSplit
import W1.lang.IntCast

namespace HeckeInert

open FTAChain DetChain LibInt GaussEuclid GaussCoprime GaussInt GaussFactor GaussUnique HeckeMult HeckePrime YMChain FiniteRecChain Frobenius LibGcd ZMod
open LibRing (castZ castN)

variable (r : Nat)

theorem cast_zero (x : Int) (h : castZ (ring (2 * (2 * r) + 1 + 1)) x = (ring (2 * (2 * r) + 1 + 1)).zero) : IDv (Int.ofNat (2 * (2 * r) + 1 + 1 + 1)) x := by
  apply (idv_iff (2 * (2 * r) + 1 + 1) x).mpr
  cases x with
  | ofNat t =>
    have : mk (2 * (2 * r) + 1 + 1) t = (ring (2 * (2 * r) + 1 + 1)).zero := (IntCast.castN_mk _ t).symm.trans h
    exact congrArg Subtype.val this
  | negSucc t =>
    have h1 : (ring (2 * (2 * r) + 1 + 1)).neg (mk (2 * (2 * r) + 1 + 1) (t + 1)) = (ring (2 * (2 * r) + 1 + 1)).zero := by
      rw [← IntCast.castN_mk]; exact h
    have h2 : mk (2 * (2 * r) + 1 + 1) (t + 1) = (ring (2 * (2 * r) + 1 + 1)).zero := by
      calc mk (2 * (2 * r) + 1 + 1) (t + 1) = (ring (2 * (2 * r) + 1 + 1)).neg ((ring (2 * (2 * r) + 1 + 1)).neg (mk (2 * (2 * r) + 1 + 1) (t + 1))) := by lib_ring
        _ = (ring (2 * (2 * r) + 1 + 1)).zero := by rw [h1]; lib_ring
    exact congrArg Subtype.val h2

theorem sqz (hq : ∀ d, Dv d (2 * (2 * r) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * r) + 1 + 1 + 1)) (A : Zp (2 * (2 * r) + 1 + 1)) (h : (ring (2 * (2 * r) + 1 + 1)).mul A A = (ring (2 * (2 * r) + 1 + 1)).zero) : A = (ring (2 * (2 * r) + 1 + 1)).zero := by
  cases Nat.decEq A.val (ring (2 * (2 * r) + 1 + 1)).zero.val with
  | isTrue h0 => exact Subtype.ext h0
  | isFalse h0 =>
    exfalso
    have hne : A ≠ (ring (2 * (2 * r) + 1 + 1)).zero := fun e => h0 (congrArg Subtype.val e)
    have hv := ZMod.inv_exists (2 * (2 * r) + 1) hq A hne
    apply hne
    calc A = (ring (2 * (2 * r) + 1 + 1)).mul (ring (2 * (2 * r) + 1 + 1)).one A := ((ring (2 * (2 * r) + 1 + 1)).one_mul A).symm
      _ = (ring (2 * (2 * r) + 1 + 1)).mul ((ring (2 * (2 * r) + 1 + 1)).mul (pw (ring (2 * (2 * r) + 1 + 1)) A (2 * (2 * r) + 1)) A) A := by rw [hv]
      _ = (ring (2 * (2 * r) + 1 + 1)).mul (pw (ring (2 * (2 * r) + 1 + 1)) A (2 * (2 * r) + 1)) ((ring (2 * (2 * r) + 1 + 1)).mul A A) := by lib_ring
      _ = (ring (2 * (2 * r) + 1 + 1)).zero := by rw [h, mul_zero]

/-- **q | a² + b² ⇒ q | a, q | b** for q ≡ 3 (mod 4). -/
theorem inert_div (hq : ∀ d, Dv d (2 * (2 * r) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * r) + 1 + 1 + 1)) (a b c : Int) (h : a * a + b * b = Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * c) : IDv (Int.ofNat (2 * (2 * r) + 1 + 1 + 1)) a ∧ IDv (Int.ofNat (2 * (2 * r) + 1 + 1 + 1)) b := by
  have hc : (ring (2 * (2 * r) + 1 + 1)).add ((ring (2 * (2 * r) + 1 + 1)).mul (castZ (ring (2 * (2 * r) + 1 + 1)) a) (castZ (ring (2 * (2 * r) + 1 + 1)) a)) ((ring (2 * (2 * r) + 1 + 1)).mul (castZ (ring (2 * (2 * r) + 1 + 1)) b) (castZ (ring (2 * (2 * r) + 1 + 1)) b)) = (ring (2 * (2 * r) + 1 + 1)).zero := by
    rw [← HasseDavenport.castZ_mul, ← HasseDavenport.castZ_mul, ← IntCast.castZ_add, h, HasseDavenport.castZ_mul, CubeAp.castP, zero_mul']
  have hB : castZ (ring (2 * (2 * r) + 1 + 1)) b = (ring (2 * (2 * r) + 1 + 1)).zero := by
    cases Nat.decEq (castZ (ring (2 * (2 * r) + 1 + 1)) b).val (ring (2 * (2 * r) + 1 + 1)).zero.val with
    | isTrue h0 => exact Subtype.ext h0
    | isFalse h0 =>
      exfalso
      have hne : castZ (ring (2 * (2 * r) + 1 + 1)) b ≠ (ring (2 * (2 * r) + 1 + 1)).zero := fun e => h0 (congrArg Subtype.val e)
      have hv := ZMod.inv_exists (2 * (2 * r) + 1) hq _ hne
      apply GaussSplit.inert_three_mod_four r hq ((ring (2 * (2 * r) + 1 + 1)).mul (castZ (ring (2 * (2 * r) + 1 + 1)) a) (pw (ring (2 * (2 * r) + 1 + 1)) (castZ (ring (2 * (2 * r) + 1 + 1)) b) (2 * (2 * r) + 1)))
      have e : (ring (2 * (2 * r) + 1 + 1)).mul (castZ (ring (2 * (2 * r) + 1 + 1)) a) (castZ (ring (2 * (2 * r) + 1 + 1)) a) = (ring (2 * (2 * r) + 1 + 1)).neg ((ring (2 * (2 * r) + 1 + 1)).mul (castZ (ring (2 * (2 * r) + 1 + 1)) b) (castZ (ring (2 * (2 * r) + 1 + 1)) b)) := DetChain.neg_unique (ring (2 * (2 * r) + 1 + 1)) _ _ hc
      rw [show (ring (2 * (2 * r) + 1 + 1)).mul ((ring (2 * (2 * r) + 1 + 1)).mul (castZ (ring (2 * (2 * r) + 1 + 1)) a) (pw (ring (2 * (2 * r) + 1 + 1)) (castZ (ring (2 * (2 * r) + 1 + 1)) b) (2 * (2 * r) + 1))) ((ring (2 * (2 * r) + 1 + 1)).mul (castZ (ring (2 * (2 * r) + 1 + 1)) a) (pw (ring (2 * (2 * r) + 1 + 1)) (castZ (ring (2 * (2 * r) + 1 + 1)) b) (2 * (2 * r) + 1)))
          = (ring (2 * (2 * r) + 1 + 1)).mul ((ring (2 * (2 * r) + 1 + 1)).mul (castZ (ring (2 * (2 * r) + 1 + 1)) a) (castZ (ring (2 * (2 * r) + 1 + 1)) a)) ((ring (2 * (2 * r) + 1 + 1)).mul (pw (ring (2 * (2 * r) + 1 + 1)) (castZ (ring (2 * (2 * r) + 1 + 1)) b) (2 * (2 * r) + 1)) (pw (ring (2 * (2 * r) + 1 + 1)) (castZ (ring (2 * (2 * r) + 1 + 1)) b) (2 * (2 * r) + 1))) by lib_ring, e,
        show (ring (2 * (2 * r) + 1 + 1)).mul ((ring (2 * (2 * r) + 1 + 1)).neg ((ring (2 * (2 * r) + 1 + 1)).mul (castZ (ring (2 * (2 * r) + 1 + 1)) b) (castZ (ring (2 * (2 * r) + 1 + 1)) b))) ((ring (2 * (2 * r) + 1 + 1)).mul (pw (ring (2 * (2 * r) + 1 + 1)) (castZ (ring (2 * (2 * r) + 1 + 1)) b) (2 * (2 * r) + 1)) (pw (ring (2 * (2 * r) + 1 + 1)) (castZ (ring (2 * (2 * r) + 1 + 1)) b) (2 * (2 * r) + 1)))
          = (ring (2 * (2 * r) + 1 + 1)).neg ((ring (2 * (2 * r) + 1 + 1)).mul ((ring (2 * (2 * r) + 1 + 1)).mul (pw (ring (2 * (2 * r) + 1 + 1)) (castZ (ring (2 * (2 * r) + 1 + 1)) b) (2 * (2 * r) + 1)) (castZ (ring (2 * (2 * r) + 1 + 1)) b)) ((ring (2 * (2 * r) + 1 + 1)).mul (pw (ring (2 * (2 * r) + 1 + 1)) (castZ (ring (2 * (2 * r) + 1 + 1)) b) (2 * (2 * r) + 1)) (castZ (ring (2 * (2 * r) + 1 + 1)) b))) by lib_ring, hv]
      lib_ring
  have hA : castZ (ring (2 * (2 * r) + 1 + 1)) a = (ring (2 * (2 * r) + 1 + 1)).zero := sqz r hq _ (by rw [hB, mul_zero, add_zero'] at hc; exact hc)
  exact ⟨cast_zero r a hA, cast_zero r b hB⟩

theorem int_cancel' (u v : Int) (k : Nat) (h : u * Int.ofNat (k + 1) = v * Int.ofNat (k + 1)) : u = v := by
  have h0 : (u - v) * Int.ofNat (k + 1) = 0 := by rw [show (u - v) * Int.ofNat (k + 1) = u * Int.ofNat (k + 1) - v * Int.ofNat (k + 1) by lib_int, h]; lib_int
  cases int_noZD _ _ h0 with
  | inl h1 => calc u = (u - v) + v := by lib_int
      _ = 0 + v := by rw [h1]; rfl
      _ = v := by lib_int
  | inr h1 => exact absurd (Int.ofNat.inj h1) (fun e => Nat.noConfusion e)

def mq : Int × Int := (-Int.ofNat (2 * (2 * r) + 1 + 1 + 1), 0)

theorem prim_mq : Prim (mq r) := ⟨⟨0, rfl⟩, ⟨-Int.ofNat r - 1, by
  show -Int.ofNat (2 * (2 * r) + 1 + 1 + 1) + 0 - 1 = 4 * (-Int.ofNat r - 1)
  show -(2 * (2 * Int.ofNat r) + 1 + 1 + 1) + 0 - 1 = 4 * (-Int.ofNat r - 1)
  lib_int⟩⟩

theorem gn_mq : gn (mq r) = Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) := by
  show -Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * -Int.ofNat (2 * (2 * r) + 1 + 1 + 1) + 0 * 0 = _; lib_int

theorem ipow_two (x : Int) : ∀ j, ipow x (2 * j) = ipow (x * x) j
  | 0 => rfl
  | j + 1 => by
    show ipow x (2 * j + 1 + 1) = ipow (x * x) j * (x * x)
    show ipow x (2 * j) * x * x = _
    rw [ipow_two x j]; lib_int

theorem q_odd : ∀ k, ∃ t, Int.ofNat ((2 * (2 * r) + 1 + 1 + 1) ^ k) = 2 * t + 1
  | 0 => ⟨0, rfl⟩
  | k + 1 => by
    match q_odd k with
    | ⟨t, ht⟩ =>
      refine ⟨t * (2 * (2 * Int.ofNat r) + 1 + 1 + 1) + (2 * Int.ofNat r + 1), ?_⟩
      show Int.ofNat ((2 * (2 * r) + 1 + 1 + 1) ^ k) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) = _
      rw [ht]; show (2 * t + 1) * (2 * (2 * Int.ofNat r) + 1 + 1 + 1) = _; lib_int

theorem gone_right (u : GI) : gmul u gone = u := gi_ext _ _ (by show u.re * 1 - u.im * 0 = u.re; lib_int) (by show u.re * 0 + u.im * 1 = u.im; lib_int)

/-- **Primary elements of norm q^k**: k is even and z = (−q)^{k/2}. -/
theorem inert_all (hq : ∀ d, Dv d (2 * (2 * r) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * r) + 1 + 1 + 1)) : ∀ k (z : Int × Int), Prim z → gn z = Int.ofNat ((2 * (2 * r) + 1 + 1 + 1) ^ k) → ∃ j, k = 2 * j ∧ z = pw (Cyclo4.cyc4 LibInt.intR) (mq r) j
  | 0, z, pz, hz => by
    have hu : IsUnit (toGI z) := norm_one _ hz
    have h1 := GaussCube.unit_primary (toGI z) gone hu GaussCube.prim_one (by rw [gone_right]; exact pz)
    exact ⟨0, rfl, toGI_inj z (Cyclo4.cyc4 LibInt.intR).one h1⟩
  | 1, z, _, hz => by
    exfalso
    have h1 : z.1 * z.1 + z.2 * z.2 = Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * 1 := by rw [show z.1 * z.1 + z.2 * z.2 = gn z from rfl, hz]; show 1 * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) = _; lib_int
    match inert_div r hq z.1 z.2 1 h1 with
    | ⟨⟨a', ha⟩, ⟨b', hb⟩⟩ =>
      have : Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * (Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * (a' * a' + b' * b')) = Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * 1 := by rw [← h1, ha, hb]; lib_int
      have h2 : Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * (a' * a' + b' * b') = 1 := int_cancel' _ _ (2 * (2 * r) + 1 + 1) (by
        rw [show Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * (a' * a' + b' * b') * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) = Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * (Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * (a' * a' + b' * b')) by lib_int, this]; lib_int)
      cases int_unit _ _ h2 with
      | inl e => exact Nat.noConfusion (Nat.succ.inj (Int.ofNat.inj e))
      | inr e => exact Int.noConfusion e
  | k + 2, z, pz, hz => by
    have h1 : z.1 * z.1 + z.2 * z.2 = Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * (Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * Int.ofNat ((2 * (2 * r) + 1 + 1 + 1) ^ k)) := by
      rw [show z.1 * z.1 + z.2 * z.2 = gn z from rfl, hz]
      show Int.ofNat ((2 * (2 * r) + 1 + 1 + 1) ^ k * (2 * (2 * r) + 1 + 1 + 1) * (2 * (2 * r) + 1 + 1 + 1)) = _; show Int.ofNat ((2 * (2 * r) + 1 + 1 + 1) ^ k) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) = _; lib_int
    match inert_div r hq z.1 z.2 _ h1 with
    | ⟨⟨a', ha⟩, ⟨b', hb⟩⟩ =>
      have hz' : z = (Cyclo4.cyc4 LibInt.intR).mul (mq r) (-a', -b') := Prod.ext (by show z.1 = -Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * -a' + -(0 * -b'); rw [ha]; lib_int)
        (by show z.2 = -Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * -b' + 0 * -a'; rw [hb]; lib_int)
      have hg : gn ((-a', -b') : Int × Int) = Int.ofNat ((2 * (2 * r) + 1 + 1 + 1) ^ k) := by
        have e : Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * gn ((-a', -b') : Int × Int) = Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * Int.ofNat ((2 * (2 * r) + 1 + 1 + 1) ^ k) := by
          calc Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * gn ((-a', -b') : Int × Int) = gn (mq r) * gn ((-a', -b') : Int × Int) := by rw [gn_mq]
            _ = gn z := by rw [← GaussEuclid.norm_mul, ← hz']
            _ = _ := by rw [hz]; show Int.ofNat ((2 * (2 * r) + 1 + 1 + 1) ^ k) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) = _; lib_int
        have e1 : Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * gn ((-a', -b') : Int × Int) = Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * Int.ofNat ((2 * (2 * r) + 1 + 1 + 1) ^ k) :=
          int_cancel' _ _ (2 * (2 * r) + 1 + 1) (by
            show Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * gn ((-a', -b') : Int × Int) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) = Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * Int.ofNat ((2 * (2 * r) + 1 + 1 + 1) ^ k) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1)
            rw [show Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * gn ((-a', -b') : Int × Int) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) = Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * gn ((-a', -b') : Int × Int) by lib_int, e]; lib_int)
        exact int_cancel' _ _ (2 * (2 * r) + 1 + 1) (by
          show gn ((-a', -b') : Int × Int) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) = Int.ofNat ((2 * (2 * r) + 1 + 1 + 1) ^ k) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1)
          rw [show gn ((-a', -b') : Int × Int) * Int.ofNat (2 * (2 * r) + 1 + 1 + 1) = Int.ofNat (2 * (2 * r) + 1 + 1 + 1) * gn ((-a', -b') : Int × Int) by lib_int, e1]; lib_int)
      have py : Prim ((-a', -b') : Int × Int) := match q_odd r k with
        | ⟨t, ht⟩ => prim_quot (mq r) _ t (by rw [hg, ht]) (prim_mq r) (by rw [← hz']; exact pz)
      match inert_all hq k _ py hg with
      | ⟨j, hj, hy⟩ =>
        exact ⟨j + 1, by rw [hj]; lib_nat, by rw [hz', hy]; show _ = (Cyclo4.cyc4 LibInt.intR).mul _ _; lib_ring⟩

theorem mq_PD (j : Nat) : PD ((2 * (2 * r) + 1 + 1 + 1) ^ (2 * j)) (pw (Cyclo4.cyc4 LibInt.intR) (mq r) j) := by
  refine ⟨?_, ?_⟩
  · rw [HeckePrime.gn_pw, gn_mq, ← ipow_two, ipow_nat]
  · unfold Prim; rw [HeckePrime.toGI_pow]; exact GaussCube.prim_pow _ (prim_mq r) _

/-- **c_{q^{2j}} = (−q)^j.** -/
theorem c_even (hq : ∀ d, Dv d (2 * (2 * r) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * r) + 1 + 1 + 1)) (j : Nat) : c ((2 * (2 * r) + 1 + 1 + 1) ^ (2 * j)) = pw (Cyclo4.cyc4 LibInt.intR) (mq r) j := by
  have hI : ∀ z, I ((2 * (2 * r) + 1 + 1 + 1) ^ (2 * j)) z = delta (Cyclo4.cyc4 LibInt.intR) z (pw (Cyclo4.cyc4 LibInt.intR) (mq r) j) := fun z => by
    by_cases hz : PD ((2 * (2 * r) + 1 + 1 + 1) ^ (2 * j)) z
    · rw [I_pos _ _ hz]
      match inert_all r hq _ z hz.2 hz.1 with
      | ⟨j', hj, hz'⟩ =>
        have e : j' = j := (Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) hj).symm
        unfold delta; rw [ite_pos' _ _ (by rw [hz', e])]
    · rw [I_neg _ _ hz]
      unfold delta; rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact mq_PD r j))]
  unfold c
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun z => by rw [hI z])]
  have hb := abs_le _ _ (mq_PD r j).1
  exact pick_box (Cyclo4.cyc4 LibInt.intR) (fun z => z) _ _ hb.1 hb.2

/-- **c_{q^{2j+1}} = 0.** -/
theorem c_odd (hq : ∀ d, Dv d (2 * (2 * r) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * r) + 1 + 1 + 1)) (j : Nat) : c ((2 * (2 * r) + 1 + 1 + 1) ^ (2 * j + 1)) = (Cyclo4.cyc4 LibInt.intR).zero := by
  have hI : ∀ z, (Cyclo4.cyc4 LibInt.intR).mul (I ((2 * (2 * r) + 1 + 1 + 1) ^ (2 * j + 1)) z) z = (Cyclo4.cyc4 LibInt.intR).zero := fun z => by
    by_cases hz : PD ((2 * (2 * r) + 1 + 1 + 1) ^ (2 * j + 1)) z
    · exfalso
      match inert_all r hq _ z hz.2 hz.1 with
      | ⟨j', hj, _⟩ => exact GaussInt.int_odd_ne_even (Int.ofNat j) (Int.ofNat j') (congrArg Int.ofNat hj)
    · rw [I_neg _ _ hz]; lib_ring
  unfold c
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ hI]
  exact HeckePrime.zsumR (Cyclo4.cyc4 LibInt.intR) _

/-- **Hecke recursion at an inert prime**: c_{q^{k+2}} = −q c_{q^k}, c_q = 0. -/
theorem c_inert_rec (hq : ∀ d, Dv d (2 * (2 * r) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * r) + 1 + 1 + 1)) (k : Nat) : c ((2 * (2 * r) + 1 + 1 + 1) ^ (k + 2)) = (Cyclo4.cyc4 LibInt.intR).mul (mq r) (c ((2 * (2 * r) + 1 + 1 + 1) ^ k)) := by
  match EveryPrime.nat_even_odd k with
  | Or.inl ⟨j, hj⟩ =>
    rw [hj, show 2 * j + 2 = 2 * (j + 1) by lib_nat, c_even r hq, c_even r hq]
    show (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (mq r) j) (mq r) = _; lib_ring
  | Or.inr ⟨j, hj⟩ =>
    rw [hj, show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by lib_nat, c_odd r hq, c_odd r hq]; lib_ring

end HeckeInert

#print axioms HeckeInert.cast_zero
#print axioms HeckeInert.sqz
#print axioms HeckeInert.inert_div
#print axioms HeckeInert.prim_mq
#print axioms HeckeInert.gn_mq
#print axioms HeckeInert.ipow_two
#print axioms HeckeInert.q_odd
#print axioms HeckeInert.inert_all
#print axioms HeckeInert.mq_PD
#print axioms HeckeInert.c_even
#print axioms HeckeInert.c_odd
#print axioms HeckeInert.c_inert_rec
