/-
  lang/HasseDavenport — T43, cycle 101: a(𝔽_{p²}) = a_p² − 2p for y² = x³ − x at every split prime p ≡ 1 (mod 4).

  S₁ = Σ_{𝔽_p} χ(x³ − x) = −2a (a + bi primary, a² + b² = p: SignCM3), S₂ = Σ_{𝔽_{p²}} χ(z³ − z) = −2A (A + Bi primary,
  A² + B² = p²: Fq2Trace), and S₂ ≡ −S₁² (mod p) (SplitHasse). Then A ≡ 2a² ≡ a² − b² (mod p); A and a² − b² are odd, so
  they differ by 2p·s, and |A|, |a² − b²| ≤ p leaves s = 0 unless A = −p with B = 0, which is not primary. Hence A = a² − b²:
    castZ_neg, castZ_mul       the cast ℤ → K is a ring map
    castZ_zero_dvd             castZ_p z = 0 ⇒ p | z
    finish                     the integer argument above
    hasse_davenport_split      −S₂ = S₁² − 2p,  i.e.  a(𝔽_{p²}) = a_p² − 2p = α² + β²  (α + β = a_p, αβ = p)
  With BaseChange (inert primes) the Frobenius-square identity holds at every odd prime: the zeta function of the CM curve
  over 𝔽_{p²} is the one predicted by the Hecke character (π² and π̄²) — Hasse–Davenport in this case, without Jacobi sums.

  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.SplitHasse
import W1.lang.Fq2Trace
import W1.lang.SignCM3

namespace HasseDavenport

open FTAChain ZMod YMChain FiniteRecChain LibRing LibInt

section Cast
variable {R : Type} (K : DetChain.CRing R)

theorem castZ_neg (z : Int) : castZ K (-z) = K.neg (castZ K z) := by
  apply DetChain.neg_unique
  rw [← IntCast.castZ_add, show -z + z = 0 by lib_int]
  rfl

theorem castZ_mul_nat (x : Int) : ∀ n : Nat, castZ K (x * Int.ofNat n) = K.mul (castZ K x) (castN K n)
  | 0 => by rw [show x * Int.ofNat 0 = 0 from Int.mul_zero x]; show K.zero = K.mul _ K.zero; rw [DetChain.mul_zero]
  | n + 1 => by
    rw [show x * Int.ofNat (n + 1) = x * Int.ofNat n + x by show x * (Int.ofNat n + 1) = x * Int.ofNat n + x; lib_int, IntCast.castZ_add,
      castZ_mul_nat x n]
    show _ = K.mul (castZ K x) (K.add K.one (castN K n))
    lib_ring

theorem castZ_mul (x y : Int) : castZ K (x * y) = K.mul (castZ K x) (castZ K y) := by
  cases y with
  | ofNat n => exact castZ_mul_nat K x n
  | negSucc n =>
    rw [show x * Int.negSucc n = -(x * Int.ofNat (n + 1)) by show x * -(Int.ofNat (n + 1)) = -(x * Int.ofNat (n + 1)); lib_int, castZ_neg,
      castZ_mul_nat]
    show _ = K.mul (castZ K x) (K.neg (castN K (n + 1)))
    lib_ring

end Cast

theorem castZ_zero_dvd (m : Nat) (z : Int) (h : castZ (ring m) z = (ring m).zero) : ∃ q : Int, z = Int.ofNat (m + 1) * q := by
  cases z with
  | ofNat a =>
    have h' : mk m a = (ring m).zero := (IntCast.castN_mk m a).symm.trans h
    match md_zero_dv m a (congrArg Subtype.val h') with
    | ⟨q, hq⟩ => exact ⟨Int.ofNat q, by rw [hq]; show Int.ofNat q * Int.ofNat (m + 1) = _; lib_int⟩
  | negSucc b =>
    have h1 : castN (ring m) (b + 1) = (ring m).zero := by
      have := congrArg (ring m).neg h
      rw [show (ring m).neg (castZ (ring m) (Int.negSucc b)) = castN (ring m) (b + 1) from DetChain.neg_neg' _ _] at this
      rw [this]; exact (DetChain.neg_unique (ring m) _ _ ((ring m).zero_add _)).symm
    have h' : mk m (b + 1) = (ring m).zero := (IntCast.castN_mk m (b + 1)).symm.trans h1
    match md_zero_dv m (b + 1) (congrArg Subtype.val h') with
    | ⟨q, hq⟩ =>
      refine ⟨-Int.ofNat q, ?_⟩
      show -(Int.ofNat (b + 1)) = _
      rw [hq]; show -(Int.ofNat q * Int.ofNat (m + 1)) = _; lib_int

theorem two_mul_zero (n : Nat) (h : 2 * n = 0) : n = 0 := by
  cases n with
  | zero => rfl
  | succ n => exact Nat.noConfusion h

theorem nat_sum_zero (a b : Nat) (h : a + b = 0) : a = 0 ∧ b = 0 := by
  cases b with
  | zero => exact ⟨h, rfl⟩
  | succ b => exact Nat.noConfusion h

theorem sq_zero (x : Int) (h : x * x = 0) : x = 0 := by
  cases int_noZD x x h with
  | inl h => exact h
  | inr h => exact h

/-- **The integer finish.** -/
theorem finish (P a b A B r c : Int) (hP4 : P = 4 * c + 1) (hab : a * a + b * b = P) (hb : ∃ e, b = 2 * e)
    (ha4 : ∃ t, a + b - 1 = 4 * t) (hAB : A * A + B * B = P * P) (hB : ∃ g, B = 2 * g) (hA4 : ∃ t, A + B - 1 = 4 * t)
    (hr : A = 2 * a * a - P * r) : A = a * a - b * b := by
  match hb, ha4, hB, hA4 with
  | ⟨e, he⟩, ⟨t, ht⟩, ⟨g, hg⟩, ⟨t', ht'⟩ =>
    have haodd : a = 2 * (2 * t - e) + 1 := by
      calc a = (a + b - 1) - b + 1 := by lib_int
        _ = 2 * (2 * t - e) + 1 := by rw [ht, he]; lib_int
    have hAodd : A = 2 * (2 * t' - g) + 1 := by
      calc A = (A + B - 1) - B + 1 := by lib_int
        _ = 2 * (2 * t' - g) + 1 := by rw [ht', hg]; lib_int
    have hdiff : A - (a * a - b * b) = P * (1 - r) := by
      calc A - (a * a - b * b) = (2 * a * a - P * r) - (a * a - b * b) := by rw [hr]
        _ = (a * a + b * b) - P * r := by lib_int
        _ = P * (1 - r) := by rw [hab]; lib_int
    match GaussInt.int_even_odd (1 - r) with
    | Or.inr ⟨s, hs⟩ =>
      exfalso
      apply GaussInt.int_odd_ne_even (4 * c * s + 2 * c + s) ((2 * t' - g) - (2 * (2 * t - e) * (2 * t - e) + 2 * (2 * t - e) - 2 * e * e))
      rw [show 2 * ((2 * t' - g) - (2 * (2 * t - e) * (2 * t - e) + 2 * (2 * t - e) - 2 * e * e))
          = A - (a * a - b * b) by rw [hAodd, haodd, he]; lib_int, hdiff, hs, hP4]
      lib_int
    | Or.inl ⟨s, hs⟩ =>
      match FinCubicSign.sq_nn s with
      | ⟨0, h0⟩ =>
        have : s = 0 := sq_zero s h0
        calc A = (A - (a * a - b * b)) + (a * a - b * b) := by lib_int
          _ = a * a - b * b := by rw [hdiff, hs, this]; lib_int
      | ⟨n' + 1, hn⟩ =>
        exfalso
        match FinCubicSign.sq_nn B, FinCubicSign.sq_nn (2 * a * b), FinCubicSign.sq_nn (A + (a * a - b * b)), FinCubicSign.sq_nn P with
        | ⟨nB, hnB⟩, ⟨n2, hn2⟩, ⟨m, hm⟩, ⟨pp, hpp⟩ =>
          have key : Int.ofNat (4 * pp * n' + m + 2 * nB + 2 * n2) = 0 := by
            show 4 * Int.ofNat pp * Int.ofNat n' + Int.ofNat m + 2 * Int.ofNat nB + 2 * Int.ofNat n2 = 0
            have e1 : (A - (a * a - b * b)) * (A - (a * a - b * b)) = 4 * (P * P) * (s * s) := by rw [hdiff, hs]; lib_int
            have e2 : (a * a - b * b) * (a * a - b * b) + (2 * a * b) * (2 * a * b) = P * P := by
              rw [← hab]; lib_int
            rw [← hpp, ← hm, ← hnB, ← hn2]
            have : s * s = Int.ofNat n' + 1 := hn
            calc 4 * (P * P) * Int.ofNat n' + (A + (a * a - b * b)) * (A + (a * a - b * b)) + 2 * (B * B) + 2 * (2 * a * b * (2 * a * b))
                = ((A - (a * a - b * b)) * (A - (a * a - b * b)) + (A + (a * a - b * b)) * (A + (a * a - b * b)))
                  + 2 * (B * B) + 2 * (2 * a * b * (2 * a * b)) - 4 * (P * P) * (s * s) + 4 * (P * P) * Int.ofNat n' := by rw [e1]; lib_int
              _ = 2 * (A * A + B * B) + 2 * ((a * a - b * b) * (a * a - b * b) + (2 * a * b) * (2 * a * b)) - 4 * (P * P) * (s * s) + 4 * (P * P) * Int.ofNat n' := by lib_int
              _ = 0 := by rw [hAB, e2, this]; lib_int
          have hk := Int.ofNat.inj key
          match nat_sum_zero _ _ hk with
          | ⟨h123, h4⟩ =>
            match nat_sum_zero _ _ h123 with
            | ⟨h12, h3⟩ =>
              match nat_sum_zero _ _ h12 with
              | ⟨_, h2⟩ =>
                have hB0 : B = 0 := sq_zero B (hnB.trans (by rw [two_mul_zero nB h3]; rfl))
                have hab0 : 2 * a * b = 0 := sq_zero _ (hn2.trans (by rw [two_mul_zero n2 h4]; rfl))
                have hm0 : A + (a * a - b * b) = 0 := sq_zero _ (hm.trans (by rw [h2]; rfl))
                have hb0 : b = 0 := by
                  cases int_noZD (2 * a) b hab0 with
                  | inr h => exact h
                  | inl h =>
                    exfalso
                    have ha0 : a = 0 := FinPrimary.two_cancel a 0 (h.trans (show (0 : Int) = 2 * 0 by lib_int))
                    exact GaussInt.int_odd_ne_even (2 * t - e) 0 ((haodd.symm.trans ha0).trans (by lib_int))
                have hAP : A = -P := by
                  calc A = (A + (a * a - b * b)) - (a * a + b * b) + 2 * (b * b) := by lib_int
                    _ = -P := by rw [hm0, hab, hb0]; lib_int
                have h4 : A + B - 1 = 4 * t' := ht'
                rw [hAP, hB0, hP4] at h4
                exact GaussInt.int_odd_ne_even (t' + c) 0 (FinPrimary.two_cancel _ _ (by
                  calc 2 * (2 * (t' + c) + 1) = 4 * t' + (4 * c + 2) := by lib_int
                    _ = (-(4 * c + 1) + 0 - 1) + (4 * c + 2) := by rw [h4]
                    _ = 2 * (2 * 0) := by lib_int))

/-- **a(𝔽_{p²}) = a_p² − 2p at every split prime p = 4k + 5** (y² = x³ − x). -/
theorem hasse_davenport_split (k : Nat) (hpr : ∀ d, Dv d (2 * (2 * k + 1) + 1 + 1 + 1) → d = 1 ∨ d = (2 * (2 * k + 1) + 1 + 1 + 1)) (n : Zp (2 * (2 * k + 1) + 1 + 1))
    (hn : Frobenius.pw (ring (2 * (2 * k + 1) + 1 + 1)) n (2 * k + 1 + 1) = (ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) :
    -sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq (2 * k + 1) hpr n hn) (FinSign.f (Fq2Inst.ffq (2 * k + 1) hpr n hn) x)) (Fq2Inst.ffq (2 * k + 1) hpr n hn).els = (-sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1))) * (-sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1))) + -2 * Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) := by
  match Fq2Trace.fq_ap_primary (2 * k + 1) hpr n hn, SignCM3.ap_primary k hpr with
  | ⟨A, B, hAB, ⟨hB, hA4⟩, hS2⟩, ⟨a, b, hab, ⟨hb, ha4⟩, hS1⟩ =>
    have hsp := SplitHasse.split_hasse k hpr n hn
    generalize sumK LibInt.intR (fun x => FinField.chi (Fq2Inst.ffq (2 * k + 1) hpr n hn) (FinSign.f (Fq2Inst.ffq (2 * k + 1) hpr n hn) x)) (Fq2Inst.ffq (2 * k + 1) hpr n hn).els = T2 at hS2 hsp ⊢
    generalize sumK LibInt.intR (fun x => QChar.chi (2 * k + 1) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x)) (ConicSum.L (2 * k + 1)) = T1 at hS1 hsp ⊢
    have h0 : castZ (ring (2 * (2 * k + 1) + 1 + 1)) (T2 + T1 * T1) = (ring (2 * (2 * k + 1) + 1 + 1)).zero := by
      rw [IntCast.castZ_add, castZ_mul, hsp]; lib_ring
    match castZ_zero_dvd (2 * (2 * k + 1) + 1 + 1) _ h0 with
    | ⟨q, hq⟩ =>
      have hP : Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) = 4 * (Int.ofNat k + 1) + 1 := by
        show 2 * (2 * Int.ofNat k + 1) + 1 + 1 + 1 = _; lib_int
      have e2 : T2 = -(2 * A) := by rw [← hS2]; lib_int
      have e1 : T1 = -(2 * a) := by rw [← hS1]; lib_int
      have hX : 2 * (2 * a * a - A) = Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) * q := by rw [← hq, e2, e1]; lib_int
      have hr : A = 2 * a * a - Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1) * ((2 * Int.ofNat k + 3) * q - (2 * a * a - A)) := by
        calc A = 2 * a * a - ((2 * Int.ofNat k + 3) * (2 * (2 * a * a - A)) - (4 * Int.ofNat k + 5) * (2 * a * a - A)) := by lib_int
          _ = _ := by rw [hX, hP]; lib_int
      have hfin := finish (Int.ofNat (2 * (2 * k + 1) + 1 + 1 + 1)) a b A B _ (Int.ofNat k + 1) hP hab hb ha4 hAB hB hA4 hr
      rw [e2, e1, hfin, ← hab]
      lib_int

end HasseDavenport

#print axioms HasseDavenport.castZ_neg
#print axioms HasseDavenport.castZ_mul_nat
#print axioms HasseDavenport.castZ_mul
#print axioms HasseDavenport.castZ_zero_dvd
#print axioms HasseDavenport.two_mul_zero
#print axioms HasseDavenport.nat_sum_zero
#print axioms HasseDavenport.sq_zero
#print axioms HasseDavenport.finish
#print axioms HasseDavenport.hasse_davenport_split
