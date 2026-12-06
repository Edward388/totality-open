/-
  lang/FermatCubic — T43, cycle 218: points of the Fermat cubic x³ + y³ = 1 over 𝔽_p through the cubic Jacobi sum.

  p = 6n + 7, χ the cubic character, J = a + bω (N(J) = p). N(a) = #{x : x³ = a} = 1 + χ(a) + χ̄(a), so
      #{(x, y) : x³ + y³ = 1} = Σ_{a+b=1} N(a)N(b) = p − 2 + J + J̄ = p − 2 + 2a − b,
  and (2a − b)² + 3b² = 4p: the trace of Frobenius on the Fermat cubic is J + J̄ with |J + J̄| ≤ 2√p.
    cube_root, three_roots, cube_count, step1, step2, fermat_count, fermat_hasse
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.JacobiNorm
import W1.lang.DLog
import W1.lang.PrimRoot
import W1.lang.HeckePrime

namespace FermatCubic

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar JacobiSum JacobiNorm

variable (n : Nat)

/-- a^N = 1, a ≠ 0 ⇒ a is a cube. -/
theorem cube_root (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (a : Zp (6 * n + 5 + 1)) (ha0 : a ≠ (ring (6 * n + 5 + 1)).zero) (ha : pw (ring (6 * n + 5 + 1)) a (2 * n + 2) = (ring (6 * n + 5 + 1)).one) : ∃ c, (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul c c) c = a := by
  match PrimRoot.primitive_root (6 * n + 5) hpr with
  | ⟨g, hg⟩ =>
    match DLog.mem_pows (6 * n + 5) g a _ (DLog.every_unit (6 * n + 5) hpr g hg a ha0) with
    | ⟨k, _, hk⟩ =>
      have h1 : pw (ring (6 * n + 5 + 1)) g (k * (2 * n + 2)) = (ring (6 * n + 5 + 1)).one := by rw [← TwoPower.pwpow, ← hk, ha]
      match hg.2 _ h1 with
      | ⟨c, hc⟩ =>
        have h3 : k = 3 * c := by
          apply Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ (2 * n + 1))
          rw [hc]; lib_nat
        refine ⟨pw (ring (6 * n + 5 + 1)) g c, ?_⟩
        rw [hk, h3, show 3 * c = c * 3 by lib_nat, ← TwoPower.pwpow]
        show _ = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one _) _) _
        lib_ring

def cube (x : Zp (6 * n + 5 + 1)) : Zp (6 * n + 5 + 1) := (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul x x) x

theorem cube_mul (x y : Zp (6 * n + 5 + 1)) : cube n ((ring (6 * n + 5 + 1)).mul x y) = (ring (6 * n + 5 + 1)).mul (cube n x) (cube n y) := by unfold cube; lib_ring

theorem w3' (w : Zp (6 * n + 5 + 1)) (_hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : cube n w = (ring (6 * n + 5 + 1)).one := by
  have : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one w) w) w := rfl
  rw [this, (ring (6 * n + 5 + 1)).one_mul] at hw3; exact hw3

theorem cube_zero (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (x : Zp (6 * n + 5 + 1)) (h : cube n x = (ring (6 * n + 5 + 1)).zero) : x = (ring (6 * n + 5 + 1)).zero := by
  by_cases hx : x = (ring (6 * n + 5 + 1)).zero
  · exact hx
  · exfalso
    have h1 : (ring (6 * n + 5 + 1)).mul x x ≠ (ring (6 * n + 5 + 1)).zero := fun e => hx (cancel n hpr x x hx e)
    exact hx (cancel n hpr _ _ h1 (by unfold cube at h; exact h))

/-- the three cube roots of c³. -/
theorem three_roots (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (c : Zp (6 * n + 5 + 1)) (hc : c ≠ (ring (6 * n + 5 + 1)).zero) (x : Zp (6 * n + 5 + 1)) :
    delta (Cyclo3.cyc3 LibInt.intR) (cube n x) (cube n c) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (delta (Cyclo3.cyc3 LibInt.intR) x c) (delta (Cyclo3.cyc3 LibInt.intR) x ((ring (6 * n + 5 + 1)).mul c w))) (delta (Cyclo3.cyc3 LibInt.intR) x ((ring (6 * n + 5 + 1)).mul c ((ring (6 * n + 5 + 1)).mul w w))) := by
  have hw0 : w ≠ (ring (6 * n + 5 + 1)).zero := w_ne_zero n w hw1 hw3
  have d1 : c ≠ (ring (6 * n + 5 + 1)).mul c w := fun e => hw1 (by
    have := cancel n hpr c ((ring (6 * n + 5 + 1)).add w ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)) hc (by rw [show (ring (6 * n + 5 + 1)).mul c ((ring (6 * n + 5 + 1)).add w ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)) = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul c w) ((ring (6 * n + 5 + 1)).neg c) by lib_ring, ← e]; lib_ring)
    exact eq_of_sub n _ _ this)
  have d2 : c ≠ (ring (6 * n + 5 + 1)).mul c ((ring (6 * n + 5 + 1)).mul w w) := fun e => ww_ne_one n w hw1 hw3 (by
    have := cancel n hpr c ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul w w) ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)) hc (by rw [show (ring (6 * n + 5 + 1)).mul c ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul w w) ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one)) = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul c ((ring (6 * n + 5 + 1)).mul w w)) ((ring (6 * n + 5 + 1)).neg c) by lib_ring, ← e]; lib_ring)
    exact eq_of_sub n _ _ this)
  have d3 : (ring (6 * n + 5 + 1)).mul c w ≠ (ring (6 * n + 5 + 1)).mul c ((ring (6 * n + 5 + 1)).mul w w) := fun e => ww_ne_w n hpr w hw1 hw3 (by
    have := cancel n hpr c ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul w w) ((ring (6 * n + 5 + 1)).neg w)) hc (by rw [show (ring (6 * n + 5 + 1)).mul c ((ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul w w) ((ring (6 * n + 5 + 1)).neg w)) = (ring (6 * n + 5 + 1)).add ((ring (6 * n + 5 + 1)).mul c ((ring (6 * n + 5 + 1)).mul w w)) ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).mul c w)) by lib_ring, ← e]; lib_ring)
    exact eq_of_sub n _ _ this)
  have hcw : cube n ((ring (6 * n + 5 + 1)).mul c w) = cube n c := by rw [cube_mul, w3' n w hw1 hw3]; lib_ring
  have hcww : cube n ((ring (6 * n + 5 + 1)).mul c ((ring (6 * n + 5 + 1)).mul w w)) = cube n c := by
    rw [cube_mul, cube_mul, w3' n w hw1 hw3]; lib_ring
  unfold delta
  by_cases hx : cube n x = cube n c
  · rw [ite_pos' _ _ hx]
    have hv := inv_exists (6 * n + 5) hpr c hc
    have ht : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul x (pw (ring (6 * n + 5 + 1)) c (6 * n + 5))) ((ring (6 * n + 5 + 1)).mul x (pw (ring (6 * n + 5 + 1)) c (6 * n + 5)))) ((ring (6 * n + 5 + 1)).mul x (pw (ring (6 * n + 5 + 1)) c (6 * n + 5))) = (ring (6 * n + 5 + 1)).one := by
      have : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul x (pw (ring (6 * n + 5 + 1)) c (6 * n + 5))) ((ring (6 * n + 5 + 1)).mul x (pw (ring (6 * n + 5 + 1)) c (6 * n + 5)))) ((ring (6 * n + 5 + 1)).mul x (pw (ring (6 * n + 5 + 1)) c (6 * n + 5)))
          = (ring (6 * n + 5 + 1)).mul (cube n x) (cube n (pw (ring (6 * n + 5 + 1)) c (6 * n + 5))) := by unfold cube; lib_ring
      rw [this, hx, ← cube_mul, (ring (6 * n + 5 + 1)).mul_comm, hv]; unfold cube; lib_ring
    have back : ∀ t, (ring (6 * n + 5 + 1)).mul x (pw (ring (6 * n + 5 + 1)) c (6 * n + 5)) = t → x = (ring (6 * n + 5 + 1)).mul c t := fun t e => by
      rw [← e, show (ring (6 * n + 5 + 1)).mul c ((ring (6 * n + 5 + 1)).mul x (pw (ring (6 * n + 5 + 1)) c (6 * n + 5))) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (pw (ring (6 * n + 5 + 1)) c (6 * n + 5)) c) x by lib_ring, hv]; lib_ring
    rcases cube_cases n hpr w hw1 hw3 _ ht with h | h | h
    · have e := back _ h; rw [show (ring (6 * n + 5 + 1)).mul c (ring (6 * n + 5 + 1)).one = c by lib_ring] at e
      rw [ite_pos' _ _ e, ite_neg' _ _ (by rw [e]; exact d1), ite_neg' _ _ (by rw [e]; exact d2)]; lib_ring
    · have e := back _ h
      rw [ite_neg' _ _ (by rw [e]; exact fun e' => d1 e'.symm), ite_pos' _ _ e, ite_neg' _ _ (by rw [e]; exact d3)]; lib_ring
    · have e := back _ h
      rw [ite_neg' _ _ (by rw [e]; exact fun e' => d2 e'.symm), ite_neg' _ _ (by rw [e]; exact fun e' => d3 e'.symm), ite_pos' _ _ e]; lib_ring
  · rw [ite_neg' _ _ hx, ite_neg' _ _ (fun e => hx (by rw [e])), ite_neg' _ _ (fun e => hx (by rw [e, hcw])),
      ite_neg' _ _ (fun e => hx (by rw [e, hcww]))]; lib_ring

theorem sum_delta1 (c : Zp (6 * n + 5 + 1)) : sumK (Cyclo3.cyc3 LibInt.intR) (fun x => delta (Cyclo3.cyc3 LibInt.intR) x c) (LL n) = (Cyclo3.cyc3 LibInt.intR).one := CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR) c

/-- **N(a) = #{x : x³ = a} = 1 + χ(a) + χ̄(a).** -/
theorem cube_count (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (a : Zp (6 * n + 5 + 1)) :
    sumK (Cyclo3.cyc3 LibInt.intR) (fun x => delta (Cyclo3.cyc3 LibInt.intR) (cube n x) a) (LL n) = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (chi3 n w a)) (cb n w a) := by
  by_cases ha : a = (ring (6 * n + 5 + 1)).zero
  · rw [ha]
    rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ (fun x => delta (Cyclo3.cyc3 LibInt.intR) x (ring (6 * n + 5 + 1)).zero) (fun x => by
      unfold delta
      by_cases hx : x = (ring (6 * n + 5 + 1)).zero
      · rw [ite_pos' _ _ hx, ite_pos' _ _ (by rw [hx]; unfold cube; lib_ring)]
      · rw [ite_neg' _ _ hx, ite_neg' _ _ (fun e => hx (cube_zero n hpr x e))]), sum_delta1]
    unfold cb; rw [chi3_zero]; show _ = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).zero) ((Cyclo3.cyc3 LibInt.intR).mul (Cyclo3.cyc3 LibInt.intR).zero (Cyclo3.cyc3 LibInt.intR).zero); lib_ring
  · by_cases hN : pw (ring (6 * n + 5 + 1)) a (2 * n + 2) = (ring (6 * n + 5 + 1)).one
    · match cube_root n hpr a ha hN with
      | ⟨c, hc⟩ =>
        have hc0 : c ≠ (ring (6 * n + 5 + 1)).zero := fun e => ha (by rw [← hc, e]; lib_ring)
        have hc' : cube n c = a := hc
        rw [← hc']
        rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun x => three_roots n hpr w hw1 hw3 c hc0 x), sumK_add, sumK_add, sum_delta1, sum_delta1, sum_delta1]
        have h1 : chi3 n w (cube n c) = (Cyclo3.cyc3 LibInt.intR).one := by
          rw [← hc'] at hN; exact val_of n hpr w hw1 hw3 _ (by rw [hc']; exact ha) 0 (Nat.zero_lt_succ 2) hN
        unfold cb; rw [h1]; lib_ring
    · have hz : ∀ x, delta (Cyclo3.cyc3 LibInt.intR) (cube n x) a = (Cyclo3.cyc3 LibInt.intR).zero := fun x => by
        unfold delta
        rw [ite_neg' _ _ (fun e => hN (by
          have hx0 : x ≠ (ring (6 * n + 5 + 1)).zero := fun e0 => ha (by rw [← e, e0]; unfold cube; lib_ring)
          rw [← e, show cube n x = pw (ring (6 * n + 5 + 1)) x 3 by unfold cube; show _ = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one x) x) x; lib_ring,
            TwoPower.pwpow, show 3 * (2 * n + 2) = 6 * n + 5 + 1 by lib_nat]
          exact unit_pow (6 * n + 5) hpr x hx0))]
      rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ hz, HeckePrime.zsumR (Cyclo3.cyc3 LibInt.intR)]
      match exists_i n hpr w hw1 hw3 a ha with
      | ⟨i, hi, ei⟩ =>
        unfold cb; rw [val_of n hpr w hw1 hw3 a ha i hi ei]
        match i, hi with
        | 0, _ => exact absurd ei hN
        | 1, _ => rfl
        | 2, _ => rfl
        | k + 3, hk => exact absurd hk (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 k) h))

def g3 (w a : Zp (6 * n + 5 + 1)) : Int × Int := (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (chi3 n w a)) (cb n w a)
def om1 (a : Zp (6 * n + 5 + 1)) : Zp (6 * n + 5 + 1) := (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg a)

/-- the number of points on x³ + y³ = 1 (in ℤ[ω], first component). -/
def Fc : Int × Int := sumK (Cyclo3.cyc3 LibInt.intR) (fun x => sumK (Cyclo3.cyc3 LibInt.intR) (fun y => delta (Cyclo3.cyc3 LibInt.intR) ((ring (6 * n + 5 + 1)).add (cube n x) (cube n y)) (ring (6 * n + 5 + 1)).one) (LL n)) (LL n)

theorem refl1 (G : Zp (6 * n + 5 + 1) → Int × Int) : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => G (om1 n a)) (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) G (LL n) :=
  reindex (Cyclo3.cyc3 LibInt.intR) _ (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) (om1 n) (om1 n) (fun x => by unfold om1; lib_ring) (fun y => by unfold om1; lib_ring) G

theorem step1 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (x : Zp (6 * n + 5 + 1)) :
    sumK (Cyclo3.cyc3 LibInt.intR) (fun y => delta (Cyclo3.cyc3 LibInt.intR) ((ring (6 * n + 5 + 1)).add (cube n x) (cube n y)) (ring (6 * n + 5 + 1)).one) (LL n) = g3 n w (om1 n (cube n x)) := by
  unfold g3; rw [← cube_count n hpr w hw1 hw3]
  exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun y => by
    unfold delta om1
    by_cases h : (ring (6 * n + 5 + 1)).add (cube n x) (cube n y) = (ring (6 * n + 5 + 1)).one
    · rw [ite_pos' _ _ h, ite_pos' _ _ (by rw [← h]; lib_ring)]
    · rw [ite_neg' _ _ h, ite_neg' _ _ (fun e => h (by rw [e]; lib_ring))]) _

theorem step2 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (h : Zp (6 * n + 5 + 1) → Int × Int) :
    sumK (Cyclo3.cyc3 LibInt.intR) (fun x => h (cube n x)) (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (h a)) (LL n) := by
  have e1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun x => h (cube n x)) (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) (fun x => sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (delta (Cyclo3.cyc3 LibInt.intR) a (cube n x)) (h a)) (LL n)) (LL n) :=
    sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun x => (pick (Cyclo3.cyc3 LibInt.intR) _ (CMInert.complete_allZ (6 * n + 5 + 1) (Cyclo3.cyc3 LibInt.intR)) h (cube n x)).symm) _
  rw [e1, sumK_swap]
  exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by
    rw [← sumK_mul]
    unfold g3; rw [← cube_count n hpr w hw1 hw3 a]
    exact congrArg (fun z => (Cyclo3.cyc3 LibInt.intR).mul z (h a)) (sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun x => delta_symm (Cyclo3.cyc3 LibInt.intR) a (cube n x)) _)) _

/-- **#(x³ + y³ = 1) = p − 2 + J + J̄**, in ℤ[ω]. -/
theorem fermat_count (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) :
    Fc n = (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Int.ofNat (6 * n + 5 + 1 + 1), 0) ((Cyclo3.cyc3 LibInt.intR).add (J n w) (cconj (J n w)))) ((Cyclo3.cyc3 LibInt.intR).neg ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one (Cyclo3.cyc3 LibInt.intR).one)) := by
  unfold Fc
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun x => step1 n hpr w hw1 hw3 x), step2 n hpr w hw1 hw3 (fun a => g3 n w (om1 n a))]
  -- expand (1 + A + B)(1 + A' + B')
  have hexp : ∀ a, (Cyclo3.cyc3 LibInt.intR).mul (g3 n w a) (g3 n w (om1 n a)) =
      (Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).add (Cyclo3.cyc3 LibInt.intR).one ((Cyclo3.cyc3 LibInt.intR).add (chi3 n w (om1 n a)) (cb n w (om1 n a)))) ((Cyclo3.cyc3 LibInt.intR).add (chi3 n w a) (cb n w a)))
        ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n w (om1 n a))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w (om1 n a)))))
        ((Cyclo3.cyc3 LibInt.intR).add ((Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w (om1 n a))) ((Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (chi3 n w (om1 n a)))) := fun a => by unfold g3; lib_ring
  rw [sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ hexp]
  rw [sumK_add, sumK_add, sumK_add, sumK_add, sumK_add, sumK_add, sumK_add, sumK_add]
  have S1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun _ : Zp (6 * n + 5 + 1) => (Cyclo3.cyc3 LibInt.intR).one) (LL n) = (Int.ofNat (6 * n + 5 + 1 + 1), 0) := JacobiSum.sum_one n _
  have SA' : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => chi3 n w (om1 n a)) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := (refl1 n (chi3 n w)).trans (chi3_sum n hpr w hw1 hw3)
  have SB' : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => cb n w (om1 n a)) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := (refl1 n (cb n w)).trans (cb_sum n hpr w hw1 hw3)
  have SAA : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n w (om1 n a))) (LL n) = J n w := rfl
  have SBB : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (cb n w (om1 n a))) (LL n) = cconj (J n w) := by
    rw [← J2_conj n hpr w hw1 hw3]
    exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by rw [(cb_eq n hpr w hw1 hw3 a).1, (cb_eq n hpr w hw1 hw3 _).1]; rfl) _
  have SAB : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w (om1 n a))) (LL n) = (Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one := by
    rw [← JacobiSum.shift1 n (fun a => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (cb n w (om1 n a)))]
    rw [← D_ne n hpr w hw1 hw3 (ring (6 * n + 5 + 1)).one (PowerSum.one_ne_zero' _)]
    exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun y => by
      show (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one y)) (cb n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one y)))) = _
      rw [show (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).one y)) = (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg y) by lib_ring, neg_b n hpr w hw1 hw3]) _
  have SBA : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (chi3 n w (om1 n a))) (LL n) = (Cyclo3.cyc3 LibInt.intR).neg (Cyclo3.cyc3 LibInt.intR).one := by
    rw [← refl1 n (fun a => (Cyclo3.cyc3 LibInt.intR).mul (cb n w a) (chi3 n w (om1 n a))), ← SAB]
    exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by
      show (Cyclo3.cyc3 LibInt.intR).mul (cb n w (om1 n a)) (chi3 n w (om1 n (om1 n a))) = _
      rw [show om1 n (om1 n a) = a by unfold om1; lib_ring, (Cyclo3.cyc3 LibInt.intR).mul_comm]) _
  have SA : sumK (Cyclo3.cyc3 LibInt.intR) (chi3 n w) (LL n) = (Cyclo3.cyc3 LibInt.intR).zero := chi3_sum n hpr w hw1 hw3
  rw [S1, SA', SB', SA, cb_sum n hpr w hw1 hw3, SAA, SBB, SAB, SBA]
  lib_ring

/-- **The Hasse bound for the Fermat cubic**: with J = a + bω, #(x³ + y³ = 1) = p − 2 + (2a − b) and (2a − b)² + 3b² = 4p. -/
theorem fermat_hasse (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) :
    (Fc n).1 = Int.ofNat (6 * n + 5 + 1 + 1) + (2 * (J n w).1 - (J n w).2) - 2 ∧
    (2 * (J n w).1 - (J n w).2) * (2 * (J n w).1 - (J n w).2) + 3 * ((J n w).2 * (J n w).2) = 4 * Int.ofNat (6 * n + 5 + 1 + 1) := by
  refine ⟨?_, ?_⟩
  · rw [fermat_count n hpr w hw1 hw3]
    show Int.ofNat (6 * n + 5 + 1 + 1) + ((J n w).1 + ((J n w).1 - (J n w).2)) + -(1 + 1) = _
    lib_int
  · rw [← jacobi_norm n hpr w hw1 hw3]; lib_int

end FermatCubic

#print axioms FermatCubic.cube_root
#print axioms FermatCubic.cube_mul
#print axioms FermatCubic.w3'
#print axioms FermatCubic.cube_zero
#print axioms FermatCubic.three_roots
#print axioms FermatCubic.sum_delta1
#print axioms FermatCubic.cube_count
#print axioms FermatCubic.refl1
#print axioms FermatCubic.step1
#print axioms FermatCubic.step2
#print axioms FermatCubic.fermat_count
#print axioms FermatCubic.fermat_hasse
