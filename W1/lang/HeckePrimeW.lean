/-
  lang/HeckePrimeW — T50, cycle 595: **Hecke characters of ℚ(i): the coefficients at split prime powers and the Hecke recursion**,
  for every multiplicative weight W on ℤ[i] (W(αβ) = W(α)W(β), W(1) = 1; e.g. W(α) = α^k):
    cw_pk     c_W(p^k) = Σ_{(j,l) ∈ Wl k} W(π^j π̄^l)
    cw_pk'    c_W(p^k) = Σ_{j+l=k} W(π)^j W(π̄)^l
    cw_rec    c_W(p^(k+2)) = (W(π) + W(π̄)) c_W(p^(k+1)) − W(π)W(π̄) c_W(p^k)
  (for W(α) = α^k: eigenvalue π^k + π̄^k and W(π)W(π̄) = p^k — the weight k + 1 Hecke recursion).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.HeckeMultW
import W1.lang.HeckePrime

namespace HeckePrime

open FTAChain DetChain LibInt GaussEuclid GaussCoprime GaussInt GaussFactor GaussUnique HeckeMult YMChain FiniteRecChain Frobenius LibGcd

def Tg {R : Type} (K : CRing R) (A B : R) (k : Nat) : R := sumK K (fun x => K.mul (pw K A x.1) (pw K B x.2)) (Wl k)

theorem Tg_succ {R : Type} (K : CRing R) (A B : R) (k : Nat) : Tg K A B (k + 1) = K.add (K.mul A (Tg K A B k)) (pw K B (k + 1)) := by
  show sumK K (fun x => K.mul (pw K A x.1) (pw K B x.2)) ((Wl k).map (fun x => (x.1 + 1, x.2)) ++ [(0, k + 1)]) = _
  rw [sumK_append, sumK_map]
  unfold Tg; rw [mul_sumK]
  have e : sumK K (fun x => K.mul (pw K A (((x.1 + 1, x.2) : Nat × Nat)).1) (pw K B (((x.1 + 1, x.2) : Nat × Nat)).2)) (Wl k) =
      sumK K (fun x => K.mul A (K.mul (pw K A x.1) (pw K B x.2))) (Wl k) :=
    sumK_ext K _ _ (fun x => by show K.mul (K.mul (pw K A x.1) A) (pw K B x.2) = _; lib_ring) _
  rw [e]
  show K.add _ (K.add (K.mul K.one (pw K B (k + 1))) K.zero) = _
  lib_ring

theorem Tg_rec {R : Type} (K : CRing R) (A B : R) (k : Nat) :
    Tg K A B (k + 2) = K.add (K.mul (K.add A B) (Tg K A B (k + 1))) (K.neg (K.mul (K.mul A B) (Tg K A B k))) := by
  have h1 := Tg_succ K A B (k + 1)
  have h2 := Tg_succ K A B k
  have h3 : pw K B (k + 1 + 1) = K.mul B (pw K B (k + 1)) := by show K.mul _ _ = _; lib_ring
  have h4 : pw K B (k + 1) = K.add (Tg K A B (k + 1)) (K.neg (K.mul A (Tg K A B k))) := by rw [h2]; lib_ring
  rw [show k + 2 = k + 1 + 1 from rfl, h1, h3, h4]; lib_ring

variable (P : Nat)

theorem cw_pk (W : Int × Int → Int × Int) (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Int)
    (hab : a * a + b * b = Int.ofNat (P + 1 + 1)) (hπ : Prim (a, b)) (k : Nat) :
    cw W ((P + 1 + 1) ^ k) = sumK (Cyclo4.cyc4 LibInt.intR) (fun x => W (w a b x)) (Wl k) := by
  have hI : ∀ z, I ((P + 1 + 1) ^ k) z = sumK (Cyclo4.cyc4 LibInt.intR) (fun x => delta (Cyclo4.cyc4 LibInt.intR) z (w a b x)) (Wl k) := fun z => by
    by_cases hz : PD ((P + 1 + 1) ^ k) z
    · rw [I_pos _ _ hz]
      have hN : gnorm (toGI z) = ipow (Int.ofNat (P + 1 + 1)) k := by rw [gnorm_toGI, hz.1, ipow_nat]
      match ThetaCoef.primary_only P hp a b hab hπ k (toGI z) hz.2 hN with
      | ⟨j, l, hjl, hx⟩ =>
        have hz' : z = w a b (j, l) := toGI_inj _ _ (by unfold w; rw [toGI_mul, toGI_pow, toGI_pow]; exact hx)
        rw [sumK_ext_all (Cyclo4.cyc4 LibInt.intR) k _ (fun x => delta (Cyclo4.cyc4 LibInt.intR) x (j, l)) (fun x hxk => by
          unfold delta
          by_cases hxe : x = (j, l)
          · rw [ite_pos' _ _ hxe, ite_pos' _ _ (by rw [hz', hxe])]
          · rw [ite_neg' _ _ hxe, ite_neg' _ _ (fun e => hxe (by
              have d := distinct P hp a b hab hπ j l x.1 x.2 (hjl.trans hxk.symm) (hz'.symm.trans e)
              exact Prod.ext d.1.symm d.2.symm))]) _ (allk_Wl k),
          count_Wl (Cyclo4.cyc4 LibInt.intR) k j l hjl]
    · rw [I_neg _ _ hz]
      rw [sumK_ext_all (Cyclo4.cyc4 LibInt.intR) k _ (fun _ => (Cyclo4.cyc4 LibInt.intR).zero) (fun x hxk => by
        unfold delta; rw [ite_neg' _ _ (fun e => hz (by rw [e]; exact w_PD P hp a b hab hπ k x hxk))]) _ (allk_Wl k)]
      exact (zsumR (Cyclo4.cyc4 LibInt.intR) _).symm
  unfold cw
  rw [sumK_ext (Cyclo4.cyc4 LibInt.intR) _ _ (fun z => by rw [hI z, sumK_mul])]
  rw [sumK_swap]
  refine sumK_ext_all (Cyclo4.cyc4 LibInt.intR) k _ _ (fun x hxk => ?_) _ (allk_Wl k)
  have hb := abs_le (w a b x) _ (w_PD P hp a b hab hπ k x hxk).1
  exact pick_box (Cyclo4.cyc4 LibInt.intR) (fun z => W z) (w a b x) _ hb.1 hb.2

theorem W_pow (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Cyclo4.cyc4 LibInt.intR).mul α β) = (Cyclo4.cyc4 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Cyclo4.cyc4 LibInt.intR).one = (Cyclo4.cyc4 LibInt.intR).one) (z : Int × Int) :
    ∀ j, W (pw (Cyclo4.cyc4 LibInt.intR) z j) = pw (Cyclo4.cyc4 LibInt.intR) (W z) j
  | 0 => hW1
  | j + 1 => by
    show W ((Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) z j) z) = (Cyclo4.cyc4 LibInt.intR).mul (pw (Cyclo4.cyc4 LibInt.intR) (W z) j) (W z)
    rw [hW, W_pow W hW hW1 z j]

theorem cw_pk' (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Cyclo4.cyc4 LibInt.intR).mul α β) = (Cyclo4.cyc4 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Cyclo4.cyc4 LibInt.intR).one = (Cyclo4.cyc4 LibInt.intR).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Int) (hab : a * a + b * b = Int.ofNat (P + 1 + 1)) (hπ : Prim (a, b)) (k : Nat) :
    cw W ((P + 1 + 1) ^ k) = Tg (Cyclo4.cyc4 LibInt.intR) (W (a, b)) (W (a, -b)) k := by
  rw [cw_pk P W hp a b hab hπ k]
  exact sumK_ext _ _ _ (fun x => by unfold w; rw [hW, W_pow W hW hW1, W_pow W hW hW1]) _

/-- **The Hecke recursion for every multiplicative weight.** -/
theorem cw_rec (W : Int × Int → Int × Int) (hW : ∀ α β, W ((Cyclo4.cyc4 LibInt.intR).mul α β) = (Cyclo4.cyc4 LibInt.intR).mul (W α) (W β))
    (hW1 : W (Cyclo4.cyc4 LibInt.intR).one = (Cyclo4.cyc4 LibInt.intR).one)
    (hp : ∀ d, Dv d (P + 1 + 1) → d = 1 ∨ d = P + 1 + 1) (a b : Int) (hab : a * a + b * b = Int.ofNat (P + 1 + 1)) (hπ : Prim (a, b)) (k : Nat) :
    cw W ((P + 1 + 1) ^ (k + 2)) = (Cyclo4.cyc4 LibInt.intR).add
      ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).add (W (a, b)) (W (a, -b))) (cw W ((P + 1 + 1) ^ (k + 1))))
      ((Cyclo4.cyc4 LibInt.intR).neg ((Cyclo4.cyc4 LibInt.intR).mul ((Cyclo4.cyc4 LibInt.intR).mul (W (a, b)) (W (a, -b))) (cw W ((P + 1 + 1) ^ k)))) := by
  rw [cw_pk' P W hW hW1 hp a b hab hπ, cw_pk' P W hW hW1 hp a b hab hπ, cw_pk' P W hW hW1 hp a b hab hπ, Tg_rec]

end HeckePrime

#print axioms HeckePrime.Tg_succ
#print axioms HeckePrime.Tg_rec
#print axioms HeckePrime.cw_pk
#print axioms HeckePrime.W_pow
#print axioms HeckePrime.cw_pk'
#print axioms HeckePrime.cw_rec
