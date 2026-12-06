/-
  lang/ConicSum — T43, cycle 42: Σ_x χ((x + b)(x + c)) = −1 for b ≠ c (the conic y² = (x + b)(x + c) has p − 1 points).

  p = 2m + 3, χ from lang/QChar, inverse ι(x) = x^(p−2) (ι(0) = 0).
    inv_inv, inv_mul        ι(ι x) = x, ι(xy) = ι(x) ι(y)
    sum_recip               Σ_x χ(1 + d ι(x)) = 0 for d ≠ 0             (x ↦ d ι(x) and y ↦ y + 1 are bijections)
    chi_pair                x ≠ 0 ⇒ χ(x (x + d)) = χ(1 + d ι(x))
    sum_xxd                 Σ_x χ(x (x + d)) = −1 for d ≠ 0
    conic_sum               Σ_x χ((x + b)(x + c)) = −1 for b ≠ c
  The input of Jacobsthal's identity Σ_a φ(a)² = 2p(p − 1) for φ(a) = Σ_x χ(x(x² + a)).

  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat from lib_shared), no axioms.
-/
import W1.lang.QChar
import W1.lang.HasseCM
import W1.lib.RingTac
import W1.lib.Semi

namespace ConicSum

open FTAChain ZMod YMChain FiniteRecChain QChar

variable (m : Nat)

def iv (x : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := Frobenius.pw (ring (2 * m + 1 + 1)) x (2 * m + 1)

def L : List (Zp (2 * m + 1 + 1)) := CMInert.allZ (2 * m + 1 + 1) (2 * m + 1 + 1 + 1)

theorem iv_zero : iv m (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero := HasseCM.pw_zero_succ (ring (2 * m + 1 + 1)) (2 * m)

theorem iv_mul_self (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1))
    (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := inv_exists (2 * m + 1) hpr x hx

theorem inv_inv (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (x : Zp (2 * m + 1 + 1)) :
    iv m (iv m x) = x := by
  by_cases hx : x = (ring (2 * m + 1 + 1)).zero
  · rw [hx, iv_zero, iv_zero]
  · show Frobenius.pw (ring (2 * m + 1 + 1)) (Frobenius.pw (ring (2 * m + 1 + 1)) x (2 * m + 1)) (2 * m + 1) = x
    rw [TwoPower.pwpow, show (2 * m + 1) * (2 * m + 1) = (2 * m + 1 + 1) * (2 * m) + 1 by lib_nat,
      HasseCM.pw_add', ← TwoPower.pwpow, unit_pow (2 * m + 1) hpr x hx, TwoPower.pwone, (ring (2 * m + 1 + 1)).one_mul]
    exact (ring (2 * m + 1 + 1)).one_mul x

theorem inv_mul (x y : Zp (2 * m + 1 + 1)) : iv m ((ring (2 * m + 1 + 1)).mul x y) = (ring (2 * m + 1 + 1)).mul (iv m x) (iv m y) :=
  Frobenius.pw_mul (ring (2 * m + 1 + 1)) x y (2 * m + 1)

theorem shift_sum (F : Zp (2 * m + 1 + 1) → Int) (c : Zp (2 * m + 1 + 1)) :
    sumK LibInt.intR (fun x => F ((ring (2 * m + 1 + 1)).add x c)) (L m) = sumK LibInt.intR F (L m) :=
  reindex LibInt.intR _ (CMInert.complete_allZ _ LibInt.intR) (fun x => (ring (2 * m + 1 + 1)).add x c) (fun x => (ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg c))
    (fun x => by rw [(ring (2 * m + 1 + 1)).add_assoc, (ring (2 * m + 1 + 1)).add_neg, DetChain.add_zero'])
    (fun y => by rw [(ring (2 * m + 1 + 1)).add_assoc, DetChain.add_neg', DetChain.add_zero']) F

theorem sum_recip (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (d : Zp (2 * m + 1 + 1))
    (hd : d ≠ (ring (2 * m + 1 + 1)).zero) : sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul d (iv m x)))) (L m) = 0 := by
  have hdd : (ring (2 * m + 1 + 1)).mul d (iv m d) = (ring (2 * m + 1 + 1)).one := by rw [(ring (2 * m + 1 + 1)).mul_comm]; exact iv_mul_self m hpr d hd
  have inv1 : ∀ x, (ring (2 * m + 1 + 1)).mul d (iv m ((ring (2 * m + 1 + 1)).mul d (iv m x))) = x := fun x => by
    rw [inv_mul, inv_inv m hpr, ← (ring (2 * m + 1 + 1)).mul_assoc, hdd, (ring (2 * m + 1 + 1)).one_mul]
  have hre := reindex LibInt.intR (L m) (CMInert.complete_allZ _ LibInt.intR) (fun x => (ring (2 * m + 1 + 1)).mul d (iv m x))
    (fun x => (ring (2 * m + 1 + 1)).mul d (iv m x)) inv1 inv1 (fun y => chi m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one y))
  rw [hre]
  have h1 := shift_sum m (chi m) (ring (2 * m + 1 + 1)).one
  have h2 : sumK LibInt.intR (fun y => chi m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one y)) (L m)
      = sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).add x (ring (2 * m + 1 + 1)).one)) (L m) :=
    sumK_ext LibInt.intR _ _ (fun y => by rw [(ring (2 * m + 1 + 1)).add_comm]) _
  rw [h2, h1]
  exact chi_sum m hpr

theorem chi_one : chi m (ring (2 * m + 1 + 1)).one = 1 :=
  chi_one_of m (ring (2 * m + 1 + 1)).one (PowerSum.one_ne_zero' (2 * m + 1)) (TwoPower.pwone (ring (2 * m + 1 + 1)) _)

theorem chi_pair (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (d x : Zp (2 * m + 1 + 1))
    (hx : x ≠ (ring (2 * m + 1 + 1)).zero) : chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add x d)) = chi m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul d (iv m x))) := by
  have e1 : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul d (iv m x)))
      = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x d) ((ring (2 * m + 1 + 1)).mul (iv m x) x)) := by lib_ring
  rw [iv_mul_self m hpr x hx] at e1
  have e2 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul x x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x d) (ring (2 * m + 1 + 1)).one) = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add x d) := by lib_ring
  rw [e2] at e1
  rw [← e1, chi_mul m hpr, chi_sq m hpr x hx]
  lib_int

/-- **Σ_x χ(x (x + d)) = −1** for d ≠ 0. -/
theorem sum_xxd (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (d : Zp (2 * m + 1 + 1))
    (hd : d ≠ (ring (2 * m + 1 + 1)).zero) : sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add x d))) (L m) = -1 := by
  have pt : ∀ x, chi m ((ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).add x d))
      = LibInt.intR.add (chi m ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).mul d (iv m x)))) (LibInt.intR.mul (-1) (delta LibInt.intR x (ring (2 * m + 1 + 1)).zero)) :=
    fun x => by
      by_cases hx : x = (ring (2 * m + 1 + 1)).zero
      · rw [hx, DetChain.zero_mul', chi_zero, iv_zero, DetChain.mul_zero, DetChain.add_zero', chi_one]
        show (0 : Int) = 1 + -1 * (if (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero then 1 else 0)
        rw [ite_pos' _ _ rfl]; rfl
      · rw [chi_pair m hpr d x hx]
        show _ = chi m _ + -1 * (if x = (ring (2 * m + 1 + 1)).zero then 1 else 0)
        rw [ite_neg' _ _ hx]; lib_int
  rw [sumK_ext LibInt.intR _ _ pt, sumK_add, sum_recip m hpr d hd, ← mul_sumK]
  have hc := CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).zero
  show (0 : Int) + -1 * sumK LibInt.intR (fun y => delta LibInt.intR y (ring (2 * m + 1 + 1)).zero) (L m) = -1
  rw [show sumK LibInt.intR (fun y => delta LibInt.intR y (ring (2 * m + 1 + 1)).zero) (L m) = 1 from hc]
  rfl

theorem sub_ne (b c : Zp (2 * m + 1 + 1)) (h : b ≠ c) : (ring (2 * m + 1 + 1)).add b ((ring (2 * m + 1 + 1)).neg c) ≠ (ring (2 * m + 1 + 1)).zero := fun e => by
  apply h
  have := congrArg (fun z => (ring (2 * m + 1 + 1)).add z c) e
  have e2 : (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add b ((ring (2 * m + 1 + 1)).neg c)) c = b := by rw [(ring (2 * m + 1 + 1)).add_assoc, DetChain.add_neg', DetChain.add_zero']
  rw [← e2]
  exact this.trans ((ring (2 * m + 1 + 1)).zero_add c)

/-- **The conic sum**: `Σ_x χ((x + b)(x + c)) = −1` for `b ≠ c`. -/
theorem conic_sum (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (b c : Zp (2 * m + 1 + 1))
    (hbc : b ≠ c) : sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x b) ((ring (2 * m + 1 + 1)).add x c))) (L m) = -1 := by
  have e : sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x b) ((ring (2 * m + 1 + 1)).add x c))) (L m)
      = sumK LibInt.intR (fun x => (fun y => chi m ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).add b ((ring (2 * m + 1 + 1)).neg c))))) ((ring (2 * m + 1 + 1)).add x c)) (L m) :=
    sumK_ext LibInt.intR _ _ (fun x => by
      show chi m _ = chi m _
      have : (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x b) ((ring (2 * m + 1 + 1)).add x c) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add x c) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add x c) ((ring (2 * m + 1 + 1)).add b ((ring (2 * m + 1 + 1)).neg c))) := by
        lib_ring
      rw [this]) _
  rw [e, shift_sum m (fun y => chi m ((ring (2 * m + 1 + 1)).mul y ((ring (2 * m + 1 + 1)).add y ((ring (2 * m + 1 + 1)).add b ((ring (2 * m + 1 + 1)).neg c))))) c]
  exact sum_xxd m hpr _ (sub_ne m b c hbc)

end ConicSum

#print axioms ConicSum.iv_zero
#print axioms ConicSum.iv_mul_self
#print axioms ConicSum.inv_inv
#print axioms ConicSum.inv_mul
#print axioms ConicSum.shift_sum
#print axioms ConicSum.sum_recip
#print axioms ConicSum.chi_one
#print axioms ConicSum.chi_pair
#print axioms ConicSum.sum_xxd
#print axioms ConicSum.sub_ne
#print axioms ConicSum.conic_sum
