/-
  lang/Conv11 — T51 / G4 (b2), step (E1a-2c3): **the Cauchy product of two level-set sums is a double sum**:
  with E i z = [N z = i] (Inv11.E, N = Euc11.en) and nrm z = |N z| (Euc11.nrm),
    conv_level   conv (i ↦ Σ_(z ∈ B) E i z f z) (j ↦ Σ_(y ∈ B) E j y g y) k
                   = Σ_(z ∈ B) Σ_(y ∈ B) f z g y [nrm z + nrm y = k]
  where [m = k] is Trunc.shn m δ k. Tools: conv_zero_left, conv_sumK_left/right (linearity over list sums),
  shn_shn (q^a q^b = q^(a+b)), shn_delta_eq/ne, E_shn (E i z = [nrm z = i]).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.Inv11
import W1.lang.TruncC
import W1.lang.PSer
import W1.lib.RingTac

namespace Conv11

open DetChain YMChain GLnLocal

section
variable {R : Type} (K : CRing R)

theorem conv_zero_left (h : Nat → R) : ∀ k, conv K (fun _ => K.zero) h k = K.zero
  | 0 => DetChain.zero_mul' K (h 0)
  | k + 1 => by
    show K.add (K.mul K.zero (h (k + 1))) (conv K (fun _ => K.zero) h k) = K.zero
    rw [DetChain.zero_mul' K, conv_zero_left h k, K.zero_add]

theorem conv_sumK_left {A : Type} (F : A → Nat → R) (h : Nat → R) (k : Nat) :
    ∀ l : List A, conv K (fun i => sumK K (fun a => F a i) l) h k = sumK K (fun a => conv K (F a) h k) l
  | [] => conv_zero_left K h k
  | a :: as => by
    show conv K (fun i => K.add (F a i) (sumK K (fun a => F a i) as)) h k = K.add (conv K (F a) h k) (sumK K (fun a => conv K (F a) h k) as)
    rw [conv_add_left K (F a) (fun i => sumK K (fun a => F a i) as) h k, conv_sumK_left F h k as]

theorem conv_sumK_right {A : Type} (c : Nat → R) (F : A → Nat → R) (k : Nat) (l : List A) :
    conv K c (fun i => sumK K (fun a => F a i) l) k = sumK K (fun a => conv K c (F a) k) l := by
  rw [PSer.conv_comm K, conv_sumK_left K F c k l]
  exact sumK_ext K _ _ (fun a => PSer.conv_comm K (F a) c k) l

theorem shn_shn (b : Nat) (f : Nat → R) : ∀ a k, Trunc.shn K a (Trunc.shn K b f) k = Trunc.shn K (b + a) f k
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | a + 1, k + 1 => shn_shn b f a k

theorem shn_delta_eq : ∀ m, Trunc.shn K m (delta K) m = K.one
  | 0 => rfl
  | m + 1 => shn_delta_eq m

theorem shn_delta_ne : ∀ m i, i ≠ m → Trunc.shn K m (delta K) i = K.zero
  | 0, 0, h => absurd rfl h
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, _ => rfl
  | m + 1, i + 1, h => shn_delta_ne m i (fun e => h (congrArg (· + 1) e))

/-- conv of two shifted deltas. -/
theorem conv_dd (a b k : Nat) : conv K (Trunc.shn K a (delta K)) (Trunc.shn K b (delta K)) k = Trunc.shn K (b + a) (delta K) k := by
  rw [Trunc.conv_shn K a _ k, shn_shn K b (delta K) a k]

end

open Inv11

/-- **E i z = [nrm z = i].** -/
theorem E_shn (i : Nat) (z : Int × Int) : E i z = Trunc.shn Z (Euc11.nrm z) (delta Z) i := by
  by_cases h : Euc11.en z = Int.ofNat i
  · have e : Euc11.nrm z = i := Int.ofNat.inj ((Euc11.nrm_cast z).trans h)
    rw [E_pos i z h, e, shn_delta_eq Z i]
  · rw [E_neg i z h, shn_delta_ne Z (Euc11.nrm z) i (fun e => h (by rw [← Euc11.nrm_cast z, e]))]

/-- **conv of level-set sums = double sum over N z + N y = k.** -/
theorem conv_level (f g : Int × Int → Int) (B : List (Int × Int)) (k : Nat) :
    conv Z (fun i => sumK Z (fun z => Z.mul (E i z) (f z)) B) (fun j => sumK Z (fun y => Z.mul (E j y) (g y)) B) k =
      sumK Z (fun z => sumK Z (fun y => Z.mul (Z.mul (f z) (g y)) (Trunc.shn Z (Euc11.nrm y + Euc11.nrm z) (delta Z) k)) B) B := by
  rw [conv_sumK_left Z (fun z i => Z.mul (E i z) (f z)) _ k B]
  refine sumK_ext Z _ _ (fun z => ?_) B
  rw [conv_ext_left Z (fun i => Z.mul (E i z) (f z)) (fun i => Z.mul (f z) (Trunc.shn Z (Euc11.nrm z) (delta Z) i)) _
      (fun i => by rw [E_shn i z]; exact Z.mul_comm _ _) k,
    conv_smul_left Z _ _ (f z) k,
    conv_sumK_right Z _ (fun y j => Z.mul (E j y) (g y)) k B, mul_sumK Z]
  refine sumK_ext Z _ _ (fun y => ?_) B
  rw [conv_ext Z _ (fun j => Z.mul (E j y) (g y)) (fun j => Z.mul (g y) (Trunc.shn Z (Euc11.nrm y) (delta Z) j))
      (fun j => by rw [E_shn j y]; exact Z.mul_comm _ _) k,
    conv_smul Z _ _ (g y) k, conv_dd Z (Euc11.nrm z) (Euc11.nrm y) k]
  lib_ring

end Conv11

#print axioms Conv11.conv_zero_left
#print axioms Conv11.conv_sumK_left
#print axioms Conv11.conv_sumK_right
#print axioms Conv11.shn_shn
#print axioms Conv11.shn_delta_eq
#print axioms Conv11.shn_delta_ne
#print axioms Conv11.conv_dd
#print axioms Conv11.E_shn
#print axioms Conv11.conv_level
