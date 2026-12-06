/-
  lang/MkFF — T43, cycle 138: a finite field of the interface from a ring, its element list, Fermat and −1 ≠ 1.

  Given K without zero divisors, its q = 2(k + 1) + 1 elements listed once each, −1 ≠ 1 and x^(q−1) = 1 for x ≠ 0:
    mkFF     the FF structure: inverses x^(q−2), Euler's criterion ±1 (sq_one), squares, the hard half (GenericEuler),
             a non-residue (Fq2Inst.nonroot_gen), and the multiplicative inverse map
  Every further field (quadratic towers, cubic extensions) only has to supply its ring, its list and Fermat.

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.GenericEuler
import W1.lang.Fq2Inst
import W1.lang.Euler

namespace MkFF

open FTAChain YMChain FiniteRecChain

def mkFF {R : Type} [DecidableEq R] (K : DetChain.CRing R) (hK : DetChain.NoZD K) (els : List R)
    (comp : Complete LibInt.intR els) (k : Nat)
    (card : sumK LibInt.intR (fun _ => (1 : Int)) els = Int.ofNat (2 * (k + 1) + 1))
    (hne1 : K.neg K.one ≠ K.one) (hferm : ∀ x, x ≠ K.zero → Frobenius.pw K x (2 * (k + 1)) = K.one) :
    FinField.FF R where
  K := K
  els := els
  comp := comp
  h := k + 1
  card := card
  nozd := hK
  inv := fun x hx => ⟨Frobenius.pw K x (2 * k + 1), by
    rw [K.mul_comm]; show K.mul (Frobenius.pw K x (2 * k + 1)) x = K.one
    rw [show K.mul (Frobenius.pw K x (2 * k + 1)) x = Frobenius.pw K x (2 * (k + 1)) from rfl]
    exact hferm x hx⟩
  euler_pm := fun x hx => Euler.sq_one K hK _ (by
    rw [← HasseCM.pw_add', show k + 1 + (k + 1) = 2 * (k + 1) by lib_nat]; exact hferm x hx)
  euler_sq := fun y hy => by
    rw [Frobenius.pw_mul, ← HasseCM.pw_add', show k + 1 + (k + 1) = 2 * (k + 1) by lib_nat]; exact hferm y hy
  euler_hard := fun x hx => GenericEuler.generic_euler_hard K hK els comp (k + 1) (Nat.le_add_left 1 k) card hferm hne1 x hx
  ne_pm := hne1
  nonres := Fq2Inst.nonroot_gen K hK els comp (k + 1) card k (Nat.le.intro (k := k) (by lib_nat))
  iv := fun x => Frobenius.pw K x (2 * k + 1)
  iv_mul := fun x hx => hferm x hx
  iv_zero := HasseCM.pw_zero_succ K (2 * k)
  iv_hom := fun x y => Frobenius.pw_mul K x y (2 * k + 1)

end MkFF

#print axioms MkFF.mkFF
