/-
  lang/Sel11B — T51 (11a weight-one factor, counting): **the α with 3 | a + b cancel** in Σ_(N α = m) (sg b − sg a).
  On a + b = 3q the map psi(a, b) = (−b − 2q, b − q) (α ↦ (ω̄/ω)·ᾱ in coordinates) keeps
  N = a² + ab + 3b², sends a + b to −(a + b), and swaps a, b mod 2; extended by the identity off 3 | a + b it is an
  involution of ℤ² (zl_neg: the box zl is symmetric), so Inv11.inv_sum gives S(T) = −S(T) = 0 for T = [3 | a + b]·D2.
    zl_neg, t3_neg, dv, dv_3q, dv_neg, t3_eq3, onP, psi, phi, phi_inv, phi_en, D2, sg_neg, D2_phi, Tp, Tp_phi, sum_Tp
  Lean 4 core only, proofs by hand (lib_int, lib_ring), no axioms.
-/
import W1.lang.Sel11A
import W1.lang.All27wF
import W1.lang.AbsTri
import W1.lib.RingTac
import W1.lib.IntRing

namespace Sel11B

open DetChain YMChain FiniteRecChain HeckeMult
open All27w (sg)
open Sel11A (t3)

abbrev Z := LibInt.intR

/-- the box zl n is symmetric under c ↦ −c. -/
theorem zl_neg (f : Int → Int) : ∀ n, sumK Z (fun c => f (-c)) (zl n) = sumK Z f (zl n)
  | 0 => rfl
  | k + 1 => by
    show sumK Z (fun c => f (-c)) (zl k ++ [Int.ofNat (k + 1), Int.negSucc k]) = sumK Z f (zl k ++ [Int.ofNat (k + 1), Int.negSucc k])
    rw [sumK_append, sumK_append, zl_neg f k]
    show Z.add (sumK Z f (zl k)) (Z.add (f (Int.negSucc k)) (Z.add (f (Int.ofNat (k + 1))) Z.zero))
      = Z.add (sumK Z f (zl k)) (Z.add (f (Int.ofNat (k + 1))) (Z.add (f (Int.negSucc k)) Z.zero))
    lib_ring

theorem neg3 (d c : Int) : delta Z (-d) (3 * c) = delta Z d (3 * (-c)) := by
  unfold delta
  by_cases h : d = 3 * (-c)
  · rw [ite_pos' _ _ (show -d = 3 * c by rw [h]; lib_int), ite_pos' _ _ h]
  · rw [ite_neg' _ _ h, ite_neg' _ _ (fun e => h (by
      calc d = -(-d) := by lib_int
        _ = -(3 * c) := by rw [e]
        _ = 3 * (-c) := by lib_int))]

theorem t3_neg (N : Nat) (d : Int) : t3 N (-d) = t3 N d :=
  (sumK_ext Z _ (fun c => delta Z d (3 * (-c))) (fun c => neg3 d c) _).trans (zl_neg (fun c => delta Z d (3 * c)) N)

/-- the quotient by 3 read off the box. -/
def dv (N : Nat) (d : Int) : Int := sumK Z (fun c => Z.mul (delta Z d (3 * c)) c) (zl N)

theorem dv_neg (N : Nat) (d : Int) : dv N (-d) = Z.neg (dv N d) := by
  calc dv N (-d) = sumK Z (fun c => Z.neg (Z.mul (delta Z d (3 * (-c))) (-c))) (zl N) :=
        sumK_ext Z _ _ (fun c => by
          rw [neg3 d c]
          show delta Z d (3 * -c) * c = -(delta Z d (3 * -c) * -c)
          lib_int) _
    _ = Z.neg (sumK Z (fun c => Z.mul (delta Z d (3 * (-c))) (-c)) (zl N)) := All27w.sumK_neg _ _
    _ = Z.neg (dv N d) := congrArg Z.neg (zl_neg (fun c => Z.mul (delta Z d (3 * c)) c) N)

theorem dv_3q (N : Nat) (q : Int) : dv N (3 * q) = Z.mul (t3 N (3 * q)) q := by
  unfold dv Sel11A.t3
  rw [sumK_mul]
  exact sumK_ext Z _ _ (fun c => by
    unfold delta
    by_cases h : 3 * q = 3 * c
    · rw [ite_pos' _ _ h]
      have e3 : 3 * (c - q) = 0 := by
        calc 3 * (c - q) = 3 * c - 3 * q := by lib_int
          _ = 0 := by rw [← h]; lib_int
      have hc : c = q := by
        calc c = (c - q) + q := by lib_int
          _ = q := by rw [All27w.three_zero _ e3]; lib_int
      rw [hc]
    · rw [ite_neg' _ _ h]; lib_ring) _

theorem one_ne : ¬ (Z.zero = Z.one) := fun e => nomatch (Int.ofNat.inj e : (0 : Nat) = 1)

theorem t3_eq3 (N : Nat) (d : Int) (h : t3 N d = Z.one) : ∃ q, d = 3 * q := by
  obtain ⟨q, r, t, hrt, hq⟩ := ColCert10.ediv 2 d
  match r, hrt, hq with
  | 0, _, hq => exact ⟨q, by rw [hq]; show (0 : Int) + 3 * q = _; lib_int⟩
  | 1, _, hq =>
    exact absurd ((Sel11A.t3_miss N d (fun c hc => Sel11A.no3' q c 1 0 1 (Nat.le_refl 1) (Nat.le_succ 1) rfl
      (by rw [← hc, hq]; show 3 * q + 1 = (1 : Int) + 3 * q + 0; lib_int))).symm.trans h) one_ne
  | 2, _, hq =>
    exact absurd ((Sel11A.t3_miss N d (fun c hc => Sel11A.no3' q c 2 0 2 (Nat.le_succ 1) (Nat.le_refl 2) rfl
      (by rw [← hc, hq]; show 3 * q + 2 = (2 : Int) + 3 * q + 0; lib_int))).symm.trans h) one_ne
  | r + 3, hrt, _ =>
    exfalso
    have h2 : r + t + 1 = 0 := Nat.succ.inj (Nat.succ.inj ((show r + t + 1 + 1 + 1 = r + 3 + t by lib_nat).trans hrt))
    nomatch h2

theorem onP (N : Nat) (z : Int × Int) (h : t3 N (z.1 + z.2) = Z.one) : ∃ q, z.1 + z.2 = 3 * q ∧ dv N (z.1 + z.2) = q := by
  obtain ⟨q, hq⟩ := t3_eq3 N _ h
  refine ⟨q, hq, ?_⟩
  rw [hq, dv_3q, ← hq, h]
  lib_ring

def psi (N : Nat) (z : Int × Int) : Int × Int := (-z.2 - 2 * dv N (z.1 + z.2), z.2 - dv N (z.1 + z.2))

def phi (N : Nat) (z : Int × Int) : Int × Int := if t3 N (z.1 + z.2) = Z.one then psi N z else z

theorem phi_on (N : Nat) (z : Int × Int) (q : Int) (h : t3 N (z.1 + z.2) = Z.one) (hd : dv N (z.1 + z.2) = q) :
    phi N z = (-z.2 - 2 * q, z.2 - q) := by
  unfold phi; rw [ite_pos' _ _ h]; unfold psi; rw [hd]

theorem phi_off (N : Nat) (z : Int × Int) (h : ¬ t3 N (z.1 + z.2) = Z.one) : phi N z = z := ite_neg' _ _ h

/-- the image of a point with 3 | a + b again has 3 | a' + b', with quotient −q. -/
theorem img (N : Nat) (z : Int × Int) (q : Int) (h : t3 N (z.1 + z.2) = Z.one) (hq : z.1 + z.2 = 3 * q) (hd : dv N (z.1 + z.2) = q) :
    t3 N ((-z.2 - 2 * q) + (z.2 - q)) = Z.one ∧ dv N ((-z.2 - 2 * q) + (z.2 - q)) = -q := by
  have hs : (-z.2 - 2 * q) + (z.2 - q) = -(z.1 + z.2) := by rw [hq]; lib_int
  rw [hs, t3_neg, dv_neg, hd]
  exact ⟨h, rfl⟩

theorem phi_inv (N : Nat) (z : Int × Int) : phi N (phi N z) = z := by
  by_cases h : t3 N (z.1 + z.2) = Z.one
  · obtain ⟨q, hq, hd⟩ := onP N z h
    rw [phi_on N z q h hd]
    obtain ⟨h', hd'⟩ := img N z q h hq hd
    rw [phi_on N (-z.2 - 2 * q, z.2 - q) (-q) h' hd']
    have hz1 : z.1 = 3 * q - z.2 := by
      calc z.1 = (z.1 + z.2) - z.2 := by lib_int
        _ = 3 * q - z.2 := by rw [hq]
    exact Prod.ext (by show -(z.2 - q) - 2 * -q = z.1; rw [hz1]; lib_int) (by show (z.2 - q) - -q = z.2; lib_int)
  · rw [phi_off N z h, phi_off N z h]

theorem phi_en (N : Nat) (z : Int × Int) : Euc11.en (phi N z) = Euc11.en z := by
  by_cases h : t3 N (z.1 + z.2) = Z.one
  · obtain ⟨q, hq, hd⟩ := onP N z h
    rw [phi_on N z q h hd]
    have hz1 : z.1 = 3 * q - z.2 := by
      calc z.1 = (z.1 + z.2) - z.2 := by lib_int
        _ = 3 * q - z.2 := by rw [hq]
    unfold Euc11.en
    show (-z.2 - 2 * q) * (-z.2 - 2 * q) + (-z.2 - 2 * q) * (z.2 - q) + 3 * ((z.2 - q) * (z.2 - q))
      = z.1 * z.1 + z.1 * z.2 + 3 * (z.2 * z.2)
    rw [hz1]; lib_int
  · rw [phi_off N z h]

/-- twice the parity difference χ_[1] − χ_[ω]:  sg b − sg a. -/
def D2 (z : Int × Int) : Int := sg z.2 - sg z.1

theorem sg_neg (x : Int) : sg (-x) = sg x := by
  unfold All27w.sg; rw [AbsTri.abs_neg]

theorem D2_phi (N : Nat) (z : Int × Int) (q : Int) (h : t3 N (z.1 + z.2) = Z.one) (hq : z.1 + z.2 = 3 * q) (hd : dv N (z.1 + z.2) = q) :
    D2 (phi N z) = -D2 z := by
  rw [phi_on N z q h hd]
  have hz1 : z.1 = (q - z.2) + 2 * q := by
    calc z.1 = (z.1 + z.2) - z.2 := by lib_int
      _ = (q - z.2) + 2 * q := by rw [hq]; lib_int
  have s1 : sg (-z.2 - 2 * q) = sg z.2 := by
    rw [show -z.2 - 2 * q = -z.2 + 2 * (-q) by lib_int, All27w.sg_even, sg_neg]
  have s2 : sg (z.2 - q) = sg (q - z.2) := by
    rw [show z.2 - q = -(q - z.2) by lib_int, sg_neg]
  have s3 : sg z.1 = sg (q - z.2) := by rw [hz1, All27w.sg_even]
  unfold D2
  show sg (z.2 - q) - sg (-z.2 - 2 * q) = -(sg z.2 - sg z.1)
  rw [s1, s2, s3]; lib_int

/-- the 3 | a + b part. -/
def Tp (N : Nat) (z : Int × Int) : Int := Z.mul (if t3 N (z.1 + z.2) = Z.one then Z.one else Z.zero) (D2 z)

theorem Tp_phi (N : Nat) (z : Int × Int) : Tp N (phi N z) = Z.neg (Tp N z) := by
  by_cases h : t3 N (z.1 + z.2) = Z.one
  · obtain ⟨q, hq, hd⟩ := onP N z h
    have hD := D2_phi N z q h hq hd
    rw [phi_on N z q h hd] at hD ⊢
    obtain ⟨h', _⟩ := img N z q h hq hd
    unfold Tp
    rw [ite_pos' _ _ h, ite_pos' _ _ h', hD]
    show 1 * -D2 z = -(1 * D2 z); lib_int
  · rw [phi_off N z h]
    unfold Tp; rw [ite_neg' _ _ h]
    show 0 * D2 z = -(0 * D2 z); lib_int

/-- **the 3 | a + b part of the level-set sum vanishes.** -/
theorem sum_Tp (m M N : Nat) (hM : 12 * m ≤ M) :
    sumK Z (fun z => Z.mul (Inv11.E m z) (Tp N z)) (box M) = Z.zero := by
  have hi := Inv11.inv_sum m M hM (phi N) (phi_inv N) (phi_en N) (Tp N)
  rw [sumK_ext Z (fun z => Z.mul (Inv11.E m z) (Tp N (phi N z))) (fun z => Z.neg (Z.mul (Inv11.E m z) (Tp N z)))
    (fun z => by rw [Tp_phi]; lib_ring), All27w.sumK_neg] at hi
  apply All27w.two_cancel
  calc 2 * sumK Z (fun z => Z.mul (Inv11.E m z) (Tp N z)) (box M)
      = sumK Z (fun z => Z.mul (Inv11.E m z) (Tp N z)) (box M) - Z.neg (sumK Z (fun z => Z.mul (Inv11.E m z) (Tp N z)) (box M)) := by
        show _ = _ - -_; lib_int
    _ = 0 := by
        rw [hi]
        show sumK Z (fun z => Z.mul (Inv11.E m z) (Tp N z)) (box M) - sumK Z (fun z => Z.mul (Inv11.E m z) (Tp N z)) (box M) = 0
        lib_int

end Sel11B

#print axioms Sel11B.zl_neg
#print axioms Sel11B.neg3
#print axioms Sel11B.t3_neg
#print axioms Sel11B.dv
#print axioms Sel11B.dv_neg
#print axioms Sel11B.dv_3q
#print axioms Sel11B.one_ne
#print axioms Sel11B.t3_eq3
#print axioms Sel11B.onP
#print axioms Sel11B.psi
#print axioms Sel11B.phi
#print axioms Sel11B.phi_on
#print axioms Sel11B.phi_off
#print axioms Sel11B.img
#print axioms Sel11B.phi_inv
#print axioms Sel11B.phi_en
#print axioms Sel11B.D2
#print axioms Sel11B.sg_neg
#print axioms Sel11B.D2_phi
#print axioms Sel11B.Tp
#print axioms Sel11B.Tp_phi
#print axioms Sel11B.sum_Tp
