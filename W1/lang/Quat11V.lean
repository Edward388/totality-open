/-
  lang/Quat11V — T51 / G4 (b2), step (E1a-2c2): **re Φ through the three classes**. For x = α + βj ∈ Λ = O + Oj put
    I1 x = [α + β̄ ≡ 0 (mod 2)]   (x ∈ Λ₁ = (1 + j)Λ)
    Iw x = [β ≡ θ ᾱ (mod 2)]       (x ∈ Λ_ω)
    Iw2 x = [β ≡ θ² ᾱ (mod 2)]     (x ∈ Λ_ω²)
  (all three contain 2Λ). If N α + N β is even (α, β both odd or both even):
    re_cls    re(χ(α)χ(β)) = 2 I1 − Iw − Iw2
  so Σ_(N x = 2n) re Φ(x) = 2 #(Λ₁, 2n) − #(Λ_ω, 2n) − #(Λ_ω², 2n).
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.Quat11R

namespace Quat11V

open All27w (sg)
open Chi11 (w11 tbl sg_pm)
open Quat11R (re)

def I1 (a b : Int × Int) : Int := if sg (a.1 + (b.1 + b.2)) = 1 ∧ sg (a.2 + -b.2) = 1 then 1 else 0
def Iw (a b : Int × Int) : Int := if sg (b.1 + a.2) = 1 ∧ sg (b.2 + a.1) = 1 then 1 else 0
def Iw2 (a b : Int × Int) : Int := if sg (b.1 + a.1) = 1 ∧ sg (b.2 + (a.1 + a.2)) = 1 then 1 else 0

def J1 (u v s t : Int) : Int := if u * (s * t) = 1 ∧ v * t = 1 then 1 else 0
def Jw (u v s t : Int) : Int := if s * v = 1 ∧ t * u = 1 then 1 else 0
def Jw2 (u v s t : Int) : Int := if s * u = 1 ∧ t * (u * v) = 1 then 1 else 0

theorem tbl_cls (u v s t : Int) (hu : u = 1 ∨ u = -1) (hv : v = 1 ∨ v = -1) (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1)
    (hp : (u = 1 ∧ v = 1) ↔ (s = 1 ∧ t = 1)) :
    re ((Cyclo3.cyc3 LibInt.intR).mul (tbl u v) (tbl s t)) = 2 * J1 u v s t - Jw u v s t - Jw2 u v s t := by
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    first
    | rfl
    | exact absurd (hp.1 ⟨rfl, rfl⟩).1 Chi11.mne
    | exact absurd (hp.1 ⟨rfl, rfl⟩).2 Chi11.mne
    | exact absurd (hp.2 ⟨rfl, rfl⟩).1 Chi11.mne
    | exact absurd (hp.2 ⟨rfl, rfl⟩).2 Chi11.mne

theorem I1_eq (a b : Int × Int) : I1 a b = J1 (sg a.1) (sg a.2) (sg b.1) (sg b.2) := by
  unfold I1 J1
  rw [Theta11A.sg_add, Theta11A.sg_add, Theta11A.sg_add, Sel11B.sg_neg]

theorem Iw_eq (a b : Int × Int) : Iw a b = Jw (sg a.1) (sg a.2) (sg b.1) (sg b.2) := by
  unfold Iw Jw
  rw [Theta11A.sg_add, Theta11A.sg_add]

theorem Iw2_eq (a b : Int × Int) : Iw2 a b = Jw2 (sg a.1) (sg a.2) (sg b.1) (sg b.2) := by
  unfold Iw2 Jw2
  rw [Theta11A.sg_add, Theta11A.sg_add, Theta11A.sg_add]

/-- **re(χ(α)χ(β)) = 2 I1 − Iw − Iw2** when α, β have the same parity class. -/
theorem re_cls (a b : Int × Int) (hp : (sg a.1 = 1 ∧ sg a.2 = 1) ↔ (sg b.1 = 1 ∧ sg b.2 = 1)) :
    re ((Cyclo3.cyc3 LibInt.intR).mul (w11 a) (w11 b)) = 2 * I1 a b - Iw a b - Iw2 a b := by
  rw [I1_eq, Iw_eq, Iw2_eq]
  exact tbl_cls _ _ _ _ (sg_pm a.1) (sg_pm a.2) (sg_pm b.1) (sg_pm b.2) hp

end Quat11V

#print axioms Quat11V.I1
#print axioms Quat11V.Iw
#print axioms Quat11V.Iw2
#print axioms Quat11V.J1
#print axioms Quat11V.Jw
#print axioms Quat11V.Jw2
#print axioms Quat11V.tbl_cls
#print axioms Quat11V.I1_eq
#print axioms Quat11V.Iw_eq
#print axioms Quat11V.Iw2_eq
#print axioms Quat11V.re_cls
