/-
  lang/BijCount — T51 / G4 (b2), counting tool for (E1b-T2): **two sums over 4-dimensional boxes agree under a partial
  bijection**. With P4 = (ℤ × ℤ) × (ℤ × ℤ), box4 n = box n × box n (HeckeMult.box), inB n z = all four |zᵢ| ≤ n:
    sumK_pairsG, delta_pairG   sums over a product list, δ on pairs
    count_box4, pick_box4      Σ_(x ∈ box4 n) δ(x, z) = 1 and Σ δ(x, z) F x = F z for z ∈ inB n
    bij_count                  if P x ≠ 0 ⇒ ψ x ∈ inB B', φ(ψ x) = x, Q(ψ x) = P x and
                               Q v ≠ 0 ⇒ φ v ∈ inB B,  ψ(φ v) = v, P(φ v) = Q v, then Σ_(box4 B) P = Σ_(box4 B') Q
  (the pattern of Inv11.inv_sum with two maps instead of one involution: termwise δ(v, ψx)P x = δ(x, φv)Q v, then swap).
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import W1.lang.Inv11
import W1.lib.RingTac

namespace BijCount

open DetChain YMChain FiniteRecChain HeckeMult

abbrev ZZ := LibInt.intR
abbrev P4 := (Int × Int) × (Int × Int)

def pairsG {A B : Type} : List A → List B → List (A × B)
  | [], _ => []
  | a :: as, bs => bs.map (fun b => (a, b)) ++ pairsG as bs

theorem sumK_pairsG {A B : Type} (f : A × B → Int) (bs : List B) : ∀ as : List A,
    sumK ZZ f (pairsG as bs) = sumK ZZ (fun a => sumK ZZ (fun b => f (a, b)) bs) as
  | [] => rfl
  | a :: as => by
    show sumK ZZ f (bs.map (fun b => (a, b)) ++ pairsG as bs) = ZZ.add _ _
    rw [sumK_append, sumK_map, sumK_pairsG f bs as]

theorem delta_pairG {A B : Type} [DecidableEq A] [DecidableEq B] (x y : A × B) :
    delta ZZ x y = ZZ.mul (delta ZZ x.1 y.1) (delta ZZ x.2 y.2) := by
  unfold delta
  by_cases h1 : x.1 = y.1
  · by_cases h2 : x.2 = y.2
    · rw [ite_pos' _ _ (Prod.ext h1 h2), ite_pos' _ _ h1, ite_pos' _ _ h2]; lib_ring
    · rw [ite_neg' _ _ (fun e => h2 (congrArg Prod.snd e)), ite_pos' _ _ h1, ite_neg' _ _ h2]; lib_ring
  · rw [ite_neg' _ _ (fun e => h1 (congrArg Prod.fst e)), ite_neg' _ _ h1]; lib_ring

def box4 (n : Nat) : List P4 := pairsG (box n) (box n)

abbrev inB (n : Nat) (z : P4) : Prop :=
  Int.natAbs z.1.1 ≤ n ∧ Int.natAbs z.1.2 ≤ n ∧ Int.natAbs z.2.1 ≤ n ∧ Int.natAbs z.2.2 ≤ n

theorem count_box4 (z : P4) (n : Nat) (h : inB n z) : sumK ZZ (fun x => delta ZZ x z) (box4 n) = ZZ.one := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold box4; rw [sumK_pairsG]
  have e : sumK ZZ (fun a => sumK ZZ (fun b => delta ZZ (a, b) z) (box n)) (box n)
      = sumK ZZ (fun a => ZZ.mul (delta ZZ a z.1) (sumK ZZ (fun b => delta ZZ b z.2) (box n))) (box n) :=
    sumK_ext ZZ _ _ (fun a => by rw [mul_sumK]; exact sumK_ext ZZ _ _ (fun b => delta_pairG (a, b) z) _) _
  rw [e, sumK_ext ZZ _ _ (fun a => by rw [count_box ZZ z.2 n h3 h4]), ← sumK_mul, count_box ZZ z.1 n h1 h2]; lib_ring

theorem pick_box4 (F : P4 → Int) (z : P4) (n : Nat) (h : inB n z) :
    sumK ZZ (fun x => ZZ.mul (delta ZZ x z) (F x)) (box4 n) = F z := by
  rw [delta_sum, count_box4 z n h, ZZ.one_mul]

theorem zsumZ {A : Type} (f : A → Int) (h : ∀ a, f a = ZZ.zero) (l : List A) : sumK ZZ f l = ZZ.zero :=
  Inv11.zsum f h l

theorem d_eq (v w : P4) (h : v = w) : delta ZZ v w = ZZ.one := by unfold delta; exact ite_pos' _ _ h
theorem d_ne (v w : P4) (h : ¬ v = w) : delta ZZ v w = ZZ.zero := by unfold delta; exact ite_neg' _ _ h

/-- **partial-bijection counting on 4-dimensional boxes.** -/
theorem bij_count (B B' : Nat) (P Q : P4 → Int) (ψ φ : P4 → P4)
    (h1 : ∀ x, P x ≠ ZZ.zero → inB B' (ψ x) ∧ φ (ψ x) = x ∧ Q (ψ x) = P x)
    (h2 : ∀ v, Q v ≠ ZZ.zero → inB B (φ v) ∧ ψ (φ v) = v ∧ P (φ v) = Q v) :
    sumK ZZ P (box4 B) = sumK ZZ Q (box4 B') := by
  have term : ∀ x v, ZZ.mul (delta ZZ v (ψ x)) (P x) = ZZ.mul (delta ZZ x (φ v)) (Q v) := fun x v => by
    by_cases hp : P x = ZZ.zero
    · by_cases hq : Q v = ZZ.zero
      · rw [hp, hq]; lib_ring
      · have hx : ¬ x = φ v := fun e => hq (by rw [← (h2 v hq).2.2, ← e]; exact hp)
        rw [d_ne x (φ v) hx, hp]; lib_ring
    · obtain ⟨_, hφψ, hQ⟩ := h1 x hp
      by_cases hv : v = ψ x
      · rw [d_eq v (ψ x) hv, d_eq x (φ v) (by rw [hv, hφψ]), hv, hQ]
      · rw [d_ne v (ψ x) hv]
        by_cases hq : Q v = ZZ.zero
        · rw [hq]; lib_ring
        · have hx : ¬ x = φ v := fun e => hv (by rw [e, (h2 v hq).2.1])
          rw [d_ne x (φ v) hx]; lib_ring
  have L : ∀ x, P x = sumK ZZ (fun v => ZZ.mul (delta ZZ v (ψ x)) (P x)) (box4 B') := fun x => by
    by_cases hp : P x = ZZ.zero
    · rw [hp]
      exact (zsumZ (fun v => ZZ.mul (delta ZZ v (ψ x)) ZZ.zero) (fun v => by lib_ring) (box4 B')).symm
    · exact (pick_box4 (fun _ => P x) (ψ x) B' (h1 x hp).1).symm
  have R : ∀ v, Q v = sumK ZZ (fun x => ZZ.mul (delta ZZ x (φ v)) (Q v)) (box4 B) := fun v => by
    by_cases hq : Q v = ZZ.zero
    · rw [hq]
      exact (zsumZ (fun x => ZZ.mul (delta ZZ x (φ v)) ZZ.zero) (fun x => by lib_ring) (box4 B)).symm
    · exact (pick_box4 (fun _ => Q v) (φ v) B (h2 v hq).1).symm
  calc sumK ZZ P (box4 B)
      = sumK ZZ (fun x => sumK ZZ (fun v => ZZ.mul (delta ZZ v (ψ x)) (P x)) (box4 B')) (box4 B) := sumK_ext ZZ _ _ L _
    _ = sumK ZZ (fun x => sumK ZZ (fun v => ZZ.mul (delta ZZ x (φ v)) (Q v)) (box4 B')) (box4 B) :=
        sumK_ext ZZ _ _ (fun x => sumK_ext ZZ _ _ (fun v => term x v) _) _
    _ = sumK ZZ (fun v => sumK ZZ (fun x => ZZ.mul (delta ZZ x (φ v)) (Q v)) (box4 B)) (box4 B') :=
        sumK_swap ZZ (fun x v => ZZ.mul (delta ZZ x (φ v)) (Q v)) (box4 B') (box4 B)
    _ = sumK ZZ Q (box4 B') := (sumK_ext ZZ _ _ R _).symm

end BijCount

#print axioms BijCount.pairsG
#print axioms BijCount.sumK_pairsG
#print axioms BijCount.delta_pairG
#print axioms BijCount.box4
#print axioms BijCount.inB
#print axioms BijCount.count_box4
#print axioms BijCount.pick_box4
#print axioms BijCount.zsumZ
#print axioms BijCount.d_eq
#print axioms BijCount.d_ne
#print axioms BijCount.bij_count
