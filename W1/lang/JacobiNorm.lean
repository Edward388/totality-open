/-
  lang/JacobiNorm — G2 (T43): the cubic Jacobi sum has norm p.

  p = 6n + 7, χ = chi3 w, χ̄ = chi3 w² (= χ², cb_eq), g = Σ χ(a) ζ^a, ḡ = Σ χ̄(a) ζ^a in ℤ[ω][C_p] (GroupRing, K = ℤ[ω]).
    g ⋆ g = J ḡ,  ḡ ⋆ ḡ = J̄ g,  g ⋆ ḡ = X := pζ⁰ − N,  X ⋆ X = p X                  (JacobiSum)
  so J J̄ X = (g ḡ)² = p X; at ζ⁰: (p − 1) J J̄ = (p − 1) p, hence
      jacobi_norm   J = a + bω  ⇒  a² − ab + b² = p
  (the cubic Jacobi sum is an element of norm p in ℤ[ω]: p = ππ̄ with π = J).
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.JacobiSum
import W1.lang.GroupRingFrob

namespace JacobiNorm

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius CubicChar JacobiSum GroupRing GroupRingFrob

variable (n : Nat)

def cconj (z : Int × Int) : Int × Int := (z.1 - z.2, -z.2)

theorem w2_ne (_hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : (ring (6 * n + 5 + 1)).mul w w ≠ (ring (6 * n + 5 + 1)).one := ww_ne_one n w hw1 hw3

theorem w2_3 (w : Zp (6 * n + 5 + 1)) (_hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : pw (ring (6 * n + 5 + 1)) ((ring (6 * n + 5 + 1)).mul w w) 3 = (ring (6 * n + 5 + 1)).one := by
  have h3 : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul w w) w = (ring (6 * n + 5 + 1)).one := by
    have : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one w) w) w := rfl
    rw [this, (ring (6 * n + 5 + 1)).one_mul] at hw3; exact hw3
  show (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).mul w w)) ((ring (6 * n + 5 + 1)).mul w w)) ((ring (6 * n + 5 + 1)).mul w w) = (ring (6 * n + 5 + 1)).one
  rw [show (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).mul w w)) ((ring (6 * n + 5 + 1)).mul w w)) ((ring (6 * n + 5 + 1)).mul w w) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul w w) w) ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul w w) w) by lib_ring, h3]
  lib_ring

theorem w4 (w : Zp (6 * n + 5 + 1)) (_hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul w w) ((ring (6 * n + 5 + 1)).mul w w) = w := by
  have h3 : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul w w) w = (ring (6 * n + 5 + 1)).one := by
    have : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one w) w) w := rfl
    rw [this, (ring (6 * n + 5 + 1)).one_mul] at hw3; exact hw3
  rw [show (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul w w) ((ring (6 * n + 5 + 1)).mul w w) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul w w) w) w by lib_ring, h3]; lib_ring

/-- χ² = χ_{w²}, and χ_{w²} = conj ∘ χ. -/
theorem cb_eq (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (x : Zp (6 * n + 5 + 1)) : cb n w x = chi3 n ((ring (6 * n + 5 + 1)).mul w w) x ∧ chi3 n ((ring (6 * n + 5 + 1)).mul w w) x = cconj (chi3 n w x) := by
  by_cases hx : x = (ring (6 * n + 5 + 1)).zero
  · rw [hx]; unfold cb; rw [chi3_zero, chi3_zero]; exact ⟨rfl, rfl⟩
  match exists_i n hpr w hw1 hw3 x hx with
  | ⟨i, hi, ei⟩ =>
    have v1 := val_of n hpr w hw1 hw3 x hx i hi ei
    unfold cb; rw [v1]
    have h3 : (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul w w) w = (ring (6 * n + 5 + 1)).one := by
      have : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one w) w) w := rfl
      rw [this, (ring (6 * n + 5 + 1)).one_mul] at hw3; exact hw3
    match i, hi with
    | 0, _ =>
      rw [val_of n hpr ((ring (6 * n + 5 + 1)).mul w w) (w2_ne n hpr w hw1 hw3) (w2_3 n w hw1 hw3) x hx 0 (Nat.zero_lt_succ 2) (ei.trans rfl)]; exact ⟨rfl, rfl⟩
    | 1, _ =>
      have e : pw (ring (6 * n + 5 + 1)) x (2 * n + 2) = pw (ring (6 * n + 5 + 1)) ((ring (6 * n + 5 + 1)).mul w w) 2 := by
        rw [ei]; show (ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one w = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).mul w w)) ((ring (6 * n + 5 + 1)).mul w w); rw [(ring (6 * n + 5 + 1)).one_mul, (ring (6 * n + 5 + 1)).one_mul, w4 n w hw1 hw3]
      rw [val_of n hpr ((ring (6 * n + 5 + 1)).mul w w) (w2_ne n hpr w hw1 hw3) (w2_3 n w hw1 hw3) x hx 2 (Nat.lt_succ_self 2) e]; exact ⟨rfl, rfl⟩
    | 2, _ =>
      have e : pw (ring (6 * n + 5 + 1)) x (2 * n + 2) = pw (ring (6 * n + 5 + 1)) ((ring (6 * n + 5 + 1)).mul w w) 1 := by
        rw [ei]; show (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one w) w = (ring (6 * n + 5 + 1)).mul (ring (6 * n + 5 + 1)).one ((ring (6 * n + 5 + 1)).mul w w); rw [(ring (6 * n + 5 + 1)).one_mul, (ring (6 * n + 5 + 1)).one_mul]
      rw [val_of n hpr ((ring (6 * n + 5 + 1)).mul w w) (w2_ne n hpr w hw1 hw3) (w2_3 n w hw1 hw3) x hx 1 (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) e]; exact ⟨rfl, rfl⟩
    | k + 3, hk => exact absurd hk (fun h => Nat.lt_irrefl 3 (Nat.lt_of_le_of_lt (Nat.le_add_left 3 k) h))

theorem cconj_mul (x y : Int × Int) : cconj ((Cyclo3.cyc3 LibInt.intR).mul x y) = (Cyclo3.cyc3 LibInt.intR).mul (cconj x) (cconj y) := by
  apply Prod.ext
  · show (x.1 * y.1 + -(x.2 * y.2)) - (x.1 * y.2 + x.2 * y.1 + -(x.2 * y.2)) = (x.1 - x.2) * (y.1 - y.2) + -(-x.2 * -y.2)
    lib_int
  · show -(x.1 * y.2 + x.2 * y.1 + -(x.2 * y.2)) = (x.1 - x.2) * -y.2 + -x.2 * (y.1 - y.2) + -(-x.2 * -y.2)
    lib_int

theorem cconj_sum {A : Type} (f : A → Int × Int) : ∀ l : List A, cconj (sumK (Cyclo3.cyc3 LibInt.intR) f l) = sumK (Cyclo3.cyc3 LibInt.intR) (fun a => cconj (f a)) l
  | [] => rfl
  | a :: l => by
    show cconj ((Cyclo3.cyc3 LibInt.intR).add (f a) (sumK (Cyclo3.cyc3 LibInt.intR) f l)) = (Cyclo3.cyc3 LibInt.intR).add (cconj (f a)) (sumK (Cyclo3.cyc3 LibInt.intR) (fun a => cconj (f a)) l)
    rw [← cconj_sum f l]
    apply Prod.ext
    · show ((f a).1 + (sumK (Cyclo3.cyc3 LibInt.intR) f l).1) - ((f a).2 + (sumK (Cyclo3.cyc3 LibInt.intR) f l).2) = ((f a).1 - (f a).2) + ((sumK (Cyclo3.cyc3 LibInt.intR) f l).1 - (sumK (Cyclo3.cyc3 LibInt.intR) f l).2)
      lib_int
    · show -((f a).2 + (sumK (Cyclo3.cyc3 LibInt.intR) f l).2) = -(f a).2 + -(sumK (Cyclo3.cyc3 LibInt.intR) f l).2
      lib_int

theorem J2_conj (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : J n ((ring (6 * n + 5 + 1)).mul w w) = cconj (J n w) := by
  unfold J; rw [cconj_sum]
  exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun t => by rw [cconj_mul, (cb_eq n hpr w hw1 hw3 t).2, (cb_eq n hpr w hw1 hw3 _).2]) _

theorem norm_form (a b : Int) : (Cyclo3.cyc3 LibInt.intR).mul (a, b) (cconj (a, b)) = (a * a - a * b + b * b, 0) := by
  apply Prod.ext
  · show a * (a - b) + -(b * -b) = a * a - a * b + b * b
    lib_int
  · show a * -b + b * (a - b) + -(b * -b) = 0
    lib_int

section Grp
variable {R : Type} (K : CRing R) (m : Nat)
theorem mono0_mulg (s : R) (u : V R (m + 1)) (c : Zp m) :
    gt K m (gmul K m (mono K m (ring m).zero s) u) c = K.mul s (gt K m u c) := by
  rw [gt_mul]
  have e : sumK K (fun a => K.mul (gt K m (mono K m (ring m).zero s) a) (gt K m u ((ring m).add c ((ring m).neg a)))) (GroupRing.L m)
      = sumK K (fun a => K.mul (delta K a (ring m).zero) (K.mul s (gt K m u ((ring m).add c ((ring m).neg a))))) (GroupRing.L m) :=
    sumK_ext K _ _ (fun a => by
      rw [gt_mono]
      show K.mul (K.mul s (delta K a (ring m).zero)) _ = _
      lib_ring) _
  rw [e]
  refine (pick K _ (CMInert.complete_allZ m K) (fun a => K.mul s (gt K m u ((ring m).add c ((ring m).neg a)))) (ring m).zero).trans ?_
  show K.mul s (gt K m u ((ring m).add c ((ring m).neg (ring m).zero))) = _
  rw [show (ring m).add c ((ring m).neg (ring m).zero) = c by lib_ring]
end Grp

def G1 (w : Zp (6 * n + 5 + 1)) : V (Int × Int) ((6 * n + 5 + 1) + 1) := tb (6 * n + 5 + 1) (chi3 n w)
def Nv : V (Int × Int) ((6 * n + 5 + 1) + 1) := tb (6 * n + 5 + 1) (fun _ => (Cyclo3.cyc3 LibInt.intR).one)
def Pe : Int × Int := (Int.ofNat (6 * n + 5 + 1 + 1), 0)
def Xv : V (Int × Int) ((6 * n + 5 + 1) + 1) := gadd (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) (gneg (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (Nv n))

theorem conv_eq (w : Zp (6 * n + 5 + 1)) (f : Zp (6 * n + 5 + 1) → Int × Int) (c : Zp (6 * n + 5 + 1)) :
    gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (G1 n w) (tb (6 * n + 5 + 1) f)) c = sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (f ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) (LL n) := by
  rw [gt_mul]
  exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by unfold G1; rw [gt_tb, gt_tb]) _

/-- g ⋆ g = J ḡ. -/
theorem sq1 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (G1 n w) (G1 n w) = gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n w)) (G1 n ((ring (6 * n + 5 + 1)).mul w w)) :=
  ext (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) _ _ (fun c => by
    refine (conv_eq n w (chi3 n w) c).trans ?_
    rw [mono0_mulg]
    show _ = (Cyclo3.cyc3 LibInt.intR).mul (J n w) (gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (tb (6 * n + 5 + 1) (chi3 n ((ring (6 * n + 5 + 1)).mul w w))) c)
    rw [gt_tb]
    by_cases hc : c = (ring (6 * n + 5 + 1)).zero
    · rw [hc, S_zero n hpr w hw1 hw3, chi3_zero]; exact (mul_zero (Cyclo3.cyc3 LibInt.intR) _).symm
    · rw [S_ne n hpr w hw1 hw3 c hc, (cb_eq n hpr w hw1 hw3 c).1, (Cyclo3.cyc3 LibInt.intR).mul_comm])

theorem sq2 (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (G1 n ((ring (6 * n + 5 + 1)).mul w w)) (G1 n ((ring (6 * n + 5 + 1)).mul w w)) = gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n ((ring (6 * n + 5 + 1)).mul w w))) (G1 n w) := by
  have h := sq1 n hpr ((ring (6 * n + 5 + 1)).mul w w) (w2_ne n hpr w hw1 hw3) (w2_3 n w hw1 hw3)
  rw [w4 n w hw1 hw3] at h
  exact h

theorem neg_b (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) (b : Zp (6 * n + 5 + 1)) : cb n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg b)) = cb n w b := by
  rw [show (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg b) = (ring (6 * n + 5 + 1)).mul ((ring (6 * n + 5 + 1)).neg (ring (6 * n + 5 + 1)).one) b by lib_ring, cb_mul n hpr w hw1 hw3]
  unfold cb; rw [chi3_neg1 n hpr w hw1 hw3]; lib_ring

/-- g ⋆ ḡ = pζ⁰ − N. -/
theorem gg (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (G1 n w) (G1 n ((ring (6 * n + 5 + 1)).mul w w)) = Xv n :=
  ext (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) _ _ (fun c => by
    refine (conv_eq n w (chi3 n ((ring (6 * n + 5 + 1)).mul w w)) c).trans ?_
    have e1 : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n ((ring (6 * n + 5 + 1)).mul w w) ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) (LL n)
        = sumK (Cyclo3.cyc3 LibInt.intR) (fun b => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).add c b)) (cb n w b)) (LL n) := by
      refine (GroupRing.shift (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w a) (chi3 n ((ring (6 * n + 5 + 1)).mul w w) ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) c).symm.trans ?_
      exact sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun b => by
        show (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).add b c)) (chi3 n ((ring (6 * n + 5 + 1)).mul w w) ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add b c)))) = _
        rw [← (cb_eq n hpr w hw1 hw3 _).1, show (ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg ((ring (6 * n + 5 + 1)).add b c)) = (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero ((ring (6 * n + 5 + 1)).neg b) by lib_ring, neg_b n hpr w hw1 hw3,
          (ring (6 * n + 5 + 1)).add_comm b c]) _
    rw [e1]
    unfold Xv gadd gneg Nv
    rw [gt_tb, gt_mono, gt_tb]
    by_cases hc : c = (ring (6 * n + 5 + 1)).zero
    · rw [hc, show (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero = fun b => (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero b from rfl]
      have e2 : sumK (Cyclo3.cyc3 LibInt.intR) (fun b => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w ((ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero b)) (cb n w b)) (LL n) = sumK (Cyclo3.cyc3 LibInt.intR) (fun b => (Cyclo3.cyc3 LibInt.intR).mul (chi3 n w b) (cb n w b)) (LL n) :=
        sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun b => by rw [(ring (6 * n + 5 + 1)).zero_add]) _
      rw [e2, D_zero n hpr w hw1 hw3]
      unfold delta; rw [ite_pos' _ _ rfl, (Cyclo3.cyc3 LibInt.intR).mul_comm, (Cyclo3.cyc3 LibInt.intR).one_mul]
      unfold Pe
      exact Prod.ext (by show Int.ofNat (6 * n + 5 + 1 + 1) - 1 = Int.ofNat (6 * n + 5 + 1 + 1) + -1; rfl) (by show (0 : Int) = 0 + -0; rfl)
    · rw [D_ne n hpr w hw1 hw3 c hc]
      unfold delta; rw [ite_neg' _ _ hc]
      rw [gt_tb]
      lib_ring)

theorem NN : gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (Nv n) (Nv n) = gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) (Nv n) :=
  ext (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) _ _ (fun c => by
    rw [gt_mul, mono0_mulg]
    unfold Nv
    rw [gt_tb]
    have e : sumK (Cyclo3.cyc3 LibInt.intR) (fun a => (Cyclo3.cyc3 LibInt.intR).mul (gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (tb (6 * n + 5 + 1) (fun _ => (Cyclo3.cyc3 LibInt.intR).one)) a) (gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (tb (6 * n + 5 + 1) (fun _ => (Cyclo3.cyc3 LibInt.intR).one)) ((ring (6 * n + 5 + 1)).add c ((ring (6 * n + 5 + 1)).neg a)))) (GroupRing.L (6 * n + 5 + 1))
        = sumK (Cyclo3.cyc3 LibInt.intR) (fun _ => (Cyclo3.cyc3 LibInt.intR).one) (CMInert.allZ (6 * n + 5 + 1) ((6 * n + 5 + 1) + 1)) :=
      sumK_ext (Cyclo3.cyc3 LibInt.intR) _ _ (fun a => by rw [gt_tb, gt_tb]; exact (Cyclo3.cyc3 LibInt.intR).one_mul _) _
    rw [e, sum_one, (Cyclo3.cyc3 LibInt.intR).mul_comm, (Cyclo3.cyc3 LibInt.intR).one_mul]
    rfl)

theorem XX : gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (Xv n) (Xv n) = gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) (Xv n) := by
  have hN := NN n
  have hc := gm_comm (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (Nv n) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n))
  show (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).add (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).neg (Nv n))) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).add (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).neg (Nv n)))
    = (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).add (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).neg (Nv n)))
  have hN' : (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (Nv n) (Nv n) = (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) (Nv n) := hN
  rw [show (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).add (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).neg (Nv n))) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).add (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).neg (Nv n)))
      = (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).add ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).add (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).neg (Nv n))))
          ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).add ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).neg ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) (Nv n))) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (Nv n) (Nv n))) by lib_ring, hN']
  lib_ring

theorem int_cancel (u v : Int) (k : Nat) (h : u * Int.ofNat (k + 1) = v * Int.ofNat (k + 1)) : u = v := by
  have h0 : (u - v) * Int.ofNat (k + 1) = 0 := by rw [show (u - v) * Int.ofNat (k + 1) = u * Int.ofNat (k + 1) - v * Int.ofNat (k + 1) by lib_int, h]; lib_int
  cases LibInt.int_noZD _ _ h0 with
  | inl h1 => calc u = (u - v) + v := by lib_int
      _ = 0 + v := by rw [h1]; rfl
      _ = v := by lib_int
  | inr h1 => exact absurd (Int.ofNat.inj h1) (fun e => Nat.noConfusion e)

/-- **N(J) = p**: the cubic Jacobi sum J = a + bω has a² − ab + b² = p. -/
theorem jacobi_norm (hpr : ∀ d, Dv d (6 * n + 5 + 1 + 1) → d = 1 ∨ d = 6 * n + 5 + 1 + 1) (w : Zp (6 * n + 5 + 1)) (hw1 : w ≠ (ring (6 * n + 5 + 1)).one) (hw3 : pw (ring (6 * n + 5 + 1)) w 3 = (ring (6 * n + 5 + 1)).one) : (J n w).1 * (J n w).1 - (J n w).1 * (J n w).2 + (J n w).2 * (J n w).2 = Int.ofNat (6 * n + 5 + 1 + 1) := by
  have h1 := sq1 n hpr w hw1 hw3
  have h2 := sq2 n hpr w hw1 hw3
  have h3 := gg n hpr w hw1 hw3
  have key : gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero ((Cyclo3.cyc3 LibInt.intR).mul (J n w) (J n ((ring (6 * n + 5 + 1)).mul w w)))) (Xv n) = gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (Pe n)) (Xv n) := by
    rw [← XX n, ← h3]
    have hm : gmul (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n w)) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n ((ring (6 * n + 5 + 1)).mul w w))) = mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero ((Cyclo3.cyc3 LibInt.intR).mul (J n w) (J n ((ring (6 * n + 5 + 1)).mul w w))) := by
      rw [mono_mul, show (ring (6 * n + 5 + 1)).add (ring (6 * n + 5 + 1)).zero (ring (6 * n + 5 + 1)).zero = (ring (6 * n + 5 + 1)).zero by lib_ring]
    rw [← hm]
    show (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n w)) (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n ((ring (6 * n + 5 + 1)).mul w w)))) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (G1 n w) (G1 n ((ring (6 * n + 5 + 1)).mul w w)))
      = (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (G1 n w) (G1 n ((ring (6 * n + 5 + 1)).mul w w))) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (G1 n w) (G1 n ((ring (6 * n + 5 + 1)).mul w w)))
    have h1' : (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (G1 n w) (G1 n w) = (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n w)) (G1 n ((ring (6 * n + 5 + 1)).mul w w)) := h1
    have h2' : (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (G1 n ((ring (6 * n + 5 + 1)).mul w w)) (G1 n ((ring (6 * n + 5 + 1)).mul w w)) = (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (mono (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (ring (6 * n + 5 + 1)).zero (J n ((ring (6 * n + 5 + 1)).mul w w))) (G1 n w) := h2
    rw [show (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (G1 n w) (G1 n ((ring (6 * n + 5 + 1)).mul w w))) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (G1 n w) (G1 n ((ring (6 * n + 5 + 1)).mul w w)))
        = (gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (G1 n w) (G1 n w)) ((gring (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1)).mul (G1 n ((ring (6 * n + 5 + 1)).mul w w)) (G1 n ((ring (6 * n + 5 + 1)).mul w w))) by lib_ring, h1', h2']
    lib_ring
  have k0 := congrArg (fun u => gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) u (ring (6 * n + 5 + 1)).zero) key
  have k1 : (Cyclo3.cyc3 LibInt.intR).mul ((Cyclo3.cyc3 LibInt.intR).mul (J n w) (J n ((ring (6 * n + 5 + 1)).mul w w))) (gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (Xv n) (ring (6 * n + 5 + 1)).zero) = (Cyclo3.cyc3 LibInt.intR).mul (Pe n) (gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (Xv n) (ring (6 * n + 5 + 1)).zero) := by
    have := k0
    rw [mono0_mulg, mono0_mulg] at this
    exact this
  have hX0 : gt (Cyclo3.cyc3 LibInt.intR) (6 * n + 5 + 1) (Xv n) (ring (6 * n + 5 + 1)).zero = (Int.ofNat (6 * n + 5 + 1), 0) := by
    unfold Xv gadd gneg Nv
    rw [gt_tb, gt_mono, gt_tb]
    unfold delta; rw [ite_pos' _ _ rfl, (Cyclo3.cyc3 LibInt.intR).mul_comm, (Cyclo3.cyc3 LibInt.intR).one_mul]
    unfold Pe
    exact Prod.ext (by show Int.ofNat (6 * n + 5 + 1) + 1 + -1 = Int.ofNat (6 * n + 5 + 1); lib_int) (by show (0 : Int) + -0 = 0; rfl)
  have hN : (Cyclo3.cyc3 LibInt.intR).mul (J n w) (J n ((ring (6 * n + 5 + 1)).mul w w)) = ((J n w).1 * (J n w).1 - (J n w).1 * (J n w).2 + (J n w).2 * (J n w).2, 0) := by
    rw [J2_conj n hpr w hw1 hw3]
    apply Prod.ext
    · show (J n w).1 * ((J n w).1 - (J n w).2) + -((J n w).2 * -(J n w).2) = (J n w).1 * (J n w).1 - (J n w).1 * (J n w).2 + (J n w).2 * (J n w).2
      lib_int
    · show (J n w).1 * -(J n w).2 + (J n w).2 * ((J n w).1 - (J n w).2) + -((J n w).2 * -(J n w).2) = 0
      lib_int
  rw [hX0, hN] at k1
  have k2 := congrArg Prod.fst k1
  change _ * Int.ofNat (6 * n + 5 + 1) + -(0 * 0) = Int.ofNat (6 * n + 5 + 1 + 1) * Int.ofNat (6 * n + 5 + 1) + -(0 * 0) at k2
  apply int_cancel _ _ (6 * n + 5)
  rw [show ((J n w).1 * (J n w).1 - (J n w).1 * (J n w).2 + (J n w).2 * (J n w).2) * Int.ofNat (6 * n + 5 + 1)
      = ((J n w).1 * (J n w).1 - (J n w).1 * (J n w).2 + (J n w).2 * (J n w).2) * Int.ofNat (6 * n + 5 + 1) + -(0 * 0) by lib_int, k2]
  lib_int

end JacobiNorm

#print axioms JacobiNorm.cconj
#print axioms JacobiNorm.w2_ne
#print axioms JacobiNorm.w2_3
#print axioms JacobiNorm.w4
#print axioms JacobiNorm.cb_eq
#print axioms JacobiNorm.cconj_mul
#print axioms JacobiNorm.cconj_sum
#print axioms JacobiNorm.J2_conj
#print axioms JacobiNorm.norm_form
#print axioms JacobiNorm.mono0_mulg
#print axioms JacobiNorm.conv_eq
#print axioms JacobiNorm.sq1
#print axioms JacobiNorm.sq2
#print axioms JacobiNorm.neg_b
#print axioms JacobiNorm.gg
#print axioms JacobiNorm.NN
#print axioms JacobiNorm.XX
#print axioms JacobiNorm.int_cancel
#print axioms JacobiNorm.jacobi_norm
