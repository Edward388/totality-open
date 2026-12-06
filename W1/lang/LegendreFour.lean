/-
  lang/LegendreFour — T43, cycle 354: #E_λ(𝔽_p) ≡ 0 (mod 4) for the Legendre curves, by an involution and an ordering.

  p = 2m + 3, λ ≠ 0, 1, g(x) = x(x − 1)(x − λ), a(λ) = Σ_x χ(g x), F(x) = χ(g x)² + χ(g x) ∈ {0, 2}.
    sig_inv       σ(x) = λ/x is an involution of 𝔽_p (σ(0) = 0)
    F_sig         F(σx) = F(x)                                       (g(λ/x) = λ² g(x)/x⁴)
    split3        Σ_x H(x) = Σ_x H(x)[x < σx] + Σ_x H(x)[σx < x] + Σ_x H(x)[σx = x]   (order on the representatives)
    swap_half     Σ_x F(x)[σx < x] = Σ_x F(x)[x < σx]                (reindex by σ)
    fixed_pts     σx = x ⟺ x = 0 or x² = λ
    legendre_four p + 1 + a(λ) = 4k                                  (#E_λ ≡ 0 mod 4: the rational 2-torsion has order 4)
  The pairing argument (orbits of a fixed-point-free involution) is written as sum identities, without finite sets.
  Lean 4 core only, proofs by hand (lib_ring, lib_int), no axioms.
-/
import W1.lang.LegendreMoment

namespace LegendreFour

open FTAChain ZMod YMChain FiniteRecChain QChar ConicSum Jacobsthal QuadTwist JacobMoment PencilMoment PencilClosed LegendreMoment
open FiniteRecChain (ite_pos' ite_neg')

variable (m : Nat)

def sig (l x : Zp (2 * m + 1 + 1)) : Zp (2 * m + 1 + 1) := (ring (2 * m + 1 + 1)).mul l (iv m x)

theorem sig_inv (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (l x : Zp (2 * m + 1 + 1)) (hl : l ≠ (ring (2 * m + 1 + 1)).zero) : sig m l (sig m l x) = x := by
  unfold sig
  rw [inv_mul, inv_inv m hpr]
  calc (ring (2 * m + 1 + 1)).mul l ((ring (2 * m + 1 + 1)).mul (iv m l) x) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m l) l) x := by lib_ring
    _ = x := by rw [iv_mul_self m hpr l hl]; lib_ring

def ltI (a b : Zp (2 * m + 1 + 1)) : Int := if a.val < b.val then 1 else 0

theorem trich (a b : Zp (2 * m + 1 + 1)) : ltI m a b + ltI m b a + delta LibInt.intR b a = 1 := by
  unfold ltI
  cases Nat.lt_or_ge a.val b.val with
  | inl h =>
    rw [ite_pos' _ _ h, ite_neg' _ _ (fun h' => Nat.lt_asymm h h'), delta_zero m _ _ (fun e => Nat.lt_irrefl a.val (by rw [e] at h; exact h))]
    rfl
  | inr h =>
    cases Nat.lt_or_ge b.val a.val with
    | inl h' =>
      rw [ite_neg' _ _ (fun h'' => Nat.lt_asymm h' h''), ite_pos' _ _ h', delta_zero m _ _ (fun e => Nat.lt_irrefl a.val (by rw [e] at h'; exact h'))]
      rfl
    | inr h' =>
      have e : b = a := Subtype.ext (Nat.le_antisymm h h')
      rw [ite_neg' _ _ (fun h'' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h'' h')), ite_neg' _ _ (fun h'' => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h'' h)),
        delta_one m _ _ e]
      rfl

theorem split3 (sg : Zp (2 * m + 1 + 1) → Zp (2 * m + 1 + 1)) (H : Zp (2 * m + 1 + 1) → Int) :
    sumK LibInt.intR H (L m) = sumK LibInt.intR (fun x => H x * ltI m x (sg x)) (L m) + sumK LibInt.intR (fun x => H x * ltI m (sg x) x) (L m)
      + sumK LibInt.intR (fun x => H x * delta LibInt.intR (sg x) x) (L m) := by
  rw [← QuadDiagonal.sI_add, ← QuadDiagonal.sI_add]
  exact sumK_ext LibInt.intR _ _ (fun x => by
    have t := trich m x (sg x)
    calc H x = H x * (ltI m x (sg x) + ltI m (sg x) x + delta LibInt.intR (sg x) x) := by rw [t]; generalize H x = h; lib_int
      _ = _ := by generalize H x = h; generalize ltI m x (sg x) = u; generalize ltI m (sg x) x = v; generalize delta LibInt.intR (sg x) x = d; lib_int) _

theorem swap_half (sg : Zp (2 * m + 1 + 1) → Zp (2 * m + 1 + 1)) (hs : ∀ x, sg (sg x) = x) (H : Zp (2 * m + 1 + 1) → Int) (hH : ∀ x, H (sg x) = H x) :
    sumK LibInt.intR (fun x => H x * ltI m (sg x) x) (L m) = sumK LibInt.intR (fun x => H x * ltI m x (sg x)) (L m) := by
  refine (FiniteRecChain.reindex LibInt.intR (L m) (QuadDiagonal.hcomp m) sg sg hs hs (fun x => H x * ltI m (sg x) x)).symm.trans ?_
  exact sumK_ext LibInt.intR _ _ (fun x => by show H (sg x) * ltI m (sg (sg x)) (sg x) = H x * ltI m x (sg x); rw [hs, hH]) _

theorem g_sig (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (l x : Zp (2 * m + 1 + 1)) (hx : x ≠ (ring (2 * m + 1 + 1)).zero) :
    (ring (2 * m + 1 + 1)).mul (f m (sig m l x)) ((ring (2 * m + 1 + 1)).add (sig m l x) ((ring (2 * m + 1 + 1)).neg l)) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l l) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (f m x) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg l))) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x)) ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x)))) := by
  have e : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x hx
  unfold sig f
  symm
  calc _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l l) ((ring (2 * m + 1 + 1)).mul (iv m x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (iv m x) x) ((ring (2 * m + 1 + 1)).neg (iv m x))) ((ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).mul (iv m x) x) ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul l (iv m x))))))) ((ring (2 * m + 1 + 1)).mul (iv m x) x) := by lib_ring
    _ = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l l) ((ring (2 * m + 1 + 1)).mul (iv m x) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg (iv m x))) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).one ((ring (2 * m + 1 + 1)).neg ((ring (2 * m + 1 + 1)).mul l (iv m x))))))) (ring (2 * m + 1 + 1)).one := by rw [e]
    _ = _ := by lib_ring

/-- F(x) = χ(g x)² + χ(g x). -/
def F (l x : Zp (2 * m + 1 + 1)) : Int := chi m ((ring (2 * m + 1 + 1)).mul (f m x) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg l))) * chi m ((ring (2 * m + 1 + 1)).mul (f m x) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg l))) + chi m ((ring (2 * m + 1 + 1)).mul (f m x) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg l)))

theorem F_sig (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (l x : Zp (2 * m + 1 + 1)) (hl : l ≠ (ring (2 * m + 1 + 1)).zero) : F m l (sig m l x) = F m l x := by
  by_cases hx : x = (ring (2 * m + 1 + 1)).zero
  · rw [hx, show sig m l (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero by unfold sig; rw [show iv m (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero from iv_zero m]; lib_ring]
  · have hix := iv_nz m hpr x hx
    have hc : chi m ((ring (2 * m + 1 + 1)).mul (f m (sig m l x)) ((ring (2 * m + 1 + 1)).add (sig m l x) ((ring (2 * m + 1 + 1)).neg l))) = chi m ((ring (2 * m + 1 + 1)).mul (f m x) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg l))) := by
      rw [g_sig m hpr l x hx, chi_mul m hpr ((ring (2 * m + 1 + 1)).mul l l), chi_mul m hpr ((ring (2 * m + 1 + 1)).mul (f m x) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg l))), chi_mul m hpr ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x)) ((ring (2 * m + 1 + 1)).mul (iv m x) (iv m x)),
        chi_sq m hpr _ hl, chi_sq m hpr _ hix]
      generalize chi m ((ring (2 * m + 1 + 1)).mul (f m x) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg l))) = t; lib_int
    unfold F; rw [hc]

theorem fixed_delta (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (l x : Zp (2 * m + 1 + 1)) (hl : l ≠ (ring (2 * m + 1 + 1)).zero) :
    delta LibInt.intR (sig m l x) x = delta LibInt.intR x (ring (2 * m + 1 + 1)).zero + delta LibInt.intR ((ring (2 * m + 1 + 1)).mul x x) l := by
  by_cases hx : x = (ring (2 * m + 1 + 1)).zero
  · rw [hx, show sig m l (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero by unfold sig; rw [show iv m (ring (2 * m + 1 + 1)).zero = (ring (2 * m + 1 + 1)).zero from iv_zero m]; lib_ring,
      delta_one m _ _ rfl, delta_zero m _ _ (fun e => hl (by rw [← e]; lib_ring))]; rfl
  · have e : (ring (2 * m + 1 + 1)).mul (iv m x) x = (ring (2 * m + 1 + 1)).one := iv_mul_self m hpr x hx
    rw [delta_zero m _ _ hx]
    by_cases h : (ring (2 * m + 1 + 1)).mul x x = l
    · rw [delta_one m _ _ h, delta_one m _ _ (by
        unfold sig; rw [← h]
        calc (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul x x) (iv m x) = (ring (2 * m + 1 + 1)).mul x ((ring (2 * m + 1 + 1)).mul (iv m x) x) := by lib_ring
          _ = x := by rw [e]; lib_ring)]; rfl
    · rw [delta_zero m _ _ h, delta_zero m _ _ (fun e' => h (by
        unfold sig at e'
        calc (ring (2 * m + 1 + 1)).mul x x = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul l (iv m x)) x := by rw [e']
          _ = (ring (2 * m + 1 + 1)).mul l ((ring (2 * m + 1 + 1)).mul (iv m x) x) := by lib_ring
          _ = l := by rw [e]; lib_ring))]; rfl

theorem F_zero (l : Zp (2 * m + 1 + 1)) : F m l (ring (2 * m + 1 + 1)).zero = 0 := by
  unfold F; rw [show (ring (2 * m + 1 + 1)).mul (f m (ring (2 * m + 1 + 1)).zero) ((ring (2 * m + 1 + 1)).add (ring (2 * m + 1 + 1)).zero ((ring (2 * m + 1 + 1)).neg l)) = (ring (2 * m + 1 + 1)).zero by unfold f; lib_ring, chi_zero]; rfl

theorem F_even (x l : Zp (2 * m + 1 + 1)) : ∃ k : Int, F m l x = 2 * k := by
  unfold F
  rcases chi_cases m ((ring (2 * m + 1 + 1)).mul (f m x) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg l))) with e | e | e
  · exact ⟨0, by rw [e]; rfl⟩
  · exact ⟨1, by rw [e]; rfl⟩
  · exact ⟨0, by rw [e]; rfl⟩

/-- the fixed points of σ contribute 0 or 4. -/
theorem fixed_sum (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (l : Zp (2 * m + 1 + 1)) (hl : l ≠ (ring (2 * m + 1 + 1)).zero) (hl1 : l ≠ (ring (2 * m + 1 + 1)).one) :
    ∃ k : Int, sumK LibInt.intR (fun x => F m l x * delta LibInt.intR (sig m l x) x) (L m) = 4 * k := by
  rw [sumK_ext LibInt.intR _ (fun x => LibInt.intR.add (LibInt.intR.mul (delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (F m l x)) (LibInt.intR.mul (delta LibInt.intR ((ring (2 * m + 1 + 1)).mul x x) l) (F m l x))) (fun x => by
    rw [fixed_delta m hpr l x hl]; show _ = delta LibInt.intR x (ring (2 * m + 1 + 1)).zero * F m l x + delta LibInt.intR ((ring (2 * m + 1 + 1)).mul x x) l * F m l x
    generalize F m l x = a; generalize delta LibInt.intR x (ring (2 * m + 1 + 1)).zero = u; generalize delta LibInt.intR ((ring (2 * m + 1 + 1)).mul x x) l = v; lib_int), sumK_add,
    FiniteRecChain.pick LibInt.intR (L m) (QuadDiagonal.hcomp m) (F m l) (ring (2 * m + 1 + 1)).zero, F_zero]
  by_cases hp : chi m l = 1
  case neg =>
      have hm := chi_pm m l hl hp
      refine ⟨0, ?_⟩
      rw [sumK_ext LibInt.intR _ (fun _ => (0 : Int)) (fun x => by
        rw [delta_zero m _ _ (fun e => by
          have hx0 : x ≠ (ring (2 * m + 1 + 1)).zero := fun h0 => hl (by rw [← e, h0]; lib_ring)
          have := chi_sq m hpr x hx0
          rw [e, hm] at this
          exact int_m1_ne this)]; show 0 * F m l x = 0; generalize F m l x = a; lib_int), QuadDiagonal.zsum]
      rfl
  case pos =>
      match QuadDiagonal.sq_root m hpr l hl (chi_one_pw m l hl hp) with
      | ⟨r, hr⟩ =>
        have hr0 : r ≠ (ring (2 * m + 1 + 1)).zero := fun h0 => hl (by rw [← hr, h0]; lib_ring)
        rw [sumK_ext LibInt.intR _ (fun x => LibInt.intR.add (LibInt.intR.mul (delta LibInt.intR x r) (F m l x)) (LibInt.intR.mul (delta LibInt.intR x ((ring (2 * m + 1 + 1)).neg r)) (F m l x))) (fun x => by
          rw [show delta LibInt.intR ((ring (2 * m + 1 + 1)).mul x x) l = delta LibInt.intR x r + delta LibInt.intR x ((ring (2 * m + 1 + 1)).neg r) from by
            rw [← hr, FiniteRecChain.delta_symm, roots_sq m hpr r x hr0]]
          show (delta LibInt.intR x r + delta LibInt.intR x ((ring (2 * m + 1 + 1)).neg r)) * F m l x = delta LibInt.intR x r * F m l x + delta LibInt.intR x ((ring (2 * m + 1 + 1)).neg r) * F m l x
          generalize F m l x = a; generalize delta LibInt.intR x r = u; generalize delta LibInt.intR x ((ring (2 * m + 1 + 1)).neg r) = v; lib_int), sumK_add,
          FiniteRecChain.pick LibInt.intR (L m) (QuadDiagonal.hcomp m) (F m l) r, FiniteRecChain.pick LibInt.intR (L m) (QuadDiagonal.hcomp m) (F m l) ((ring (2 * m + 1 + 1)).neg r)]
        -- F(±r) = χ(−1)² + χ(−1): g(±r) = −r²(r ∓ 1)²
        have hgr : ∀ t : Zp (2 * m + 1 + 1), (ring (2 * m + 1 + 1)).mul t t = l → t ≠ (ring (2 * m + 1 + 1)).zero → (ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero →
            F m l t = chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) * chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) + chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := fun t ht ht0 ht1 => by
          have hg : (ring (2 * m + 1 + 1)).mul (f m t) ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg l)) = (ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ((ring (2 * m + 1 + 1)).mul ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one))) ((ring (2 * m + 1 + 1)).mul t ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)))) := by
            unfold f; rw [← ht]; lib_ring
          have hc : chi m ((ring (2 * m + 1 + 1)).mul (f m t) ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg l))) = chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) := by
            rw [hg, chi_mul m hpr, chi_sq m hpr _ (nzm m hpr _ _ ht0 ht1)]; generalize chi m ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) = e; lib_int
          unfold F; rw [hc]
        have hne1 : ∀ t : Zp (2 * m + 1 + 1), (ring (2 * m + 1 + 1)).mul t t = l → (ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one) ≠ (ring (2 * m + 1 + 1)).zero := fun t ht h1 => hl1 (by
          rw [← ht, show t = (ring (2 * m + 1 + 1)).add ((ring (2 * m + 1 + 1)).add t ((ring (2 * m + 1 + 1)).neg (ring (2 * m + 1 + 1)).one)) (ring (2 * m + 1 + 1)).one by lib_ring, h1]; lib_ring)
        rw [hgr r hr hr0 (hne1 r hr), hgr ((ring (2 * m + 1 + 1)).neg r) (by rw [← hr]; lib_ring) (negnz m _ hr0) (hne1 _ (by rw [← hr]; lib_ring))]
        cases QuadDiagonal.e_val m hpr with
        | inl e1 => exact ⟨1, by rw [e1]; rfl⟩
        | inr e1 => exact ⟨0, by rw [e1]; rfl⟩

/-- **#E_λ(𝔽_p) ≡ 0 (mod 4)**: p + 1 + a(λ) = 4k for λ ≠ 0, 1 (a(λ) = Σ_x χ(x(x − 1)(x − λ))). -/
theorem legendre_four (hpr : ∀ d, Dv d (2 * m + 1 + 1 + 1) → d = 1 ∨ d = 2 * m + 1 + 1 + 1) (l : Zp (2 * m + 1 + 1)) (hl : l ≠ (ring (2 * m + 1 + 1)).zero) (hl1 : l ≠ (ring (2 * m + 1 + 1)).one) :
    ∃ k : Int, P m + 1 + A m l = 4 * k := by
  have hsq : sumK LibInt.intR (fun x => chi m ((ring (2 * m + 1 + 1)).mul (f m x) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg l))) * chi m ((ring (2 * m + 1 + 1)).mul (f m x) ((ring (2 * m + 1 + 1)).add x ((ring (2 * m + 1 + 1)).neg l)))) (L m) = P m + -1 + -1 + -1 := by
    rw [sumK_ext LibInt.intR _ (fun x => LibInt.intR.add (LibInt.intR.mul 1 1) (LibInt.intR.add (LibInt.intR.mul (-1) (delta LibInt.intR x (ring (2 * m + 1 + 1)).zero)) (LibInt.intR.add (LibInt.intR.mul (-1) (delta LibInt.intR x (ring (2 * m + 1 + 1)).one)) (LibInt.intR.mul (-1) (delta LibInt.intR x l))))) (fun x => by
      rw [QuadDiagonal.sqchi m hpr, cubic_delta m hpr l x hl hl1]
      show 1 + -(delta LibInt.intR x (ring (2 * m + 1 + 1)).zero + delta LibInt.intR x (ring (2 * m + 1 + 1)).one + delta LibInt.intR x l) = 1 * 1 + (-1 * delta LibInt.intR x (ring (2 * m + 1 + 1)).zero + (-1 * delta LibInt.intR x (ring (2 * m + 1 + 1)).one + -1 * delta LibInt.intR x l))
      generalize delta LibInt.intR x (ring (2 * m + 1 + 1)).zero = u; generalize delta LibInt.intR x (ring (2 * m + 1 + 1)).one = v; generalize delta LibInt.intR x l = w; lib_int)]
    rw [sumK_add, sumK_add, sumK_add, ← mul_sumK, ← mul_sumK, ← mul_sumK, ← mul_sumK, sum_one,
      show sumK LibInt.intR (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).zero) (L m) = 1 from CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).zero,
      show sumK LibInt.intR (fun x => delta LibInt.intR x (ring (2 * m + 1 + 1)).one) (L m) = 1 from CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR (ring (2 * m + 1 + 1)).one,
      show sumK LibInt.intR (fun x => delta LibInt.intR x l) (L m) = 1 from CMInert.complete_allZ (2 * m + 1 + 1) LibInt.intR l]
    show 1 * P m + (-1 * 1 + (-1 * 1 + -1 * 1)) = _
    lib_int
  have hF : sumK LibInt.intR (F m l) (L m) = (P m + -1 + -1 + -1) + A m l := by
    rw [← hsq]; unfold A; rw [← QuadDiagonal.sI_add]; rfl
  have hsplit := split3 m (sig m l) (F m l)
  rw [swap_half m (sig m l) (fun x => sig_inv m hpr l x hl) (F m l) (fun x => F_sig m hpr l x hl)] at hsplit
  match even_sum m (L m) (fun x => F m l x * ltI m x (sig m l x)) (fun x => by
    match F_even m x l with
    | ⟨k, hk⟩ => exact ⟨k * ltI m x (sig m l x), by rw [hk]; generalize ltI m x (sig m l x) = t; lib_int⟩), fixed_sum m hpr l hl hl1 with
  | ⟨k1, hk1⟩, ⟨k2, hk2⟩ =>
    refine ⟨k1 + k2 + 1, ?_⟩
    have : (P m + -1 + -1 + -1) + A m l = 2 * k1 + 2 * k1 + 4 * k2 := by rw [← hF, hsplit, hk1, hk2]
    calc P m + 1 + A m l = ((P m + -1 + -1 + -1) + A m l) + 4 := by generalize A m l = a; lib_int
      _ = _ := by rw [this]; lib_int

end LegendreFour

#print axioms LegendreFour.sig_inv
#print axioms LegendreFour.trich
#print axioms LegendreFour.split3
#print axioms LegendreFour.swap_half
#print axioms LegendreFour.g_sig
#print axioms LegendreFour.F_sig
#print axioms LegendreFour.fixed_delta
#print axioms LegendreFour.F_zero
#print axioms LegendreFour.F_even
#print axioms LegendreFour.fixed_sum
#print axioms LegendreFour.legendre_four
