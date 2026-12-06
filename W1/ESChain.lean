/-
  ESChain.lean
  Counting points on 11a:  y^2 + y = x^3 - x^2,  for every odd prime p
  (links 49-50).

  Lean 4 core plus FTAChain, FrobChain and QRChain. Proofs are
  hand-written terms and plain rewriting; no omega / simp / ring /
  decide / norm_num / linarith. Concrete numerical checks use `rfl`.

  An odd prime is written `h + h + 1`.  The Legendre symbol enters as
  `legV p d = 1 + (d|p)`, with `(0|p) = 0`:
     legV p d = 1  if p ∣ d,   2  if d is a nonzero square,   0  otherwise.

  Proved here:
    rem_eq_mod      FTAChain's `rem` is the core `%` (no axioms)
    odd_sq          (2y+1)^2 = 4(y^2+y) + 1
    cnt_sq          #{y : y^2 + y ≡ c} = 1 + (4c+1 | p)
    nE_formula      #E(F_p) = 1 + Σ_x (1 + (4x^3-4x^2+1 | p))
    nE_signed       #E(F_p) + N = p + 1 + P,  where P (N) counts the x with
                    (4x^3-4x^2+1 | p) = +1 (-1);  i.e.
                    a_p := p + 1 - #E(F_p) = N - P = -Σ_x (4x^3-4x^2+1 | p)
    modular_check   for every prime p < 200, the q^p coefficient of
                    q Π (1-q^n)^2 (1-q^{11n})^2 equals p + 1 - #E(F_p)   (rfl)
-/
import W1.QRChain

namespace ESChain
open FTAChain FrobChain QRChain

/-! ## `rem` is `%` -/

theorem modgo_spec (y : Nat) (hy : 0 < y) : ∀ (fuel x : Nat) (hf : x < fuel),
    ∃ q, x = q * y + Nat.modCore.go y hy fuel x hf
  | 0, x, hf => absurd hf (Nat.not_lt_zero x)
  | fuel + 1, x, hf => by
    rw [Nat.modCore.go.eq_def]
    show ∃ q, x = q * y +
      (if h : y ≤ x then Nat.modCore.go y hy fuel (x - y) (Nat.div_rec_fuel_lemma hy h hf) else x)
    match Nat.decLe y x with
    | isTrue h =>
      rw [dite_eq_left h]
      have ⟨q, hq⟩ := modgo_spec y hy fuel (x - y) (Nat.div_rec_fuel_lemma hy h hf)
      refine ⟨q + 1, ?_⟩
      rw [nsucc_mul, Nat.add_right_comm, ← hq, Nat.add_comm]
      exact (add_sub_of_le' y x h).symm
    | isFalse h =>
      rw [dite_eq_right h]
      exact ⟨0, by rw [nzero_mul, nzero_add]⟩

theorem mod_decomp (m : Nat) (hm : 0 < m) : ∀ n : Nat, ∃ q, n = q * m + n % m
  | 0 => ⟨0, by rw [Nat.zero_mod, nzero_mul]⟩
  | k + 1 => by
    show ∃ q, k + 1 = q * m + Nat.mod (k + 1) m
    rw [Nat.mod.eq_def]
    show ∃ q, k + 1 = q * m + (if m ≤ k + 1 then Nat.modCore (k + 1) m else k + 1)
    match Nat.decLe m (k + 1) with
    | isTrue h =>
      rw [ite_eq_left h, Nat.modCore.eq_def, dite_eq_left hm]
      exact modgo_spec m hm _ _ _
    | isFalse h =>
      rw [ite_eq_right h]
      exact ⟨0, by rw [nzero_mul, nzero_add]⟩

theorem rem_eq_mod (m' n : Nat) : rem (m' + 1) n = n % (m' + 1) :=
  match mod_decomp (m' + 1) (Nat.zero_lt_succ m') n,
    Nat.le.dest (Nat.mod_lt n (Nat.zero_lt_succ m')) with
  | ⟨q, hq⟩, ⟨k, hk⟩ =>
    have hk' : n % (m' + 1) + (k + 1) = m' + 1 := (Nat.succ_add _ k).symm.trans hk
    Eq.trans (congrArg (rem (m' + 1)) hq) (rem_div m' q _ k hk')

/-! ## Indicators and counting -/

def b2n : Bool → Nat
  | true => 1
  | false => 0

/-- `[y = a]`. -/
def eqI (y a : Nat) : Nat := if y = a then 1 else 0

theorem b2n_beq (a b : Nat) : b2n (Nat.beq a b) = if a = b then 1 else 0 :=
  match Nat.decEq a b with
  | isTrue e => by rw [ite_eq_left e, e, beq_refl']; rfl
  | isFalse ne => by
    rw [ite_eq_right ne]
    cases hb : Nat.beq a b with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) ne

theorem sum_zero : ∀ (n : Nat) (f : Nat → Nat), (∀ y, y < n → f y = 0) → sumTo n f = 0
  | 0, _, _ => rfl
  | n + 1, f, h => by
    show sumTo n f + f n = 0
    rw [sum_zero n f (fun y hy => h y (Nat.lt_succ_of_lt hy)), h n (Nat.lt_succ_self n)]

theorem sum_eqI (a : Nat) : ∀ n : Nat, a < n → sumTo n (fun y => eqI y a) = 1
  | 0, h => absurd h (Nat.not_lt_zero a)
  | n + 1, h => by
    show sumTo n (fun y => eqI y a) + eqI n a = 1
    match Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with
    | Or.inl e =>
      rw [e, sum_zero n (fun y => eqI y n) (fun y hy => ite_eq_right (Nat.ne_of_lt hy)),
        show eqI n n = 1 from ite_eq_left rfl]
    | Or.inr l =>
      rw [sum_eqI a n l, show eqI n a = 0 from ite_eq_right (fun e2 => Nat.ne_of_lt l e2.symm)]

theorem sum_const1 : ∀ n : Nat, sumTo n (fun _ => 1) = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (sum_const1 n)

/-! ## Odd squares -/

theorem four_mul (t : Nat) : 4 * t = t + t + t + t := by
  rw [nmul_comm]
  show t * 0 + t + t + t + t = _
  rw [Nat.mul_zero, nzero_add]

theorem odd_sq (y : Nat) : (y + y + 1) * (y + y + 1) = 4 * (y * y + y) + 1 := by
  rw [four_mul]
  show (y + y + 1) * (y + y) + (y + y) + 1 = _
  rw [nsucc_mul (y + y) (y + y), nright_distrib y y (y + y), nleft_distrib y y y]
  apply congrArg Nat.succ
  rw [Nat.add_assoc ((y * y + y * y) + (y * y + y * y)) (y + y) (y + y),
    mid4 (y * y + y * y) (y * y + y * y) (y + y) (y + y),
    mid4 (y * y) (y * y) y y, ← Nat.add_assoc]

theorem not_dv_two (h : Nat) (hp : Pr (h + h + 1)) : ¬ Dv (h + h + 1) 2 :=
  not_dv_of_lt _ 2 (Nat.zero_lt_succ 1)
    (Nat.succ_le_succ (Nat.add_le_add (h_pos h hp) (h_pos h hp)))

theorem not_dv_four (h : Nat) (hp : Pr (h + h + 1)) : ¬ Dv (h + h + 1) 4 := fun hd =>
  match euclid _ 2 2 hp hd with
  | Or.inl h2 => not_dv_two h hp h2
  | Or.inr h2 => not_dv_two h hp h2

/-- `y^2 + y ≡ c` exactly when `(2y+1)^2 ≡ 4c + 1`. -/
theorem root_iff (h y c : Nat) (hp : Pr (h + h + 1)) :
    rem (h + h + 1) (y * y + y) = rem (h + h + 1) c ↔
      rem (h + h + 1) ((y + y + 1) * (y + y + 1)) = rem (h + h + 1) (4 * c + 1) := by
  rw [odd_sq]
  constructor
  · intro e
    exact rem_add_congr _ _ _ 1 (rem_mul_congr' _ _ _ 4 e)
  · intro e
    exact rem_cancel_mul _ 4 _ _ hp (not_dv_four h hp) (rem_cancel_add _ _ _ 1 e)

/-! ## The number of solutions of y^2 + y ≡ c -/

/-- `#{y ∈ 0..p-1 : y^2 + y ≡ c}`. -/
def cntY (p c : Nat) : Nat := sumTo p (fun y => b2n (Nat.beq (rem p (y * y + y)) (rem p c)))

/-- `1 + (d|p)`, with `(0|p) = 0`. -/
def legV (p d : Nat) : Nat := if rem p d = 0 then 1 else cond (legB p d) 2 0

theorem two_y_lt (h y : Nat) (hy : y < h + h + 1) : y + y + 1 < (h + h + 1) + (h + h + 1) :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (hy : y + 1 ≤ h + h + 1) y)
    (Nat.add_lt_add_right hy _)

/-- When `p ∣ 4c+1` the only solution is `y = h`. -/
theorem roots_zero (h c y : Nat) (hp : Pr (h + h + 1)) (hd : rem (h + h + 1) (4 * c + 1) = 0)
    (hy : y < h + h + 1) :
    rem (h + h + 1) (y * y + y) = rem (h + h + 1) c ↔ y = h := by
  refine (root_iff h y c hp).trans ?_
  rw [hd]
  constructor
  · intro e
    have hdv : Dv (h + h + 1) (y + y + 1) :=
      match euclid _ _ _ hp (dv_of_rem_zero _ _ e) with
      | Or.inl d => d
      | Or.inr d => d
    match hdv with
    | ⟨0, hq⟩ => exact absurd hq (fun e => Nat.noConfusion (e.trans (nzero_mul _)))
    | ⟨1, hq⟩ =>
      rw [Nat.one_mul] at hq
      exact double_inj y h (succ_inj' hq)
    | ⟨q + 1 + 1, hq⟩ =>
      rw [nsucc_mul, nsucc_mul] at hq
      have l := two_y_lt h y hy
      rw [hq, Nat.add_assoc] at l
      exact absurd (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) l) (Nat.lt_irrefl _)
  · intro e
    rw [e]
    exact rem_zero_of_dv _ _ ⟨h + h + 1, rfl⟩

theorem leg_root (h c y : Nat) (hp : Pr (h + h + 1))
    (e : rem (h + h + 1) (y * y + y) = rem (h + h + 1) c) :
    legB (h + h + 1) (4 * c + 1) = true :=
  (legB_iff (h + h) _).mpr ⟨y + y + 1, (root_iff h y c hp).mp e⟩

/-- The polynomial `X^2 + X + (p - c)`, whose roots are the solutions. -/
theorem poly_root (h c y : Nat) (e : rem (h + h + 1) (y * y + y) = rem (h + h + 1) c) :
    rem (h + h + 1) (ev y [1, 1, (h + h + 1) - rem (h + h + 1) c]) = 0 := by
  show rem (h + h + 1) (1 * (1 * y * y) + (1 * (1 * y) + (((h + h + 1) - rem (h + h + 1) c) * 1 + 0))) = 0
  repeat rw [Nat.one_mul]
  rw [Nat.mul_one, Nat.add_zero, ← Nat.add_assoc]
  rw [rem_add_congr _ _ (rem (h + h + 1) c) _ (e.trans (rem_idem _ c).symm),
    Nat.add_zero ((h + h + 1) - rem (h + h + 1) c),
    add_sub_of_le' _ _ (Nat.le_of_lt (rem_lt' _ c))]
  exact rem_zero_of_dv _ _ (dv_refl _)

/-- At most two solutions. -/
theorem at_most_two (h c y y0 y1 : Nat) (hp : Pr (h + h + 1))
    (hy : y < h + h + 1) (hy0 : y0 < h + h + 1) (hy1 : y1 < h + h + 1) (h01 : y0 ≠ y1)
    (e : rem (h + h + 1) (y * y + y) = rem (h + h + 1) c)
    (e0 : rem (h + h + 1) (y0 * y0 + y0) = rem (h + h + 1) c)
    (e1 : rem (h + h + 1) (y1 * y1 + y1) = rem (h + h + 1) c) : y = y0 ∨ y = y1 :=
  match Nat.decEq y y0, Nat.decEq y y1 with
  | isTrue a, _ => Or.inl a
  | _, isTrue b => Or.inr b
  | isFalse a, isFalse b => by
    have hle := roots_le (h + h) hp 1 [1, (h + h + 1) - rem (h + h + 1) c] [y, y0, y1]
      (not_dv_of_lt _ 1 Nat.zero_lt_one (Nat.succ_lt_succ (hh_pos h hp)))
      ⟨fun hm => match hm with
        | Or.inl x => a x
        | Or.inr (Or.inl x) => b x,
       fun hm => match hm with
        | Or.inl x => h01 x,
       fun hm => hm, True.intro⟩
      ⟨⟨hy, poly_root h c y e⟩, ⟨hy0, poly_root h c y0 e0⟩, ⟨hy1, poly_root h c y1 e1⟩, True.intro⟩
    exact absurd hle (Nat.not_succ_le_self 2)

/-- The partner solution `p - 1 - y0`. -/
theorem partner (h c y0 y1 : Nat) (hs : y0 + y1 + 1 = h + h + 1)
    (e0 : rem (h + h + 1) (y0 * y0 + y0) = rem (h + h + 1) c) :
    rem (h + h + 1) (y1 * y1 + y1) = rem (h + h + 1) c := by
  rw [← e0]
  apply rem_cancel_add (h + h) _ _ (y1 * y0)
  have a1 : y1 * y1 + y1 + y1 * y0 = y1 * (h + h + 1) := by
    rw [← hs]
    show y1 * y1 + y1 + y1 * y0 = y1 * (y0 + y1) + y1
    rw [nleft_distrib, Nat.add_comm (y1 * y0) (y1 * y1), Nat.add_right_comm]
  have a2 : y0 * y0 + y0 + y1 * y0 = y0 * (h + h + 1) := by
    rw [← hs, nmul_comm y1 y0]
    show y0 * y0 + y0 + y0 * y1 = y0 * (y0 + y1) + y0
    rw [nleft_distrib, Nat.add_right_comm]
  rw [a1, a2, rem_zero_of_dv (h + h) (y1 * (h + h + 1)) ⟨y1, rfl⟩,
    rem_zero_of_dv (h + h) (y0 * (h + h + 1)) ⟨y0, rfl⟩]

/-- **Solutions of y^2 + y ≡ c.**  `#{y : y^2 + y ≡ c (mod p)} = 1 + (4c+1 | p)`. -/
theorem cnt_sq (h c : Nat) (hp : Pr (h + h + 1)) :
    cntY (h + h + 1) c = legV (h + h + 1) (4 * c + 1) := by
  unfold cntY legV
  match Nat.decEq (rem (h + h + 1) (4 * c + 1)) 0 with
  | isTrue hd =>
    rw [ite_eq_left hd]
    rw [sum_ext _ _ (fun y => eqI y h) (fun y hy => by
      rw [b2n_beq]
      match Nat.decEq (rem (h + h + 1) (y * y + y)) (rem (h + h + 1) c) with
      | isTrue e2 =>
        rw [ite_eq_left e2, show eqI y h = 1 from ite_eq_left ((roots_zero h c y hp hd hy).mp e2)]
      | isFalse n2 =>
        rw [ite_eq_right n2, show eqI y h = 0 from
          ite_eq_right (fun e3 => n2 ((roots_zero h c y hp hd hy).mpr e3))])]
    exact sum_eqI h _ (lt_p_of_le_h h h (Nat.le_refl h))
  | isFalse hd =>
    rw [ite_eq_right hd]
    cases hl : legB (h + h + 1) (4 * c + 1) with
    | false =>
      show _ = 0
      exact sum_zero _ _ (fun y _ => by
        rw [b2n_beq]
        exact ite_eq_right (fun e => Bool.noConfusion (hl.symm.trans (leg_root h c y hp e))))
    | true =>
      show _ = 2
      have ⟨z0, hz0⟩ := (legB_iff (h + h) _).mp hl
      -- a solution y0 with 2 y0 + 1 ≡ z0
      have hW : rem (h + h + 1) ((z0 + h + h) * (h + 1) + (z0 + h + h) * (h + 1) + 1)
          = rem (h + h + 1) z0 := by
        have e1 : (z0 + h + h) * (h + 1) + (z0 + h + h) * (h + 1) + 1
            = (z0 + h + h) * (h + h + 1) + z0 * 1 + (h + h + 1) := by
          rw [← nleft_distrib, Nat.add_right_comm h 1 (h + 1), ← Nat.add_assoc h h 1]
          show (z0 + h + h) * (h + h + 1) + (z0 + h + h) + 1 = _
          rw [Nat.mul_one, Nat.add_assoc ((z0 + h + h) * (h + h + 1)) z0 (h + h + 1)]
          rw [Nat.add_assoc ((z0 + h + h) * (h + h + 1)) (z0 + h + h) 1, Nat.add_assoc z0 h h]
          rfl
        rw [e1, rem_add_dv _ _ _ (dv_refl _), rem_add_mul, Nat.mul_one]
      let y0 := rem (h + h + 1) ((z0 + h + h) * (h + 1))
      have hy0 : y0 < h + h + 1 := rem_lt' _ _
      have h2y0 : rem (h + h + 1) (y0 + y0 + 1) = rem (h + h + 1) z0 := by
        rw [← hW]
        apply rem_add_congr _ _ _ 1
        exact rem_add_congr2 _ _ _ _ _ (rem_idem _ _) (rem_idem _ _)
      have e0 : rem (h + h + 1) (y0 * y0 + y0) = rem (h + h + 1) c :=
        (root_iff h y0 c hp).mpr ((rem_mul_congr2 _ _ _ _ _ h2y0 h2y0).trans hz0)
      have ⟨y1, hy1s⟩ := Nat.le.dest (Nat.le_of_lt_succ hy0)
      have hs : y0 + y1 + 1 = h + h + 1 := congrArg Nat.succ hy1s
      have hy1 : y1 < h + h + 1 :=
        Nat.lt_succ_of_le (Nat.le.intro (by rw [Nat.add_comm]; exact hy1s))
      have e1 := partner h c y0 y1 hs e0
      have h01 : y0 ≠ y1 := fun e => by
        rw [← e] at hs
        have hyh : y0 = h := double_inj y0 h (succ_inj' hs)
        rw [hyh] at h2y0
        have hz : rem (h + h + 1) (z0 * z0) = 0 := by
          rw [← rem_mul_congr2 _ _ _ _ _ h2y0 h2y0]
          exact rem_zero_of_dv _ _ ⟨h + h + 1, rfl⟩
        exact hd (hz0.symm.trans hz)
      rw [sum_ext _ _ (fun y => eqI y y0 + eqI y y1) (fun y hy => by
        rw [b2n_beq]
        match Nat.decEq (rem (h + h + 1) (y * y + y)) (rem (h + h + 1) c) with
        | isTrue e2 =>
          rw [ite_eq_left e2]
          match at_most_two h c y y0 y1 hp hy hy0 hy1 h01 e2 e0 e1 with
          | Or.inl a =>
            rw [show eqI y y0 = 1 from ite_eq_left a,
              show eqI y y1 = 0 from ite_eq_right (fun b => h01 (a.symm.trans b))]
          | Or.inr b =>
            rw [show eqI y y0 = 0 from ite_eq_right (fun a => h01 (a.symm.trans b)),
              show eqI y y1 = 1 from ite_eq_left b]
        | isFalse n2 =>
          rw [ite_eq_right n2,
            show eqI y y0 = 0 from ite_eq_right (fun a => n2 (by rw [a]; exact e0)),
            show eqI y y1 = 0 from ite_eq_right (fun b => n2 (by rw [b]; exact e1))]),
        sum_add, sum_eqI y0 _ hy0, sum_eqI y1 _ hy1]

/-! ## Points of y^2 + y = x^3 - x^2 -/

/-- `x^3 - x^2` (never truncated: `x^2 ≤ x^3`). -/
def cx (x : Nat) : Nat := x * x * x - x * x

/-- `4x^3 - 4x^2 + 1`. -/
def dx (x : Nat) : Nat := 4 * cx x + 1

/-- Affine points of `y^2 + y = x^3 - x^2` over F_p, written
    `y^2 + y + x^2 ≡ x^3`. -/
def affE (p : Nat) : Nat :=
  sumTo p (fun x => sumTo p (fun y =>
    b2n (Nat.beq (rem p (y * y + y + x * x)) (rem p (x * x * x)))))

/-- `#E(F_p)`: the affine points and the point at infinity. -/
def nE (p : Nat) : Nat := affE p + 1

theorem sq_le_cube : ∀ x : Nat, x * x ≤ x * x * x
  | 0 => Nat.le_refl 0
  | k + 1 => Nat.le_add_left ((k + 1) * (k + 1)) ((k + 1) * (k + 1) * k)

theorem cx_add (x : Nat) : cx x + x * x = x * x * x := by
  unfold cx
  rw [Nat.add_comm]
  exact add_sub_of_le' _ _ (sq_le_cube x)

theorem ite_iff {P Q : Prop} [dP : Decidable P] [dQ : Decidable Q] (h : P ↔ Q) :
    (if P then (1 : Nat) else 0) = (if Q then 1 else 0) :=
  match dP with
  | isTrue hp => by rw [ite_eq_left hp, ite_eq_left (h.mp hp)]
  | isFalse hn => by rw [ite_eq_right hn, ite_eq_right (fun hq => hn (h.mpr hq))]

theorem affE_eq (m' : Nat) :
    affE (m' + 1) = sumTo (m' + 1) (fun x => cntY (m' + 1) (cx x)) :=
  sum_ext _ _ _ (fun x _ => sum_ext _ _ _ (fun y _ => by
    rw [b2n_beq, b2n_beq]
    apply ite_iff
    rw [← cx_add x]
    exact ⟨rem_cancel_add m' _ _ (x * x), rem_add_congr m' _ _ (x * x)⟩))

/-- **Point count.** `#E(F_p) = 1 + Σ_x (1 + (4x^3 - 4x^2 + 1 | p))`
    for every odd prime p. -/
theorem nE_formula (h : Nat) (hp : Pr (h + h + 1)) :
    nE (h + h + 1) = 1 + sumTo (h + h + 1) (fun x => legV (h + h + 1) (dx x)) := by
  unfold nE
  rw [affE_eq (h + h), sum_ext _ _ _ (fun x _ => cnt_sq h (cx x) hp)]
  exact Nat.add_comm _ _

/-- `[v = 2]`: the x with `(4x^3-4x^2+1 | p) = +1`. -/
def twoI (v : Nat) : Nat := if v = 2 then 1 else 0
/-- `[v = 0]`: the x with `(4x^3-4x^2+1 | p) = -1`. -/
def zeroI (v : Nat) : Nat := if v = 0 then 1 else 0

def Pcount (p : Nat) : Nat := sumTo p (fun x => twoI (legV p (dx x)))
def Ncount (p : Nat) : Nat := sumTo p (fun x => zeroI (legV p (dx x)))

theorem legV_cases (p d : Nat) : legV p d = 0 ∨ legV p d = 1 ∨ legV p d = 2 := by
  unfold legV
  match Nat.decEq (rem p d) 0 with
  | isTrue e => rw [ite_eq_left e]; exact Or.inr (Or.inl rfl)
  | isFalse n =>
    rw [ite_eq_right n]
    cases legB p d with
    | true => exact Or.inr (Or.inr rfl)
    | false => exact Or.inl rfl

theorem signed_point (v : Nat) (h : v = 0 ∨ v = 1 ∨ v = 2) : v + zeroI v = 1 + twoI v :=
  match h with
  | Or.inl e => by rw [e]; rfl
  | Or.inr (Or.inl e) => by rw [e]; rfl
  | Or.inr (Or.inr e) => by rw [e]; rfl

/-- **The trace.**  `#E(F_p) + N = p + 1 + P`, where `P` and `N` count the x with
    `(4x^3 - 4x^2 + 1 | p)` equal to `+1` and `-1`.  So
    `a_p := p + 1 - #E(F_p) = N - P = -Σ_x (4x^3 - 4x^2 + 1 | p)`. -/
theorem nE_signed (h : Nat) (hp : Pr (h + h + 1)) :
    nE (h + h + 1) + Ncount (h + h + 1) = (h + h + 1) + 1 + Pcount (h + h + 1) := by
  rw [nE_formula h hp]
  unfold Ncount Pcount
  rw [Nat.add_assoc, ← sum_add,
    sum_ext _ _ (fun x => 1 + twoI (legV (h + h + 1) (dx x)))
      (fun x _ => signed_point _ (legV_cases _ _)),
    sum_add, sum_const1, ← Nat.add_assoc, Nat.add_comm 1 (h + h + 1)]

/-! ## The modular form, checked against #E(F_p) for p < 200 -/

/-- `affE` with the core `%` (equal to `affE`, and fast to evaluate). -/
def affC (p : Nat) : Nat :=
  sumTo p (fun x => sumTo p (fun y =>
    b2n (Nat.beq ((y * y + y + x * x) % p) ((x * x * x) % p))))

theorem affE_affC : ∀ p : Nat, affE p = affC p
  | 0 => rfl
  | _ + 1 => sum_ext _ _ _ (fun _ _ => sum_ext _ _ _ (fun _ _ => by rw [rem_eq_mod, rem_eq_mod]))

/-- `a_p = p + 1 - #E(F_p)`. -/
def ap (p : Nat) : Int := Int.ofNat (p + 1) - Int.ofNat (nE p)

def apC (p : Nat) : Int := Int.ofNat (p + 1) - Int.ofNat (affC p + 1)

theorem ap_eq (p : Nat) : ap p = apC p := by
  unfold ap apC nE
  rw [affE_affC]

/-- Coefficient lists of power series (index i is the coefficient of q^i). -/
def zsub : List Int → List Int → List Int
  | a :: as, b :: bs => (a - b) :: zsub as bs
  | as, [] => as
  | [], _ :: _ => []

def zeros : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zeros n

/-- Multiply by `1 - q^k`, keeping the length. -/
def mul1m (k : Nat) (l : List Int) : List Int := zsub l (zeros k ++ l)

/-- Multiply by `Π_{n=1}^{N} (1 - q^n)^2`. -/
def prodA : Nat → List Int → List Int
  | 0, l => l
  | n + 1, l => prodA n (mul1m (n + 1) (mul1m (n + 1) l))

/-- Multiply by `Π_{n=1}^{N} (1 - q^{11n})^2`. -/
def prodB : Nat → List Int → List Int
  | 0, l => l
  | n + 1, l => prodB n (mul1m (11 * (n + 1)) (mul1m (11 * (n + 1)) l))

def oneS : Nat → List Int
  | 0 => []
  | n + 1 => 1 :: zeros n

/-- The coefficients of `q^0, ..., q^{N-1}` of `Π_{n≥1} (1-q^n)^2 (1-q^{11n})^2`
    (factors with n > N do not reach these). -/
def etaProd (N : Nat) : List Int := prodB N (prodA N (oneS N))

/-- The coefficient of `q^p` in `q Π_{n≥1} (1-q^n)^2 (1-q^{11n})^2`, for `1 ≤ p ≤ 200`. -/
def nth : List Int → Nat → Int
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, n + 1 => nth as n

def coef (p : Nat) : Int := nth (etaProd 200) (p - 1)

def primes200 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
   181, 191, 193, 197, 199]

/-- Trial division. -/
def noDivFrom (n : Nat) : Nat → Bool
  | 0 => true
  | 1 => true
  | d + 2 => noDivFrom n (d + 1) && !(Nat.beq (n % (d + 2)) 0)

def isPrimeB (n : Nat) : Bool := Nat.blt 1 n && noDivFrom n (n - 1)

def primesBelow : Nat → List Nat
  | 0 => []
  | n + 1 => primesBelow n ++ (if isPrimeB n then [n] else [])

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem primes200_def : primesBelow 200 = primes200 := by rfl

theorem map_congr' (f g : Nat → Int) (hfg : ∀ p, f p = g p) :
    ∀ L : List Nat, L.map f = L.map g
  | [] => rfl
  | x :: xs => by
    show f x :: xs.map f = g x :: xs.map g
    rw [hfg x, map_congr' f g hfg xs]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
theorem modular_check_fast : primes200.map coef = primes200.map apC := by rfl

/-- **Modularity check.** For every prime `p < 200`, the coefficient of `q^p` in
    `q Π (1-q^n)^2 (1-q^{11n})^2` equals `a_p = p + 1 - #E(F_p)`. -/
theorem modular_check : primes200.map coef = primes200.map ap :=
  modular_check_fast.trans (map_congr' _ _ (fun p => (ap_eq p).symm) primes200)

end ESChain
#print axioms ESChain.modgo_spec
#print axioms ESChain.mod_decomp
#print axioms ESChain.rem_eq_mod
#print axioms ESChain.b2n_beq
#print axioms ESChain.sum_zero
#print axioms ESChain.sum_eqI
#print axioms ESChain.sum_const1
#print axioms ESChain.four_mul
#print axioms ESChain.odd_sq
#print axioms ESChain.not_dv_two
#print axioms ESChain.not_dv_four
#print axioms ESChain.root_iff
#print axioms ESChain.two_y_lt
#print axioms ESChain.roots_zero
#print axioms ESChain.leg_root
#print axioms ESChain.poly_root
#print axioms ESChain.at_most_two
#print axioms ESChain.partner
#print axioms ESChain.cnt_sq
#print axioms ESChain.sq_le_cube
#print axioms ESChain.cx_add
#print axioms ESChain.ite_iff
#print axioms ESChain.affE_eq
#print axioms ESChain.nE_formula
#print axioms ESChain.legV_cases
#print axioms ESChain.signed_point
#print axioms ESChain.nE_signed
#print axioms ESChain.affE_affC
#print axioms ESChain.ap_eq
#print axioms ESChain.primes200_def
#print axioms ESChain.map_congr'
#print axioms ESChain.modular_check_fast
#print axioms ESChain.modular_check
