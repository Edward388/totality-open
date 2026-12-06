/-
  lang/GenericEuler — T43, cycle 137: Euler's criterion (hard half) in any finite field, from Fermat and counting alone.

  K a commutative ring without zero divisors whose q = 2h + 1 elements are listed once each, with −1 ≠ 1 and x^(2h) = 1 for
  x ≠ 0. Then x^h = 1 ⇒ x is a square:
    memD, sqs                the distinct squares of the units (built by insertion)
    sq_two                   a distinct list of square roots of one element has length ≤ 2 (y² = y₀² ⇒ y = ±y₀)
    sum_fiber                Σ_{s ∈ S} #{y ∈ U : y² = s} = |U|
    h_le_sqs                 h ≤ |S|
    generic_euler_hard       x^h = 1 ⇒ ∃ y, y² = x       (S ∪ {x} would be h + 1 roots of X^h − 1: RootBound)
  No explicit square roots are needed, so every field built from a list (towers of quadratic extensions, cubic
  extensions) gets Euler's criterion for free.

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.FinDLog
import W1.lang.FinList

namespace GenericEuler

open FTAChain YMChain FiniteRecChain FinList RootBound FinDLog

variable {R : Type} [DecidableEq R] (K : DetChain.CRing R)

def memD (a : R) : List R → Bool
  | [] => false
  | b :: l => if a = b then true else memD a l

theorem memD_true (a : R) : ∀ l : List R, memD a l = true → memL a l
  | [], h => Bool.noConfusion h
  | b :: l, h => by
    unfold memD at h
    by_cases e : a = b
    · exact Or.inl e
    · rw [ite_neg' _ _ e] at h; exact Or.inr (memD_true a l h)

theorem memD_false (a : R) : ∀ l : List R, memD a l = false → ¬ memL a l
  | [], _, h => h
  | b :: l, h, hm => by
    unfold memD at h
    by_cases e : a = b
    · rw [ite_pos' _ _ e] at h; exact Bool.noConfusion h
    · rw [ite_neg' _ _ e] at h
      cases hm with
      | inl e' => exact e e'
      | inr e' => exact memD_false a l h e'

def sqs : List R → List R
  | [] => []
  | y :: l => if memD (K.mul y y) (sqs l) = true then sqs l else K.mul y y :: sqs l

theorem sqs_dist : ∀ l : List R, Dist (sqs K l)
  | [] => trivial
  | y :: l => by
    unfold sqs
    cases hm : memD (K.mul y y) (sqs K l) with
    | true => rw [ite_pos' _ _ rfl]; exact sqs_dist l
    | false =>
      rw [ite_neg' _ _ (fun e => Bool.noConfusion e)]
      exact ⟨fun s hs e => memD_false _ _ hm (e ▸ hs), sqs_dist l⟩

theorem sqs_cover : ∀ (l : List R) (y : R), memL y l → memL (K.mul y y) (sqs K l)
  | [], _, h => False.elim h
  | b :: l, y, h => by
    unfold sqs
    cases hm : memD (K.mul b b) (sqs K l) with
    | true =>
      rw [ite_pos' _ _ rfl]
      cases h with
      | inl e => rw [e]; exact memD_true _ _ hm
      | inr e => exact sqs_cover l y e
    | false =>
      rw [ite_neg' _ _ (fun e => Bool.noConfusion e)]
      cases h with
      | inl e => rw [e]; exact Or.inl rfl
      | inr e => exact Or.inr (sqs_cover l y e)

theorem sqs_from : ∀ (l : List R) (s : R), memL s (sqs K l) → ∃ y, memL y l ∧ K.mul y y = s
  | [], _, h => False.elim h
  | b :: l, s, h => by
    unfold sqs at h
    cases hm : memD (K.mul b b) (sqs K l) with
    | true =>
      rw [hm, ite_pos' _ _ rfl] at h
      match sqs_from l s h with | ⟨y, hy, e⟩ => exact ⟨y, Or.inr hy, e⟩
    | false =>
      rw [hm, ite_neg' _ _ (fun e => Bool.noConfusion e)] at h
      cases h with
      | inl e => exact ⟨b, Or.inl rfl, e.symm⟩
      | inr e => match sqs_from l s e with | ⟨y, hy, e'⟩ => exact ⟨y, Or.inr hy, e'⟩

/-- number of y in l with y² = s. -/
def fib (s : R) : List R → Nat
  | [] => 0
  | y :: l => (if K.mul y y = s then 1 else 0) + fib s l

omit [DecidableEq R] in
theorem sq_eq (hK : DetChain.NoZD K) (a b : R) (h : K.mul a a = K.mul b b) : a = b ∨ a = K.neg b := by
  have e : K.mul (K.add a (K.neg b)) (K.add a b) = K.zero := by
    rw [show K.mul (K.add a (K.neg b)) (K.add a b) = K.add (K.mul a a) (K.neg (K.mul b b)) by lib_ring, h, K.add_neg]
  cases hK _ _ e with
  | inl h1 =>
    left
    have h2 : K.add (K.add a (K.neg b)) b = K.add K.zero b := congrArg (fun z => K.add z b) h1
    rw [show K.add (K.add a (K.neg b)) b = a by lib_ring, K.zero_add] at h2
    exact h2
  | inr h1 =>
    right
    exact DetChain.neg_unique K _ _ h1

def flt (s : R) : List R → List R
  | [] => []
  | y :: l => if K.mul y y = s then y :: flt s l else flt s l

theorem fib_len (s : R) : ∀ l : List R, fib K s l = (flt K s l).length
  | [] => rfl
  | y :: l => by
    unfold fib flt
    by_cases e : K.mul y y = s
    · rw [ite_pos' _ _ e, ite_pos' _ _ e, fib_len s l]; show 1 + _ = _ + 1; lib_nat
    · rw [ite_neg' _ _ e, ite_neg' _ _ e, fib_len s l, Nat.zero_add]

theorem flt_mem (s : R) : ∀ (l : List R) (y : R), memL y (flt K s l) → memL y l ∧ K.mul y y = s
  | [], _, h => False.elim h
  | b :: l, y, h => by
    unfold flt at h
    by_cases e : K.mul b b = s
    · rw [ite_pos' _ _ e] at h
      cases h with
      | inl e' => exact ⟨Or.inl e', by rw [e']; exact e⟩
      | inr e' => have := flt_mem s l y e'; exact ⟨Or.inr this.1, this.2⟩
    · rw [ite_neg' _ _ e] at h
      have := flt_mem s l y h; exact ⟨Or.inr this.1, this.2⟩

theorem flt_dist (s : R) : ∀ l : List R, Dist l → Dist (flt K s l)
  | [], _ => trivial
  | b :: l, hd => by
    unfold flt
    by_cases e : K.mul b b = s
    · rw [ite_pos' _ _ e]; exact ⟨fun t ht => hd.1 t (flt_mem K s l t ht).1, flt_dist s l hd.2⟩
    · rw [ite_neg' _ _ e]; exact flt_dist s l hd.2

omit [DecidableEq R] in
/-- **At most two square roots.** -/
theorem len_le2 (hK : DetChain.NoZD K) (s : R) :
    ∀ L : List R, Dist L → (∀ y, memL y L → K.mul y y = s) → L.length ≤ 2
  | [], _, _ => Nat.zero_le 2
  | [_], _, _ => Nat.le_succ 1
  | [_, _], _, _ => Nat.le_refl 2
  | a :: b :: c :: rest, hd, hs => by
    exfalso
    have hab := sq_eq K hK b a ((hs b (Or.inr (Or.inl rfl))).trans (hs a (Or.inl rfl)).symm)
    have hac := sq_eq K hK c a ((hs c (Or.inr (Or.inr (Or.inl rfl)))).trans (hs a (Or.inl rfl)).symm)
    have nba : b ≠ a := hd.1 b (Or.inl rfl)
    have nca : c ≠ a := hd.1 c (Or.inr (Or.inl rfl))
    have ncb : c ≠ b := hd.2.1 c (Or.inl rfl)
    cases hab with
    | inl e => exact nba e
    | inr eb =>
      cases hac with
      | inl e => exact nca e
      | inr ec => exact ncb (ec.trans eb.symm)

theorem fib_le2 (hK : DetChain.NoZD K) (s : R) (l : List R) (hd : Dist l) :
    fib K s l ≤ 2 := by
  rw [fib_len]
  exact len_le2 K hK s _ (flt_dist K s l hd) (fun y hy => (flt_mem K s l y hy).2)

theorem ind_cnt (y : R) : ∀ S : List R, sumN (fun s => if K.mul y y = s then 1 else 0) S = cnt (K.mul y y) S
  | [] => rfl
  | a :: S => by
    show (if K.mul y y = a then 1 else 0) + _ = (if a = K.mul y y then 1 else 0) + _
    rw [ind_cnt y S]
    by_cases e : K.mul y y = a
    · rw [ite_pos' _ _ e, ite_pos' _ _ e.symm]
    · rw [ite_neg' _ _ e, ite_neg' _ _ (fun e' => e e'.symm)]

/-- **Σ_{s ∈ S} #{y ∈ U : y² = s} = |U|.** -/
theorem sum_fiber (S : List R) (hS : Dist S) : ∀ U : List R, (∀ y, memL y U → memL (K.mul y y) S) →
    sumN (fun s => fib K s U) S = U.length
  | [], _ => by
    show sumN (fun _ => 0) S = 0
    have : ∀ l : List R, sumN (fun _ => (0 : Nat)) l = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons _ l ih => show 0 + _ = 0; rw [ih]
    exact this S
  | y :: U, hU => by
    show sumN (fun s => (if K.mul y y = s then 1 else 0) + fib K s U) S = U.length + 1
    rw [sumN_add, ind_cnt, sum_fiber S hS U (fun z hz => hU z (Or.inr hz))]
    have h1 : cnt (K.mul y y) S = 1 :=
      Nat.le_antisymm (cnt_le_one_of_dist _ S hS) (cnt_pos _ S (hU y (Or.inl rfl)))
    rw [h1, Nat.add_comm]

omit [DecidableEq R] in
theorem sumN_const2 : ∀ S : List R, sumN (fun _ => (2 : Nat)) S = 2 * S.length
  | [] => rfl
  | _ :: S => by show 2 + sumN _ S = 2 * (S.length + 1); rw [sumN_const2 S]; lib_nat

/-- **Euler's criterion, hard half, in any finite field.** -/
theorem generic_euler_hard (hK : DetChain.NoZD K) (els : List R) (comp : Complete LibInt.intR els) (h : Nat) (hh : 1 ≤ h)
    (card : sumK LibInt.intR (fun _ => (1 : Int)) els = Int.ofNat (2 * h + 1))
    (hferm : ∀ x, x ≠ K.zero → Frobenius.pw K x (2 * h) = K.one) (hne1 : K.neg K.one ≠ K.one)
    (x : R) (hx : Frobenius.pw K x h = K.one) : ∃ y, K.mul y y = x := by
  have hlen : els.length = 2 * h + 1 := Int.ofNat.inj ((len_int els).symm.trans card)
  have hc1 : cnt K.zero els = 1 := Int.ofNat.inj ((cnt_int K.zero els).symm.trans (comp K.zero))
  have hl := len_nzL K.zero els
  rw [hc1, hlen] at hl
  have hU : (nzL K.zero els).length = 2 * h := Nat.succ.inj hl
  have hUd := dist_nzL K.zero els (dist_of_complete els comp)
  have hS := sqs_dist K (nzL K.zero els)
  have one0 : K.one ≠ K.zero := fun e => hne1 (by
    rw [e]; exact (DetChain.neg_unique K _ _ (K.zero_add K.zero)).symm)
  have hcount : 2 * h ≤ 2 * (sqs K (nzL K.zero els)).length := by
    rw [← hU, ← sum_fiber K _ hS _ (sqs_cover K _), ← sumN_const2]
    exact sumN_le _ _ (fun s => fib_le2 K hK s _ hUd) _
  have hle : h ≤ (sqs K (nzL K.zero els)).length := Nat.le_of_mul_le_mul_left hcount (Nat.zero_lt_succ 1)
  have hroots : ∀ s, memL s (sqs K (nzL K.zero els)) → Frobenius.pw K s h = K.one := fun s hs => by
    match sqs_from K _ s hs with
    | ⟨y, hy, e⟩ =>
      rw [← e, Frobenius.pw_mul, ← HasseCM.pw_add', show h + h = 2 * h by lib_nat]
      exact hferm y (mem_nzL K.zero y els hy).2
  cases hm : memD x (sqs K (nzL K.zero els)) with
  | true =>
    match sqs_from K _ x (memD_true _ _ hm) with
    | ⟨y, _, e⟩ => exact ⟨y, e⟩
  | false =>
    exfalso
    cases h with
    | zero => exact Nat.not_succ_le_zero 0 hh
    | succ k =>
      have hb := root_bound K hK (k + 1) K.one (EulerHard.binomL.zerosThen K k) one0 (EulerHard.len_zerosThen _ k)
        (x :: sqs K (nzL K.zero els)) ⟨fun s hs e => memD_false _ _ hm (e ▸ hs), hS⟩
        (fun r hr => by
          show evH K r (EulerHard.binomL K k) = _
          rw [EulerHard.ev_binom]
          cases hr with
          | inl e => rw [e, hx, K.add_neg]
          | inr e => rw [hroots r e, K.add_neg])
      exact Nat.not_succ_le_self _ (Nat.le_trans (Nat.succ_le_succ hle) hb)

end GenericEuler

#print axioms GenericEuler.memD_true
#print axioms GenericEuler.memD_false
#print axioms GenericEuler.sqs_dist
#print axioms GenericEuler.sqs_cover
#print axioms GenericEuler.sqs_from
#print axioms GenericEuler.sq_eq
#print axioms GenericEuler.fib_len
#print axioms GenericEuler.flt_mem
#print axioms GenericEuler.flt_dist
#print axioms GenericEuler.len_le2
#print axioms GenericEuler.fib_le2
#print axioms GenericEuler.ind_cnt
#print axioms GenericEuler.sum_fiber
#print axioms GenericEuler.sumN_const2
#print axioms GenericEuler.generic_euler_hard
