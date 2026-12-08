/-
  Map step: BSD/T39F-E3
  Author's contribution (Yoonsu Lee, @Edward388), in the parallel world Contrib/, not part of the main chain.
  Target: maps/BSD.md, T39F-E3

  A number field exists in the sense of W2/stmt/bsdf/Sha: the polynomial t^2 - 2, written
  g2 = [qI (-2), zeroQ, oneQ] (lowest degree first), satisfies NF (monic, normalized, degree 2, and not a product
  of two polynomials of degree >= 1 over Q).

  Proof. Coefficients coef p k of the list polynomials; pnorm keeps every coefficient (pnorm_cons), and its length
  m + 1 gives a nonzero coefficient at m and zeros above it (top_of_len). For such a and b the coefficient of
  pmul a b at n + m is the product of the top coefficients and everything above vanishes (pmul_top). Comparing with
  t^2 - 2 forces degrees 1 and 1, and then u = a0 * b1 satisfies u * u = 2 (a ring identity, LibRing.sound),
  which has no rational solution (parity of numerator and denominator of a reduced fraction).

  Lean 4 core, hand proofs, no axioms.
-/
import W2.stmt.bsdf.Sha
import W2.lib.Ring

/-!
  Map step: BSD/T39F-E3
  Author's contribution: t^2 - 2 is irreducible over Q (NF g2), so a number field exists in the sense of the chain.
-/

namespace Contrib.Edward388.T39FE3
open LibRat Open.RQ Open.BSDF

/-! ## Coefficients -/

/-- The coefficient of t^k (zero beyond the list). -/
def coef : QP → Nat → Q
  | [], _ => zeroQ
  | x :: _, 0 => x
  | _ :: p, k + 1 => coef p k

theorem coef_nil : ∀ k, coef [] k = zeroQ
  | 0 => rfl
  | _ + 1 => rfl

theorem mul_zeroQ (x : Q) : mulQ x zeroQ = zeroQ := DetChain.mul_zero ratR x
theorem zero_mulQ (x : Q) : mulQ zeroQ x = zeroQ := DetChain.zero_mul' ratR x
theorem add_zeroQ (x : Q) : addQ x zeroQ = x := DetChain.add_zero' ratR x
theorem zero_addQ (x : Q) : addQ zeroQ x = x := ratR.zero_add x

theorem coef_padd : ∀ (a b : QP) (k : Nat), coef (padd a b) k = addQ (coef a k) (coef b k)
  | [], b, k => by
    show coef b k = addQ (coef [] k) (coef b k)
    rw [coef_nil, zero_addQ]
  | x :: a, [], k => by
    show coef (x :: a) k = addQ (coef (x :: a) k) (coef [] k)
    rw [coef_nil, add_zeroQ]
  | _ :: _, _ :: _, 0 => rfl
  | _ :: a, _ :: b, k + 1 => coef_padd a b k

theorem coef_pscale (c : Q) : ∀ (a : QP) (k : Nat), coef (pscale c a) k = mulQ c (coef a k)
  | [], k => by
    show coef [] k = mulQ c (coef [] k)
    rw [coef_nil, mul_zeroQ]
  | _ :: _, 0 => rfl
  | _ :: a, k + 1 => coef_pscale c a k

theorem pmul_cons (x : Q) (a b : QP) : pmul (x :: a) b = padd (pscale x b) (zeroQ :: pmul a b) := rfl

theorem coef_pmul_cons0 (x : Q) (a b : QP) : coef (pmul (x :: a) b) 0 = mulQ x (coef b 0) := by
  rw [pmul_cons, coef_padd, coef_pscale]
  exact add_zeroQ _

theorem coef_pmul_consS (x : Q) (a b : QP) (k : Nat) :
    coef (pmul (x :: a) b) (k + 1) = addQ (mulQ x (coef b (k + 1))) (coef (pmul a b) k) := by
  rw [pmul_cons, coef_padd, coef_pscale]
  all_goals rfl

theorem coef_pmul0 : ∀ (a b : QP), coef (pmul a b) 0 = mulQ (coef a 0) (coef b 0)
  | [], b => (zero_mulQ (coef b 0)).symm
  | x :: a, b => coef_pmul_cons0 x a b

/-- The product with an all-zero polynomial is all zero. -/
theorem pmul_zeroL (b : QP) : ∀ (a : QP), (∀ j, coef a j = zeroQ) → ∀ k, coef (pmul a b) k = zeroQ
  | [], _, k => coef_nil k
  | x :: a, h, 0 => by
    rw [coef_pmul_cons0]
    have hx : x = zeroQ := h 0
    rw [hx]; exact zero_mulQ _
  | x :: a, h, k + 1 => by
    rw [coef_pmul_consS]
    have hx : x = zeroQ := h 0
    rw [hx, zero_mulQ, pmul_zeroL b a (fun j => h (j + 1)) k]
    exact zero_addQ _

/-! ## Top coefficients -/

/-- All coefficients above m vanish. -/
def Van (p : QP) (m : Nat) : Prop := ∀ i, coef p (i + (m + 1)) = zeroQ

theorem van_nil (m : Nat) : Van [] m := fun _ => coef_nil _

/-- The coefficient of pmul a b at n + m is the product of the coefficients at m and n when a vanishes above m
    and b vanishes above n, and the product vanishes above n + m. -/
theorem pmul_top (b : QP) (n : Nat) (hb : Van b n) :
    ∀ (a : QP) (m : Nat), Van a m →
      coef (pmul a b) (n + m) = mulQ (coef a m) (coef b n) ∧ Van (pmul a b) (n + m)
  | [], m, _ => ⟨by
      show coef [] (n + m) = mulQ (coef [] m) (coef b n)
      rw [coef_nil, coef_nil, zero_mulQ], van_nil _⟩
  | x :: a, 0, ha => by
    have hz : ∀ j, coef a j = zeroQ := fun j => ha j
    have tail0 : ∀ k, coef (zeroQ :: pmul a b) k = zeroQ := fun k => by
      cases k with
      | zero => rfl
      | succ k => exact pmul_zeroL b a hz k
    refine ⟨?_, ?_⟩
    · show coef (pmul (x :: a) b) n = mulQ x (coef b n)
      rw [pmul_cons, coef_padd, coef_pscale, tail0]
      exact add_zeroQ _
    · intro i
      show coef (pmul (x :: a) b) (i + (n + 1)) = zeroQ
      rw [pmul_cons, coef_padd, coef_pscale, tail0, hb i, mul_zeroQ]
      exact add_zeroQ _
  | x :: a, m + 1, ha => by
    have ha' : Van a m := fun i => ha i
    have ih := pmul_top b n hb a m ha'
    have hb1 : coef b (n + m + 1) = zeroQ := by
      rw [show n + m + 1 = m + (n + 1) by lib_nat]; exact hb m
    refine ⟨?_, ?_⟩
    · show coef (pmul (x :: a) b) (n + m + 1) = mulQ (coef a m) (coef b n)
      rw [coef_pmul_consS, hb1, mul_zeroQ, ih.1]
      exact zero_addQ _
    · intro i
      show coef (pmul (x :: a) b) (i + (n + m + 1) + 1) = zeroQ
      rw [coef_pmul_consS, ih.2 i]
      have e : coef b (i + (n + m + 1) + 1) = zeroQ := by
        rw [show i + (n + m + 1) + 1 = (i + m + 1) + (n + 1) by lib_nat]; exact hb _
      rw [e, mul_zeroQ]
      exact add_zeroQ _

/-! ## Normalization -/

theorem isz_true (x : Q) (h : isZeroQ x = true) : x.num = 0 := of_decide_eq_true h
theorem isz_false (x : Q) (h : isZeroQ x = false) : x.num ≠ 0 := of_decide_eq_false h

/-- Prepend x to a normalized list. -/
def pcons (x : Q) : QP → QP
  | [] => match isZeroQ x with
    | true => []
    | false => [x]
  | y :: q => x :: y :: q

theorem pcons_nil (x : Q) : pcons x [] = (match isZeroQ x with | true => [] | false => [x]) := rfl

theorem pcons_nil_t (x : Q) (h : isZeroQ x = true) : pcons x [] = [] := by
  rw [pcons_nil, h]

theorem pcons_nil_f (x : Q) (h : isZeroQ x = false) : pcons x [] = [x] := by
  rw [pcons_nil, h]

theorem app_single (y : Q) (acc : QP) : ∀ L : QP, (L ++ [y]) ++ acc = L ++ (y :: acc)
  | [] => rfl
  | z :: L => congrArg (z :: ·) (app_single y acc L)

theorem rax : ∀ (l acc : QP), List.reverseAux l acc = List.reverseAux l [] ++ acc
  | [], _ => rfl
  | y :: l, acc => by
    show List.reverseAux l (y :: acc) = List.reverseAux l [y] ++ acc
    rw [rax l (y :: acc), rax l [y], app_single]

theorem rev_cons (x : Q) (p : QP) : (x :: p).reverse = p.reverse ++ [x] := rax p [x]

theorem rev_snoc (x : Q) : ∀ l : QP, (l ++ [x]).reverse = x :: l.reverse
  | [] => rfl
  | w :: l => by
    show (w :: (l ++ [x])).reverse = x :: (w :: l).reverse
    rw [rev_cons, rev_snoc x l, rev_cons]
    all_goals rfl

theorem dw_cons (y : Q) (l : QP) :
    List.dropWhile isZeroQ (y :: l) = (match isZeroQ y with | true => List.dropWhile isZeroQ l | false => y :: l) := rfl

theorem dw_t {y : Q} {l : QP} (h : isZeroQ y = true) : List.dropWhile isZeroQ (y :: l) = List.dropWhile isZeroQ l := by
  rw [dw_cons, h]

theorem dw_f {y : Q} {l : QP} (h : isZeroQ y = false) : List.dropWhile isZeroQ (y :: l) = y :: l := by
  rw [dw_cons, h]

theorem dw_snoc_nil (x : Q) : ∀ l : QP, List.dropWhile isZeroQ l = [] →
    List.dropWhile isZeroQ (l ++ [x]) = List.dropWhile isZeroQ [x]
  | [], _ => rfl
  | w :: l, h => by
    cases hw : isZeroQ w with
    | true =>
      rw [dw_t hw] at h
      show List.dropWhile isZeroQ (w :: (l ++ [x])) = _
      rw [dw_t hw]; exact dw_snoc_nil x l h
    | false =>
      rw [dw_f hw] at h; exact nomatch h

theorem dw_snoc_cons (x y : Q) (r : QP) : ∀ l : QP, List.dropWhile isZeroQ l = y :: r →
    List.dropWhile isZeroQ (l ++ [x]) = y :: (r ++ [x])
  | [], h => by
    have h' : ([] : QP) = y :: r := h
    exact nomatch h'
  | w :: l, h => by
    cases hw : isZeroQ w with
    | true =>
      rw [dw_t hw] at h
      show List.dropWhile isZeroQ (w :: (l ++ [x])) = _
      rw [dw_t hw]; exact dw_snoc_cons x y r l h
    | false =>
      rw [dw_f hw] at h
      show List.dropWhile isZeroQ (w :: (l ++ [x])) = _
      rw [dw_f hw]
      have e := List.cons.inj h
      rw [e.1, e.2]

theorem pnorm_cons (x : Q) (p : QP) : pnorm (x :: p) = pcons x (pnorm p) := by
  unfold pnorm
  rw [rev_cons]
  cases hD : List.dropWhile isZeroQ p.reverse with
  | nil =>
    show (List.dropWhile isZeroQ (p.reverse ++ [x])).reverse = pcons x []
    rw [dw_snoc_nil x _ hD]
    cases hx : isZeroQ x with
    | true => rw [dw_t hx, pcons_nil_t x hx]; all_goals rfl
    | false => rw [dw_f hx, pcons_nil_f x hx]; all_goals rfl
  | cons y r =>
    rw [dw_snoc_cons x y r _ hD]
    show (y :: (r ++ [x])).reverse = pcons x (y :: r).reverse
    rw [rev_cons, rev_snoc, rev_cons]
    cases r.reverse with
    | nil => rfl
    | cons _ _ => rfl

theorem coef_pcons (x : Q) (q : QP) (k : Nat) : coef (pcons x q) k = coef (x :: q) k := by
  cases q with
  | cons _ _ => rfl
  | nil =>
    cases hx : isZeroQ x with
    | false => rw [pcons_nil_f x hx]
    | true =>
      rw [pcons_nil_t x hx]
      cases k with
      | zero => exact (zero_eq x (isz_true x hx)).symm
      | succ k =>
        show coef [] (k + 1) = coef [] k
        rw [coef_nil, coef_nil]

theorem coef_pnorm : ∀ (p : QP) (k : Nat), coef (pnorm p) k = coef p k
  | [], _ => rfl
  | x :: p, k => by
    rw [pnorm_cons, coef_pcons]
    cases k with
    | zero => rfl
    | succ k => exact coef_pnorm p k

/-- A normalized list of length m + 1: nonzero coefficient at m, zeros above. -/
theorem top_norm : ∀ (p : QP) (m : Nat), (pnorm p).length = m + 1 →
    isZeroQ (coef (pnorm p) m) = false ∧ Van (pnorm p) m
  | [], _, h => Nat.noConfusion h
  | x :: p, m, h => by
    rw [pnorm_cons] at h ⊢
    have ih := top_norm p
    generalize pnorm p = q at h ih ⊢
    cases q with
    | nil =>
      cases hx : isZeroQ x with
      | true => rw [pcons_nil_t x hx] at h; exact Nat.noConfusion h
      | false =>
        rw [pcons_nil_f x hx] at h ⊢
        have hm : 0 = m := Nat.succ.inj h
        rw [← hm]
        exact ⟨hx, fun i => coef_nil i⟩
    | cons y q =>
      cases m with
      | zero =>
        have h' : q.length + 1 = 0 := Nat.succ.inj h
        exact Nat.noConfusion h'
      | succ m =>
        have h' : (y :: q).length = m + 1 := Nat.succ.inj h
        exact ih m h'

theorem top_of_len (p : QP) (m : Nat) (h : (pnorm p).length = m + 1) :
    (coef p m).num ≠ 0 ∧ Van p m := by
  have t := top_norm p m h
  refine ⟨?_, fun i => ?_⟩
  · rw [← coef_pnorm p m]; exact isz_false _ t.1
  · rw [← coef_pnorm p (i + (m + 1))]; exact t.2 i

/-- A normalized list of length at least 2 has a top coefficient at some m + 1. -/
theorem top_of_two (p : QP) (h : 2 ≤ (pnorm p).length) :
    ∃ m, (coef p (m + 1)).num ≠ 0 ∧ Van p (m + 1) := by
  generalize hL : (pnorm p).length = L at h
  cases L with
  | zero => exact absurd h (Nat.not_succ_le_zero 1)
  | succ L =>
    cases L with
    | zero => exact absurd (Nat.le_of_succ_le_succ h) (Nat.not_succ_le_zero 0)
    | succ m => exact ⟨m, top_of_len p (m + 1) hL⟩

/-! ## No rational square root of 2 -/

theorem two_odd : ∀ (q p : Nat), 2 * p + 1 = 2 * q → False
  | 0, _, h => Nat.noConfusion h
  | q + 1, 0, h => by
    have h' : 0 = 2 * q + 1 := Nat.succ.inj h
    exact Nat.noConfusion h'
  | q + 1, p + 1, h => by
    have h' : 2 * p + 1 + 1 = 2 * q + 1 := Nat.succ.inj h
    exact two_odd q p (Nat.succ.inj h')

theorem parity : ∀ x : Nat, (∃ k, x = 2 * k) ∨ (∃ k, x = 2 * k + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | x + 1 => by
    cases parity x with
    | inl h => obtain ⟨k, hk⟩ := h; exact Or.inr ⟨k, by rw [hk]⟩
    | inr h =>
      obtain ⟨k, hk⟩ := h
      exact Or.inl ⟨k + 1, calc x + 1 = 2 * k + 1 + 1 := by rw [hk]
        _ = 2 * (k + 1) := rfl⟩

theorem even_of_sq (x y : Nat) (h : x * x = 2 * y) : ∃ k, x = 2 * k := by
  cases parity x with
  | inl e => exact e
  | inr e =>
    obtain ⟨k, hk⟩ := e
    rw [hk] at h
    exact (two_odd y (2 * k * k + 2 * k) (by rw [← h]; lib_nat)).elim

theorem sq_int (n : Int) : n * n = Int.ofNat (absN n * absN n) := by
  cases n with
  | ofNat a => rfl
  | negSucc a => rfl

/-- There is no rational u with u * u = 2. -/
theorem no_sqrt2 (u : Q) (h : mulQ u u = addQ oneQ oneQ) : False := by
  have hs : addQ oneQ oneQ = normQ 2 1 (Nat.succ_le_succ (Nat.zero_le 0)) := by
    show addQ (normQ 1 1 _) (normQ 1 1 _) = _
    rw [add_nn]; apply (normQ_eq_iff _ _ _ _ _ _).2; lib_int
  rw [hs] at h
  have e : u.num * u.num * Int.ofNat 1 = 2 * Int.ofNat (u.den * u.den) := (normQ_eq_iff _ _ _ _ _ _).1 h
  rw [sq_int u.num] at e
  have e' : Int.ofNat (absN u.num * absN u.num * 1) = Int.ofNat (2 * (u.den * u.den)) := e
  have eN : absN u.num * absN u.num * 1 = 2 * (u.den * u.den) := Int.ofNat.inj e'
  rw [Nat.mul_one] at eN
  obtain ⟨k, hk⟩ := even_of_sq _ _ eN
  have e2 : (u.den * u.den) * 2 = (k * k * 2) * 2 := by
    have : 2 * (u.den * u.den) = 2 * (2 * (k * k)) := by rw [← eN, hk]; lib_nat
    rw [show (u.den * u.den) * 2 = 2 * (u.den * u.den) by lib_nat, this]; lib_nat
  have e3 : u.den * u.den = 2 * (k * k) := by
    rw [LibBurnside.nat_cancel (Nat.succ_le_succ (Nat.zero_le 1)) _ _ e2]; lib_nat
  obtain ⟨j, hj⟩ := even_of_sq _ _ e3
  have h21 : 2 = 1 := u.red 2 ⟨k, hk⟩ ⟨j, hj⟩
  exact Nat.noConfusion (Nat.succ.inj h21)

/-! ## t^2 - 2 is irreducible -/

/-- t^2 - 2, lowest degree first. -/
def g2 : QP := [qI (-2), zeroQ, oneQ]

theorem oneQ_num : oneQ.num ≠ 0 := by
  intro h
  have c : 1 * Int.ofNat oneQ.den = oneQ.num * Int.ofNat 1 := normQ_cross 1 1 _
  have z : Int.ofNat oneQ.den = 0 := by
    calc Int.ofNat oneQ.den = 1 * Int.ofNat oneQ.den := by lib_int
      _ = oneQ.num * Int.ofNat 1 := c
      _ = 0 * Int.ofNat 1 := by rw [h]
      _ = 0 := by lib_int
  exact nat_pos_of_ne oneQ.den_pos z

theorem isz_oneQ : isZeroQ oneQ = false := by
  cases h : isZeroQ oneQ with
  | false => rfl
  | true => exact absurd (isz_true _ h) oneQ_num

theorem qI_m2 : qI (-2) = negQ (addQ oneQ oneQ) := by
  show normQ (-2) 1 _ = negQ (addQ (normQ 1 1 _) (normQ 1 1 _))
  rw [add_nn, neg_n]; apply (normQ_eq_iff _ _ _ _ _ _).2; lib_int

theorem ne_zeroQ_of (x : Q) (h : x.num ≠ 0) : x ≠ zeroQ := fun e => h (num_eq_zero_of x e)

theorem mul_ne_zeroQ (x y : Q) (hx : x.num ≠ 0) (hy : y.num ≠ 0) : mulQ x y ≠ zeroQ := by
  intro e
  cases rat_noZD x y e with
  | inl h => exact ne_zeroQ_of x hx h
  | inr h => exact ne_zeroQ_of y hy h

/-- The ring identity behind the degree-1 case. -/
theorem key_id (a0 a1 b0 b1 : Q) :
    mulQ (mulQ a0 b1) (mulQ a0 b1)
      = addQ (mulQ (mulQ a0 b1) (addQ (mulQ a0 b1) (mulQ a1 b0))) (negQ (mulQ (mulQ a0 b0) (mulQ a1 b1))) :=
  LibRing.sound ratR (LibRing.asg ratR [a0, a1, b0, b1])
    (.mul (.mul (.var 0) (.var 3)) (.mul (.var 0) (.var 3)))
    (.sub (.mul (.mul (.var 0) (.var 3)) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))))
      (.mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))) rfl

theorem const_id (u : Q) :
    addQ (mulQ u zeroQ) (negQ (mulQ (negQ (addQ oneQ oneQ)) oneQ)) = addQ oneQ oneQ :=
  LibRing.sound ratR (LibRing.asg ratR [u])
    (.sub (.mul (.var 0) .zero) (.mul (.neg (.add .one .one)) .one)) (.add .one .one) rfl

/-- Degrees 1 and 1: the factorization would give a rational square root of 2. -/
theorem deg11 (a b : QP) (h : ∀ k, coef (pmul a b) k = coef g2 k)
    (ha : (coef a 1).num ≠ 0) (hb : Van b 1) (ha' : Van a 1) : False := by
  cases a with
  | nil => exact ha (num_eq_zero_of _ (coef_nil 1))
  | cons a0 a =>
    have e0 : mulQ a0 (coef b 0) = negQ (addQ oneQ oneQ) := by
      have t := coef_pmul_cons0 a0 a b
      rw [h 0] at t
      rw [← t]; exact qI_m2
    have e1 : addQ (mulQ a0 (coef b 1)) (mulQ (coef a 0) (coef b 0)) = zeroQ := by
      have t := coef_pmul_consS a0 a b 0
      rw [coef_pmul0] at t
      exact t.symm.trans (h 1)
    have e2 : mulQ (coef a 0) (coef b 1) = oneQ := by
      have t := (pmul_top b 1 hb (a0 :: a) 1 ha').1
      rw [h] at t
      exact t.symm
    have k := key_id a0 (coef a 0) (coef b 0) (coef b 1)
    rw [e1, e0, e2, const_id] at k
    exact no_sqrt2 _ k

/-- **t^2 - 2 is irreducible over Q**: NF g2, so the number field Q(sqrt 2) exists in the sense of the chain. -/
theorem nf_g2 : NF g2 := by
  refine ⟨?_, Nat.le.step Nat.le.refl, rfl, ?_⟩
  · show pnorm (qI (-2) :: zeroQ :: oneQ :: []) = _
    rw [pnorm_cons, pnorm_cons, pnorm_cons]
    show pcons (qI (-2)) (pcons zeroQ (pcons oneQ [])) = _
    rw [pcons_nil_f oneQ isz_oneQ]
    all_goals rfl
  · intro a b ha hb h
    have hc : ∀ k, coef (pmul a b) k = coef g2 k := fun k => by rw [← coef_pnorm (pmul a b) k, h]
    obtain ⟨m, am, av⟩ := top_of_two a ha
    obtain ⟨n, bm, bv⟩ := top_of_two b hb
    have t := pmul_top b (n + 1) bv a (m + 1) av
    cases m with
    | succ m =>
      have e : coef (pmul a b) (n + 1 + (m + 1 + 1)) = zeroQ := by
        rw [hc, show n + 1 + (m + 1 + 1) = (n + m) + 3 by lib_nat]; exact coef_nil (n + m)
      exact mul_ne_zeroQ _ _ am bm (t.1.symm.trans e)
    | zero =>
      cases n with
      | succ n =>
        have e : coef (pmul a b) (n + 1 + 1 + (0 + 1)) = zeroQ := by
          rw [hc]; exact coef_nil n
        exact mul_ne_zeroQ _ _ am bm (t.1.symm.trans e)
      | zero => exact deg11 a b hc am bv av

/-- A number field in the sense of the chain exists. -/
theorem nf_exists : ∃ g, NF g := ⟨g2, nf_g2⟩

end Contrib.Edward388.T39FE3

#print axioms Contrib.Edward388.T39FE3.nf_g2
#print axioms Contrib.Edward388.T39FE3.nf_exists
#print axioms Contrib.Edward388.T39FE3.no_sqrt2
#print axioms Contrib.Edward388.T39FE3.pmul_top
#print axioms Contrib.Edward388.T39FE3.pnorm_cons
