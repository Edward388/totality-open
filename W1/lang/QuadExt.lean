/-
  lang/QuadExt — T43, cycle 139: the quadratic extension F[√n] of any finite field F of the interface.

  F of order q = 2h + 1 (h = j + 1), n a non-residue of F. E = quad F n on pairs:
    pairsL, comp_pairs, card_pairs     the q² pairs, listed once each
    cnt_nzL                            counts in the list of nonzero pairs
    norm_ne                            N(x) = a² − n b² ≠ 0 for x ≠ 0     (n is not a square)
    ivE, ivE_mul, nozdE                inverses x̄ · N(x)⁻¹, no zero divisors
    fermatE                            x^(q²−1) = 1                        (FiniteField.unit_pow)
    quadExt                            the FF structure on E               (MkFF)
  So 𝔽_{q²} is an instance whenever 𝔽_q is: the towers 𝔽_{p^(2^k)} and all FF theorems over them.

  Lean 4 core only, proofs by hand (lib_ring, lib_nat, lib_int), no axioms.
-/
import W1.lang.MkFF
import W1.lang.FiniteField
import W1.lang.Quad

namespace QuadExt

open FTAChain YMChain FiniteRecChain FinField Quad

variable {R : Type} [DecidableEq R]

abbrev Z := LibInt.intR

def pairsL (els : List R) : List R → List (R × R)
  | [] => []
  | a :: l => els.map (fun b => (a, b)) ++ pairsL els l

theorem sumK_map {A B : Type} (f : B → Int) (g : A → B) : ∀ l : List A, sumK Z f (l.map g) = sumK Z (fun a => f (g a)) l
  | [] => rfl
  | a :: l => by show f (g a) + sumK Z f (l.map g) = _; rw [sumK_map f g l]; rfl

omit [DecidableEq R] in
theorem sum_pairsL (els : List R) (G : R × R → Int) : ∀ l : List R,
    sumK Z G (pairsL els l) = sumK Z (fun a => sumK Z (fun b => G (a, b)) els) l
  | [] => rfl
  | a :: l => by
    show sumK Z G (els.map (fun b => (a, b)) ++ pairsL els l) = _
    rw [CMInert.sumK_app', sum_pairsL els G l, sumK_map]
    rfl

theorem delta_pair (y z : R × R) : delta Z y z = delta Z y.1 z.1 * delta Z y.2 z.2 := by
  unfold delta
  by_cases h1 : y.1 = z.1
  · by_cases h2 : y.2 = z.2
    · rw [ite_pos' _ _ (Prod.ext h1 h2), ite_pos' _ _ h1, ite_pos' _ _ h2]; rfl
    · rw [ite_neg' _ _ (fun e => h2 (congrArg Prod.snd e)), ite_pos' _ _ h1, ite_neg' _ _ h2]; rfl
  · rw [ite_neg' _ _ (fun e => h1 (congrArg Prod.fst e)), ite_neg' _ _ h1]; exact (DetChain.zero_mul' Z _).symm

theorem comp_pairs (els : List R) (hc : Complete Z els) : Complete Z (pairsL els els) := fun z => by
  rw [sum_pairsL]
  have pt : ∀ a, sumK Z (fun b => delta Z (a, b) z) els = delta Z a z.1 := fun a => by
    rw [sumK_ext Z _ (fun b => Z.mul (delta Z a z.1) (delta Z b z.2)) (fun b => delta_pair (a, b) z), ← mul_sumK, hc z.2]
    show delta Z a z.1 * 1 = _; lib_int
  rw [sumK_ext Z _ _ pt]
  exact hc z.1

omit [DecidableEq R] in
theorem card_pairs (els : List R) (q : Int) (hq : sumK Z (fun _ => (1 : Int)) els = q) :
    sumK Z (fun _ => (1 : Int)) (pairsL els els) = q * q := by
  rw [sum_pairsL, sumK_ext Z _ (fun _ => q) (fun _ => hq)]
  rw [show sumK Z (fun _ => q) els = Z.mul q (sumK Z (fun _ => (1 : Int)) els) by
    rw [mul_sumK]; exact sumK_ext Z _ _ (fun _ => by show _ = q * 1; lib_int) _, hq]
  rfl

theorem cnt_eq (z : R) : ∀ l : List R, FiniteField.cnt z l = FinList.cnt z l
  | [] => rfl
  | a :: l => by show (if a = z then 1 else 0) + _ = (if a = z then 1 else 0) + _; rw [cnt_eq z l]

theorem cnt_nzL (z w : R) : ∀ l : List R, FinList.cnt z (FinList.nzL w l) = if z = w then 0 else FinList.cnt z l
  | [] => by
    show 0 = if z = w then 0 else 0
    by_cases e : z = w
    · rw [ite_pos' _ _ e]
    · rw [ite_neg' _ _ e]
  | a :: l => by
    show FinList.cnt z (if a = w then FinList.nzL w l else a :: FinList.nzL w l) = _
    by_cases ea : a = w
    · rw [ite_pos' _ _ ea, cnt_nzL z w l]
      show _ = if z = w then 0 else (if a = z then 1 else 0) + FinList.cnt z l
      by_cases ez : z = w
      · rw [ite_pos' _ _ ez, ite_pos' _ _ ez]
      · rw [ite_neg' _ _ ez, ite_neg' _ _ ez, ite_neg' _ _ (fun (e : a = z) => ez (e ▸ ea)), Nat.zero_add]
    · rw [ite_neg' _ _ ea]
      show (if a = z then 1 else 0) + FinList.cnt z (FinList.nzL w l) = _
      rw [cnt_nzL z w l]
      by_cases ez : z = w
      · rw [ite_pos' _ _ ez, ite_pos' _ _ ez, ite_neg' _ _ (fun e => ea (e.trans ez))]
      · rw [ite_neg' _ _ ez, ite_neg' _ _ ez]; rfl

variable (F : FF R) (n : R)

theorem norm_ne (hn0 : n ≠ F.K.zero) (hnr : Frobenius.pw F.K n F.h ≠ F.K.one) (x : R × R) (hx : x ≠ (quad F.K n).zero) : qnorm F.K n x ≠ F.K.zero := fun hN => by
  by_cases hb : x.2 = F.K.zero
  · have ha : x.1 ≠ F.K.zero := fun ha => hx (Prod.ext ha hb)
    have : F.K.mul x.1 x.1 = F.K.zero := by
      rw [← hN]; show _ = F.K.add (F.K.mul x.1 x.1) (F.K.neg (F.K.mul n (F.K.mul x.2 x.2))); rw [hb]; lib_ring
    cases F.nozd _ _ this with
    | inl h => exact ha h
    | inr h => exact ha h
  · have hab : F.K.mul x.1 x.1 = F.K.mul n (F.K.mul x.2 x.2) := FinMoment.eq_of_sub_zero F _ _ hN
    have hbi := F.iv_mul x.2 hb
    have ht : F.K.mul (F.K.mul x.1 (F.iv x.2)) (F.K.mul x.1 (F.iv x.2)) = n := by
      rw [show F.K.mul (F.K.mul x.1 (F.iv x.2)) (F.K.mul x.1 (F.iv x.2)) = F.K.mul (F.K.mul x.1 x.1) (F.K.mul (F.iv x.2) (F.iv x.2)) by lib_ring,
        hab, show F.K.mul (F.K.mul n (F.K.mul x.2 x.2)) (F.K.mul (F.iv x.2) (F.iv x.2)) = F.K.mul n (F.K.mul (F.K.mul (F.iv x.2) x.2) (F.K.mul (F.iv x.2) x.2)) by lib_ring,
        hbi]
      lib_ring
    have ht0 : F.K.mul x.1 (F.iv x.2) ≠ F.K.zero := fun e => hn0 (by rw [← ht, e]; exact DetChain.mul_zero F.K _)
    exact hnr (by rw [← ht]; exact F.euler_sq _ ht0)

def ivE (x : R × R) : R × R := (quad F.K n).mul (qconj F.K x) (F.iv (qnorm F.K n x), F.K.zero)

theorem ivE_mul (hn0 : n ≠ F.K.zero) (hnr : Frobenius.pw F.K n F.h ≠ F.K.one) (x : R × R) (hx : x ≠ (quad F.K n).zero) : (quad F.K n).mul (ivE F n x) x = (quad F.K n).one := by
  have hN := F.iv_mul _ (norm_ne F n hn0 hnr x hx)
  rw [show (quad F.K n).mul (ivE F n x) x = (quad F.K n).mul ((quad F.K n).mul x (qconj F.K x)) (F.iv (qnorm F.K n x), F.K.zero) by
      unfold ivE; lib_ring, mul_self_norm]
  apply Prod.ext
  · show F.K.add (F.K.mul (qnorm F.K n x) (F.iv (qnorm F.K n x))) (F.K.mul n (F.K.mul F.K.zero F.K.zero)) = F.K.one
    rw [F.K.mul_comm (qnorm F.K n x), hN]; lib_ring
  · show F.K.add (F.K.mul (qnorm F.K n x) F.K.zero) (F.K.mul F.K.zero (F.iv (qnorm F.K n x))) = F.K.zero
    lib_ring

theorem nozdE (hn0 : n ≠ F.K.zero) (hnr : Frobenius.pw F.K n F.h ≠ F.K.one) : DetChain.NoZD (quad F.K n) := fun x y e => by
  by_cases hx : x = (quad F.K n).zero
  · exact Or.inl hx
  · right
    calc y = (quad F.K n).mul (quad F.K n).one y := ((quad F.K n).one_mul y).symm
      _ = (quad F.K n).mul ((quad F.K n).mul (ivE F n x) x) y := by rw [ivE_mul F n hn0 hnr x hx]
      _ = (quad F.K n).mul (ivE F n x) ((quad F.K n).mul x y) := (quad F.K n).mul_assoc _ _ _
      _ = (quad F.K n).zero := by rw [e]; exact DetChain.mul_zero (quad F.K n) _

theorem sq_form (j : Nat) : (2 * (j + 1) + 1) * (2 * (j + 1) + 1) = 2 * (2 * j * j + 6 * j + 3 + 1) + 1 := by lib_nat

theorem cardE (j : Nat) (hj : F.h = j + 1) :
    sumK Z (fun _ => (1 : Int)) (pairsL F.els F.els) = Int.ofNat (2 * (2 * j * j + 6 * j + 3 + 1) + 1) := by
  rw [card_pairs F.els _ F.card, hj, ← sq_form j]; rfl

theorem fermatE (j : Nat) (hj : F.h = j + 1) (hn0 : n ≠ F.K.zero) (hnr : Frobenius.pw F.K n F.h ≠ F.K.one)
    (x : R × R) (hx : x ≠ (quad F.K n).zero) :
    Frobenius.pw (quad F.K n) x (2 * (2 * j * j + 6 * j + 3 + 1)) = (quad F.K n).one := by
  have hc : ∀ z, FinList.cnt z (pairsL F.els F.els) = 1 := fun z =>
    Int.ofNat.inj ((FinList.cnt_int z _).symm.trans (comp_pairs F.els F.comp z))
  have hl := FinList.len_nzL (quad F.K n).zero (pairsL F.els F.els)
  have hlen : (pairsL F.els F.els).length = 2 * (2 * j * j + 6 * j + 3 + 1) + 1 :=
    Int.ofNat.inj ((FinList.len_int _).symm.trans (cardE F j hj))
  rw [hc, hlen] at hl
  have hus : (FinList.nzL (quad F.K n).zero (pairsL F.els F.els)).length = 2 * (2 * j * j + 6 * j + 3 + 1) := Nat.succ.inj hl
  rw [← hus]
  apply FiniteField.unit_pow (quad F.K n) (nozdE F n hn0 hnr) (ivE F n) (ivE_mul F n hn0 hnr)
  · intro z
    rw [cnt_eq, cnt_nzL]
    by_cases e : z = (quad F.K n).zero
    · rw [ite_pos' _ _ e, ite_pos' _ _ e]
    · rw [ite_neg' _ _ e, ite_neg' _ _ e, hc]
  · intro z hz e
    rw [cnt_eq, cnt_nzL, ite_pos' _ _ e] at hz
    exact Nat.lt_irrefl 0 hz
  · exact fun e => FinConic.one_ne_zero F (congrArg Prod.fst e)
  · exact hx

/-- **𝔽_{q²} = F[√n] as a finite field of the interface.** -/
def quadExt (j : Nat) (hj : F.h = j + 1) (hn0 : n ≠ F.K.zero) (hnr : Frobenius.pw F.K n F.h ≠ F.K.one) : FF (R × R) :=
  MkFF.mkFF (quad F.K n) (nozdE F n hn0 hnr) (pairsL F.els F.els) (comp_pairs F.els F.comp) (2 * j * j + 6 * j + 3)
    (cardE F j hj) (fun e => F.ne_pm (congrArg Prod.fst e)) (fermatE F n j hj hn0 hnr)

end QuadExt

#print axioms QuadExt.pairsL
#print axioms QuadExt.sumK_map
#print axioms QuadExt.sum_pairsL
#print axioms QuadExt.delta_pair
#print axioms QuadExt.comp_pairs
#print axioms QuadExt.card_pairs
#print axioms QuadExt.cnt_eq
#print axioms QuadExt.cnt_nzL
#print axioms QuadExt.norm_ne
#print axioms QuadExt.ivE
#print axioms QuadExt.ivE_mul
#print axioms QuadExt.nozdE
#print axioms QuadExt.sq_form
#print axioms QuadExt.cardE
#print axioms QuadExt.fermatE
#print axioms QuadExt.quadExt
