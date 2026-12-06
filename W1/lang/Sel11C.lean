/-
  lang/Sel11C — T51: **11a weight-one factor, the selection sum as a parity count** (Sel11A, Sel11B, Inv11):
    4·c11 n (2(n + 1)) = Σ_(z ∈ box(12(n + 1)), N z = n + 1) (sg z.2 − sg z.1),
  i.e. 2·[q^(n+1)] η(2z)η(22z) = #[α ≡ 1 (mod 2)] − #[α ≡ ω (mod 2)] over α = a + bω, N α = n + 1.
    conv1  c11 as a level-set sum of L z = sel(a + b)·sg b   (δ(a + b, 6c + 1) = δ(a, 6c + 1 − b), swaps)
    pw     E·2(L z + L(−z)) = E·(D2 z − Tp z)                (Sel11A.pt6, sg b·sg(a + b) = sg a)
    sel11  the theorem (Inv11.inv_sum for z ↦ −z, Sel11B.sum_Tp)
  Lean 4 core only, proofs by hand (lib_int, lib_ring, lib_nat), no axioms.
-/
import W1.lang.Sel11B
import W1.lang.All11wF
import W1.lib.RingTac
import W1.lib.IntRing
import W1.lib.Semi

namespace Sel11C

open DetChain YMChain FiniteRecChain HeckeMult
open All27w (sg)
open Sel11A (sel t3)
open Inv11 (E E_pos E_neg)

abbrev Z := LibInt.intR

def L (Ns : Nat) (z : Int × Int) : Int := Z.mul (sel Ns (z.1 + z.2)) (sg z.2)

def sig (z : Int × Int) : Int × Int := (-z.1, -z.2)

theorem sig_inv (z : Int × Int) : sig (sig z) = z :=
  Prod.ext (by show -(-z.1) = z.1; lib_int) (by show -(-z.2) = z.2; lib_int)

theorem sig_en (z : Int × Int) : Euc11.en (sig z) = Euc11.en z := by
  unfold Euc11.en
  show (-z.1) * (-z.1) + (-z.1) * (-z.2) + 3 * ((-z.2) * (-z.2)) = z.1 * z.1 + z.1 * z.2 + 3 * (z.2 * z.2)
  lib_int

theorem dshift (a b c : Int) : delta Z (a + b) (6 * c + 1) = delta Z a (6 * c + 1 - b) := by
  unfold delta
  by_cases h : a = 6 * c + 1 - b
  · rw [ite_pos' _ _ h, ite_pos' _ _ (show a + b = 6 * c + 1 by rw [h]; lib_int)]
  · rw [ite_neg' _ _ h, ite_neg' _ _ (fun e => h (by
      calc a = (a + b) - b := by lib_int
        _ = 6 * c + 1 - b := by rw [e]))]

/-- the a-sum picks the point a = 6c + 1 − b. -/
theorem eval_a (n : Nat) (b c : Int) :
    sumK Z (fun a => Z.mul (delta Z a (6 * c + 1 - b)) (Z.mul (E (n + 1) (a, b)) (sg b))) (zl (12 * (n + 1)))
      = Z.mul (sg b) (All11w.H11 n b c) := by
  rw [delta_sum]
  by_cases h : Euc11.en (6 * c + 1 - b, b) = Int.ofNat (n + 1)
  · obtain ⟨b1, _⟩ := HeckeMult11.abs_le11 (6 * c + 1 - b, b) (n + 1) h
    have h' : All11w.nrm (6 * c + 1 - b) b = Int.ofNat (n + 1) := h
    rw [count_zl Z _ (12 * (n + 1)) b1, E_pos _ _ h]
    unfold All11w.H11; rw [ite_pos' _ _ h']
    lib_ring
  · have h' : ¬ All11w.nrm (6 * c + 1 - b) b = Int.ofNat (n + 1) := h
    rw [E_neg _ _ h]
    unfold All11w.H11; rw [ite_neg' _ _ h']
    lib_ring

theorem inner_c (n : Nat) (a b : Int) :
    Z.mul (E (n + 1) (a, b)) (L (2 * (n + 1)) (a, b))
      = sumK Z (fun c => Z.mul (delta Z a (6 * c + 1 - b)) (Z.mul (E (n + 1) (a, b)) (sg b))) (zl (2 * (n + 1))) := by
  unfold L Sel11A.sel
  show Z.mul (E (n + 1) (a, b)) (Z.mul (sumK Z (fun c => delta Z (a + b) (6 * c + 1)) (zl (2 * (n + 1)))) (sg b)) = _
  rw [sumK_mul, mul_sumK]
  exact sumK_ext Z _ _ (fun c => by rw [dshift]; lib_ring) _

/-- extending the box by points where F vanishes. -/
theorem zl_extend (F : Int → Int) (N1 : Nat) (hF : ∀ x, N1 < Int.natAbs x → F x = Z.zero) :
    ∀ d, sumK Z F (zl (N1 + d)) = sumK Z F (zl N1)
  | 0 => rfl
  | d + 1 => by
    show sumK Z F (zl (N1 + d) ++ [Int.ofNat (N1 + d + 1), Int.negSucc (N1 + d)]) = _
    rw [sumK_append, zl_extend F N1 hF d]
    show Z.add (sumK Z F (zl N1)) (Z.add (F (Int.ofNat (N1 + d + 1))) (Z.add (F (Int.negSucc (N1 + d))) Z.zero)) = _
    rw [hF (Int.ofNat (N1 + d + 1)) (Nat.lt_succ_of_le (Nat.le_add_right N1 d)),
      hF (Int.negSucc (N1 + d)) (Nat.lt_succ_of_le (Nat.le_add_right N1 d))]
    show Z.add (sumK Z F (zl N1)) (Z.add Z.zero (Z.add Z.zero Z.zero)) = _
    lib_ring

/-- a solution with a = 6c + 1 − b has |b| ≤ 2(n + 1). -/
theorem bnd_b (n : Nat) (x c : Int) (hh : All11w.nrm (6 * c + 1 - x) x = Int.ofNat (n + 1)) : Int.natAbs x ≤ 2 * (n + 1) := by
  obtain ⟨bj, bk⟩ := Bij11wB.box_bound (c - x) c (n + 1) ((All11w.exp_jk x c).trans hh)
  have e : c + -(c - x) = x := by lib_int
  have h := AbsTri.abs_sub c (c - x)
  rw [e] at h
  exact Nat.le_trans h (Nat.le_trans (Nat.add_le_add bk bj) (Nat.le_of_eq (by lib_nat)))

/-- **c11 as a level-set sum.** -/
theorem conv1 (n : Nat) :
    All11w.c11 n (2 * (n + 1)) = sumK Z (fun z => Z.mul (E (n + 1) z) (L (2 * (n + 1)) z)) (box (12 * (n + 1))) := by
  apply Eq.symm
  unfold box
  rw [sumK_pairs]
  rw [sumK_ext Z _ _ (fun a => sumK_ext Z _ _ (fun b => inner_c n a b) _) _]
  rw [sumK_swap Z (fun a b => sumK Z (fun c => Z.mul (delta Z a (6 * c + 1 - b)) (Z.mul (E (n + 1) (a, b)) (sg b))) (zl (2 * (n + 1))))
    (zl (12 * (n + 1))) (zl (12 * (n + 1)))]
  rw [sumK_ext Z (fun b => sumK Z (fun a => sumK Z (fun c => Z.mul (delta Z a (6 * c + 1 - b)) (Z.mul (E (n + 1) (a, b)) (sg b))) (zl (2 * (n + 1)))) (zl (12 * (n + 1))))
    (fun b => sumK Z (fun c => Z.mul (sg b) (All11w.H11 n b c)) (zl (2 * (n + 1)))) (fun b => by
    rw [sumK_swap Z (fun a c => Z.mul (delta Z a (6 * c + 1 - b)) (Z.mul (E (n + 1) (a, b)) (sg b))) (zl (2 * (n + 1))) (zl (12 * (n + 1)))]
    exact sumK_ext Z _ _ (fun c => eval_a n b c) _) _]
  have hF : ∀ x, 2 * (n + 1) < Int.natAbs x → sumK Z (fun c => Z.mul (sg x) (All11w.H11 n x c)) (zl (2 * (n + 1))) = Z.zero :=
    fun x hx => Inv11.zsum _ (fun c => by
      unfold All11w.H11
      by_cases hh : All11w.nrm (6 * c + 1 - x) x = Int.ofNat (n + 1)
      · exact absurd (Nat.lt_of_lt_of_le hx (bnd_b n x c hh)) (Nat.lt_irrefl _)
      · rw [ite_neg' _ _ hh]; lib_ring) _
  rw [show 12 * (n + 1) = 2 * (n + 1) + 10 * (n + 1) by lib_nat, zl_extend _ (2 * (n + 1)) hF (10 * (n + 1))]
  rfl

theorem bnd1 (n : Nat) (z : Int × Int) (h : Euc11.en z = Int.ofNat (n + 1)) (q : Int) (hd : z.1 + z.2 = 6 * q + 1) :
    Int.natAbs q ≤ 2 * (n + 1) := by
  have hz : z.1 = 6 * q + 1 - z.2 := by
    calc z.1 = (z.1 + z.2) - z.2 := by lib_int
      _ = 6 * q + 1 - z.2 := by rw [hd]
  have e := All11w.exp_jk z.2 q
  have e2 : All11w.nrm (6 * q + 1 - z.2) z.2 = Int.ofNat (n + 1) := by rw [← hz]; exact h
  obtain ⟨_, bk⟩ := Bij11wB.box_bound (q - z.2) q (n + 1) (e.trans e2)
  exact Nat.le_trans bk (Nat.le_trans (Nat.le_add_left (n + 1) (n + 1)) (Nat.le_of_eq (by lib_nat)))

theorem bnd3 (n : Nat) (z : Int × Int) (h : Euc11.en z = Int.ofNat (n + 1)) (c : Int) (hc : z.1 + z.2 = 3 * c) :
    Int.natAbs c ≤ 24 * (n + 1) := by
  obtain ⟨b1, b2⟩ := HeckeMult11.abs_le11 z (n + 1) h
  calc Int.natAbs c ≤ 3 * Int.natAbs c := Nat.le_trans (Nat.le_add_right _ (2 * Int.natAbs c)) (Nat.le_of_eq (by lib_nat))
    _ = Int.natAbs (3 * c) := (AbsTri.abs_c 3 c).symm
    _ = Int.natAbs (z.1 + z.2) := by rw [hc]
    _ ≤ Int.natAbs z.1 + Int.natAbs z.2 := AbsTri.abs_add _ _
    _ ≤ 12 * (n + 1) + 12 * (n + 1) := Nat.add_le_add b1 b2
    _ = 24 * (n + 1) := by lib_nat

theorem t3_01 (Nt : Nat) (d : Int) (ht : ∀ c, d = 3 * c → Int.natAbs c ≤ Nt) :
    (if t3 Nt d = Z.one then Z.one else Z.zero) = t3 Nt d := by
  obtain ⟨q, r, t, hrt, hq⟩ := ColCert10.ediv 2 d
  match r, hrt, hq with
  | 0, _, hq =>
    have hd : d = 3 * q := by rw [hq]; show (0 : Int) + 3 * q = _; lib_int
    have h1 := Sel11A.t3_hit Nt d q hd (ht q hd)
    rw [h1, ite_pos' _ _ rfl]
  | 1, _, hq =>
    have h0 := Sel11A.t3_miss Nt d (fun c hc => Sel11A.no3' q c 1 0 1 (Nat.le_refl 1) (Nat.le_succ 1) rfl
      (by rw [← hc, hq]; show 3 * q + 1 = (1 : Int) + 3 * q + 0; lib_int))
    rw [h0, ite_neg' _ _ Sel11B.one_ne]
  | 2, _, hq =>
    have h0 := Sel11A.t3_miss Nt d (fun c hc => Sel11A.no3' q c 2 0 2 (Nat.le_succ 1) (Nat.le_refl 2) rfl
      (by rw [← hc, hq]; show 3 * q + 2 = (2 : Int) + 3 * q + 0; lib_int))
    rw [h0, ite_neg' _ _ Sel11B.one_ne]
  | r + 3, hrt, _ =>
    exfalso
    have h2 : r + t + 1 = 0 := Nat.succ.inj (Nat.succ.inj ((show r + t + 1 + 1 + 1 = r + 3 + t by lib_nat).trans hrt))
    nomatch h2

/-- **the pointwise identity on the level set.** -/
theorem pw (n : Nat) (z : Int × Int) :
    Z.mul (E (n + 1) z) (Z.mul 2 (Z.add (L (2 * (n + 1)) z) (L (2 * (n + 1)) (sig z))))
      = Z.mul (E (n + 1) z) (Z.add (Sel11B.D2 z) (Z.neg (Sel11B.Tp (24 * (n + 1)) z))) := by
  by_cases h : Euc11.en z = Int.ofNat (n + 1)
  · have hs5 : ∀ q, -(z.1 + z.2) = 6 * q + 1 → Int.natAbs q ≤ 2 * (n + 1) := fun q hq =>
      bnd1 n (sig z) ((sig_en z).trans h) q (by show -z.1 + -z.2 = 6 * q + 1; rw [← hq]; lib_int)
    have hp := Sel11A.pt6 (z.1 + z.2) (2 * (n + 1)) (24 * (n + 1)) (bnd1 n z h) hs5 (bnd3 n z h)
    have hsl : L (2 * (n + 1)) (sig z) = Z.mul (sel (2 * (n + 1)) (-(z.1 + z.2))) (sg z.2) := by
      show Z.mul (sel (2 * (n + 1)) (-z.1 + -z.2)) (sg (-z.2)) = _
      rw [Sel11B.sg_neg, show -z.1 + -z.2 = -(z.1 + z.2) by lib_int]
    have hss : Z.mul (sg z.2) (sg (z.1 + z.2)) = sg z.1 := by
      rw [All11w.sg_sub, show z.1 + z.2 - z.2 = z.1 by lib_int]
    have htp : Sel11B.Tp (24 * (n + 1)) z = Z.mul (t3 (24 * (n + 1)) (z.1 + z.2)) (Sel11B.D2 z) := by
      unfold Sel11B.Tp; rw [t3_01 _ _ (bnd3 n z h)]
    rw [hsl, htp, E_pos _ _ h]
    unfold L Sel11B.D2
    rw [← hss]
    show 1 * (2 * (sel (2 * (n + 1)) (z.1 + z.2) * sg z.2 + sel (2 * (n + 1)) (-(z.1 + z.2)) * sg z.2))
      = 1 * ((sg z.2 - sg z.2 * sg (z.1 + z.2)) + -(t3 (24 * (n + 1)) (z.1 + z.2) * (sg z.2 - sg z.2 * sg (z.1 + z.2))))
    calc 1 * (2 * (sel (2 * (n + 1)) (z.1 + z.2) * sg z.2 + sel (2 * (n + 1)) (-(z.1 + z.2)) * sg z.2))
        = (2 * (sel (2 * (n + 1)) (z.1 + z.2) + sel (2 * (n + 1)) (-(z.1 + z.2)))) * sg z.2 := by lib_int
      _ = ((1 - t3 (24 * (n + 1)) (z.1 + z.2)) * (1 - sg (z.1 + z.2))) * sg z.2 := by rw [hp]
      _ = _ := by lib_int
  · rw [E_neg _ _ h]
    lib_ring

/-- **the selection sum as a parity count.** -/
theorem sel11 (n : Nat) :
    4 * All11w.c11 n (2 * (n + 1)) = sumK Z (fun z => Z.mul (E (n + 1) z) (Sel11B.D2 z)) (box (12 * (n + 1))) := by
  have c1 := conv1 n
  have c2 := Inv11.inv_sum (n + 1) (12 * (n + 1)) (Nat.le_refl _) sig sig_inv sig_en (L (2 * (n + 1)))
  have c3 := sumK_ext Z _ _ (pw n) (box (12 * (n + 1)))
  have l3 : sumK Z (fun z => Z.mul (E (n + 1) z) (Z.mul 2 (Z.add (L (2 * (n + 1)) z) (L (2 * (n + 1)) (sig z))))) (box (12 * (n + 1)))
      = Z.mul 2 (Z.add (sumK Z (fun z => Z.mul (E (n + 1) z) (L (2 * (n + 1)) z)) (box (12 * (n + 1))))
          (sumK Z (fun z => Z.mul (E (n + 1) z) (L (2 * (n + 1)) (sig z))) (box (12 * (n + 1))))) := by
    rw [sumK_ext Z (fun z => Z.mul (E (n + 1) z) (Z.mul 2 (Z.add (L (2 * (n + 1)) z) (L (2 * (n + 1)) (sig z)))))
      (fun z => Z.mul 2 (Z.add (Z.mul (E (n + 1) z) (L (2 * (n + 1)) z)) (Z.mul (E (n + 1) z) (L (2 * (n + 1)) (sig z)))))
      (fun z => by lib_ring),
      ← mul_sumK Z 2 (fun z => Z.add (Z.mul (E (n + 1) z) (L (2 * (n + 1)) z)) (Z.mul (E (n + 1) z) (L (2 * (n + 1)) (sig z)))),
      sumK_add]
  have r3 : sumK Z (fun z => Z.mul (E (n + 1) z) (Z.add (Sel11B.D2 z) (Z.neg (Sel11B.Tp (24 * (n + 1)) z)))) (box (12 * (n + 1)))
      = Z.add (sumK Z (fun z => Z.mul (E (n + 1) z) (Sel11B.D2 z)) (box (12 * (n + 1))))
          (Z.neg (sumK Z (fun z => Z.mul (E (n + 1) z) (Sel11B.Tp (24 * (n + 1)) z)) (box (12 * (n + 1))))) := by
    rw [sumK_ext Z (fun z => Z.mul (E (n + 1) z) (Z.add (Sel11B.D2 z) (Z.neg (Sel11B.Tp (24 * (n + 1)) z))))
      (fun z => Z.add (Z.mul (E (n + 1) z) (Sel11B.D2 z)) (Z.neg (Z.mul (E (n + 1) z) (Sel11B.Tp (24 * (n + 1)) z))))
      (fun z => by lib_ring), sumK_add, All27w.sumK_neg]
  calc 4 * All11w.c11 n (2 * (n + 1))
      = Z.mul 2 (Z.add (sumK Z (fun z => Z.mul (E (n + 1) z) (L (2 * (n + 1)) z)) (box (12 * (n + 1))))
          (sumK Z (fun z => Z.mul (E (n + 1) z) (L (2 * (n + 1)) (sig z))) (box (12 * (n + 1))))) := by
        rw [c2, c1]
        show (4 : Int) * sumK Z (fun z => Z.mul (E (n + 1) z) (L (2 * (n + 1)) z)) (box (12 * (n + 1))) = 2 * (sumK Z (fun z => Z.mul (E (n + 1) z) (L (2 * (n + 1)) z)) (box (12 * (n + 1))) + sumK Z (fun z => Z.mul (E (n + 1) z) (L (2 * (n + 1)) z)) (box (12 * (n + 1))))
        lib_int
    _ = _ := l3.symm
    _ = _ := c3
    _ = _ := r3
    _ = sumK Z (fun z => Z.mul (E (n + 1) z) (Sel11B.D2 z)) (box (12 * (n + 1))) := by
        rw [Sel11B.sum_Tp (n + 1) (12 * (n + 1)) (24 * (n + 1)) (Nat.le_refl _)]; lib_ring

end Sel11C

#print axioms Sel11C.L
#print axioms Sel11C.sig
#print axioms Sel11C.sig_inv
#print axioms Sel11C.sig_en
#print axioms Sel11C.dshift
#print axioms Sel11C.eval_a
#print axioms Sel11C.inner_c
#print axioms Sel11C.zl_extend
#print axioms Sel11C.bnd_b
#print axioms Sel11C.conv1
#print axioms Sel11C.bnd1
#print axioms Sel11C.bnd3
#print axioms Sel11C.t3_01
#print axioms Sel11C.pw
#print axioms Sel11C.sel11
