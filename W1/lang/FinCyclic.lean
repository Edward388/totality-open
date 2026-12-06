/-
  lang/FinCyclic — T43, cycle 79: every finite field of the interface has a primitive root (𝔽_q^× is cyclic).

  For an FF of order q = 2h + 1:
    fermat_ff          x ≠ 0 ⇒ x^(q−1) = 1                       (Euler: x^h = ±1)
    exists_nonroot_ff  d + 2 ≤ q − 1 ⇒ some g ≠ 0 has g^(d+1) ≠ 1  (RootBound with the q − 1 distinct units, FinList)
    split_pow_ff       ℓ^(s+1) | q − 1 ⇒ an element y with y^(ℓ^(s+1)) = 1, y^(ℓ^s) ≠ 1
    ord_prime_pow_ff   … of exact order ℓ^(s+1)
    ord_of_dvd_ff      every divisor of q − 1 is an order
    primitive_root_ff  some g has order q − 1
  Ports of PowerSum/CycloPow/OrdMul/PrimRoot from ℤ/p to every FF instance (in particular 𝔽_{p²}).

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.FinList
import W1.lang.FinConic
import W1.lang.PrimRoot

namespace FinCyclic

open FTAChain YMChain FiniteRecChain FinField OrdMul TwoPower Order PrimeOneModQ PrimePowerOne PrimRoot

variable {R : Type} [DecidableEq R] (F : FF R)

theorem h_pos : 1 ≤ F.h := by
  cases hh : F.h with
  | zero => exact absurd (by match F.nonres with | ⟨n, _, hnr⟩ => exact absurd (by rw [hh]; rfl) hnr) (fun x => x)
  | succ h' => exact Nat.succ_le_succ (Nat.zero_le _)

theorem fermat_ff (x : R) (hx : x ≠ F.K.zero) : Frobenius.pw F.K x (2 * F.h) = F.K.one := by
  rw [Nat.two_mul, HasseCM.pw_add']
  cases F.euler_pm x hx with
  | inl h => rw [h, F.K.one_mul]
  | inr h => rw [h, DetChain.neg_mul_left, F.K.one_mul, DetChain.neg_neg']

theorem find_nonroot (k : Nat) : ∀ l : List R,
    (∃ g, memL g l ∧ Frobenius.pw F.K g (k + 1) ≠ F.K.one) ∨ (∀ g, memL g l → Frobenius.pw F.K g (k + 1) = F.K.one)
  | [] => Or.inr (fun _ h => False.elim h)
  | a :: l => by
    by_cases ha : Frobenius.pw F.K a (k + 1) = F.K.one
    · cases find_nonroot k l with
      | inl h => match h with | ⟨g, hg, e⟩ => exact Or.inl ⟨g, Or.inr hg, e⟩
      | inr h => exact Or.inr (fun g hg => by cases hg with
          | inl e => rw [e]; exact ha
          | inr e => exact h g e)
    · exact Or.inl ⟨a, Or.inl rfl, ha⟩

theorem exists_nonroot_ff (k : Nat) (hk : k + 1 + 1 ≤ 2 * F.h) :
    ∃ g, g ≠ F.K.zero ∧ Frobenius.pw F.K g (k + 1) ≠ F.K.one := by
  have hnz := FinList.nz_list F
  cases find_nonroot F k (FinList.nzL F.K.zero F.els) with
  | inl h => match h with | ⟨g, hg, e⟩ => exact ⟨g, hnz.2.2 g hg, e⟩
  | inr h =>
    exfalso
    have := RootBound.root_bound F.K F.nozd (k + 1) F.K.one (EulerHard.binomL.zerosThen F.K k)
      (FinConic.one_ne_zero F) (EulerHard.len_zerosThen _ k) _ hnz.1
      (fun r hr => by
        show RootBound.evH F.K r (EulerHard.binomL F.K k) = _
        rw [EulerHard.ev_binom, h r hr, F.K.add_neg])
    rw [hnz.2.1] at this
    exact Nat.not_succ_le_self _ (Nat.le_trans hk this)

theorem f_le' (N f t : Nat) (h : N = f * (t + 2)) (hf : 1 ≤ f) : f + 1 ≤ N := by
  rw [h, show f * (t + 2) = f * t + f + f by lib_nat]
  exact Nat.add_le_add (Nat.le_add_left f (f * t)) hf

theorem split_pow_ff (t s : Nat) (hd : Dv ((t + 1 + 1) ^ (s + 1)) (2 * F.h)) :
    ∃ y, Frobenius.pw F.K y ((t + 1 + 1) ^ (s + 1)) = F.K.one ∧ Frobenius.pw F.K y ((t + 1 + 1) ^ s) ≠ F.K.one := by
  match hd, pow_succ_form (t + 1) s with
  | ⟨0, h⟩, _ =>
    exfalso
    have : 2 * 1 ≤ 2 * F.h := Nat.mul_le_mul_left 2 (h_pos F)
    rw [h, Nat.zero_mul] at this
    exact Nat.not_succ_le_zero 1 this
  | ⟨f' + 1, h⟩, ⟨n, hn⟩ =>
    have hF : 2 * F.h = ((f' + 1) * (t + 1 + 1) ^ s) * (t + 1 + 1) := by rw [h, pow_succ', nmul_assoc]
    have hF1 : (f' + 1) * (t + 1 + 1) ^ s = ((f' + 1) * n + f') + 1 := by rw [hn]; rfl
    have hFJ := f_le' (2 * F.h) ((f' + 1) * (t + 1 + 1) ^ s) t hF (by rw [hF1]; exact Nat.succ_le_succ (Nat.zero_le _))
    rw [hF1] at hFJ
    match exists_nonroot_ff F ((f' + 1) * n + f') hFJ with
    | ⟨g, hg0, hg⟩ =>
      refine ⟨Frobenius.pw F.K g (f' + 1), ?_, ?_⟩
      · rw [pwpow, ← h]; exact fermat_ff F g hg0
      · rw [pwpow, hF1]; exact hg

theorem ord_prime_pow_ff (t s : Nat) (hq : ∀ d, Dv d (t + 1 + 1) → d = 1 ∨ d = t + 1 + 1)
    (hd : Dv ((t + 1 + 1) ^ (s + 1)) (2 * F.h)) : ∃ y, Ord F.K y ((t + 1 + 1) ^ (s + 1)) := by
  match split_pow_ff F t s hd with
  | ⟨x, hxfull, hX1⟩ =>
    obtain ⟨n, hn⟩ := pow_succ_form (t + 1) (s + 1)
    rw [hn] at hxfull
    obtain ⟨d, hd1, hdmin⟩ := ord_exists F.K x n hxfull
    obtain ⟨c, hc⟩ := ord_dvd F.K x d hd1 hdmin (n + 1) hxfull
    have hdq : d + 1 = (t + 1 + 1) ^ (s + 1) := by
      cases c with
      | zero => rw [nzero_mul] at hc; exact absurd hc (Nat.noConfusion)
      | succ c =>
        cases c with
        | zero => rw [hn, hc, nmul_comm, nmul_one]
        | succ c =>
          exfalso
          apply hX1
          have hpd := proper_div t s (d + 1) c hq (by rw [hn, hc, nmul_comm])
          obtain ⟨m', hm'⟩ := hpd
          rw [hm']
          exact pw_qe F.K x (d + 1) 0 hd1 m'
    exact ⟨x, hdq ▸ ord_of_min F.K x d hd1 hdmin⟩

theorem ord_one_ff : Ord F.K F.K.one 1 := ⟨pwone F.K 1, fun r _ => LibGcd.one_dvd' r⟩

theorem ord_of_dvd_ff : ∀ N n, n ≤ N → n ∣ 2 * F.h → ∃ g, Ord F.K g n
  | _, 0, _, h => by
    match h with
    | ⟨c, e⟩ =>
      exfalso
      have := h_pos F
      rw [Nat.zero_mul] at e
      cases hh : F.h with
      | zero => rw [hh] at this; exact Nat.not_succ_le_zero 0 this
      | succ h' => rw [hh] at e; exact Nat.noConfusion (show Nat.succ (2 * h' + 1) = 0 from by rw [← e]; lib_nat)
  | _, 1, _, _ => ⟨F.K.one, ord_one_ff F⟩
  | 0, k + 2, hN, _ => absurd hN (Nat.not_succ_le_zero _)
  | N + 1, k + 2, hN, hd => by
    match lp_exists k with
    | ⟨l, hl, hmin⟩ =>
      have hlp := lp_prime _ l hl hmin
      match extract l (k + 2) (k + 2) (Nat.le_refl _) (Nat.succ_le_succ (Nat.zero_le _)) with
      | ⟨0, n', he, hn'⟩ =>
        exfalso; apply hn'
        rw [Nat.pow_zero, Nat.one_mul] at he
        rw [← he]; exact dvd_of_dv hl
      | ⟨s + 1, n', he, hn'⟩ =>
        have hn1 : 1 ≤ n' := by
          cases n' with
          | zero => rw [Nat.mul_zero] at he; exact absurd he (fun e => Nat.noConfusion e)
          | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)
        have hP2 : 2 ≤ (l + 1 + 1) ^ (s + 1) := by
          rw [Nat.pow_succ]
          have hp1 : 1 ≤ (l + 1 + 1) ^ s := match pow_succ_form (l + 1) s with
            | ⟨r, hr⟩ => by rw [hr]; exact Nat.succ_le_succ (Nat.zero_le r)
          have := Nat.mul_le_mul hp1 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le l)))
          rw [Nat.one_mul] at this
          exact this
        have hlt : n' < k + 2 := by
          rw [he]
          have a : 2 * n' ≤ (l + 1 + 1) ^ (s + 1) * n' := Nat.mul_le_mul_right n' hP2
          have b : n' < 2 * n' := by rw [Nat.two_mul]; exact Nat.lt_add_of_pos_right hn1
          exact Nat.lt_of_lt_of_le b a
        have hPd : (l + 1 + 1) ^ (s + 1) ∣ 2 * F.h := LibGcd.dvd_trans' ⟨n', he⟩ hd
        have hnd : n' ∣ 2 * F.h := LibGcd.dvd_trans' ⟨(l + 1 + 1) ^ (s + 1), by rw [he, Nat.mul_comm]⟩ hd
        match ord_prime_pow_ff F l s hlp (dv_of_dvd hPd),
          ord_of_dvd_ff N n' (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hN)) hnd with
        | ⟨y, hy⟩, ⟨z, hz⟩ =>
          refine ⟨F.K.mul y z, ?_⟩
          rw [he]
          exact ord_mul_coprime F.K y z _ _ hy hz (coprime_pow l s n' hlp hn1 hn')

/-- **𝔽_q^× is cyclic** for every FF. -/
theorem primitive_root_ff : ∃ g, Ord F.K g (2 * F.h) :=
  ord_of_dvd_ff F (2 * F.h) (2 * F.h) (Nat.le_refl _) (LibGcd.dvd_refl' _)

end FinCyclic

#print axioms FinCyclic.h_pos
#print axioms FinCyclic.fermat_ff
#print axioms FinCyclic.find_nonroot
#print axioms FinCyclic.exists_nonroot_ff
#print axioms FinCyclic.f_le'
#print axioms FinCyclic.split_pow_ff
#print axioms FinCyclic.ord_prime_pow_ff
#print axioms FinCyclic.ord_one_ff
#print axioms FinCyclic.ord_of_dvd_ff
#print axioms FinCyclic.primitive_root_ff
