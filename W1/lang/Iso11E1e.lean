/-
  lang/Iso11E1e — T51 / G4 (b2), step (E1a-0): **(C ⋆ C)(2k) is the k-th coefficient of η(z)²η(11z)²**:
    conv C C (2k) = [q^k] fM,   fM = q (q; q)²_n (q¹¹; q¹¹)²_n in ℤ[q]/(q^M)   (k < M, 2k + 1 ≤ n),
  with C(k) = [q^k] η(2z)η(22z) (Iso11E1c.C). Combined with Iso11E1d: r₁(n) = r_A(n) + 4 a_η(n).
    pw_le, pp_le     Q^T = 0 ⇒ Q^n = 0 and (Q; Q)_n = (Q; Q)_T for n ≥ T
    coefC            [q^k] gM = C(k) for k < 2M, k + 1 ≤ n (TruncRes.res to length k + 1, All11wF.eta11w)
    conv_eta         EtaSq.coef_sq with the coefficients of gM replaced by C (Iso11E1c.conv_congr_le)
    e1a_eta          r₁(n) = r_A(n) + 4 [q^n] fM
  Lean 4 core only, proofs by hand (lib_ring, lib_int, lib_nat), no axioms.
-/
import W1.lang.Iso11E1d
import W1.lang.EtaSq
import W1.lang.TruncRes
import W1.lib.RingTac

namespace Iso11E1e

open GLnLocal Trunc
open YMChain (sumK)
open Inv11 (Z)

section
variable {R : Type} (K : DetChain.CRing R)

theorem pw_le (Q : R) (T : Nat) (h : Frobenius.pw K Q T = K.zero) : ∀ n, T ≤ n → Frobenius.pw K Q n = K.zero
  | 0, hn => by
    have e : T = 0 := Nat.eq_zero_of_le_zero hn
    rw [e] at h
    exact h
  | n + 1, hn =>
    match Nat.lt_or_eq_of_le hn with
    | Or.inl hl => by
      show K.mul (Frobenius.pw K Q n) Q = K.zero
      rw [pw_le Q T h n (Nat.le_of_lt_succ hl)]
      lib_ring
    | Or.inr he => by
      rw [he] at h
      exact h

theorem pp_le (Q : R) (T : Nat) (h : Frobenius.pw K Q T = K.zero) : ∀ n, T ≤ n → QBinom.pp K Q n = QBinom.pp K Q T
  | 0, hn => by
    have e : T = 0 := Nat.eq_zero_of_le_zero hn
    rw [e]
  | n + 1, hn =>
    match Nat.lt_or_eq_of_le hn with
    | Or.inl hl => by
      show K.mul (QBinom.pp K Q n) (K.add K.one (K.neg (Frobenius.pw K Q (n + 1)))) = QBinom.pp K Q T
      rw [pp_le Q T h n (Nat.le_of_lt_succ hl), pw_le K Q T h (n + 1) hn]
      lib_ring
    | Or.inr he => by rw [he]

end

/-- q^(a·T) = 0 in ℤ[q]/(q^T) for a ≥ 1. -/
theorem qa_nil (T a : Nat) : Frobenius.pw (TR Z T) (Frobenius.pw (TR Z T) (qe Z T) (a + 1)) T = (TR Z T).zero := by
  rw [EtaBr.pw_pw (TR Z T) (qe Z T) (a + 1) T]
  exact pw_le (TR Z T) (qe Z T) T (qe_nil Z T) ((a + 1) * T)
    (Nat.le_trans (Nat.le_add_left T (a * T)) (Nat.le_of_eq (by lib_nat)))

/-- **[q^k] η(2z)η(22z) through gM.** -/
theorem coefC (M n k : Nat) (hk : k < 2 * M) (hn : k + 1 ≤ n) : nth Z (2 * M) (EtaSq.gM Z M n) k = Iso11E1c.C k := by
  cases k with
  | zero =>
    show nth Z (2 * M) ((TR Z (2 * M)).mul (qe Z (2 * M)) _) 0 = 0
    rw [nth_qmul Z (2 * M) _ 0 hk]
    rfl
  | succ j =>
    have hm : j + 2 ≤ 2 * M := hk
    rw [← TruncRes.nth_res Z (2 * M) (j + 2) _ (j + 1) (Nat.lt_succ_self _)]
    unfold EtaSq.gM
    rw [TruncRes.res_mul Z (2 * M) (j + 2) hm, TruncRes.res_mul Z (2 * M) (j + 2) hm, TruncRes.res_qe Z (2 * M) (j + 2) hm,
      TruncRes.res_pp Z (2 * M) (j + 2) hm, TruncRes.res_pp Z (2 * M) (j + 2) hm,
      TruncRes.res_pw Z (2 * M) (j + 2) hm, TruncRes.res_pw Z (2 * M) (j + 2) hm, TruncRes.res_qe Z (2 * M) (j + 2) hm,
      pp_le (TR Z (j + 2)) _ (j + 2) (qa_nil (j + 2) 1) n hn,
      pp_le (TR Z (j + 2)) _ (j + 2) (qa_nil (j + 2) 21) n hn]
    exact All11w.eta11w j

/-- **(C ⋆ C)(2k) = [q^k] fM.** -/
theorem conv_eta (M n k : Nat) (hk : k < M) (hn : 2 * k + 1 ≤ n) :
    conv Z Iso11E1c.C Iso11E1c.C (2 * k) = nth Z M (EtaSq.fM Z M n) k := by
  have hk2 : 2 * k < 2 * M :=
    Nat.le_trans (Nat.le_succ (2 * k + 1))
      (Nat.le_trans (Nat.le_of_eq (by lib_nat : 2 * k + 1 + 1 = 2 * (k + 1))) (Nat.mul_le_mul_left 2 hk))
  have c : ∀ i, i ≤ 2 * k → nth Z (2 * M) (EtaSq.gM Z M n) i = Iso11E1c.C i := fun i hi =>
    coefC M n i (Nat.lt_of_le_of_lt hi hk2) (Nat.le_trans (Nat.succ_le_succ hi) hn)
  rw [← EtaSq.coef_sq Z M n k hk2]
  exact (Iso11E1c.conv_congr_le _ _ (2 * k) _ _ c c).symm

/-- **E1a with the η-product: r₁(n) = r_A(n) + 4 [q^n] η(z)²η(11z)².** -/
theorem e1a_eta (n : Nat) :
    sumK Z (Iso11E1a.R1 n) (BijCount.box4 (192 * n)) =
      sumK Z (Iso11E1a.RA n) (BijCount.box4 (192 * n)) + 4 * nth Z (n + 1) (EtaSq.fM Z (n + 1) (2 * n + 1)) n := by
  rw [Iso11E1d.e1a n, conv_eta (n + 1) (2 * n + 1) n (Nat.lt_succ_self n) (Nat.le_refl _)]

end Iso11E1e

#print axioms Iso11E1e.pw_le
#print axioms Iso11E1e.pp_le
#print axioms Iso11E1e.qa_nil
#print axioms Iso11E1e.coefC
#print axioms Iso11E1e.conv_eta
#print axioms Iso11E1e.e1a_eta
