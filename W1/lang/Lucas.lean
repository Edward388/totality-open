/-
  lang/Lucas — T43, cycle 98: Lucas' theorem for two digits, in every commutative ring of prime characteristic p.

  Binomial coefficients as Satake coefficients: rp n = [−1, …, −1] (n entries), cf(rp n) = coefficients of (1 + X)^n.
    B_C          cf(rp n)_k = C(n, k)·1
    sRn, sRn_low, sRn_shift, conv_sRn, conv_delta_right     shifts by p and Cauchy products
    B_p          in characteristic p: (1 + X)^p = 1 + X^p            (p | C(p, k), 0 < k < p: Frobenius.dv_choose)
    B_step       (1 + X)^(n + p) = (1 + X)^n + X^p (1 + X)^n
    lucas        b, d < p:  C(b + a p, c p + d)·1 = C(a, c) C(b, d)·1
  Used for C((p²−1)/2, (p²−1)/4) ≡ C((p−1)/2, (p−1)/4)² (mod p): the Hasse invariant over 𝔽_{p²} is the square of the one over
  𝔽_p (FinHasse), the ordinarity input for a(𝔽_{p²}) = a_p² − 2p at split primes.

  Lean 4 core only, proofs by hand (lib_ring, lib_nat), no axioms.
-/
import W1.lang.SymNLocal
import W1.lib.RingTac
import W1.lib.Semi

namespace Lucas

open FTAChain GLnLocal SymNLocal Frobenius

variable {R : Type} (K : DetChain.CRing R)

def rp : Nat → List R
  | 0 => []
  | n + 1 => K.neg K.one :: rp n

theorem B_C : ∀ n k, cf K (rp K n) k = nsm K (C n k) K.one
  | 0, 0 => (K.zero_add _).symm
  | 0, _ + 1 => rfl
  | n + 1, 0 => by
    show cf K (rp K n) 0 = nsm K (C (n + 1) 0) K.one
    rw [B_C n 0, C_zero_right, C_zero_right]
  | n + 1, k + 1 => by
    show K.add (cf K (rp K n) (k + 1)) (K.neg (K.mul (K.neg K.one) (cf K (rp K n) k))) = nsm K (C n k + C n (k + 1)) K.one
    rw [B_C n (k + 1), B_C n k, nsm_add]
    lib_ring

def sRn : Nat → (Nat → R) → Nat → R
  | 0, f => f
  | n + 1, f => sR K (sRn n f)

theorem sRn_low (f : Nat → R) : ∀ n k, k < n → sRn K n f k = K.zero
  | 0, k, h => absurd h (Nat.not_lt_zero k)
  | _ + 1, 0, _ => rfl
  | n + 1, k + 1, h => sRn_low f n k (Nat.lt_of_succ_lt_succ h)

theorem sRn_shift (f : Nat → R) : ∀ n k, sRn K n f (k + n) = f k
  | 0, _ => rfl
  | n + 1, k => sRn_shift f n k

theorem sRn_ext (f g : Nat → R) (hfg : ∀ i, f i = g i) : ∀ n k, sRn K n f k = sRn K n g k
  | 0, k => hfg k
  | n + 1, k => sR_ext K _ _ (fun i => sRn_ext f g hfg n i) k

theorem conv_sRn (c h : Nat → R) : ∀ n k, conv K c (sRn K n h) k = sRn K n (conv K c h) k
  | 0, _ => rfl
  | n + 1, k => by
    show conv K c (sR K (sRn K n h)) k = sR K (sRn K n (conv K c h)) k
    rw [conv_sR]
    exact sR_ext K _ _ (fun i => conv_sRn c h n i) k

theorem conv_delta_right (c : Nat → R) : ∀ k, conv K c (delta K) k = c k := by
  intro k
  induction k generalizing c with
  | zero => show K.mul (c 0) K.one = c 0; rw [K.mul_comm, K.one_mul]
  | succ k ih =>
    show K.add (K.mul (c 0) K.zero) (conv K (fun i => c (i + 1)) (delta K) k) = c (k + 1)
    rw [DetChain.mul_zero, K.zero_add, ih]

theorem rp_add : ∀ m n, rp K (m + n) = rp K m ++ rp K n
  | 0, n => by rw [Nat.zero_add]; rfl
  | m + 1, n => by
    rw [Nat.succ_add]
    show K.neg K.one :: rp K (m + n) = K.neg K.one :: (rp K m ++ rp K n)
    rw [rp_add m n]


/-- **(1 + X)^p = 1 + X^p in characteristic p.** -/
theorem B_p (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hp : nsm K (j + 1 + 1) K.one = K.zero) (k : Nat) : cf K (rp K (j + 1 + 1)) k = K.add (delta K k) (sRn K (j + 1 + 1) (delta K) k) := by
  rw [B_C]
  cases Nat.lt_or_ge k (j + 1 + 1) with
  | inl hk =>
    rw [sRn_low K _ _ k hk, DetChain.add_zero']
    cases k with
    | zero => rw [C_zero_right]; exact K.zero_add _
    | succ k' =>
      match dv_choose j k' hpr (Nat.le.dest hk) with
      | ⟨q, hq⟩ => rw [hq, nsm_char K _ q hp]; rfl
  | inr hk =>
    match Nat.le.dest hk with
    | ⟨m, hm⟩ =>
      rw [← hm, Nat.add_comm (j + 1 + 1) m, sRn_shift]
      cases m with
      | zero =>
        rw [Nat.zero_add, C_self]
        show K.add K.zero K.one = K.add K.zero K.one
        rfl
      | succ m' =>
        rw [show m' + 1 + (j + 1 + 1) = m' + (j + 1 + 1) + 1 by lib_nat, C_above]
        show K.zero = K.add K.zero K.zero
        exact (K.zero_add _).symm

/-- **(1 + X)^(n + p) = (1 + X)^n + X^p (1 + X)^n.** -/
theorem B_step (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hp : nsm K (j + 1 + 1) K.one = K.zero) (n k : Nat) :
    cf K (rp K (n + (j + 1 + 1))) k = K.add (cf K (rp K n) k) (sRn K (j + 1 + 1) (cf K (rp K n)) k) := by
  rw [rp_add, cf_append, conv_ext K _ _ _ (B_p K j hpr hp) k, conv_add, conv_delta_right, conv_sRn]
  rw [sRn_ext K _ _ (conv_delta_right K _) (j + 1 + 1) k]

/-- **Lucas' theorem for two digits**: C(b + a p, c p + d) ≡ C(a, c) C(b, d) (mod p) for b, d < p. -/
theorem lucas (j : Nat) (hpr : ∀ d, Dv d (j + 1 + 1) → d = 1 ∨ d = j + 1 + 1) (hp : nsm K (j + 1 + 1) K.one = K.zero) (b d : Nat) (hb : b < j + 1 + 1) (hd : d < j + 1 + 1) : ∀ a c,
    nsm K (C (b + a * (j + 1 + 1)) (c * (j + 1 + 1) + d)) K.one = nsm K (C a c * C b d) K.one
  | 0, c => by
    rw [Nat.zero_mul, Nat.add_zero]
    cases c with
    | zero => rw [Nat.zero_mul, Nat.zero_add]; show _ = nsm K (1 * C b d) K.one; rw [Nat.one_mul]
    | succ c' =>
      show nsm K (C b ((c' + 1) * (j + 1 + 1) + d)) K.one = nsm K (0 * C b d) K.one
      have hle : b + 1 ≤ (c' + 1) * (j + 1 + 1) + d :=
        Nat.le_trans hb (Nat.le_trans (Nat.le_add_left _ (c' * (j + 1 + 1))) (by rw [Nat.succ_mul]; exact Nat.le_add_right _ _))
      match Nat.le.dest hle with
      | ⟨m, hm⟩ =>
        rw [← hm, show b + 1 + m = m + b + 1 by lib_nat, C_above, Nat.zero_mul]
  | a + 1, c => by
    have e1 : b + (a + 1) * (j + 1 + 1) = (b + a * (j + 1 + 1)) + (j + 1 + 1) := by lib_nat
    rw [← B_C, e1, B_step K j hpr hp]
    cases c with
    | zero =>
      rw [sRn_low K _ _ _ (by rw [Nat.zero_mul, Nat.zero_add]; exact hd), DetChain.add_zero', B_C,
        lucas j hpr hp b d hb hd a 0, C_zero_right, C_zero_right]
    | succ c' =>
      rw [show (c' + 1) * (j + 1 + 1) + d = (c' * (j + 1 + 1) + d) + (j + 1 + 1) by lib_nat, sRn_shift,
        show c' * (j + 1 + 1) + d + (j + 1 + 1) = (c' + 1) * (j + 1 + 1) + d by lib_nat, B_C, B_C,
        lucas j hpr hp b d hb hd a (c' + 1), lucas j hpr hp b d hb hd a c', ← nsm_add]
      show _ = nsm K ((C a c' + C a (c' + 1)) * C b d) K.one
      rw [show (C a c' + C a (c' + 1)) * C b d = C a (c' + 1) * C b d + C a c' * C b d by lib_nat]

end Lucas

#print axioms Lucas.B_C
#print axioms Lucas.sRn_low
#print axioms Lucas.sRn_shift
#print axioms Lucas.sRn_ext
#print axioms Lucas.conv_sRn
#print axioms Lucas.conv_delta_right
#print axioms Lucas.rp_add
#print axioms Lucas.B_p
#print axioms Lucas.B_step
#print axioms Lucas.lucas
