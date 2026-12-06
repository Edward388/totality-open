/-
  lang/HasseEisen — T43, cycle 40: the Hasse invariant of y² = x³ + 1 at split primes p = 6k + 7.

  p = J + 2, h = (p − 1)/2 = 3k + 3. (x³ + 1)^h = Σ_i C(h, i) x^(3i) (Frobenius.ev_row with a = x³, b = 1); summing over
  x with the power sums (PowerSum, HasseCM.ps): the exponent 0 gives p · 1 = 0, the exponents 3i ∈ [3, p − 2] and
  [p, 2p − 3] give 0, and 3i = p − 1 (i = 2k + 2) gives −1:
    ps_zero          Σ_x 1 = 0
    T3, T3_cons, T3_zero, T3_skip, skip3_many    one coefficient at a time
    hasse_eisen      Σ_x (x³ + 1)^((p−1)/2) = −C(3k + 3, 2k + 2)
  So a_p(y² = x³ + 1) ≡ C((p−1)/2, (p−1)/3) (mod p) at every split prime of ℤ[ω] — the companion of CMEisen
  (inert primes) and of HasseCM for ℤ[i].

  Lean 4 core only, proofs by hand (lib_nat), no axioms.
-/
import W1.lang.HasseCM
import W1.lib.Semi

namespace HasseEisen

open FTAChain ZMod YMChain Frobenius HasseCM

variable (J : Nat)

theorem sum_one_partial : ∀ n, n ≤ J + 1 →
    sumK (ring (J + 1)) (fun x => pw (ring (J + 1)) x 0) (CMInert.allZ (J + 1) (n + 1)) = mk (J + 1) (n + 1)
  | 0, _ => by
    show (ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).zero = mk (J + 1) 1
    rw [DetChain.add_zero']; rfl
  | n + 1, hn => by
    show sumK (ring (J + 1)) _ (CMInert.allZ (J + 1) (n + 1) ++ [mk (J + 1) (n + 1)]) = _
    rw [CMInert.sumK_app', sum_one_partial n (Nat.le_of_succ_le hn)]
    show (ring (J + 1)).add (mk (J + 1) (n + 1)) ((ring (J + 1)).add (ring (J + 1)).one (ring (J + 1)).zero) = _
    rw [DetChain.add_zero', TwoPower.mk_add_one]

theorem ps_zero : ps J 0 = (ring (J + 1)).zero := by
  show sumK (ring (J + 1)) (fun x => pw (ring (J + 1)) x 0) (CMInert.allZ (J + 1) (J + 1 + 1)) = _
  rw [sum_one_partial J (J + 1) (Nat.le_refl _)]
  exact Subtype.ext (md_self (J + 1))

def ev3 (x : Zp (J + 1)) (cs : List Nat) : Zp (J + 1) := ev (ring (J + 1)) (pw (ring (J + 1)) x 3) (ring (J + 1)).one cs

def T3 (e : Nat) (cs : List Nat) : Zp (J + 1) :=
  sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x e) (ev3 J x cs)) (CMInert.allZ (J + 1) (J + 1 + 1))

theorem T3_cons (e c : Nat) (cs : List Nat) :
    T3 J e (c :: cs) = (ring (J + 1)).add ((ring (J + 1)).mul (nsm (ring (J + 1)) c (ring (J + 1)).one) (ps J e)) (T3 J (e + 3) cs) := by
  have pt : ∀ x : Zp (J + 1), (ring (J + 1)).mul (pw (ring (J + 1)) x e) (ev3 J x (c :: cs))
      = (ring (J + 1)).add ((ring (J + 1)).mul (nsm (ring (J + 1)) c (ring (J + 1)).one) (pw (ring (J + 1)) x e)) ((ring (J + 1)).mul (pw (ring (J + 1)) x (e + 3)) (ev3 J x cs)) := fun x => by
    show (ring (J + 1)).mul (pw (ring (J + 1)) x e) ((ring (J + 1)).add (nsm (ring (J + 1)) c (pw (ring (J + 1)) (ring (J + 1)).one cs.length)) ((ring (J + 1)).mul (pw (ring (J + 1)) x 3) (ev3 J x cs))) = _
    rw [TwoPower.pwone, (ring (J + 1)).distrib, (ring (J + 1)).mul_comm (pw (ring (J + 1)) x e) (nsm (ring (J + 1)) c _), ← (ring (J + 1)).mul_assoc, ← pw_add' (ring (J + 1)) x e 3]
  show sumK (ring (J + 1)) _ _ = _
  rw [sumK_ext (ring (J + 1)) _ _ pt, sumK_add, ← mul_sumK]
  rfl

theorem T3_nil (e : Nat) : T3 J e [] = (ring (J + 1)).zero := by
  show sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x e) (ring (J + 1)).zero) _ = _
  rw [sumK_ext (ring (J + 1)) _ (fun _ => (ring (J + 1)).zero) (fun x => DetChain.mul_zero (ring (J + 1)) _), sumK_zero']

theorem idx3 (e i : Nat) : e + 3 + 3 * i = e + 3 * (i + 1) := by lib_nat

theorem T3_zero : ∀ (cs : List Nat) (e : Nat), (∀ i, i < cs.length → ps J (e + 3 * i) = (ring (J + 1)).zero) → T3 J e cs = (ring (J + 1)).zero
  | [], e, _ => T3_nil J e
  | c :: cs, e, h => by
    have h0 : ps J e = (ring (J + 1)).zero := h 0 (Nat.zero_lt_succ _)
    rw [T3_cons, h0, DetChain.mul_zero, (ring (J + 1)).zero_add]
    exact T3_zero cs (e + 3) (fun i hi => by rw [idx3]; exact h (i + 1) (Nat.succ_lt_succ hi))

theorem skip3_many (n m : Nat) : ∀ (i j e : Nat), (∀ i', i' < i → ps J (e + 3 * i') = (ring (J + 1)).zero) →
    T3 J e (Frobenius.listC n j (i + m)) = T3 J (e + 3 * i) (Frobenius.listC n (j + i) m)
  | 0, j, e, _ => by rw [Nat.zero_add]; rfl
  | i + 1, j, e, h => by
    rw [Nat.succ_add]
    show T3 J e (Frobenius.C n j :: Frobenius.listC n (j + 1) (i + m)) = _
    have h0 : ps J e = (ring (J + 1)).zero := h 0 (Nat.zero_lt_succ _)
    rw [T3_cons, h0, DetChain.mul_zero, (ring (J + 1)).zero_add,
      skip3_many n m i (j + 1) (e + 3) (fun i' hi' => by rw [idx3]; exact h (i' + 1) (Nat.succ_lt_succ hi')),
      idx3, Nat.add_assoc j 1 i, Nat.add_comm 1 i]

/-- **The Hasse invariant of y² = x³ + 1** at p = 6k + 7:
    `Σ_x (x³ + 1)^((p−1)/2) = −C(3k + 3, 2k + 2)`. -/
theorem hasse_eisen (k : Nat) (hpr : ∀ d, Dv d ((6 * k + 5) + 1 + 1) → d = 1 ∨ d = (6 * k + 5) + 1 + 1) :
    sumK (ring ((6 * k + 5) + 1)) (fun x => pw (ring ((6 * k + 5) + 1)) ((ring ((6 * k + 5) + 1)).add (pw (ring ((6 * k + 5) + 1)) x 3) (ring ((6 * k + 5) + 1)).one) (3 * k + 3)) (CMInert.allZ ((6 * k + 5) + 1) ((6 * k + 5) + 1 + 1))
      = (ring ((6 * k + 5) + 1)).neg (nsm (ring ((6 * k + 5) + 1)) (Frobenius.C (3 * k + 3) (2 * k + 2)) (ring ((6 * k + 5) + 1)).one) := by
  have eA : sumK (ring ((6 * k + 5) + 1)) (fun x => pw (ring ((6 * k + 5) + 1)) ((ring ((6 * k + 5) + 1)).add (pw (ring ((6 * k + 5) + 1)) x 3) (ring ((6 * k + 5) + 1)).one) (3 * k + 3)) (CMInert.allZ ((6 * k + 5) + 1) ((6 * k + 5) + 1 + 1))
      = T3 (6 * k + 5) 0 (Frobenius.row (3 * k + 3)) :=
    sumK_ext (ring ((6 * k + 5) + 1)) _ _ (fun x => by
      show _ = (ring ((6 * k + 5) + 1)).mul (ring ((6 * k + 5) + 1)).one (ev3 (6 * k + 5) x (Frobenius.row (3 * k + 3)))
      rw [(ring ((6 * k + 5) + 1)).one_mul, ev3, ev_row]) _
  rw [eA, Frobenius.row_eq, show 3 * k + 3 + 1 = (2 * k + 2) + (k + 2) by lib_nat,
    skip3_many (6 * k + 5) (3 * k + 3) (k + 2) (2 * k + 2) 0 0 (fun i' hi' => by
      cases i' with
      | zero => exact ps_zero (6 * k + 5)
      | succ i'' =>
        apply ps_low (6 * k + 5) hpr
        · rw [show 0 + 3 * (i'' + 1) = 1 + (3 * i'' + 2) by lib_nat]; exact Nat.le_add_right 1 _
        · have hi : i'' ≤ 2 * k := Nat.le_of_succ_le_succ (Nat.le_of_lt_succ hi')
          have a : 0 + 3 * (i'' + 1) ≤ 0 + 3 * (2 * k + 1) := Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.succ_le_succ hi)) 0
          exact Nat.le_trans a (by rw [show 0 + 3 * (2 * k + 1) = 6 * k + 3 by lib_nat]; exact Nat.le_succ_of_le (Nat.le_succ _)))]
  rw [show 0 + (2 * k + 2) = 2 * k + 2 by lib_nat]
  show T3 (6 * k + 5) (0 + 3 * (2 * k + 2)) (Frobenius.C (3 * k + 3) (2 * k + 2) :: Frobenius.listC (3 * k + 3) (2 * k + 2 + 1) (k + 1)) = _
  rw [T3_cons, show 0 + 3 * (2 * k + 2) = (6 * k + 5) + 1 by lib_nat, ps_top (6 * k + 5) hpr,
    T3_zero (6 * k + 5) _ _ (fun i hi => by
      rw [Frobenius.len_listC] at hi
      rw [show (6 * k + 5) + 1 + 3 + 3 * i = (6 * k + 5) + 1 + (3 * i + 3) by lib_nat]
      apply ps_high (6 * k + 5) hpr
      · exact Nat.le_add_left 1 _
      · have a : 3 * i + 3 ≤ 3 * k + 3 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 (Nat.le_of_lt_succ hi)) 3
        exact Nat.le_trans a (by rw [show 6 * k + 5 = (3 * k + 3) + (3 * k + 2) by lib_nat]; exact Nat.le_add_right _ _)),
    DetChain.add_zero', mul_neg_r (ring ((6 * k + 5) + 1)), (ring ((6 * k + 5) + 1)).mul_comm _ (ring ((6 * k + 5) + 1)).one, (ring ((6 * k + 5) + 1)).one_mul]

end HasseEisen

#print axioms HasseEisen.sum_one_partial
#print axioms HasseEisen.ps_zero
#print axioms HasseEisen.T3_cons
#print axioms HasseEisen.T3_nil
#print axioms HasseEisen.idx3
#print axioms HasseEisen.T3_zero
#print axioms HasseEisen.skip3_many
#print axioms HasseEisen.hasse_eisen
