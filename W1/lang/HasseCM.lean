/-
  lang/HasseCM — T43, cycle 28: the Hasse invariant of y² = x³ − x at p = 4k + 5.

  p = J + 2 prime, h = (p − 1)/2. Writing (x³ − x)^h = x^h (x² − 1)^h = x^h Σ_i C(h, i) x^(2i) (−1)^(h−i)
  (Frobenius.ev_row) and summing over x with the power sums of lang/PowerSum:
    ps_low, ps_top, ps_high   Σ_x x^e = 0 (1 ≤ e ≤ p−2), = −1 (e = p−1), = 0 (p ≤ e ≤ 2p−3)
    T, T_cons, T_zero, T_skip, skip_many   Σ_x x^e · ev(x², −1, cs), one coefficient at a time
    cub_factor                x³ − x = x (x² − 1)
    hasse_cm                  for p = 4k + 5:  Σ_x (x³ − x)^((p−1)/2) = −(−1)^(k+1) · C(2k + 2, k + 1)
  Since #E(𝔽_p) = p + 1 + Σ_x χ(x³ − x), this gives a_p ≡ (−1)^(k+1) C((p−1)/2, (p−1)/4) (mod p) at every split
  prime — the Hasse invariant; with |a_p| < 2√p it fixes a_p (next: C((p−1)/2, (p−1)/4) ≡ ±2u (mod p),
  p = u² + v², Gauss).

  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.PowerSum

namespace HasseCM

open FTAChain ZMod YMChain Frobenius

variable (J : Nat)

def ps (e : Nat) : Zp (J + 1) :=
  sumK (ring (J + 1)) (fun x => pw (ring (J + 1)) x e) (CMInert.allZ (J + 1) (J + 1 + 1))

theorem pw_add' {R : Type} (K : DetChain.CRing R) (x : R) (a : Nat) : ∀ b, pw K x (a + b) = K.mul (pw K x a) (pw K x b)
  | 0 => by show pw K x a = K.mul (pw K x a) K.one; rw [K.mul_comm, K.one_mul]
  | b + 1 => by
    show K.mul (pw K x (a + b)) x = K.mul (pw K x a) (K.mul (pw K x b) x)
    rw [pw_add' K x a b, K.mul_assoc]

theorem pw_zero_succ {R : Type} (K : DetChain.CRing R) (r : Nat) : pw K K.zero (r + 1) = K.zero :=
  DetChain.mul_zero K _

theorem ps_low (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (e : Nat) (h1 : 1 ≤ e) (h2 : e ≤ J) :
    ps J e = (ring (J + 1)).zero := by
  cases e with
  | zero => exact absurd h1 (Nat.not_succ_le_zero 0)
  | succ e' => exact PowerSum.power_sum_zero J hpr e' h2

theorem ps_top (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) : ps J (J + 1) = (ring (J + 1)).neg (ring (J + 1)).one :=
  PowerSum.power_sum_top J hpr

theorem ps_high (hpr : ∀ d, Dv d (J + 1 + 1) → d = 1 ∨ d = J + 1 + 1) (r : Nat) (h1 : 1 ≤ r) (h2 : r ≤ J) :
    ps J (J + 1 + r) = (ring (J + 1)).zero := by
  have e : ps J (J + 1 + r) = ps J r := sumK_ext (ring (J + 1)) _ _ (fun x => by
    show pw (ring (J + 1)) x (J + 1 + r) = pw (ring (J + 1)) x r
    by_cases hx : x = (ring (J + 1)).zero
    · rw [hx]
      cases r with
      | zero => exact absurd h1 (Nat.not_succ_le_zero 0)
      | succ r' => rw [pw_zero_succ, ← Nat.add_assoc, pw_zero_succ]
    · rw [pw_add' (ring (J + 1)) x (J + 1) r, unit_pow J hpr x hx, (ring (J + 1)).one_mul]) _
  rw [e]
  exact ps_low J hpr r h1 h2

def evs (x : Zp (J + 1)) (cs : List Nat) : Zp (J + 1) := ev (ring (J + 1)) ((ring (J + 1)).mul x x) ((ring (J + 1)).neg (ring (J + 1)).one) cs

def T (e : Nat) (cs : List Nat) : Zp (J + 1) :=
  sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x e) (evs J x cs)) (CMInert.allZ (J + 1) (J + 1 + 1))

theorem T_cons (e c : Nat) (cs : List Nat) :
    T J e (c :: cs) = (ring (J + 1)).add ((ring (J + 1)).mul (nsm (ring (J + 1)) c (pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) cs.length)) (ps J e)) (T J (e + 2) cs) := by
  have pt : ∀ x : Zp (J + 1), (ring (J + 1)).mul (pw (ring (J + 1)) x e) (evs J x (c :: cs))
      = (ring (J + 1)).add ((ring (J + 1)).mul (nsm (ring (J + 1)) c (pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) cs.length)) (pw (ring (J + 1)) x e)) ((ring (J + 1)).mul (pw (ring (J + 1)) x (e + 2)) (evs J x cs)) :=
    fun x => by
      show (ring (J + 1)).mul (pw (ring (J + 1)) x e) ((ring (J + 1)).add (nsm (ring (J + 1)) c (pw (ring (J + 1)) ((ring (J + 1)).neg (ring (J + 1)).one) cs.length)) ((ring (J + 1)).mul ((ring (J + 1)).mul x x) (evs J x cs))) = _
      rw [(ring (J + 1)).distrib, (ring (J + 1)).mul_comm (pw (ring (J + 1)) x e) (nsm (ring (J + 1)) c _)]
      show _ = (ring (J + 1)).add _ ((ring (J + 1)).mul ((ring (J + 1)).mul ((ring (J + 1)).mul (pw (ring (J + 1)) x e) x) x) (evs J x cs))
      rw [(ring (J + 1)).mul_assoc ((ring (J + 1)).mul (pw (ring (J + 1)) x e) x) x, (ring (J + 1)).mul_assoc (pw (ring (J + 1)) x e) x, ← (ring (J + 1)).mul_assoc x x]
  show sumK (ring (J + 1)) _ _ = _
  rw [sumK_ext (ring (J + 1)) _ _ pt, sumK_add, ← mul_sumK]
  rfl

theorem idx2 (e i : Nat) : e + 2 + 2 * i = e + 2 * (i + 1) := by
  rw [Nat.add_assoc, Nat.add_comm 2 (2 * i)]
  rfl

theorem sumK_zero' {A : Type} : ∀ l : List A, sumK (ring (J + 1)) (fun _ => (ring (J + 1)).zero) l = (ring (J + 1)).zero
  | [] => rfl
  | _ :: l => by
    show (ring (J + 1)).add (ring (J + 1)).zero (sumK (ring (J + 1)) (fun _ => (ring (J + 1)).zero) l) = (ring (J + 1)).zero
    rw [sumK_zero' l, (ring (J + 1)).zero_add]

theorem T_nil (e : Nat) : T J e [] = (ring (J + 1)).zero := by
  show sumK (ring (J + 1)) (fun x => (ring (J + 1)).mul (pw (ring (J + 1)) x e) (ring (J + 1)).zero) _ = _
  rw [sumK_ext (ring (J + 1)) _ (fun _ => (ring (J + 1)).zero) (fun x => DetChain.mul_zero (ring (J + 1)) _), sumK_zero']

theorem T_zero : ∀ (cs : List Nat) (e : Nat), (∀ i, i < cs.length → ps J (e + 2 * i) = (ring (J + 1)).zero) → T J e cs = (ring (J + 1)).zero
  | [], e, _ => T_nil J e
  | c :: cs, e, h => by
    have h0 : ps J e = (ring (J + 1)).zero := h 0 (Nat.zero_lt_succ _)
    rw [T_cons, h0, DetChain.mul_zero, (ring (J + 1)).zero_add]
    exact T_zero cs (e + 2) (fun i hi => by rw [idx2]; exact h (i + 1) (Nat.succ_lt_succ hi))

theorem T_skip (e c : Nat) (cs : List Nat) (h : ps J e = (ring (J + 1)).zero) : T J e (c :: cs) = T J (e + 2) cs := by
  rw [T_cons, h, DetChain.mul_zero, (ring (J + 1)).zero_add]

theorem skip_many (n : Nat) (m : Nat) : ∀ (i j e : Nat), (∀ i', i' < i → ps J (e + 2 * i') = (ring (J + 1)).zero) →
    T J e (Frobenius.listC n j (i + m)) = T J (e + 2 * i) (Frobenius.listC n (j + i) m)
  | 0, j, e, _ => by rw [Nat.zero_add]; rfl
  | i + 1, j, e, h => by
    rw [Nat.succ_add]
    show T J e (Frobenius.C n j :: Frobenius.listC n (j + 1) (i + m)) = _
    rw [T_skip J e _ _ (h 0 (Nat.zero_lt_succ _) : ps J e = _),
      skip_many n m i (j + 1) (e + 2) (fun i' hi' => by rw [idx2]; exact h (i' + 1) (Nat.succ_lt_succ hi')),
      idx2, Nat.add_assoc j 1 i, Nat.add_comm 1 i]

theorem cub_factor (x : Zp (J + 1)) :
    CMInert.cub (ring (J + 1)) x = (ring (J + 1)).mul x ((ring (J + 1)).add ((ring (J + 1)).mul x x) ((ring (J + 1)).neg (ring (J + 1)).one)) := by
  show (ring (J + 1)).add ((ring (J + 1)).mul ((ring (J + 1)).mul x x) x) ((ring (J + 1)).neg x) = _
  rw [(ring (J + 1)).distrib, mul_neg_r (ring (J + 1)), (ring (J + 1)).mul_comm x (ring (J + 1)).one, (ring (J + 1)).one_mul, (ring (J + 1)).mul_comm ((ring (J + 1)).mul x x) x]

theorem ar1 (k : Nat) : 2 * k + 2 + 1 = k + 1 + (k + 2) := by
  rw [Nat.two_mul, Nat.add_assoc k k 2, Nat.add_assoc k (k + 2) 1, Nat.add_assoc k 1 (k + 2), Nat.add_comm 1 (k + 2)]

theorem ar2 (k : Nat) : 2 * k + 2 + 2 * (k + 1) = 2 * (2 * k + 1) + 1 + 1 := by
  show 2 * k + 2 + (2 * k + 2) = 2 * (2 * k) + 2 + 1 + 1
  rw [Nat.two_mul (2 * k), ← Nat.add_assoc, Nat.add_right_comm (2 * k) 2 (2 * k)]

theorem ar3 (k i : Nat) (hi : i ≤ k) : 2 * k + 2 + 2 * i ≤ 2 * (2 * k + 1) + 1 := by
  have a : 2 * k + 2 + 2 * i ≤ 2 * k + 2 + 2 * k := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hi) _
  have b : 2 * k + 2 + 2 * k = 2 * (2 * k + 1) := by
    show 2 * k + 2 + 2 * k = 2 * (2 * k) + 2
    rw [Nat.two_mul (2 * k), Nat.add_right_comm (2 * k) 2 (2 * k)]
  rw [b] at a
  exact Nat.le_succ_of_le a

theorem ar4 (k i : Nat) (hi : i ≤ k) : 2 + 2 * i ≤ 2 * (2 * k + 1) + 1 :=
  Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left 2 (2 * k)) (2 * i)) (ar3 k i hi)

/-- **The Hasse invariant of y² = x³ − x** at p = 4k + 5:
    `Σ_x (x³ − x)^((p−1)/2) = −(−1)^(k+1) C(2k+2, k+1)`. -/
theorem hasse_cm (k : Nat) (hpr : ∀ d, Dv d ((2 * (2 * k + 1) + 1) + 1 + 1) → d = 1 ∨ d = (2 * (2 * k + 1) + 1) + 1 + 1) :
    sumK (ring (2 * (2 * k + 1) + 1 + 1)) (fun x => pw (ring (2 * (2 * k + 1) + 1 + 1)) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x) (2 * k + 2)) (CMInert.allZ ((2 * (2 * k + 1) + 1) + 1) ((2 * (2 * k + 1) + 1) + 1 + 1))
      = (ring (2 * (2 * k + 1) + 1 + 1)).neg (nsm (ring (2 * (2 * k + 1) + 1 + 1)) (Frobenius.C (2 * k + 2) (k + 1)) (pw (ring (2 * (2 * k + 1) + 1 + 1)) ((ring (2 * (2 * k + 1) + 1 + 1)).neg (ring (2 * (2 * k + 1) + 1 + 1)).one) (k + 1))) := by
  have eA : sumK (ring (2 * (2 * k + 1) + 1 + 1)) (fun x => pw (ring (2 * (2 * k + 1) + 1 + 1)) (CMInert.cub (ring (2 * (2 * k + 1) + 1 + 1)) x) (2 * k + 2)) (CMInert.allZ ((2 * (2 * k + 1) + 1) + 1) ((2 * (2 * k + 1) + 1) + 1 + 1))
      = T (2 * (2 * k + 1) + 1) (2 * k + 2) (Frobenius.row (2 * k + 2)) :=
    sumK_ext (ring (2 * (2 * k + 1) + 1 + 1)) _ _ (fun x => by
      rw [cub_factor (2 * (2 * k + 1) + 1) x, pw_mul, ← ev_row]
      rfl) _
  rw [eA, Frobenius.row_eq, ar1 k,
    skip_many (2 * (2 * k + 1) + 1) (2 * k + 2) (k + 2) (k + 1) 0 (2 * k + 2) (fun i' hi' =>
      ps_low (2 * (2 * k + 1) + 1) hpr _ (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_add_right _ _))
        (ar3 k i' (Nat.le_of_lt_succ hi'))),
    Nat.zero_add]
  show T (2 * (2 * k + 1) + 1) (2 * k + 2 + 2 * (k + 1))
    (Frobenius.C (2 * k + 2) (k + 1) :: Frobenius.listC (2 * k + 2) (k + 1 + 1) (k + 1)) = _
  rw [T_cons, Frobenius.len_listC, ar2 k, ps_top (2 * (2 * k + 1) + 1) hpr,
    T_zero (2 * (2 * k + 1) + 1) _ _ (fun i hi => by
      rw [Frobenius.len_listC] at hi
      rw [Nat.add_assoc (2 * (2 * k + 1) + 1 + 1) 2 (2 * i)]
      exact ps_high (2 * (2 * k + 1) + 1) hpr _ (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 1)) (Nat.le_add_right 2 _))
        (ar4 k i (Nat.le_of_lt_succ hi))),
    DetChain.add_zero', mul_neg_r (ring (2 * (2 * k + 1) + 1 + 1)), (ring (2 * (2 * k + 1) + 1 + 1)).mul_comm _ (ring (2 * (2 * k + 1) + 1 + 1)).one, (ring (2 * (2 * k + 1) + 1 + 1)).one_mul]

end HasseCM

#print axioms HasseCM.pw_add'
#print axioms HasseCM.pw_zero_succ
#print axioms HasseCM.ps_low
#print axioms HasseCM.ps_top
#print axioms HasseCM.ps_high
#print axioms HasseCM.T_cons
#print axioms HasseCM.idx2
#print axioms HasseCM.sumK_zero'
#print axioms HasseCM.T_nil
#print axioms HasseCM.T_zero
#print axioms HasseCM.T_skip
#print axioms HasseCM.skip_many
#print axioms HasseCM.cub_factor
#print axioms HasseCM.ar1
#print axioms HasseCM.ar2
#print axioms HasseCM.ar3
#print axioms HasseCM.ar4
#print axioms HasseCM.hasse_cm
