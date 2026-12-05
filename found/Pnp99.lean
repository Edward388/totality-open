/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 99. found/Pnp99 -- r rounds of the restriction game (proof complexity ladder,
  step 1: general resolution; Beame--Pitassi).

  Let M = n * (n + 1) and M = N + L. If every good restriction with t remaining pigeons has
  a wide alive clause in Ws (K >= 1), then for a good restriction with t + r remaining
  pigeons (and one fewer free hole)
      M ^ r <= K rho * N ^ r,
  and for the empty restriction (n + 1 = t + r)
      M ^ r <= (length of Ws) * N ^ r.
  Proved:
    * cntI_le_k, le_ex, add_cancel_r', mul_le_l', mul_assoc', pow_pos': arithmetic;
    * K_mono: K does not grow under ext;
    * round: one round in the form K' * M <= K * N;
    * iter: r rounds;
    * rho0_good, rem0, free0, lcnt_len, iter0: from the empty restriction.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp98

namespace Found.Pnp99

open Found.RootComp (Clause)
open Found.Pnp65 (cntI bv anyI)
open Found.Pnp87 (optEq)
open Found.Pnp90 (isNone)
open Found.Pnp94 (freeH remP Good rank_ex)
open Found.Pnp96 (ext good_ext rem_ext free_ext)
open Found.Pnp97 (lcnt)
open Found.Pnp98 (K wa wa_back step mul_add' mul_le_r mul_pos' lcnt_le)

theorem cntI_le_k (g : Nat -> Bool) : forall k, cntI g k <= k
  | 0 => Nat.le_refl 0
  | k + 1 => by
    show cntI g k + bv (g k) <= k + 1
    refine Nat.add_le_add (cntI_le_k g k) ?_
    cases g k <;> first | exact Nat.zero_le 1 | exact Nat.le_refl 1

theorem le_ex : forall b a : Nat, a <= b -> Exists fun d => b = a + d
  | 0, a, h => Exists.intro 0 (Found.Pnp66.le_zero_eq h).symm
  | b + 1, a, h => by
    cases Nat.lt_or_ge b a with
    | inl l =>
      have e : a = b + 1 := Nat.le_antisymm h l
      exact Exists.intro 0 e.symm
    | inr r =>
      cases le_ex b a r with
      | intro d hd => exact Exists.intro (d + 1) (by rw [hd]; rfl)

theorem add_cancel_r' {a b : Nat} : forall c, a + c <= b + c -> a <= b
  | 0, h => h
  | c + 1, h => add_cancel_r' c (Nat.le_of_succ_le_succ h)

theorem mul_le_l' {a b : Nat} (h : a <= b) (c : Nat) : c * a <= c * b := by
  rw [Nat.mul_comm c a, Nat.mul_comm c b]
  exact mul_le_r h c

theorem mul_assoc' (a b : Nat) : forall c, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    show (a * b) * c + a * b = a * (b * c + b)
    rw [mul_assoc' a b c, mul_add']

theorem pow_pos' {M : Nat} (h : 1 <= M) : forall r, 1 <= M ^ r
  | 0 => Nat.le_refl 1
  | r + 1 => mul_pos' (pow_pos' h r) h

theorem K_mono (n : Nat) (rho : Nat -> Option Nat) (L : Nat) (Ws : List Clause) (i j : Nat) (hi : i < n + 1)
    (hr : rho i = none) (hj : j < n) : K n (ext rho i j) L Ws <= K n rho L Ws :=
  lcnt_le _ _ (fun D h => Found.Pnp62.and_l (wa_back n rho L i j hi hr hj D h)) Ws

/-- One round in multiplicative form. -/
theorem round (n N L K0 K1 F R : Nat) (hM : N + L = n * (n + 1)) (hF : F <= n) (hR : R <= n + 1)
    (hK : K1 <= K0) (hs : (K1 * F) * R + K0 * L <= (K0 * F) * R) : K1 * (n * (n + 1)) <= K0 * N := by
  have hQ : F * R <= n * (n + 1) := Nat.le_trans (mul_le_r hF R) (mul_le_l' hR n)
  cases le_ex _ _ hQ with
  | intro d hd =>
    rw [mul_assoc', mul_assoc'] at hs
    have a : K1 * (n * (n + 1)) + K0 * L <= K0 * (n * (n + 1)) := by
      rw [hd, mul_add', mul_add', Nat.add_right_comm]
      exact Nat.add_le_add hs (mul_le_r hK d)
    have e : K0 * (n * (n + 1)) = K0 * N + K0 * L := by rw [<- hM, mul_add']
    exact add_cancel_r' _ (Nat.le_trans a (Nat.le_of_eq e))

theorem rearr (a e b c d : Nat) (h : a * b <= c * d) : (a * e) * b <= c * (e * d) :=
  calc (a * e) * b = a * (e * b) := mul_assoc' a e b
    _ = a * (b * e) := by rw [Nat.mul_comm e b]
    _ = (a * b) * e := (mul_assoc' a b e).symm
    _ <= (c * d) * e := mul_le_r h e
    _ = c * (d * e) := mul_assoc' c d e
    _ = c * (e * d) := by rw [Nat.mul_comm d e]

theorem succ_inj' {a b : Nat} (h : a + 1 = b + 1) : a = b :=
  Nat.le_antisymm (Nat.le_of_succ_le_succ (Nat.le_of_eq h)) (Nat.le_of_succ_le_succ (Nat.le_of_eq h.symm))

/-- r rounds. -/
theorem iter (n N L t : Nat) (Ws : List Clause) (hM : N + L = n * (n + 1)) (hL : 1 <= L) (ht : 1 <= t)
    (hfin : forall rho, Good n rho -> cntI (freeH n rho) n + 1 = cntI (remP rho) (n + 1) ->
      cntI (remP rho) (n + 1) = t -> 1 <= K n rho L Ws) :
    forall r rho, Good n rho -> cntI (freeH n rho) n + 1 = cntI (remP rho) (n + 1) ->
      cntI (remP rho) (n + 1) = t + r -> (n * (n + 1)) ^ r <= K n rho L Ws * N ^ r
  | 0, rho, hg, hF, hR => by
    show 1 <= K n rho L Ws * 1
    rw [Nat.mul_one]
    exact hfin rho hg hF hR
  | r + 1, rho, hg, hF, hR => by
    have M1 : 1 <= n * (n + 1) := by rw [hM.symm]; exact Nat.le_trans hL (Nat.le_add_left L N)
    have next : forall i j, i < n + 1 -> j < n -> rho i = none -> freeH n rho j = true ->
        Good n (ext rho i j) /\ cntI (freeH n (ext rho i j)) n + 1 = cntI (remP (ext rho i j)) (n + 1) /\
        cntI (remP (ext rho i j)) (n + 1) = t + r := by
      intro i j hi hj hr hf
      have e1 := rem_ext n rho i j hi hr
      have e2 := free_ext n rho i j hi hr hj hf
      refine And.intro (good_ext n rho hg i j hi hr hj hf) (And.intro ?_ ?_)
      · rw [e1, e2] at hF; exact succ_inj' hF
      · rw [e1] at hR; exact succ_inj' hR
    cases Nat.lt_or_ge 0 (K n rho L Ws) with
    | inl kp =>
      cases step n rho L Ws kp hL with
      | intro i hi =>
        cases hi with
        | intro j hj =>
          have nx := next i j hj.1 hj.2.1 hj.2.2.1 hj.2.2.2.1
          have ih := iter n N L t Ws hM hL ht hfin r (ext rho i j) nx.1 nx.2.1 nx.2.2
          have rd := round n N L (K n rho L Ws) (K n (ext rho i j) L Ws) (cntI (freeH n rho) n) (cntI (remP rho) (n + 1))
            hM (cntI_le_k _ n) (cntI_le_k _ (n + 1)) (K_mono n rho L Ws i j hj.1 hj.2.2.1 hj.2.1) hj.2.2.2.2
          show (n * (n + 1)) ^ r * (n * (n + 1)) <= K n rho L Ws * (N ^ r * N)
          refine Nat.le_trans (mul_le_r ih _) ?_
          exact rearr _ _ _ _ _ rd
    | inr k0 =>
      have z : K n rho L Ws = 0 := Found.Pnp66.le_zero_eq k0
      have Rp : 0 < cntI (remP rho) (n + 1) := by rw [hR]; exact Nat.succ_pos _
      have Fp : 0 < cntI (freeH n rho) n := by
        have e : cntI (freeH n rho) n + 1 = t + r + 1 := hF.trans hR
        have e' := succ_inj' e
        rw [e']
        exact Nat.lt_of_lt_of_le ht (Nat.le_add_right t r)
      cases rank_ex _ _ 0 Rp with
      | intro i hi =>
        cases rank_ex _ _ 0 Fp with
        | intro j hj =>
          have hr : rho i = none := Found.Pnp90.isNone_eq _ hi.2.1
          have nx := next i j hi.1 hj.1 hr hj.2.1
          have ih := iter n N L t Ws hM hL ht hfin r (ext rho i j) nx.1 nx.2.1 nx.2.2
          have km := K_mono n rho L Ws i j hi.1 hr hj.1
          rw [z] at km
          have z' : K n (ext rho i j) L Ws = 0 := Found.Pnp66.le_zero_eq km
          rw [z', Found.Pnp97.zero_mul'] at ih
          exact absurd (Nat.lt_of_lt_of_le (pow_pos' M1 r) ih) (Nat.lt_irrefl 0)

def rho0 : Nat -> Option Nat := fun _ => none

theorem cntI_all (g : Nat -> Bool) : forall k, (forall j, j < k -> g j = true) -> cntI g k = k
  | 0, _ => rfl
  | k + 1, h => by
    show cntI g k + bv (g k) = k + 1
    rw [cntI_all g k (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]
    rfl

theorem rem0 (n : Nat) : cntI (remP rho0) (n + 1) = n + 1 := cntI_all _ (n + 1) (fun _ _ => rfl)

theorem free0 (n : Nat) : cntI (freeH n rho0) n = n := by
  refine cntI_all _ n ?_
  intro j _
  show (!(anyI (fun a => optEq (rho0 a) j) (n + 1))) = true
  have z : anyI (fun a => optEq (rho0 a) j) (n + 1) = false := Found.Pnp66.anyI_none _ (n + 1) (fun _ _ => rfl)
  rw [z]
  rfl

theorem rho0_good (n : Nat) : Good n rho0 := by
  refine Good.mk (fun _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h) ?_
  rw [rem0, free0]
  exact Nat.le_refl _

theorem lcnt_len (p : Clause -> Bool) : forall L : List Clause, lcnt p L <= L.length
  | [] => Nat.le_refl 0
  | D :: L => by
    show bv (p D) + lcnt p L <= L.length + 1
    rw [Nat.add_comm]
    refine Nat.add_le_add (lcnt_len p L) ?_
    cases p D <;> first | exact Nat.zero_le 1 | exact Nat.le_refl 1

/-- From the empty restriction. -/
theorem iter0 (n N L t r : Nat) (Ws : List Clause) (hM : N + L = n * (n + 1)) (hL : 1 <= L) (ht : 1 <= t)
    (hn : n + 1 = t + r)
    (hfin : forall rho, Good n rho -> cntI (freeH n rho) n + 1 = cntI (remP rho) (n + 1) ->
      cntI (remP rho) (n + 1) = t -> 1 <= K n rho L Ws) :
    (n * (n + 1)) ^ r <= Ws.length * N ^ r := by
  have h := iter n N L t Ws hM hL ht hfin r rho0 (rho0_good n) (by rw [rem0, free0]) (by rw [rem0]; exact hn)
  exact Nat.le_trans h (mul_le_r (lcnt_len _ Ws) _)

end Found.Pnp99

#print axioms Found.Pnp99.cntI_le_k
#print axioms Found.Pnp99.le_ex
#print axioms Found.Pnp99.add_cancel_r'
#print axioms Found.Pnp99.mul_le_l'
#print axioms Found.Pnp99.mul_assoc'
#print axioms Found.Pnp99.pow_pos'
#print axioms Found.Pnp99.K_mono
#print axioms Found.Pnp99.round
#print axioms Found.Pnp99.rearr
#print axioms Found.Pnp99.succ_inj'
#print axioms Found.Pnp99.iter
#print axioms Found.Pnp99.cntI_all
#print axioms Found.Pnp99.rem0
#print axioms Found.Pnp99.free0
#print axioms Found.Pnp99.rho0_good
#print axioms Found.Pnp99.lcnt_len
#print axioms Found.Pnp99.iter0
