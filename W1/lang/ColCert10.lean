/-
  lang/ColCert10 — T21, cycle 822: **division with remainder without `%`** (for the box covering every class of H₁).
    step, dm    division by e + 1 by structural recursion, carrying (q, r, s) with r + s = e (no Nat subtraction)
    dm_spec     n = r + (e + 1) q and r + s = e
    ediv        every integer z is r + (e + 1) q with 0 ≤ r ≤ e (r + s = e)
    cover       if F_i · x = r_i + d_i q_i for all i, then x ≡ Σ r_i W_i modulo the rows (with explicit coefficients)
  Lean 4 core only, proofs by hand, no axioms.
-/
import W1.lang.ColCert8

namespace ColCert10

/-- one step of division by e + 1 on (quotient, remainder, e − remainder). -/
def step : Nat × Nat × Nat → Nat × Nat × Nat
  | (q, r, 0) => (q + 1, 0, r)
  | (q, r, s + 1) => (q, r + 1, s)

/-- (n / (e + 1), n % (e + 1), e − n % (e + 1)) by counting up. -/
def dm (e : Nat) : Nat → Nat × Nat × Nat
  | 0 => (0, 0, e)
  | n + 1 => step (dm e n)

theorem step_spec (e n : Nat) : ∀ p : Nat × Nat × Nat, n = p.2.1 + (e + 1) * p.1 → p.2.1 + p.2.2 = e →
    n + 1 = (step p).2.1 + (e + 1) * (step p).1 ∧ (step p).2.1 + (step p).2.2 = e
  | (q, r, 0), h1, h2 => by
    have h1' : n = r + (e + 1) * q := h1
    have h2' : r + 0 = e := h2
    show n + 1 = 0 + (e + 1) * (q + 1) ∧ 0 + r = e
    constructor
    · rw [h1', ← h2']
      lib_nat
    · rw [← h2']
      lib_nat
  | (q, r, s + 1), h1, h2 => by
    have h1' : n = r + (e + 1) * q := h1
    have h2' : r + (s + 1) = e := h2
    show n + 1 = (r + 1) + (e + 1) * q ∧ (r + 1) + s = e
    constructor
    · rw [h1']
      lib_nat
    · rw [← h2']
      lib_nat

/-- **division by e + 1**: n = r + (e + 1) q with r + s = e. -/
theorem dm_spec (e : Nat) : ∀ n : Nat, n = (dm e n).2.1 + (e + 1) * (dm e n).1 ∧ (dm e n).2.1 + (dm e n).2.2 = e
  | 0 => And.intro (by show 0 = 0 + (e + 1) * 0; lib_nat) (by show 0 + e = e; lib_nat)
  | n + 1 => step_spec e n (dm e n) (dm_spec e n).1 (dm_spec e n).2

/-- **every integer has a remainder in [0, e]**: z = r + (e + 1) q with r + s = e. -/
theorem ediv (e : Nat) (z : Int) : ∃ (q : Int) (r s : Nat), r + s = e ∧ z = (r : Int) + ((e + 1 : Nat) : Int) * q := by
  cases z with
  | ofNat n =>
    have h := dm_spec e n
    have c : (((dm e n).2.1 + (e + 1) * (dm e n).1 : Nat) : Int)
        = ((dm e n).2.1 : Int) + ((e + 1 : Nat) : Int) * ((dm e n).1 : Int) := rfl
    exact ⟨((dm e n).1 : Int), (dm e n).2.1, (dm e n).2.2, h.2, (congrArg Int.ofNat h.1).trans c⟩
  | negSucc n =>
    have h := dm_spec e n
    refine ⟨-(((dm e n).1 : Int) + 1), (dm e n).2.2, (dm e n).2.1, ?_, ?_⟩
    · show (dm e n).2.2 + (dm e n).2.1 = e
      rw [Nat.add_comm]
      exact h.2
    · generalize (dm e n).1 = q at h ⊢
      generalize (dm e n).2.1 = r at h ⊢
      generalize (dm e n).2.2 = s at h ⊢
      have e1 : Int.negSucc n = -((n : Int) + 1) := rfl
      rw [e1, h.1, ← h.2]
      have c1 : ((r + (r + s + 1) * q : Nat) : Int) = (r : Int) + ((r : Int) + (s : Int) + 1) * (q : Int) := rfl
      have c2 : ((r + s + 1 : Nat) : Int) = (r : Int) + (s : Int) + 1 := rfl
      rw [c1, c2]
      lib_int

/-- the free coordinate's "remainder" is the value itself: z = z + 0·0. -/
theorem free_rem (z : Int) : z = z + 0 * 0 := by lib_int

open ColCert2 ColCert6 ColCert8 in
/-- **covering**: if x ≡ Σ g_i W_i (hrep), g_i = r_i + d_i q_i (hag) and d_i W_i = Σ_k B_ik r_k (hB), then
    x ≡ Σ r_i W_i modulo the rows, with coefficients Σ_c x_c a_c + Σ_i q_i B_i. -/
theorem cover (M Ws As G Bs : List (List Int)) (ds qs rs x : List Int) (X : Nat → Int)
    (hrep : ∀ j, nth0 (lcomb (lcomb x As) M) j + nth0 (lcomb (lcomb x G) Ws) j = X j)
    (hag : Agree Ws.length (lcomb x G) (vadd rs (mulL ds qs)) 0)
    (hB : Bs.map (fun B => lcomb B M) = scl ds Ws) (j : Nat) :
    nth0 (lcomb (vadd (lcomb x As) (lcomb qs Bs)) M) j + nth0 (lcomb rs Ws) j = X j := by
  have hag' : Agree (Ws.map (fun w => nth0 w j)).length (lcomb x G) (vadd rs (mulL ds qs)) 0 := by
    rw [len_map]
    exact hag
  have e : nth0 (lcomb (lcomb x G) Ws) j = nth0 (lcomb rs Ws) j + nth0 (lcomb (lcomb qs Bs) M) j := by
    rw [nth0_lcomb, dot_comm, dot_dotN, dotN_congr _ _ _ 0 hag', ← dot_dotN, dot_comm, ← nth0_lcomb,
      nth0_lcomb_vadd, lcomb_scl, ← hB, lcomb_map]
  rw [nth0_lcomb_vadd, ← hrep j, e]
  lib_int

/-- mapping a concatenation (rows to rows). -/
theorem mapL_app (f : List Int → List Int) : ∀ A B : List (List Int), (A ++ B).map f = A.map f ++ B.map f
  | [], _ => rfl
  | a :: A, B => congrArg (f a :: ·) (mapL_app f A B)

/-- gluing two chunks of a row-image certificate: A.map f = CA.map g and B.map f = CB.map g. -/
theorem pres_app (f g : List Int → List Int) (A B CA CB : List (List Int))
    (ha : A.map f = CA.map g) (hb : B.map f = CB.map g) : (A ++ B).map f = (CA ++ CB).map g := by
  rw [mapL_app, mapL_app, ha, hb]

end ColCert10

#print axioms ColCert10.step_spec
#print axioms ColCert10.dm_spec
#print axioms ColCert10.ediv
#print axioms ColCert10.cover
#print axioms ColCert10.free_rem
#print axioms ColCert10.mapL_app
#print axioms ColCert10.pres_app
