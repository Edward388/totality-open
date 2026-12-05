/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T96b. found/EffectiveK1 — realizability over Kleene's first algebra
  (codes = μ-recursive programs MR of T207 with their relational semantics
  Ev), the effective-topos point:
  * a numbering of programs: enc : MR → ℕ with a decoder (dec_enc), built
    on the pairing ⟨a,b⟩ = 2^a(2b+1) with hand-written parity/halving;
  * Ev is deterministic;
  * Church's thesis is realized (a realizer of ∀n∃m φ is a program);
  * ∀n (H n ∨ ¬H n) has no realizer, for H n = "program n halts on n"
    (diagonal: the program μt.d(n) halts on n exactly when d says no).

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ChurchTuring3

namespace Found

namespace K1

open CT3 Rec

/-! ## pairing ⟨a,b⟩ = 2^a (2b+1) -/

def dbl (n : Nat) : Nat := n + n

def pr : Nat → Nat → Nat
  | 0, b => dbl b + 1
  | a + 1, b => dbl (pr a b)

/-- parity: n = 2q + r -/
def par : Nat → Bool × Nat
  | 0 => (false, 0)
  | 1 => (true, 0)
  | n + 2 => ((par n).1, (par n).2 + 1)

theorem par_dbl : (n : Nat) → par (dbl n) = (false, n)
  | 0 => rfl
  | n + 1 => by
    show par (n + 1 + (n + 1)) = _
    have e : n + 1 + (n + 1) = (n + n) + 2 := by
      rw [Nat.add_succ, Nat.succ_add]
    rw [e]
    show ((par (dbl n)).1, (par (dbl n)).2 + 1) = _
    rw [par_dbl n]

theorem par_dbl1 : (n : Nat) → par (dbl n + 1) = (true, n)
  | 0 => rfl
  | n + 1 => by
    have e : dbl (n + 1) + 1 = (dbl n + 1) + 2 := by
      show n + 1 + (n + 1) + 1 = n + n + 1 + 2
      rw [Nat.add_succ (n + 1) n, Nat.succ_add n n]
    rw [e]
    show ((par (dbl n + 1)).1, (par (dbl n + 1)).2 + 1) = _
    rw [par_dbl1 n]

def unp : Nat → Nat → Nat × Nat
  | 0, _ => (0, 0)
  | f + 1, w => match par w with
    | (true, q) => (0, q)
    | (false, q) => ((unp f q).1 + 1, (unp f q).2)

theorem unp_pr : (a b f : Nat) → a < f → unp f (pr a b) = (a, b)
  | 0, b, f + 1, _ => by
    show (match par (dbl b + 1) with
      | (true, q) => (0, q)
      | (false, q) => ((unp f q).1 + 1, (unp f q).2)) = _
    rw [par_dbl1]
  | a + 1, b, f + 1, h => by
    show (match par (dbl (pr a b)) with
      | (true, q) => (0, q)
      | (false, q) => ((unp f q).1 + 1, (unp f q).2)) = _
    rw [par_dbl]
    show ((unp f (pr a b)).1 + 1, (unp f (pr a b)).2) = _
    rw [unp_pr a b f (Nat.lt_of_succ_lt_succ h)]
  | _, _, 0, h => absurd h (Nat.not_lt_zero _)

theorem pr_ge : (a b : Nat) → a + b < pr a b
  | 0, b => by
    show 0 + b < b + b + 1
    rw [Nat.zero_add]
    exact Nat.lt_succ_of_le (Nat.le_add_left b b)
  | a + 1, b => by
    show a + 1 + b < pr a b + pr a b
    have h := pr_ge a b
    have h1 : a + 1 + b ≤ pr a b := by
      rw [Nat.add_right_comm]
      exact h
    exact Nat.lt_of_le_of_lt h1 (Nat.lt_add_of_pos_right (Nat.lt_of_le_of_lt (Nat.zero_le _) h))

def unpS (w : Nat) : Nat × Nat := unp w w

theorem unpS_pr (a b : Nat) : unpS (pr a b) = (a, b) :=
  unp_pr a b _ (Nat.lt_of_le_of_lt (Nat.le_add_right a b) (pr_ge a b))

/-! ## numbering of programs -/

mutual
def enc : MR → Nat
  | .zero => pr 0 0
  | .succ => pr 1 0
  | .proj i => pr 2 i
  | .comp f gs => pr 3 (pr (enc f) (encL gs))
  | .prec f g => pr 4 (pr (enc f) (enc g))
  | .mu f => pr 5 (enc f)
def encL : List MR → Nat
  | [] => 0
  | g :: gs => pr (enc g) (encL gs) + 1
end

mutual
def dec : Nat → Nat → MR
  | 0, _ => .zero
  | f + 1, n => match (unpS n).1 with
    | 0 => .zero
    | 1 => .succ
    | 2 => .proj (unpS n).2
    | 3 => .comp (dec f (unpS (unpS n).2).1) (decL f (unpS (unpS n).2).2)
    | 4 => .prec (dec f (unpS (unpS n).2).1) (dec f (unpS (unpS n).2).2)
    | 5 => .mu (dec f (unpS n).2)
    | _ + 6 => .zero
def decL : Nat → Nat → List MR
  | 0, _ => []
  | _ + 1, 0 => []
  | f + 1, n + 1 => dec f (unpS n).1 :: decL f (unpS n).2
end

theorem lt_pr_l (a b : Nat) : a < pr a b := Nat.lt_of_le_of_lt (Nat.le_add_right a b) (pr_ge a b)
theorem lt_pr_r (a b : Nat) : b < pr a b := Nat.lt_of_le_of_lt (Nat.le_add_left b a) (pr_ge a b)

mutual
theorem dec_enc : (g : MR) → (f : Nat) → enc g < f → dec f (enc g) = g
  | .zero, f + 1, _ => by unfold enc dec; rw [unpS_pr]
  | .succ, f + 1, _ => by unfold enc dec; rw [unpS_pr]
  | .proj i, f + 1, _ => by unfold enc dec; rw [unpS_pr]
  | .comp g gs, f + 1, h => by
    unfold enc dec
    rw [unpS_pr]
    show MR.comp (dec f (unpS (pr (enc g) (encL gs))).1) (decL f (unpS (pr (enc g) (encL gs))).2) = _
    rw [unpS_pr]
    have h1 : pr (enc g) (encL gs) < f + 1 := Nat.lt_trans (lt_pr_r 3 _) h
    rw [dec_enc g f (Nat.lt_of_lt_of_le (lt_pr_l _ _) (Nat.le_of_lt_succ h1)),
        decL_encL gs f (Nat.lt_of_lt_of_le (lt_pr_r _ _) (Nat.le_of_lt_succ h1))]
  | .prec g k, f + 1, h => by
    unfold enc dec
    rw [unpS_pr]
    show MR.prec (dec f (unpS (pr (enc g) (enc k))).1) (dec f (unpS (pr (enc g) (enc k))).2) = _
    rw [unpS_pr]
    have h1 : pr (enc g) (enc k) < f + 1 := Nat.lt_trans (lt_pr_r 4 _) h
    rw [dec_enc g f (Nat.lt_of_lt_of_le (lt_pr_l _ _) (Nat.le_of_lt_succ h1)),
        dec_enc k f (Nat.lt_of_lt_of_le (lt_pr_r _ _) (Nat.le_of_lt_succ h1))]
  | .mu g, f + 1, h => by
    unfold enc dec
    rw [unpS_pr]
    show MR.mu (dec f (enc g)) = _
    rw [dec_enc g f (Nat.lt_of_lt_of_le (lt_pr_r 5 _) (Nat.le_of_lt_succ h))]
  | _, 0, h => absurd h (Nat.not_lt_zero _)
theorem decL_encL : (gs : List MR) → (f : Nat) → encL gs < f → decL f (encL gs) = gs
  | [], f + 1, _ => rfl
  | g :: gs, f + 1, h => by
    show dec f (unpS (pr (enc g) (encL gs))).1 :: decL f (unpS (pr (enc g) (encL gs))).2 = _
    rw [unpS_pr]
    have h1 : pr (enc g) (encL gs) < f := Nat.lt_of_succ_lt_succ h
    rw [dec_enc g f (Nat.lt_trans (lt_pr_l _ _) h1), decL_encL gs f (Nat.lt_trans (lt_pr_r _ _) h1)]
  | _, 0, h => absurd h (Nat.not_lt_zero _)
end

/-- the program numbered n -/
def prog (n : Nat) : MR := dec (n + 1) n

theorem prog_enc (g : MR) : prog (enc g) = g := dec_enc g _ (Nat.lt_succ_self _)

/-! ## determinism -/

def hdN : List Nat → Nat
  | [] => 0
  | a :: _ => a

def tlN : List Nat → List Nat
  | [] => []
  | _ :: l => l

def isNilB : List Nat → Bool
  | [] => true
  | _ :: _ => false

def getF : MR → MR
  | .zero => .zero
  | .succ => .zero
  | .proj _ => .zero
  | .comp f _ => f
  | .prec f _ => f
  | .mu f => f

def getG : MR → MR
  | .zero => .zero
  | .succ => .zero
  | .proj _ => .zero
  | .comp _ _ => .zero
  | .prec _ g => g
  | .mu _ => .zero

def getGs : MR → List MR
  | .zero => []
  | .succ => []
  | .proj _ => []
  | .comp _ gs => gs
  | .prec _ _ => []
  | .mu _ => []

def tag : MR → Nat
  | .zero => 0
  | .succ => 1
  | .proj _ => 2
  | .comp _ _ => 3
  | .prec _ _ => 4
  | .mu _ => 5

def hdM : List MR → MR
  | [] => .zero
  | g :: _ => g

def tlM : List MR → List MR
  | [] => []
  | _ :: l => l

def isNilM : List MR → Bool
  | [] => true
  | _ :: _ => false

/-! Inversion lemmas with variable indices: `cases` on a derivation whose index is a
  constructor application unifies through injEq lemmas (propext), so every inversion
  goes through equations and projection functions instead. -/

theorem beq_refl' : (n : Nat) → Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_refl' n

theorem tag_ne' {m m' : MR} (e : m = m') (h : Nat.beq (tag m) (tag m') = false) : False :=
  Bool.noConfusion (h.symm.trans ((congrArg (fun x => Nat.beq (tag x) (tag m')) e).trans (beq_refl' (tag m'))))

theorem inv_zero {h a v} (d : Ev h a v) (eh : h = .zero) : v = 0 := by
  cases d with
  | zero => rfl
  | succ => exact (tag_ne' eh rfl).elim
  | proj => exact (tag_ne' eh rfl).elim
  | comp => exact (tag_ne' eh rfl).elim
  | precNil => exact (tag_ne' eh rfl).elim
  | prec0 => exact (tag_ne' eh rfl).elim
  | precS => exact (tag_ne' eh rfl).elim
  | mu => exact (tag_ne' eh rfl).elim

theorem inv_succ {h a v} (d : Ev h a v) (eh : h = .succ) : v = nth a 0 + 1 := by
  cases d with
  | succ => rfl
  | zero => exact (tag_ne' eh rfl).elim
  | proj => exact (tag_ne' eh rfl).elim
  | comp => exact (tag_ne' eh rfl).elim
  | precNil => exact (tag_ne' eh rfl).elim
  | prec0 => exact (tag_ne' eh rfl).elim
  | precS => exact (tag_ne' eh rfl).elim
  | mu => exact (tag_ne' eh rfl).elim

def projIdx : MR → Nat
  | .zero => 0
  | .succ => 0
  | .proj i => i
  | .comp _ _ => 0
  | .prec _ _ => 0
  | .mu _ => 0

theorem inv_proj {h a v i} (d : Ev h a v) (eh : h = .proj i) : v = nth a i := by
  cases d with
  | proj j => exact congrArg (nth a) (congrArg projIdx eh)
  | zero => exact (tag_ne' eh rfl).elim
  | succ => exact (tag_ne' eh rfl).elim
  | comp => exact (tag_ne' eh rfl).elim
  | precNil => exact (tag_ne' eh rfl).elim
  | prec0 => exact (tag_ne' eh rfl).elim
  | precS => exact (tag_ne' eh rfl).elim
  | mu => exact (tag_ne' eh rfl).elim

theorem inv_comp {h a v f gs} (d : Ev h a v) (eh : h = .comp f gs) : ∃ bs, EvL gs a bs ∧ Ev f bs v := by
  cases d with
  | @comp f' gs' _ bs _ l e =>
    have hf : f' = f := congrArg getF eh
    have hg : gs' = gs := congrArg getGs eh
    subst hf hg
    exact ⟨bs, l, e⟩
  | zero => exact (tag_ne' eh rfl).elim
  | succ => exact (tag_ne' eh rfl).elim
  | proj => exact (tag_ne' eh rfl).elim
  | precNil => exact (tag_ne' eh rfl).elim
  | prec0 => exact (tag_ne' eh rfl).elim
  | precS => exact (tag_ne' eh rfl).elim
  | mu => exact (tag_ne' eh rfl).elim

theorem inv_mu {h a v f} (d : Ev h a v) (eh : h = .mu f) : MuS f a 0 v := by
  cases d with
  | @mu f' _ _ m =>
    have hf : f' = f := congrArg getF eh
    subst hf
    exact m
  | zero => exact (tag_ne' eh rfl).elim
  | succ => exact (tag_ne' eh rfl).elim
  | proj => exact (tag_ne' eh rfl).elim
  | comp => exact (tag_ne' eh rfl).elim
  | precNil => exact (tag_ne' eh rfl).elim
  | prec0 => exact (tag_ne' eh rfl).elim
  | precS => exact (tag_ne' eh rfl).elim

/-- prec-shaped derivations: the three cases, by the shape of the arguments -/
theorem inv_prec {h a v f g} (d : Ev h a v) (eh : h = .prec f g) :
    (a = [] ∧ Ev f [] v) ∨ (∃ rest, a = 0 :: rest ∧ Ev f rest v) ∨
    (∃ k rest v0, a = (k + 1) :: rest ∧ Ev (.prec f g) (k :: rest) v0 ∧ Ev g (k :: v0 :: rest) v) := by
  cases d with
  | @precNil f' g' _ e =>
    have hf : f' = f := congrArg getF eh
    subst hf
    exact Or.inl ⟨rfl, e⟩
  | @prec0 f' g' rest _ e =>
    have hf : f' = f := congrArg getF eh
    subst hf
    exact Or.inr (Or.inl ⟨rest, rfl, e⟩)
  | @precS f' g' k rest v0 _ p e =>
    have hf : f' = f := congrArg getF eh
    have hg : g' = g := congrArg getG eh
    subst hf hg
    exact Or.inr (Or.inr ⟨k, rest, v0, rfl, p, e⟩)
  | zero => exact (tag_ne' eh rfl).elim
  | succ => exact (tag_ne' eh rfl).elim
  | proj => exact (tag_ne' eh rfl).elim
  | comp => exact (tag_ne' eh rfl).elim
  | mu => exact (tag_ne' eh rfl).elim

theorem invL {gs a bs} (d : EvL gs a bs) :
    (gs = [] ∧ bs = []) ∨ (∃ b bs', bs = b :: bs' ∧ Ev (hdM gs) a b ∧ EvL (tlM gs) a bs') := by
  cases d with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons g gs' _ b bs' e l => exact Or.inr ⟨b, bs', rfl, e, l⟩

mutual
theorem ev_det : {h : MR} → {a : List Nat} → {v v' : Nat} → Ev h a v → Ev h a v' → v = v'
  | _, _, _, _, .zero _, d => (inv_zero d rfl).symm
  | _, _, _, _, .succ _, d => (inv_succ d rfl).symm
  | _, _, _, _, .proj _ _, d => (inv_proj d rfl).symm
  | _, _, _, _, .comp l1 e1, d => match inv_comp d rfl with
    | ⟨_, l2, e2⟩ => by
      have hb := evL_det l1 l2
      subst hb
      exact ev_det e1 e2
  | _, _, _, _, .precNil e1, d => match inv_prec d rfl with
    | Or.inl ⟨_, e2⟩ => ev_det e1 e2
    | Or.inr (Or.inl ⟨_, ea, _⟩) => Bool.noConfusion (congrArg isNilB ea)
    | Or.inr (Or.inr ⟨_, _, _, ea, _, _⟩) => Bool.noConfusion (congrArg isNilB ea)
  | _, _, _, _, .prec0 (rest := rest) e1, d => match inv_prec d rfl with
    | Or.inl ⟨ea, _⟩ => Bool.noConfusion (congrArg isNilB ea)
    | Or.inr (Or.inl ⟨rest', ea, e2⟩) => by
      have hr : rest = rest' := congrArg tlN ea
      subst hr
      exact ev_det e1 e2
    | Or.inr (Or.inr ⟨_, _, _, ea, _, _⟩) => Nat.noConfusion (congrArg hdN ea)
  | _, _, _, _, .precS (k := k) (rest := rest) p1 e1, d => match inv_prec d rfl with
    | Or.inl ⟨ea, _⟩ => Bool.noConfusion (congrArg isNilB ea)
    | Or.inr (Or.inl ⟨_, ea, _⟩) => Nat.noConfusion (congrArg hdN ea)
    | Or.inr (Or.inr ⟨k', rest', _, ea, p2, e2⟩) => by
      have hk : k = k' := Nat.succ.inj (congrArg hdN ea)
      have hr : rest = rest' := congrArg tlN ea
      subst hk hr
      have hv := ev_det p1 p2
      subst hv
      exact ev_det e1 e2
  | _, _, _, _, .mu m1, d => muS_det m1 (inv_mu d rfl)
theorem evL_det : {gs : List MR} → {a bs bs' : List Nat} → EvL gs a bs → EvL gs a bs' → bs = bs'
  | _, _, _, _, .nil _, d => match invL d with
    | Or.inl ⟨_, e⟩ => e.symm
    | Or.inr ⟨_, _, _, _, _⟩ => by
      cases d with
      | nil => rfl
  | _, _, _, _, .cons e1 l1, d => match invL d with
    | Or.inl ⟨eg, _⟩ => Bool.noConfusion (congrArg isNilM eg)
    | Or.inr ⟨_, _, eb, e2, l2⟩ => by
      rw [eb, ev_det e1 e2, evL_det l1 l2]
theorem muS_det : {f : MR} → {a : List Nat} → {j n n' : Nat} → MuS f a j n → MuS f a j n' → n = n'
  | _, _, _, _, _, .stop e1, d => by
    cases d with
    | stop _ => rfl
    | next e2 _ => exact Nat.noConfusion (ev_det e1 e2)
  | _, _, _, _, _, .next e1 m1, d => by
    cases d with
    | stop e2 => exact Nat.noConfusion (ev_det e1 e2)
    | next _ m2 => exact muS_det m1 m2
end

/-! ## realizability: Church's thesis, and the failure of decidability of halting -/

/-- e realizes ∀n ∃m φ n m -/
def RealizesAE (e : MR) (φ : Nat → Nat → Prop) : Prop := ∀ n, ∃ m, Ev e [n] m ∧ φ n m

/-- Church's thesis: a realized ∀∃ statement has a program computing its witnesses -/
theorem church_thesis (φ : Nat → Nat → Prop) (e : MR) (h : RealizesAE e φ) :
    ∃ g : MR, ∀ n, ∃ m, Ev g [n] m ∧ φ n m := ⟨e, h⟩

/-- e realizes ∀n (P n ∨ ¬P n): it answers 1 for P and 0 for ¬P -/
def RealizesDec (e : MR) (P : Nat → Prop) : Prop :=
  ∀ n, (Ev e [n] 1 ∧ P n) ∨ (Ev e [n] 0 ∧ ¬ P n)

def Halts (n : Nat) : Prop := ∃ v, Ev (prog n) [n] v

/-- the diagonal program for a candidate decider d: μt. d(n) -/
def diag (d : MR) : MR := .mu (.comp d [.proj 1])

theorem diag_halts (d : MR) (n : Nat) (h : Ev d [n] 0) : Ev (diag d) [n] 0 :=
  .mu (.stop (.comp (.cons (.proj 1 [0, n]) (.nil _)) h))

theorem diag_mu (d : MR) (n : Nat) (h : Ev d [n] 1) : (f : MR) → (a : List Nat) → (j w : Nat) →
    MuS f a j w → f = .comp d [.proj 1] → a = [n] → False
  | _, _, _, _, .stop e, hf, ha => by
    subst hf ha
    match inv_comp e rfl with
    | ⟨bs, l, e'⟩ => match invL l with
      | Or.inl ⟨eg, _⟩ => exact Bool.noConfusion (congrArg isNilM eg)
      | Or.inr ⟨b, bs', eb, ep, l'⟩ =>
        have eb' : bs' = [] := evL_det l' (EvL.nil _)
        have hb : b = n := inv_proj ep rfl
        have e'' : Ev d [n] 0 := by rw [eb, eb', hb] at e'; exact e'
        exact Nat.noConfusion (ev_det h e'')
  | _, _, _, _, .next _ ms, hf, ha => diag_mu d n h _ _ _ _ ms hf ha

theorem diag_diverges (d : MR) (n : Nat) (h : Ev d [n] 1) : ∀ v, ¬ Ev (diag d) [n] v := by
  intro v hv
  cases hv with
  | mu m =>
    exact diag_mu d n h _ _ _ _ m rfl rfl

/-- ∀n (Halts n ∨ ¬Halts n) has no realizer -/
theorem no_halting_realizer : ¬ ∃ d : MR, RealizesDec d Halts := fun ⟨d, hd⟩ => by
  have hp : prog (enc (diag d)) = diag d := prog_enc (diag d)
  cases hd (enc (diag d)) with
  | inl h =>
    match h.2 with
    | ⟨v, hv⟩ =>
      rw [hp] at hv
      exact diag_diverges d _ h.1 v hv
  | inr h =>
    exact h.2 ⟨0, by rw [hp]; exact diag_halts d _ h.1⟩

end K1

end Found

#print axioms Found.K1.unpS_pr
#print axioms Found.K1.pr_ge
#print axioms Found.K1.dec_enc
#print axioms Found.K1.prog_enc
#print axioms Found.K1.ev_det
#print axioms Found.K1.church_thesis
#print axioms Found.K1.diag_diverges
#print axioms Found.K1.no_halting_realizer
