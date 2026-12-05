/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T78. found/Lambda — the untyped λ-calculus and Church–Rosser (scopes indexed by List Unit: Nat-indexed matching pulls in propext).

  * Well-scoped de Bruijn terms `T n`, renaming and simultaneous
    substitution; the σ-calculus laws are proved pointwise (no funext).
  * β-reduction, parallel reduction, complete development (Takahashi);
    triangle lemma, diamond for parallel reduction, Church–Rosser for β*.
  * Consequence: a term has at most one β-normal form.

  Lean 4 core only, hand-written proofs, no arithmetic, no axioms.
-/

namespace Found

namespace UL

inductive V : List Unit → Type where
  | z {n} : V (() :: n)
  | s {n} : V n → V (() :: n)

inductive T : List Unit → Type where
  | var {n} : V n → T n
  | app {n} : T n → T n → T n
  | lam {n} : T (() :: n) → T n

def lift {m n : List Unit} (r : V m → V n) : V (() :: m) → V (() :: n)
  | .z => .z
  | .s v => .s (r v)

def ren {m n : List Unit} (r : V m → V n) : T m → T n
  | .var v => .var (r v)
  | .app a b => .app (ren r a) (ren r b)
  | .lam t => .lam (ren (lift r) t)

def liftS {m n : List Unit} (σ : V m → T n) : V (() :: m) → T (() :: n)
  | .z => .var .z
  | .s v => ren V.s (σ v)

def sub {m n : List Unit} (σ : V m → T n) : T m → T n
  | .var v => σ v
  | .app a b => .app (sub σ a) (sub σ b)
  | .lam t => .lam (sub (liftS σ) t)

def single {n : List Unit} (u : T n) : V (() :: n) → T n
  | .z => u
  | .s v => .var v

def inst {n : List Unit} (t : T (() :: n)) (u : T n) : T n := sub (single u) t

/-! ## σ-calculus, pointwise -/

theorem lift_ext {m n : List Unit} {r r' : V m → V n} (h : ∀ v, r v = r' v) : ∀ v, lift r v = lift r' v
  | .z => rfl
  | .s v => congrArg V.s (h v)

theorem cong2 {α β γ : Type} (f : α → β → γ) {a a' : α} {b b' : β} (h1 : a = a') (h2 : b = b') :
    f a b = f a' b' := by
  cases h1
  cases h2
  rfl

theorem ren_ext : {m : List Unit} → (t : T m) → ∀ {n : List Unit} {r r' : V m → V n},
    (∀ v, r v = r' v) → ren r t = ren r' t
  | _, .var v, _, _, _, h => congrArg T.var (h v)
  | _, .app a b, _, _, _, h => cong2 T.app (ren_ext a h) (ren_ext b h)
  | _, .lam t, _, _, _, h => congrArg T.lam (ren_ext t (lift_ext h))

theorem ren_ren : {m : List Unit} → (t : T m) → ∀ {n k : List Unit} (r : V n → V k) (r' : V m → V n),
    ren r (ren r' t) = ren (fun x => r (r' x)) t
  | _, .var _, _, _, _, _ => rfl
  | _, .app a b, _, _, r, r' => cong2 T.app (ren_ren a r r') (ren_ren b r r')
  | _, .lam t, _, _, r, r' => congrArg T.lam ((ren_ren t (lift r) (lift r')).trans
      (ren_ext t (fun v => match v with | .z => rfl | .s _ => rfl)))

theorem liftS_ext {m n : List Unit} {σ τ : V m → T n} (h : ∀ v, σ v = τ v) : ∀ v, liftS σ v = liftS τ v
  | .z => rfl
  | .s v => congrArg (ren V.s) (h v)

theorem sub_ext : {m : List Unit} → (t : T m) → ∀ {n : List Unit} {σ τ : V m → T n},
    (∀ v, σ v = τ v) → sub σ t = sub τ t
  | _, .var v, _, _, _, h => h v
  | _, .app a b, _, _, _, h => cong2 T.app (sub_ext a h) (sub_ext b h)
  | _, .lam t, _, _, _, h => congrArg T.lam (sub_ext t (liftS_ext h))

theorem sub_ren : {m : List Unit} → (t : T m) → ∀ {n k : List Unit} (σ : V n → T k) (r : V m → V n),
    sub σ (ren r t) = sub (fun x => σ (r x)) t
  | _, .var _, _, _, _, _ => rfl
  | _, .app a b, _, _, σ, r => cong2 T.app (sub_ren a σ r) (sub_ren b σ r)
  | _, .lam t, _, _, σ, r => congrArg T.lam ((sub_ren t (liftS σ) (lift r)).trans
      (sub_ext t (fun v => match v with | .z => rfl | .s _ => rfl)))

theorem ren_sub : {m : List Unit} → (t : T m) → ∀ {n k : List Unit} (r : V n → V k) (σ : V m → T n),
    ren r (sub σ t) = sub (fun x => ren r (σ x)) t
  | _, .var _, _, _, _, _ => rfl
  | _, .app a b, _, _, r, σ => cong2 T.app (ren_sub a r σ) (ren_sub b r σ)
  | _, .lam t, _, _, r, σ => congrArg T.lam ((ren_sub t (lift r) (liftS σ)).trans
      (sub_ext t (fun v => match v with
        | .z => rfl
        | .s w => (ren_ren (σ w) (lift r) V.s).trans (ren_ren (σ w) V.s r).symm)))

theorem sub_sub : {m : List Unit} → (t : T m) → ∀ {n k : List Unit} (σ : V n → T k) (τ : V m → T n),
    sub σ (sub τ t) = sub (fun x => sub σ (τ x)) t
  | _, .var _, _, _, _, _ => rfl
  | _, .app a b, _, _, σ, τ => cong2 T.app (sub_sub a σ τ) (sub_sub b σ τ)
  | _, .lam t, _, _, σ, τ => congrArg T.lam ((sub_sub t (liftS σ) (liftS τ)).trans
      (sub_ext t (fun v => match v with
        | .z => rfl
        | .s w => (sub_ren (τ w) (liftS σ) V.s).trans (ren_sub (τ w) V.s σ).symm)))

theorem sub_var : {m : List Unit} → (t : T m) → sub T.var t = t
  | _, .var _ => rfl
  | _, .app a b => cong2 T.app (sub_var a) (sub_var b)
  | _, .lam t => congrArg T.lam
      ((sub_ext t (σ := liftS T.var) (τ := T.var) (fun v => match v with | .z => rfl | .s _ => rfl)).trans (sub_var t))

/-- substitution commutes with instantiation -/
theorem sub_inst {m n : List Unit} (σ : V m → T n) (t : T (() :: m)) (u : T m) :
    inst (sub (liftS σ) t) (sub σ u) = sub σ (inst t u) :=
  (sub_sub t (single (sub σ u)) (liftS σ)).trans ((sub_ext t
    (σ := fun x => sub (single (sub σ u)) (liftS σ x)) (τ := fun x => sub σ (single u x))
    (fun v => match v with
    | .z => rfl
    | .s w => (sub_ren (σ w) (single (sub σ u)) V.s).trans (sub_var (σ w)))).trans (sub_sub t σ (single u)).symm)

theorem ren_inst {m n : List Unit} (r : V m → V n) (t : T (() :: m)) (u : T m) :
    ren r (inst t u) = inst (ren (lift r) t) (ren r u) :=
  (ren_sub t r (single u)).trans ((sub_ext t
    (σ := fun x => ren r (single u x)) (τ := fun x => single (ren r u) (lift r x))
    (fun v => match v with
    | .z => rfl
    | .s _ => rfl)).trans (sub_ren t (single (ren r u)) (lift r)).symm)

/-! ## Reductions -/

inductive Beta : {n : List Unit} → T n → T n → Prop where
  | beta {n} (t : T (() :: n)) (u : T n) : Beta (.app (.lam t) u) (inst t u)
  | appL {n} {a a' : T n} (b : T n) : Beta a a' → Beta (.app a b) (.app a' b)
  | appR {n} (a : T n) {b b' : T n} : Beta b b' → Beta (.app a b) (.app a b')
  | lam {n} {t t' : T (() :: n)} : Beta t t' → Beta (.lam t) (.lam t')

inductive Star {α : Type} (R : α → α → Prop) : α → α → Prop where
  | refl (a : α) : Star R a a
  | step {a b c : α} : R a b → Star R b c → Star R a c

theorem Star.trans' {α : Type} {R : α → α → Prop} {a b c : α} (h : Star R a b) (k : Star R b c) :
    Star R a c := by
  induction h with
  | refl => exact k
  | step r _ ih => exact .step r (ih k)

theorem Star.one {α : Type} {R : α → α → Prop} {a b : α} (r : R a b) : Star R a b := .step r (.refl b)

theorem Star.map {α β : Type} {R : α → α → Prop} {S : β → β → Prop} (f : α → β)
    (hf : ∀ {a b}, R a b → S (f a) (f b)) {a b : α} (h : Star R a b) : Star S (f a) (f b) := by
  induction h with
  | refl => exact .refl _
  | step r _ ih => exact .step (hf r) ih

inductive Par : {n : List Unit} → T n → T n → Prop where
  | var {n} (v : V n) : Par (.var v) (.var v)
  | app {n} {a a' b b' : T n} : Par a a' → Par b b' → Par (.app a b) (.app a' b')
  | lam {n} {t t' : T (() :: n)} : Par t t' → Par (.lam t) (.lam t')
  | beta {n} {t t' : T (() :: n)} {u u' : T n} : Par t t' → Par u u' → Par (.app (.lam t) u) (inst t' u')

theorem par_refl {n : List Unit} (t : T n) : Par t t := by
  induction t with
  | var v => exact .var v
  | app a b iha ihb => exact .app iha ihb
  | lam t ih => exact .lam ih

theorem par_ren {m : List Unit} {t t' : T m} (h : Par t t') : ∀ {n : List Unit} (r : V m → V n), Par (ren r t) (ren r t') := by
  induction h with
  | var v => exact fun r => .var (r v)
  | app _ _ iha ihb => exact fun r => .app (iha r) (ihb r)
  | lam _ ih => exact fun r => .lam (ih (lift r))
  | @beta _ t t' u u' _ _ iht ihu =>
    exact fun r => (ren_inst r t' u') ▸ Par.beta (iht (lift r)) (ihu r)

theorem par_sub {m : List Unit} {t t' : T m} (h : Par t t') :
    ∀ {n : List Unit} {σ τ : V m → T n}, (∀ v, Par (σ v) (τ v)) → Par (sub σ t) (sub τ t') := by
  induction h with
  | var v => exact fun hs => hs v
  | app _ _ iha ihb => exact fun hs => .app (iha hs) (ihb hs)
  | lam _ ih => exact fun hs => .lam (ih (fun v => match v with
      | .z => .var .z
      | .s w => par_ren (hs w) V.s))
  | @beta _ t t' u u' _ _ iht ihu =>
    exact fun {_ σ τ} hs => (sub_inst τ t' u') ▸ Par.beta (iht (fun v => match v with
      | .z => .var .z
      | .s w => par_ren (hs w) V.s)) (ihu hs)

theorem par_inst {n : List Unit} {t t' : T (() :: n)} {u u' : T n} (ht : Par t t') (hu : Par u u') :
    Par (inst t u) (inst t' u') :=
  par_sub ht (fun v => match v with
    | .z => hu
    | .s w => .var w)

/-! ## Complete development and the triangle -/

def cd {n : List Unit} : T n → T n
  | .var v => .var v
  | .lam t => .lam (cd t)
  | .app (.lam t) u => inst (cd t) (cd u)
  | .app (.var v) u => .app (.var v) (cd u)
  | .app (.app a b) u => .app (cd (.app a b)) (cd u)

theorem par_lam_inv {n : List Unit} {t : T (() :: n)} {s : T n} (h : Par (.lam t) s) :
    ∃ t', s = .lam t' ∧ Par t t' := by
  cases h with
  | lam k => exact ⟨_, rfl, k⟩

theorem triangle {n : List Unit} {t u : T n} (h : Par t u) : Par u (cd t) := by
  induction h with
  | var v => exact .var v
  | lam _ ih => exact .lam ih
  | @app _ a a' b b' ha _ iha ihb =>
    cases a with
    | var v => cases ha; exact .app (.var v) ihb
    | app a₁ a₂ => exact .app iha ihb
    | lam t =>
      match par_lam_inv ha with
      | ⟨t', e, k⟩ =>
        cases e
        match par_lam_inv iha with
        | ⟨_, e', k'⟩ =>
          cases e'
          exact .beta k' ihb
  | beta _ _ iht ihu => exact par_inst iht ihu

theorem par_diamond {n : List Unit} {t u₁ u₂ : T n} (h₁ : Par t u₁) (h₂ : Par t u₂) :
    ∃ w, Par u₁ w ∧ Par u₂ w := ⟨cd t, triangle h₁, triangle h₂⟩

/-! ## Church–Rosser -/

theorem strip {n : List Unit} {t u₁ u₂ : T n} (h₁ : Par t u₁) (h₂ : Star Par t u₂) :
    ∃ w, Star Par u₁ w ∧ Par u₂ w := by
  induction h₂ generalizing u₁ with
  | refl => exact ⟨u₁, .refl _, h₁⟩
  | step r _ ih =>
    match par_diamond h₁ r with
    | ⟨w, k₁, k₂⟩ =>
      match ih k₂ with
      | ⟨w', s, k⟩ => exact ⟨w', .step k₁ s, k⟩

theorem par_cr {n : List Unit} {t u₁ u₂ : T n} (h₁ : Star Par t u₁) (h₂ : Star Par t u₂) :
    ∃ w, Star Par u₁ w ∧ Star Par u₂ w := by
  induction h₁ generalizing u₂ with
  | refl => exact ⟨u₂, h₂, .refl _⟩
  | step r _ ih =>
    match strip r h₂ with
    | ⟨w, s, k⟩ =>
      match ih s with
      | ⟨w', s₁, s₂⟩ => exact ⟨w', s₁, .step k s₂⟩

theorem beta_par {n : List Unit} {t u : T n} (h : Beta t u) : Par t u := by
  induction h with
  | beta t u => exact .beta (par_refl t) (par_refl u)
  | appL b _ ih => exact .app ih (par_refl b)
  | appR a _ ih => exact .app (par_refl a) ih
  | lam _ ih => exact .lam ih

theorem par_betas {n : List Unit} {t u : T n} (h : Par t u) : Star Beta t u := by
  induction h with
  | var v => exact .refl _
  | @app _ a a' b b' _ _ iha ihb =>
    exact (Star.map (fun x => T.app x b) (fun r => .appL b r) iha).trans'
      (Star.map (fun y => T.app a' y) (fun r => .appR a' r) ihb)
  | lam _ ih => exact Star.map T.lam (fun r => .lam r) ih
  | @beta _ t t' u u' _ _ iht ihu =>
    exact ((Star.map (fun x => T.app (T.lam x) u) (fun r => .appL u (.lam r)) iht).trans'
      (Star.map (fun y => T.app (T.lam t') y) (fun r => .appR _ r) ihu)).trans' (.one (.beta t' u'))

theorem betas_pars {n : List Unit} {t u : T n} (h : Star Beta t u) : Star Par t u :=
  Star.map (fun x => x) (fun r => beta_par r) h

theorem pars_betas {n : List Unit} {t u : T n} (h : Star Par t u) : Star Beta t u := by
  induction h with
  | refl => exact .refl _
  | step r _ ih => exact (par_betas r).trans' ih

/-- Church–Rosser for β -/
theorem church_rosser {n : List Unit} {t u₁ u₂ : T n} (h₁ : Star Beta t u₁) (h₂ : Star Beta t u₂) :
    ∃ w, Star Beta u₁ w ∧ Star Beta u₂ w :=
  match par_cr (betas_pars h₁) (betas_pars h₂) with
  | ⟨w, s₁, s₂⟩ => ⟨w, pars_betas s₁, pars_betas s₂⟩

def Normal {n : List Unit} (t : T n) : Prop := ∀ u, ¬ Beta t u

theorem normal_star {n : List Unit} {t u : T n} (hn : Normal t) (h : Star Beta t u) : t = u := by
  cases h with
  | refl => rfl
  | step r _ => exact (hn _ r).elim

/-- uniqueness of normal forms -/
theorem nf_unique {n : List Unit} {t u₁ u₂ : T n} (h₁ : Star Beta t u₁) (h₂ : Star Beta t u₂)
    (n₁ : Normal u₁) (n₂ : Normal u₂) : u₁ = u₂ :=
  match church_rosser h₁ h₂ with
  | ⟨_, s₁, s₂⟩ => (normal_star n₁ s₁).trans (normal_star n₂ s₂).symm

end UL

end Found

#print axioms Found.UL.ren_ren
#print axioms Found.UL.sub_ren
#print axioms Found.UL.ren_sub
#print axioms Found.UL.sub_sub
#print axioms Found.UL.sub_var
#print axioms Found.UL.sub_inst
#print axioms Found.UL.ren_inst
#print axioms Found.UL.par_ren
#print axioms Found.UL.par_sub
#print axioms Found.UL.triangle
#print axioms Found.UL.par_diamond
#print axioms Found.UL.church_rosser
#print axioms Found.UL.nf_unique
