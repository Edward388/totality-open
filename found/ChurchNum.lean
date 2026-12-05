/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T207 slice L1a. found/ChurchNum — Church numerals in the untyped
  λ-calculus (T78): the line arithmetic (ℕ, T86) → λ.
  * church k = λf.λx. fᵏ x;  succ = λn.λf.λx. f (n f x).
  * For every k: succ (church k) →β* church (k+1).
  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.Lambda

namespace Found

namespace UL

def iterApp {Γ : List Unit} (f x : T Γ) : Nat → T Γ
  | 0 => x
  | k + 1 => .app f (iterApp f x k)

theorem sub_iter {Γ Δ : List Unit} (σ : V Γ → T Δ) (f x : T Γ) :
    ∀ k, sub σ (iterApp f x k) = iterApp (sub σ f) (sub σ x) k
  | 0 => rfl
  | k + 1 => congrArg (T.app (sub σ f)) (sub_iter σ f x k)

theorem ren_iter {Γ Δ : List Unit} (r : V Γ → V Δ) (f x : T Γ) :
    ∀ k, ren r (iterApp f x k) = iterApp (ren r f) (ren r x) k
  | 0 => rfl
  | k + 1 => congrArg (T.app (ren r f)) (ren_iter r f x k)

def church {Γ : List Unit} (k : Nat) : T Γ := .lam (.lam (iterApp (.var (.s .z)) (.var .z) k))

theorem ren_church {Γ Δ : List Unit} (r : V Γ → V Δ) (k : Nat) : ren r (church k) = church k :=
  congrArg T.lam (congrArg T.lam (ren_iter _ _ _ k))

def succT {Γ : List Unit} : T Γ :=
  .lam (.lam (.lam (.app (.var (.s .z)) (.app (.app (.var (.s (.s .z))) (.var (.s .z))) (.var .z)))))

theorem star_lam {Γ : List Unit} {a b : T (() :: Γ)} (h : Star Beta a b) : Star Beta (.lam a) (.lam b) :=
  Star.map T.lam (fun r => .lam r) h

theorem star_appR {Γ : List Unit} (f : T Γ) {a b : T Γ} (h : Star Beta a b) : Star Beta (.app f a) (.app f b) :=
  Star.map (T.app f) (fun r => .appR f r) h

/-- applying a Church numeral to f and x unfolds to fᵏ x -/
theorem church_app {Γ : List Unit} (k : Nat) (f x : T Γ) :
    Star Beta (.app (.app (church k) f) x) (iterApp f x k) := by
  have s1 : Beta (.app (church k) f) (inst (.lam (iterApp (.var (.s .z)) (.var .z) k)) f) := .beta _ _
  have e1 : inst (.lam (iterApp (.var (.s .z)) (.var .z) k)) f = .lam (iterApp (ren V.s f) (.var .z) k) := by
    show T.lam (sub (liftS (single f)) (iterApp (.var (.s .z)) (.var .z) k)) = _
    rw [sub_iter]
    rfl
  have s2 : Beta (.app (.lam (iterApp (ren V.s f) (.var .z) k)) x)
      (inst (iterApp (ren V.s f) (.var .z) k) x) := .beta _ _
  have e2 : inst (iterApp (ren V.s f) (.var .z) k) x = iterApp f x k := by
    show sub (single x) (iterApp (ren V.s f) (.var .z) k) = _
    rw [sub_iter, sub_ren]
    have hf : sub (fun v => single x (V.s v)) f = f :=
      (sub_ext f (τ := T.var) (fun _ => rfl)).trans (sub_var f)
    rw [hf]
    rfl
  rw [e1] at s1
  rw [e2] at s2
  exact .step (.appL x s1) (.step s2 (.refl _))

/-- succ (church k) →β* church (k+1) -/
theorem succ_church {Γ : List Unit} (k : Nat) : Star Beta (.app succT (church (Γ := Γ) k)) (church (k + 1)) := by
  have s1 : Beta (.app (succT (Γ := Γ)) (church k))
      (.lam (.lam (.app (.var (.s .z)) (.app (.app (church k) (.var (.s .z))) (.var .z))))) := by
    have b := Beta.beta (.lam (.lam (.app (.var (.s .z)) (.app (.app (.var (.s (.s .z))) (.var (.s .z))) (.var .z)))))
      (church (Γ := Γ) k)
    have e : inst (.lam (.lam (.app (.var (.s .z)) (.app (.app (.var (.s (.s .z))) (.var (.s .z))) (.var .z)))))
        (church (Γ := Γ) k) =
        .lam (.lam (.app (.var (.s .z)) (.app (.app (church k) (.var (.s .z))) (.var .z)))) := by
      show T.lam (T.lam (T.app (T.var (V.s V.z)) (T.app (T.app (ren V.s (ren V.s (church k))) (T.var (V.s V.z))) (T.var V.z)))) = _
      rw [ren_church, ren_church]
    rw [e] at b
    exact b
  have inner := church_app (Γ := () :: () :: Γ) k (.var (.s .z)) (.var .z)
  exact .step s1 (star_lam (star_lam (star_appR _ inner)))

theorem iter_add {Γ : List Unit} (f x : T Γ) (b : Nat) : ∀ a, iterApp f (iterApp f x b) a = iterApp f x (a + b)
  | 0 => by rw [Nat.zero_add]; rfl
  | a + 1 => by
    rw [Nat.add_right_comm]
    exact congrArg (T.app f) (iter_add f x b a)

theorem star_appL {Γ : List Unit} {a b : T Γ} (u : T Γ) (h : Star Beta a b) : Star Beta (.app a u) (.app b u) :=
  Star.map (fun t => T.app t u) (fun r => .appL u r) h

def addT {Γ : List Unit} : T Γ :=
  .lam (.lam (.lam (.lam (.app (.app (.var (.s (.s (.s .z)))) (.var (.s .z)))
    (.app (.app (.var (.s (.s .z))) (.var (.s .z))) (.var .z))))))

/-- add (church a) (church b) →β* church (a + b) -/
theorem add_church {Γ : List Unit} (a b : Nat) :
    Star Beta (.app (.app addT (church (Γ := Γ) a)) (church b)) (church (a + b)) := by
  have s1 : Beta (.app (addT (Γ := Γ)) (church a))
      (.lam (.lam (.lam (.app (.app (church a) (.var (.s .z)))
        (.app (.app (.var (.s (.s .z))) (.var (.s .z))) (.var .z)))))) := by
    have bt := Beta.beta (.lam (.lam (.lam (.app (.app (.var (.s (.s (.s .z)))) (.var (.s .z)))
      (.app (.app (.var (.s (.s .z))) (.var (.s .z))) (.var .z)))))) (church (Γ := Γ) a)
    have e : inst (.lam (.lam (.lam (.app (.app (.var (.s (.s (.s .z)))) (.var (.s .z)))
        (.app (.app (.var (.s (.s .z))) (.var (.s .z))) (.var .z)))))) (church (Γ := Γ) a) =
        .lam (.lam (.lam (.app (.app (church a) (.var (.s .z)))
          (.app (.app (.var (.s (.s .z))) (.var (.s .z))) (.var .z))))) := by
      show T.lam (T.lam (T.lam (T.app (T.app (ren V.s (ren V.s (ren V.s (church a)))) (T.var (V.s V.z)))
        (T.app (T.app (T.var (V.s (V.s V.z))) (T.var (V.s V.z))) (T.var V.z))))) = _
      rw [ren_church, ren_church, ren_church]
    rw [e] at bt
    exact bt
  have s2 : Beta (.app (.lam (.lam (.lam (.app (.app (church a) (.var (.s .z)))
        (.app (.app (.var (.s (.s .z))) (.var (.s .z))) (.var .z)))))) (church (Γ := Γ) b))
      (.lam (.lam (.app (.app (church a) (.var (.s .z)))
        (.app (.app (church b) (.var (.s .z))) (.var .z))))) := by
    have bt := Beta.beta (.lam (.lam (.app (.app (church (Γ := () :: () :: () :: Γ) a) (.var (.s .z)))
        (.app (.app (.var (.s (.s .z))) (.var (.s .z))) (.var .z))))) (church (Γ := Γ) b)
    have e : inst (.lam (.lam (.app (.app (church (Γ := () :: () :: () :: Γ) a) (.var (.s .z)))
        (.app (.app (.var (.s (.s .z))) (.var (.s .z))) (.var .z))))) (church (Γ := Γ) b) =
        .lam (.lam (.app (.app (church a) (.var (.s .z)))
          (.app (.app (church b) (.var (.s .z))) (.var .z)))) := by
      show T.lam (T.lam (T.app (T.app (sub (liftS (liftS (single (church b)))) (church a)) (T.var (V.s V.z)))
        (T.app (T.app (ren V.s (ren V.s (church b))) (T.var (V.s V.z))) (T.var V.z)))) = _
      rw [ren_church, ren_church]
      have h : sub (liftS (liftS (single (church (Γ := Γ) b)))) (church (Γ := () :: () :: () :: Γ) a) = church a :=
        congrArg T.lam (congrArg T.lam ((sub_iter _ _ _ a).trans rfl))
      rw [h]
    rw [e] at bt
    exact bt
  have inner_b := church_app (Γ := () :: () :: Γ) b (.var (.s .z)) (.var .z)
  have inner_a := church_app (Γ := () :: () :: Γ) a (.var (.s .z)) (iterApp (.var (.s .z)) (.var .z) b)
  have body : Star Beta (.app (.app (church a) (.var (.s .z))) (.app (.app (church b) (.var (.s .z))) (.var .z)))
      (iterApp (T.var (n := () :: () :: Γ) (.s .z)) (.var .z) (a + b)) :=
    (star_appR _ inner_b).trans' ((iter_add (.var (.s .z)) (.var .z) b a) ▸ inner_a)
  exact (star_appL _ (.one s1)).trans' (.step s2 (star_lam (star_lam body)))

theorem iter_church {Γ : List Unit} (b : Nat) (f x : T Γ) :
    ∀ a, Star Beta (iterApp (.app (church b) f) x a) (iterApp f x (a * b))
  | 0 => by rw [Nat.zero_mul]; exact .refl _
  | a + 1 => by
    have h1 := star_appR (.app (church b) f) (iter_church b f x a)
    have h2 := church_app b f (iterApp f x (a * b))
    have e : iterApp f (iterApp f x (a * b)) b = iterApp f x ((a + 1) * b) := by
      rw [iter_add, Nat.succ_mul, Nat.add_comm]
    exact h1.trans' (e ▸ h2)

/-- one-argument application of a Church numeral -/
theorem church_app1 {Γ : List Unit} (k : Nat) (g : T Γ) :
    Beta (.app (church k) g) (.lam (iterApp (ren V.s g) (.var .z) k)) := by
  have s1 : Beta (.app (church k) g) (inst (.lam (iterApp (.var (.s .z)) (.var .z) k)) g) := .beta _ _
  have e1 : inst (.lam (iterApp (.var (.s .z)) (.var .z) k)) g = .lam (iterApp (ren V.s g) (.var .z) k) := by
    show T.lam (sub (liftS (single g)) (iterApp (.var (.s .z)) (.var .z) k)) = _
    rw [sub_iter]
    rfl
  rw [e1] at s1
  exact s1

def mulT {Γ : List Unit} : T Γ := .lam (.lam (.lam (.app (.var (.s (.s .z))) (.app (.var (.s .z)) (.var .z)))))

/-- mul (church a) (church b) →β* church (a * b) -/
theorem mul_church {Γ : List Unit} (a b : Nat) :
    Star Beta (.app (.app mulT (church (Γ := Γ) a)) (church b)) (church (a * b)) := by
  have s1 : Beta (.app (mulT (Γ := Γ)) (church a))
      (.lam (.lam (.app (church a) (.app (.var (.s .z)) (.var .z))))) := by
    have bt := Beta.beta (.lam (.lam (.app (.var (.s (.s .z))) (.app (.var (.s .z)) (.var .z))))) (church (Γ := Γ) a)
    have e : inst (.lam (.lam (.app (.var (.s (.s .z))) (.app (.var (.s .z)) (.var .z))))) (church (Γ := Γ) a) =
        .lam (.lam (.app (church a) (.app (.var (.s .z)) (.var .z)))) := by
      show T.lam (T.lam (T.app (ren V.s (ren V.s (church a))) (T.app (T.var (V.s V.z)) (T.var V.z)))) = _
      rw [ren_church, ren_church]
    rw [e] at bt
    exact bt
  have s2 : Beta (.app (.lam (.lam (.app (church a) (.app (.var (.s .z)) (.var .z))))) (church (Γ := Γ) b))
      (.lam (.app (church a) (.app (church b) (.var .z)))) := by
    have bt := Beta.beta (.lam (.app (church (Γ := () :: () :: Γ) a) (.app (.var (.s .z)) (.var .z)))) (church (Γ := Γ) b)
    have e : inst (.lam (.app (church (Γ := () :: () :: Γ) a) (.app (.var (.s .z)) (.var .z)))) (church (Γ := Γ) b) =
        .lam (.app (church a) (.app (church b) (.var .z))) := by
      show T.lam (T.app (sub (liftS (single (church b))) (church a)) (T.app (ren V.s (church b)) (T.var V.z))) = _
      rw [ren_church]
      have h : sub (liftS (single (church (Γ := Γ) b))) (church (Γ := () :: () :: Γ) a) = church a :=
        congrArg T.lam (congrArg T.lam ((sub_iter _ _ _ a).trans rfl))
      rw [h]
    rw [e] at bt
    exact bt
  have s3 := church_app1 (Γ := () :: Γ) a (.app (church b) (.var .z))
  have e3 : ren V.s (T.app (church (Γ := () :: Γ) b) (.var .z)) = .app (church b) (.var (.s .z)) := by
    show T.app (ren V.s (church b)) (T.var (V.s V.z)) = _
    rw [ren_church]
  rw [e3] at s3
  have s4 := iter_church (Γ := () :: () :: Γ) b (.var (.s .z)) (.var .z) a
  exact (star_appL _ (.one s1)).trans' (.step s2 (star_lam (.step s3 (star_lam s4))))

def tru {Γ : List Unit} : T Γ := .lam (.lam (.var (.s .z)))
def fls {Γ : List Unit} : T Γ := .lam (.lam (.var .z))

/-- iszero = λn. n (λ_. fls) tru -/
def iszero {Γ : List Unit} : T Γ := .lam (.app (.app (.var .z) (.lam fls)) tru)

theorem iszero_church {Γ : List Unit} (k : Nat) :
    Star Beta (.app iszero (church (Γ := Γ) k)) (match k with | 0 => tru | _ + 1 => fls) := by
  have s1 : Beta (.app (iszero (Γ := Γ)) (church k)) (.app (.app (church k) (.lam fls)) tru) := .beta _ _
  have s2 := church_app (Γ := Γ) k (.lam fls) tru
  refine .step s1 (s2.trans' ?_)
  cases k with
  | zero => exact .refl _
  | succ k => exact .one (.beta _ _)

/-- Turing's fixed-point combinator Θ = A A, A = λx.λy. y (x x y) -/
def Aθ {Γ : List Unit} : T Γ := .lam (.lam (.app (.var .z) (.app (.app (.var (.s .z)) (.var (.s .z))) (.var .z))))
def Θ {Γ : List Unit} : T Γ := .app Aθ Aθ

theorem theta_fix {Γ : List Unit} (g : T Γ) : Star Beta (.app Θ g) (.app g (.app Θ g)) := by
  have s1 : Beta (.app (Aθ (Γ := Γ)) Aθ) (.lam (.app (.var .z) (.app (.app Aθ Aθ) (.var .z)))) := .beta _ _
  have s2 : Beta (.app (.lam (.app (.var .z) (.app (.app (Aθ (Γ := () :: Γ)) Aθ) (.var .z)))) g)
      (.app g (.app (.app Aθ Aθ) g)) := .beta _ _
  exact .step (.appL g s1) (.one s2)

end UL

end Found

#print axioms Found.UL.sub_iter
#print axioms Found.UL.ren_church
#print axioms Found.UL.church_app
#print axioms Found.UL.succ_church
#print axioms Found.UL.iter_add
#print axioms Found.UL.add_church
#print axioms Found.UL.iter_church
#print axioms Found.UL.mul_church
#print axioms Found.UL.iszero_church
#print axioms Found.UL.theta_fix
