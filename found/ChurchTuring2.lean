/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T207 (L1, Church–Turing line). found/ChurchTuring2 — every primitive
  recursive function (T81's PR syntax and eval) is λ-definable on Church
  numerals (T78/ChurchNum): a compiler PR → λ-terms and, for every f and
  every argument list of the right length, a β-reduction to the Church
  numeral of eval f args.
  Part 1 (this block): substitution congruence for →β*, Church pairs.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ChurchNum
import found.Recursive

namespace Found

namespace CT

open UL

theorem star_trans {Γ : List Unit} {a b c : T Γ} (h : Star Beta a b) (k : Star Beta b c) : Star Beta a c :=
  h.trans' k

theorem star_ren {m n : List Unit} (r : V m → V n) {a b : T m} (h : Star Beta a b) :
    Star Beta (ren r a) (ren r b) := by
  induction h with
  | refl => exact .refl _
  | step s _ ih => exact star_trans (par_betas (par_ren (beta_par s) r)) ih

theorem star_app {Γ : List Unit} {a a' b b' : T Γ} (h : Star Beta a a') (k : Star Beta b b') :
    Star Beta (.app a b) (.app a' b') :=
  star_trans (star_appL _ h) (star_appR _ k)

theorem star_sub : {m : List Unit} → (t : T m) → ∀ {n : List Unit} {σ τ : V m → T n},
    (∀ v, Star Beta (σ v) (τ v)) → Star Beta (sub σ t) (sub τ t)
  | _, .var v, _, _, _, h => h v
  | _, .app a b, _, _, _, h => star_app (star_sub a h) (star_sub b h)
  | _, .lam t, _, _, _, h => star_lam (star_sub t (fun v => match v with
      | .z => .refl _
      | .s w => star_ren V.s (h w)))

/-- weakening then instantiating is the identity -/
theorem inst_ren {Γ : List Unit} (a u : T Γ) : inst (ren V.s a) u = a := by
  show sub (single u) (ren V.s a) = a
  rw [sub_ren]
  exact (sub_ext a (τ := T.var) (fun _ => rfl)).trans (sub_var a)

/-- K-reductions: tru a b →β* a, fls a b →β* b -/
theorem tru_ab {Γ : List Unit} (a b : T Γ) : Star Beta (.app (.app tru a) b) a := by
  have s1 : Beta (.app (tru (Γ := Γ)) a) (.lam (ren V.s a)) := .beta _ _
  have s2 : Beta (.app (.lam (ren V.s a)) b) (inst (ren V.s a) b) := .beta _ _
  rw [inst_ren] at s2
  exact .step (.appL b s1) (.one s2)

theorem fls_ab {Γ : List Unit} (a b : T Γ) : Star Beta (.app (.app fls a) b) b :=
  .step (.appL b (.beta _ _)) (.one (.beta _ _))

/-- Church pairs -/
def pairT {Γ : List Unit} (a b : T Γ) : T Γ := .lam (.app (.app (.var .z) (ren V.s a)) (ren V.s b))
def fstT {Γ : List Unit} (p : T Γ) : T Γ := .app p tru
def sndT {Γ : List Unit} (p : T Γ) : T Γ := .app p fls

theorem pair_sel {Γ : List Unit} (a b s : T Γ) : Star Beta (.app (pairT a b) s) (.app (.app s a) b) := by
  have s1 : Beta (.app (pairT a b) s) (inst (.app (.app (.var .z) (ren V.s a)) (ren V.s b)) s) := .beta _ _
  have e : inst (.app (.app (.var .z) (ren V.s a)) (ren V.s b)) s = .app (.app s a) b := by
    show T.app (T.app s (inst (ren V.s a) s)) (inst (ren V.s b) s) = _
    rw [inst_ren, inst_ren]
  rw [e] at s1
  exact .one s1

theorem fst_pair {Γ : List Unit} (a b : T Γ) : Star Beta (fstT (pairT a b)) a :=
  star_trans (pair_sel a b tru) (tru_ab a b)

theorem snd_pair {Γ : List Unit} (a b : T Γ) : Star Beta (sndT (pairT a b)) b :=
  star_trans (pair_sel a b fls) (fls_ab a b)

theorem star_pair {Γ : List Unit} {a a' b b' : T Γ} (h : Star Beta a a') (k : Star Beta b b') :
    Star Beta (pairT a b) (pairT a' b') :=
  star_lam (star_app (star_appR _ (star_ren V.s h)) (star_ren V.s k))

theorem sub_church {Γ Δ : List Unit} (σ : V Γ → T Δ) (k : Nat) : sub σ (church k) = church k :=
  congrArg T.lam (congrArg T.lam (sub_iter _ _ _ k))

theorem sub_succT {Γ Δ : List Unit} (σ : V Γ → T Δ) : sub σ succT = succT := rfl
theorem sub_tru {Γ Δ : List Unit} (σ : V Γ → T Δ) : sub σ tru = tru := rfl
theorem sub_fls {Γ Δ : List Unit} (σ : V Γ → T Δ) : sub σ fls = fls := rfl

theorem sub_pair {Γ Δ : List Unit} (σ : V Γ → T Δ) (a b : T Γ) :
    sub σ (pairT a b) = pairT (sub σ a) (sub σ b) := by
  show T.lam (T.app (T.app (T.var V.z) (sub (liftS σ) (ren V.s a))) (sub (liftS σ) (ren V.s b))) = _
  rw [sub_ren, sub_ren]
  show T.lam (T.app (T.app (T.var V.z) (sub (fun v => ren V.s (σ v)) a)) (sub (fun v => ren V.s (σ v)) b)) = _
  rw [← ren_sub, ← ren_sub]
  rfl

/-! ## Part 2: the compiler PR → λ and its correctness -/

open Rec

@[reducible] def ctx : Nat → List Unit
  | 0 => []
  | n + 1 => () :: ctx n

def varAt : (n : Nat) → Nat → T (ctx n)
  | 0, _ => church 0
  | _ + 1, 0 => .var .z
  | n + 1, i + 1 => ren V.s (varAt n i)

def tl : List Nat → List Nat
  | [] => []
  | _ :: l => l

def env {Δ : List Unit} : (n : Nat) → List Nat → V (ctx n) → T Δ
  | _ + 1, args, .z => church (nth args 0)
  | n + 1, args, .s v => env n (tl args) v

theorem nth_nil : (i : Nat) → nth [] i = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem env_var {Δ : List Unit} : (n : Nat) → (args : List Nat) → args.length = n → (i : Nat) →
    sub (env (Δ := Δ) n args) (varAt n i) = church (nth args i)
  | 0, [], _, i => by rw [nth_nil]; exact sub_church _ 0
  | n + 1, _ :: _, _, 0 => rfl
  | n + 1, a :: rest, h, i + 1 => by
    exact (sub_ren (varAt n i) (env (Δ := Δ) (n + 1) (a :: rest)) V.s).trans (env_var n rest (Nat.succ.inj h) i)

/-- body of the iteration step for primitive recursion -/
def rho (m : Nat) : V (ctx (m + 2)) → T (() :: ctx (m + 1))
  | .z => fstT (.var .z)
  | .s .z => sndT (.var .z)
  | .s (.s v) => .var (.s (.s v))

mutual
def comp : PR → (n : Nat) → T (ctx n)
  | .zero, _ => church 0
  | .succ, n => .app succT (varAt n 0)
  | .proj i, n => varAt n i
  | .comp f gs, n => sub (compL gs n) (comp f gs.length)
  | .prec f _, 0 => comp f 0
  | .prec f g, m + 1 => sndT (.app (.app (.var .z)
      (.lam (pairT (.app succT (fstT (.var .z))) (sub (rho m) (comp g (m + 2))))))
      (pairT (church 0) (ren V.s (comp f m))))
def compL : (gs : List PR) → (n : Nat) → V (ctx gs.length) → T (ctx n)
  | g :: _, n, .z => comp g n
  | _ :: gs, n, .s v => compL gs n v
end

theorem len_evalList : (gs : List PR) → (args : List Nat) → (evalList gs args).length = gs.length
  | [], _ => rfl
  | _ :: gs, args => congrArg (· + 1) (len_evalList gs args)

/-- one iteration step of the compiled primitive recursion -/
theorem step_red {Δ : List Unit} (m : Nat) (gc : T (ctx (m + 2))) (G : List Nat → Nat)
    (hg : ∀ args' : List Nat, args'.length = m + 2 →
      Star Beta (sub (env (Δ := Δ) (m + 2) args') gc) (church (G args')))
    (a : Nat) (rest : List Nat) (hlen : rest.length = m) (k v : Nat) :
    Star Beta (T.app (sub (env (Δ := Δ) (m + 1) (a :: rest))
        (T.lam (pairT (.app succT (fstT (.var .z))) (sub (rho m) gc)))) (pairT (church k) (church v)))
      (pairT (church (k + 1)) (church (G (k :: v :: rest)))) := by
  refine .step (.beta _ _) ?_
  show Star Beta (sub (single (pairT (church k) (church v))) (sub (liftS (env (m + 1) (a :: rest)))
      (pairT (.app succT (fstT (.var .z))) (sub (rho m) gc)))) _
  rw [sub_sub, sub_pair, sub_sub]
  refine star_pair (star_trans (star_appR succT (fst_pair _ _)) (succ_church k)) ?_
  refine star_trans (star_sub gc (σ := fun w => sub (fun u => sub (single (pairT (church k) (church v)))
      (liftS (env (m + 1) (a :: rest)) u)) (rho m w)) (τ := env (m + 2) (k :: v :: rest)) ?_) ?_
  · intro w
    match w with
    | .z => exact fst_pair _ _
    | .s .z => exact snd_pair _ _
    | .s (.s w) =>
      show Star Beta (inst (ren V.s (env m rest w)) (pairT (church k) (church v))) (env m rest w)
      rw [inst_ren]
      exact .refl _
  · exact hg (k :: v :: rest) (congrArg (· + 2) hlen)

theorem iter_red {Δ : List Unit} (m : Nat) (gc : T (ctx (m + 2))) (F G : List Nat → Nat)
    (hg : ∀ args' : List Nat, args'.length = m + 2 →
      Star Beta (sub (env (Δ := Δ) (m + 2) args') gc) (church (G args')))
    (a : Nat) (rest : List Nat) (hlen : rest.length = m) (B0 : T Δ) (hB : Star Beta B0 (church (F rest))) :
    ∀ k, Star Beta (iterApp (sub (env (Δ := Δ) (m + 1) (a :: rest))
        (T.lam (pairT (.app succT (fstT (.var .z))) (sub (rho m) gc)))) (pairT (church 0) B0) k)
      (pairT (church k) (church (precIter F G k rest)))
  | 0 => star_pair (.refl _) hB
  | k + 1 => star_trans (star_appR _ (iter_red m gc F G hg a rest hlen B0 hB k))
      (step_red m gc G hg a rest hlen k _)

mutual
theorem correct : (f : PR) → (n : Nat) → (args : List Nat) → args.length = n → ∀ {Δ : List Unit},
    Star Beta (sub (env (Δ := Δ) n args) (comp f n)) (church (eval f args))
  | .zero, n, args, _, Δ => by
    show Star Beta (sub (env (Δ := Δ) n args) (church 0)) (church 0)
    rw [sub_church]
    exact .refl _
  | .succ, n, args, h, Δ => by
    show Star Beta (T.app succT (sub (env (Δ := Δ) n args) (varAt n 0))) (church (nth args 0 + 1))
    rw [env_var n args h 0]
    exact succ_church _
  | .proj i, n, args, h, Δ => by
    show Star Beta (sub (env (Δ := Δ) n args) (varAt n i)) (church (nth args i))
    rw [env_var n args h i]
    exact .refl _
  | .comp f gs, n, args, h, Δ => by
    show Star Beta (sub (env (Δ := Δ) n args) (sub (compL gs n) (comp f gs.length)))
      (church (eval f (evalList gs args)))
    rw [sub_sub]
    exact star_trans (star_sub _ (fun v => correctL gs n args h v))
      (correct f gs.length (evalList gs args) (len_evalList gs args))
  | .prec f _, 0, [], _, Δ => correct f 0 [] rfl
  | .prec _ _, 0, _ :: _, h, _ => Nat.noConfusion h
  | .prec _ _, _ + 1, [], h, _ => Nat.noConfusion h
  | .prec f g, m + 1, a :: rest, h, Δ => by
    have hlen : rest.length = m := Nat.succ.inj h
    show Star Beta (T.app (T.app (T.app (church a)
        (sub (env (Δ := Δ) (m + 1) (a :: rest))
          (T.lam (pairT (.app succT (fstT (.var .z))) (sub (rho m) (comp g (m + 2)))))))
        (sub (env (m + 1) (a :: rest)) (pairT (church 0) (ren V.s (comp f m))))) fls)
      (church (precIter (eval f) (eval g) a rest))
    rw [sub_pair, sub_church, sub_ren]
    refine star_trans (star_appL _ (church_app a _ _)) ?_
    exact star_trans (star_appL _ (iter_red m (comp g (m + 2)) (eval f) (eval g)
      (fun args' h' => correct g (m + 2) args' h') a rest hlen _ (correct f m rest hlen) a)) (snd_pair _ _)
theorem correctL : (gs : List PR) → (n : Nat) → (args : List Nat) → args.length = n → ∀ {Δ : List Unit}
    (v : V (ctx gs.length)), Star Beta (sub (env (Δ := Δ) n args) (compL gs n v))
      (env (Δ := Δ) gs.length (evalList gs args) v)
  | g :: _, n, args, h, _, .z => correct g n args h
  | _ :: gs, n, args, h, _, .s v => correctL gs n args h v
end

/-- closing: λ-abstract the n argument variables -/
def lams : (n : Nat) → T (ctx n) → T []
  | 0, t => t
  | n + 1, t => lams n (.lam t)

end CT

end Found

#print axioms Found.CT.env_var
#print axioms Found.CT.comp
#print axioms Found.CT.step_red
#print axioms Found.CT.iter_red
#print axioms Found.CT.correct

#print axioms Found.CT.star_sub
#print axioms Found.CT.fst_pair
#print axioms Found.CT.snd_pair
#print axioms Found.CT.star_pair
#print axioms Found.CT.sub_church
#print axioms Found.CT.sub_pair
