/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T207 (L1, Church–Turing line), part 3. found/ChurchTuring3 — every
  μ-recursive function is λ-definable.
  * MR: zero, succ, proj, comp, prec, mu (nested μ allowed); relational
    semantics Ev (partial functions), with μ by an explicit search
    derivation MuS (no choice: each skipped value carries its own nonzero
    evaluation).
  * Compiler mr : MR → λ-terms (μ via Turing's Θ and iszero), and
    correctness: Ev h args n ⟹ sub env (mr h m) →β* church n.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.ChurchTuring2

namespace Found

namespace CT3

open UL CT Rec

inductive MR where
  | zero : MR
  | succ : MR
  | proj : Nat → MR
  | comp : MR → List MR → MR
  | prec : MR → MR → MR
  | mu : MR → MR

mutual
inductive Ev : MR → List Nat → Nat → Prop where
  | zero (args) : Ev .zero args 0
  | succ (args) : Ev .succ args (nth args 0 + 1)
  | proj (i args) : Ev (.proj i) args (nth args i)
  | comp {f gs args bs n} : EvL gs args bs → Ev f bs n → Ev (.comp f gs) args n
  | precNil {f g n} : Ev f [] n → Ev (.prec f g) [] n
  | prec0 {f g rest n} : Ev f rest n → Ev (.prec f g) (0 :: rest) n
  | precS {f g k rest v n} : Ev (.prec f g) (k :: rest) v → Ev g (k :: v :: rest) n →
      Ev (.prec f g) ((k + 1) :: rest) n
  | mu {f args n} : MuS f args 0 n → Ev (.mu f) args n
inductive EvL : List MR → List Nat → List Nat → Prop where
  | nil (args) : EvL [] args []
  | cons {g gs args b bs} : Ev g args b → EvL gs args bs → EvL (g :: gs) args (b :: bs)
inductive MuS : MR → List Nat → Nat → Nat → Prop where
  | stop {f args j} : Ev f (j :: args) 0 → MuS f args j j
  | next {f args j i n} : Ev f (j :: args) (i + 1) → MuS f args (j + 1) n → MuS f args j n
end

def rhoMu (n : Nat) : V (ctx (n + 1)) → T (() :: () :: ctx n)
  | .z => .var .z
  | .s v => .var (.s (.s v))

def muBody {n : Nat} (F : T (() :: () :: ctx n)) : T (ctx n) :=
  .lam (.lam (.app (.app (.app iszero F) (.var .z)) (.app (.var (.s .z)) (.app succT (.var .z)))))

mutual
def mr : MR → (n : Nat) → T (ctx n)
  | .zero, _ => church 0
  | .succ, n => .app succT (varAt n 0)
  | .proj i, n => varAt n i
  | .comp f gs, n => sub (mrL gs n) (mr f gs.length)
  | .prec f _, 0 => mr f 0
  | .prec f g, m + 1 => sndT (.app (.app (.var .z)
      (.lam (pairT (.app succT (fstT (.var .z))) (sub (rho m) (mr g (m + 2))))))
      (pairT (church 0) (ren V.s (mr f m))))
  | .mu f, n => .app (.app Θ (muBody (sub (rhoMu n) (mr f (n + 1))))) (church 0)
def mrL : (gs : List MR) → (n : Nat) → V (ctx gs.length) → T (ctx n)
  | g :: _, n, .z => mr g n
  | _ :: gs, n, .s v => mrL gs n v
end

/-! ## correctness -/

def envIdx : (n : Nat) → List Nat → V (ctx n) → Nat
  | _ + 1, args, .z => nth args 0
  | n + 1, args, .s v => envIdx n (tl args) v

theorem env_eq {Δ : List Unit} : (n : Nat) → (args : List Nat) → (v : V (ctx n)) →
    env (Δ := Δ) n args v = church (envIdx n args v)
  | _ + 1, _, .z => rfl
  | n + 1, args, .s v => env_eq n (tl args) v

theorem ren_env {Δ Δ' : List Unit} (r : V Δ → V Δ') (n : Nat) (args : List Nat) (v : V (ctx n)) :
    ren r (env (Δ := Δ) n args v) = env n args v := by
  rw [env_eq, env_eq, ren_church]

theorem sub_env {Δ Δ' : List Unit} (σ : V Δ → T Δ') (n : Nat) (args : List Nat) (v : V (ctx n)) :
    sub σ (env (Δ := Δ) n args v) = env n args v := by
  rw [env_eq, env_eq, sub_church]

/-- one unfolding of the compiled μ-search at the numeral j -/
theorem mu_step {Δ : List Unit} (n : Nat) (args : List Nat) (M : T (ctx (n + 1))) (j w : Nat)
    (hw : Star Beta (sub (env (Δ := Δ) (n + 1) (j :: args)) M) (church w)) :
    Star Beta (.app (.app Θ (sub (env (Δ := Δ) n args) (muBody (sub (rhoMu n) M)))) (church j))
      (.app (.app (.app iszero (church w)) (church j))
        (.app (.app Θ (sub (env (Δ := Δ) n args) (muBody (sub (rhoMu n) M)))) (.app succT (church j)))) := by
  refine star_trans (star_appL _ (theta_fix _)) ?_
  refine .step (.appL _ (.beta _ _)) (.step (.beta _ _) ?_)
  generalize hG : sub (env (Δ := Δ) n args) (muBody (sub (rhoMu n) M)) = G
  show Star Beta (sub (single (church j)) (sub (liftS (single (T.app Θ G)))
    (sub (liftS (liftS (env n args))) (.app (.app (.app iszero (sub (rhoMu n) M)) (.var .z))
      (.app (.var (.s .z)) (.app succT (.var .z))))))) _
  rw [sub_sub, sub_sub]
  have hsz : inst (ren V.s (T.app Θ G)) (church j) = T.app Θ G := inst_ren _ _
  have hF : sub (fun v => sub (fun u => sub (single (church j)) (liftS (single (T.app Θ G)) u))
      (liftS (liftS (env (Δ := Δ) n args)) v)) (sub (rhoMu n) M) = sub (env (n + 1) (j :: args)) M := by
    rw [sub_sub]
    refine sub_ext M (fun v => ?_)
    match v with
    | .z => rfl
    | .s w =>
      show sub (fun u => sub (single (church j)) (liftS (single (T.app Θ G)) u))
        (ren V.s (ren V.s (env n args w))) = env n args w
      rw [ren_env, ren_env, sub_env]
  show Star Beta (.app (.app (.app iszero (sub (fun v => sub (fun u => sub (single (church j))
      (liftS (single (T.app Θ G)) u)) (liftS (liftS (env (Δ := Δ) n args)) v)) (sub (rhoMu n) M)))
      (church j)) (.app (inst (ren V.s (T.app Θ G)) (church j)) (.app succT (church j)))) _
  rw [hF, hsz]
  exact star_appL _ (star_appL _ (star_appR _ hw))

theorem step_red' {Δ : List Unit} (m : Nat) (gc : T (ctx (m + 2))) (a : Nat) (rest : List Nat)
    (k v w : Nat) (hg : Star Beta (sub (env (Δ := Δ) (m + 2) (k :: v :: rest)) gc) (church w)) :
    Star Beta (T.app (sub (env (Δ := Δ) (m + 1) (a :: rest))
        (T.lam (pairT (.app succT (fstT (.var .z))) (sub (rho m) gc)))) (pairT (church k) (church v)))
      (pairT (church (k + 1)) (church w)) := by
  refine .step (.beta _ _) ?_
  show Star Beta (sub (single (pairT (church k) (church v))) (sub (liftS (env (m + 1) (a :: rest)))
      (pairT (.app succT (fstT (.var .z))) (sub (rho m) gc)))) _
  rw [sub_sub, sub_pair, sub_sub]
  refine star_pair (star_trans (star_appR succT (fst_pair _ _)) (succ_church k)) ?_
  refine star_trans (star_sub gc (σ := fun x => sub (fun u => sub (single (pairT (church k) (church v)))
      (liftS (env (m + 1) (a :: rest)) u)) (rho m x)) (τ := env (m + 2) (k :: v :: rest)) ?_) hg
  intro x
  match x with
  | .z => exact fst_pair _ _
  | .s .z => exact snd_pair _ _
  | .s (.s x) =>
    show Star Beta (inst (ren V.s (env m rest x)) (pairT (church k) (church v))) (env m rest x)
    rw [inst_ren]
    exact .refl _

theorem evL_len : {gs : List MR} → {args bs : List Nat} → EvL gs args bs → bs.length = gs.length
  | _, _, _, .nil _ => rfl
  | _, _, _, .cons _ dl => congrArg (· + 1) (evL_len dl)

abbrev Sx {Δ : List Unit} (_f g : MR) (m a : Nat) (rest : List Nat) : T Δ :=
  sub (env (Δ := Δ) (m + 1) (a :: rest)) (T.lam (pairT (.app succT (fstT (.var .z))) (sub (rho m) (mr g (m + 2)))))

abbrev P0 {Δ : List Unit} (f : MR) (m : Nat) (rest : List Nat) : T Δ :=
  pairT (church 0) (sub (env (Δ := Δ) m rest) (mr f m))

theorem fin_prec {Δ : List Unit} (f g : MR) (m a n : Nat) (rest : List Nat)
    (hit : Star Beta (iterApp (Sx (Δ := Δ) f g m a rest) (P0 f m rest) a) (pairT (church a) (church n))) :
    Star Beta (sub (env (Δ := Δ) (m + 1) (a :: rest)) (mr (.prec f g) (m + 1))) (church n) := by
  show Star Beta (T.app (T.app (T.app (church a) (Sx (Δ := Δ) f g m a rest))
      (sub (env (m + 1) (a :: rest)) (pairT (church 0) (ren V.s (mr f m))))) fls) (church n)
  rw [sub_pair, sub_church, sub_ren]
  exact star_trans (star_appL _ (star_trans (church_app a _ _) hit)) (snd_pair _ _)

/-- the iteration claim for a derivation about `prec f g` at `k :: rest` -/
def ItP {Δ : List Unit} (m a : Nat) (v : Nat) : MR → List Nat → Prop
  | .prec f g, k :: rest => rest.length = m →
      Star Beta (iterApp (Sx (Δ := Δ) f g m a rest) (P0 f m rest) k) (pairT (church k) (church v))
  | .prec _ _, [] => True
  | .zero, _ => True
  | .succ, _ => True
  | .proj _, _ => True
  | .comp _ _, _ => True
  | .mu _, _ => True

abbrev Gm {Δ : List Unit} (f : MR) (m : Nat) (args : List Nat) : T Δ :=
  sub (env (Δ := Δ) m args) (muBody (sub (rhoMu m) (mr f (m + 1))))

mutual
theorem cor : {h : MR} → {args : List Nat} → {n : Nat} → Ev h args n → (m : Nat) → args.length = m →
    {Δ : List Unit} → Star Beta (sub (env (Δ := Δ) m args) (mr h m)) (church n)
  | _, args, _, .zero _, m, _, Δ => by
    show Star Beta (sub (env (Δ := Δ) m args) (church 0)) (church 0)
    rw [sub_church]
    exact .refl _
  | _, args, _, .succ _, m, hl, Δ => by
    show Star Beta (T.app succT (sub (env (Δ := Δ) m args) (varAt m 0))) (church (nth args 0 + 1))
    rw [env_var m args hl 0]
    exact succ_church _
  | _, args, _, .proj i _, m, hl, Δ => by
    show Star Beta (sub (env (Δ := Δ) m args) (varAt m i)) (church (nth args i))
    rw [env_var m args hl i]
    exact .refl _
  | .comp f gs, args, n, .comp (bs := bs) dl d, m, hl, Δ => by
    show Star Beta (sub (env (Δ := Δ) m args) (sub (mrL gs m) (mr f gs.length))) (church n)
    rw [sub_sub]
    exact star_trans (star_sub _ (fun v => corL dl m hl v)) (cor d gs.length (evL_len dl))
  | _, _, _, .precNil d, 0, _, _ => cor d 0 rfl
  | _, _, _, .precNil _, _ + 1, hl, _ => Nat.noConfusion hl
  | _, _, _, .prec0 (f := f) (g := g) (rest := rest) d, m + 1, hl, Δ =>
    fin_prec f g m 0 _ rest (star_pair (.refl _) (cor d m (Nat.succ.inj hl)))
  | _, _, _, .precS (f := f) (g := g) (k := k) (rest := rest) d1 d2, m + 1, hl, Δ =>
    fin_prec f g m (k + 1) _ rest (star_trans (star_appR _ (corIt d1 m (k + 1) (Nat.succ.inj hl)))
      (step_red' m (mr g (m + 2)) (k + 1) rest k _ _ (cor d2 (m + 2) (congrArg (· + 2) (Nat.succ.inj hl)))))
  | _, _, _, .prec0 _, 0, hl, _ => Nat.noConfusion hl
  | _, _, _, .precS _ _, 0, hl, _ => Nat.noConfusion hl
  | .mu f, args, _, .mu ms, m, hl, Δ => corMu ms m hl
theorem corIt : {h : MR} → {args : List Nat} → {v : Nat} → Ev h args v →
    (m a : Nat) → {Δ : List Unit} → ItP (Δ := Δ) m a v h args
  | _, _, _, .zero _, _, _, _ => trivial
  | _, _, _, .succ _, _, _, _ => trivial
  | _, _, _, .proj _ _, _, _, _ => trivial
  | _, _, _, .comp _ _, _, _, _ => trivial
  | _, _, _, .mu _, _, _, _ => trivial
  | _, _, _, .precNil _, _, _, _ => trivial
  | _, _, _, .prec0 d, m, _, _ => fun hl => star_pair (.refl _) (cor d m hl)
  | _, _, _, .precS (g := g) (k := k) (rest := rest) d1 d2, m, a, _ => fun hl =>
    star_trans (star_appR _ (corIt d1 m a hl))
      (step_red' m (mr g (m + 2)) a rest k _ _ (cor d2 (m + 2) (congrArg (· + 2) hl)))
theorem corL : {gs : List MR} → {args bs : List Nat} → EvL gs args bs → (m : Nat) → args.length = m →
    {Δ : List Unit} → (v : V (ctx gs.length)) →
    Star Beta (sub (env (Δ := Δ) m args) (mrL gs m v)) (env (Δ := Δ) gs.length bs v)
  | _, _, _, .cons d _, m, hl, _, .z => cor d m hl
  | _, _, _, .cons _ dl, m, hl, _, .s v => corL dl m hl v
theorem corMu : {f : MR} → {args : List Nat} → {j n : Nat} → MuS f args j n → (m : Nat) → args.length = m →
    {Δ : List Unit} → Star Beta (.app (.app Θ (Gm (Δ := Δ) f m args)) (church j)) (church n)
  | _, args, j, _, .stop (f := f) d, m, hl, _ =>
    star_trans (mu_step m args (mr f (m + 1)) j 0 (cor d (m + 1) (congrArg (· + 1) hl)))
      (star_trans (star_appL _ (star_appL _ (iszero_church 0))) (tru_ab _ _))
  | f, args, j, _, .next (i := i) d ms, m, hl, _ =>
    star_trans (mu_step m args (mr f (m + 1)) j (i + 1) (cor d (m + 1) (congrArg (· + 1) hl)))
      (star_trans (star_appL _ (star_appL _ (iszero_church (i + 1))))
        (star_trans (fls_ab _ _) (star_trans (star_appR _ (succ_church j)) (corMu ms m hl))))
end

end CT3

end Found

#print axioms Found.CT3.mr
#print axioms Found.CT3.mu_step
#print axioms Found.CT3.cor
#print axioms Found.CT3.corMu
#print axioms Found.CT3.corL
