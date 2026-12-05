/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 36. found/Pnp36 -- a unary evaluator for polynomials (CL3b, 17).

  The time bound T and the width W of the tableau are polynomials of the input length n
  (Pnp3.PE). EVAL e D f compiles e to register code: with n ones in register N and the
  scratch register B empty, it adds pe e n ones in front of register D. Constants are
  EMIT blocks, the variable is COPY N -> D, a sum is one code after the other, and a
  product a * b computes a into the fresh register f and loops over it, adding b each
  time (fresh registers from f + 1 for the inner codes). Proved: if D, B, N lie below f
  and are distinct and every register from f on is empty, EVAL e D f runs as a fragment
  in exactly ecost e n steps (an explicit function: a sum of n-linear terms and products
  of the values of subterms) and changes only register D, which gets pe e n more ones.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp35
import found.Pnp3

namespace Found.Pnp36

open Found.Pnp3 (PE pe)
open Found.Pnp20
open Found.Pnp21
open Found.Pnp22 (steps iter)
open Found.Pnp23 (tr tr_len mapI appI app_nil'' revApp_tr ne_symm')
open Found.Pnp24 (pushAll_eq len_appI len_mapI len_emit upd_upd)
open Found.Pnp26 (loop_inv)
open Found.Pnp27 (copyF copy_run)
open Found.Pnp28 (seqI frag_seq)
open Found.Pnp35 (seq_runs runs_len)

/-! ## Small facts -/

theorem lt_beq (a b : Nat) (h : a < b) : Nat.beq a b = false :=
  Found.Pnp2.beq_false_of_ne a b (fun e => Nat.lt_irrefl b (Eq.subst (motive := fun z => z < b) e h))

theorem gt_beq (a b : Nat) (h : a < b) : Nat.beq b a = false := ne_symm' a b (lt_beq a b h)

theorem upd_self (x : Nat -> List Bool) (r : Nat) (v : List Bool) (h : x r = v) : forall i, upd x r v i = x i := by
  intro i
  show selR (Nat.beq i r) v (x i) = x i
  cases e : Nat.beq i r with
  | false => rfl
  | true =>
    have ei : i = r := Found.Pnp2.beq_eq i r e
    rw [ei, h]
    rfl

theorem upd_congr (x y : Nat -> List Bool) (h : forall i, x i = y i) (r : Nat) (v : List Bool) :
    forall i, upd x r v i = upd y r v i := by
  intro i
  show selR (Nat.beq i r) v (x i) = selR (Nat.beq i r) v (y i)
  rw [h i]

theorem tr_app' (b : Nat) : forall a, tr a ++ tr b = tr (b + a) := by
  intro a
  induction a with
  | zero => rfl
  | succ a ih => exact congrArg (fun l => true :: l) ih

theorem runs_post (prog : List Ins) (n o o' : Nat) (x y z : Nat -> List Bool) (h : Runs prog n o x o' y)
    (e : forall i, y i = z i) : Runs prog n o x o' z :=
  And.intro h.1 (fun i => (h.2 i).trans (e i))

theorem runs_cnt (prog : List Ins) (a b o o' : Nat) (x y : Nat -> List Bool) (e : a = b)
    (h : Runs prog a o x o' y) : Runs prog b o x o' y :=
  Eq.subst (motive := fun z => Runs prog z o x o' y) e h

theorem steps_const (c C : Nat) (F : (Nat -> List Bool) -> (Nat -> List Bool)) :
    forall m (y : Nat -> List Bool), steps c (fun _ => C) F (tr m) y = m * (C + 2) + 1 := by
  intro m
  induction m with
  | zero => intro y; show 1 = 0 * (C + 2) + 1; rw [Nat.zero_mul]
  | succ m ih =>
    intro y
    show ((1 + C) + 1) + steps c (fun _ => C) F (tr m) (F (upd y c (tr m))) = (m + 1) * (C + 2) + 1
    rw [ih, Nat.succ_mul, Nat.add_comm 1 C, Nat.add_comm (C + 1 + 1) (m * (C + 2) + 1), Nat.add_right_comm (m * (C + 2)) 1]

/-! ## The evaluator -/

section
variable (B N : Nat)

def comp : PE -> Nat -> Nat -> List Ins
  | .x, D, _ => copyF N B D
  | .c k, D, _ => emit D (tr k)
  | .add a b, D, f => seqI (comp a D f) (comp b D f)
  | .mul a b, D, f => seqI (comp a f (f + 1))
      (appI (appI [.pop f ((comp b D (f + 1)).length + 2) 1 1] (mapI (shift 1) (comp b D (f + 1)))) [.jmp 0])

def ecost : PE -> Nat -> Nat
  | .x, n => 4 * n + 1 + (3 * n + 1)
  | .c k, _ => k
  | .add a b, n => ecost a n + ecost b n
  | .mul a b, n => ecost a n + (pe a n * (ecost b n + 2) + 1)

/-- The preconditions: scratch empty, n in N, every register from f on empty. -/
def Pre (n f : Nat) (x : Nat -> List Bool) : Prop :=
  x B = [] /\ x N = tr n /\ forall i, f <= i -> x i = []

theorem pre_upd (n f : Nat) (x : Nat -> List Bool) (h : Pre B N n f x) (D : Nat) (hD : D < f)
    (hBD : Nat.beq B D = false) (hND : Nat.beq N D = false) (v : List Bool) : Pre B N n f (upd x D v) :=
  And.intro ((upd_other x D B v hBD).trans h.1) (And.intro ((upd_other x D N v hND).trans h.2.1)
    (fun i hi => (upd_other x D i v (gt_beq D i (Nat.lt_of_lt_of_le hD hi))).trans (h.2.2 i hi)))

/-- The loop of a product: what it does to the registers. -/
theorem mul_iter (D f pb : Nat) (hDf : Nat.beq D f = false) (hfD : Nat.beq f D = false) :
    forall m (z : Nat -> List Bool), z f = tr m ->
      forall i, iter f (fun y => upd y D (tr pb ++ y D)) (tr m) z i = upd (upd z f []) D (tr (m * pb) ++ z D) i := by
  intro m
  induction m with
  | zero =>
    intro z hz i
    show z i = upd (upd z f []) D (tr (0 * pb) ++ z D) i
    rw [Nat.zero_mul]
    show z i = upd (upd z f []) D ([] ++ z D) i
    have a := upd_self z D (z D) rfl i
    have b := upd_congr (upd z f []) z (upd_self z f [] hz) D ([] ++ z D) i
    exact (b.trans a).symm
  | succ m ih =>
    intro z hz i
    let z' := upd (upd z f (tr m)) D (tr pb ++ upd z f (tr m) D)
    have hz' : z' f = tr m := (upd_other _ D f _ hfD).trans (upd_same z f (tr m))
    show iter f (fun y => upd y D (tr pb ++ y D)) (tr m) z' i = _
    rw [ih z' hz' i]
    have eD : z' D = tr pb ++ z D := by
      show upd (upd z f (tr m)) D (tr pb ++ upd z f (tr m) D) D = _
      rw [upd_same, upd_other z f D _ hDf]
    show selR (Nat.beq i D) (tr (m * pb) ++ z' D) (upd z' f [] i) =
      selR (Nat.beq i D) (tr ((m + 1) * pb) ++ z D) (upd z f [] i)
    rw [eD, <- Found.Pnp19.app_assoc', tr_app', Nat.succ_mul, Nat.add_comm pb (m * pb)]
    cases e : Nat.beq i D with
    | true => rfl
    | false =>
      show selR (Nat.beq i f) [] (z' i) = selR (Nat.beq i f) [] (z i)
      cases e2 : Nat.beq i f with
      | true => rfl
      | false =>
        show upd (upd z f (tr m)) D _ i = z i
        rw [upd_other _ D i _ e, upd_other z f i _ e2]

theorem comp_run (prog : List Ins) (n : Nat) (hBN : Nat.beq B N = false) :
    forall (e : PE) (D f o : Nat) (x : Nat -> List Bool), Frag prog o (comp B N e D f) -> Pre B N n f x ->
      D < f -> B < f -> N < f -> Nat.beq D B = false -> Nat.beq D N = false ->
      Runs prog (ecost e n) o x (o + (comp B N e D f).length) (upd x D (tr (pe e n) ++ x D)) := by
  intro e
  induction e with
  | x =>
    intro D f o x hf hp _ _ _ hDB hDN
    exact copy_run prog o N B D hf (ne_symm' B N hBN) (ne_symm' D N hDN) (ne_symm' D B hDB) n x hp.2.1 hp.1
  | c k =>
    intro D f o x hf _ _ _ _ _ _
    have r := runs_len prog _ _ _ _ _ _ (len_emit D (tr k)).symm (frag_emit_run prog D (tr k) o x hf)
    have r2 := runs_cnt prog _ _ _ _ _ _ (tr_len k) r
    exact runs_post prog _ _ _ _ _ _ r2 (fun i => (pushAll_eq D (tr k) x i).trans
      (congrArg (fun v => upd x D v i) (revApp_tr k (x D))))
  | add a b iha ihb =>
    intro D f o x hf hp hD hB hN hDB hDN
    have g := frag_seq prog o _ _ hf
    have ra := iha D f o x g.1 hp hD hB hN hDB hDN
    let xa := upd x D (tr (pe a n) ++ x D)
    have hpa : Pre B N n f xa := pre_upd B N n f x hp D hD (ne_symm' D B hDB) (ne_symm' D N hDN) _
    have rb := ihb D f _ xa g.2 hpa hD hB hN hDB hDN
    have r := seq_runs prog o _ _ _ _ x xa _ ra rb
    refine runs_post prog _ _ _ _ _ _ r (fun i => ?_)
    rw [upd_upd]
    show selR (Nat.beq i D) (tr (pe b n) ++ xa D) (x i) = selR (Nat.beq i D) (tr (pe a n + pe b n) ++ x D) (x i)
    have eD : xa D = tr (pe a n) ++ x D := upd_same x D _
    rw [eD, <- Found.Pnp19.app_assoc', tr_app']
  | mul a b iha ihb =>
    intro D f o x hf hp hD hB hN hDB hDN
    have g := frag_seq prog o _ _ hf
    have hfB : Nat.beq f B = false := gt_beq B f hB
    have hfN : Nat.beq f N = false := gt_beq N f hN
    have hDf : Nat.beq D f = false := lt_beq D f hD
    have hfD : Nat.beq f D = false := gt_beq D f hD
    -- a into register f
    have hp1 : Pre B N n (f + 1) x := And.intro hp.1 (And.intro hp.2.1 (fun i hi => hp.2.2 i (Nat.le_of_succ_le hi)))
    have ra := iha f (f + 1) o x g.1 hp1 (Nat.lt_succ_self f) (Nat.lt_succ_of_lt hB) (Nat.lt_succ_of_lt hN) hfB hfN
    have xf : x f = [] := hp.2.2 f (Nat.le_refl f)
    let xa := upd x f (tr (pe a n) ++ x f)
    -- the loop
    let L := (comp B N b D (f + 1)).length
    let o' := o + (comp B N a f (f + 1)).length
    have gl := g.2
    have fa := Found.Pnp23.frag_app_l prog o' _ _ gl
    have fbd : Frag prog (o' + 1) (comp B N b D (f + 1)) := Found.Pnp23.frag_app prog o' [.pop f (L + 2) 1 1] _ fa
    have i0 : nthI prog o' = some (.pop f (o' + (L + 2)) (o' + 1) (o' + 1)) := fa 0 _ rfl
    have hl : (appI [.pop f (L + 2) 1 1] (mapI (shift 1) (comp B N b D (f + 1)))).length = 1 + L := by
      rw [len_appI, len_mapI]; rfl
    have i1 : nthI prog (o' + 1 + L) = some (.jmp o') := by
      have e0 := gl ((appI [.pop f (L + 2) 1 1] (mapI (shift 1) (comp B N b D (f + 1)))).length + 0) (.jmp 0)
        (Found.Pnp23.nthI_app_r _ [.jmp 0] 0)
      rw [hl] at e0
      have e : nthI prog (o' + (1 + L)) = some (.jmp o') := e0
      rw [Nat.add_assoc]
      exact e
    let P : (Nat -> List Bool) -> Prop := fun z => Pre B N n (f + 1) z
    have hbody : forall z, P z -> Runs prog (ecost b n) (o' + 1) z (o' + 1 + L) (upd z D (tr (pe b n) ++ z D)) :=
      fun z hz => ihb D (f + 1) (o' + 1) z fbd hz (Nat.lt_succ_of_lt hD) (Nat.lt_succ_of_lt hB) (Nat.lt_succ_of_lt hN) hDB hDN
    have hkeep : forall z, upd z D (tr (pe b n) ++ z D) f = z f := fun z => upd_other z D f _ hfD
    have hP1 : forall z c l, P z -> z f = c :: l -> P (upd z f l) := fun z _ l hz _ =>
      pre_upd B N n (f + 1) z hz f (Nat.lt_succ_self f) (ne_symm' f B hfB) (ne_symm' f N hfN) l
    have hP2 : forall z, P z -> P (upd z D (tr (pe b n) ++ z D)) := fun z hz =>
      pre_upd B N n (f + 1) z hz D (Nat.lt_succ_of_lt hD) (ne_symm' D B hDB) (ne_symm' D N hDN) _
    have hxa : xa f = tr (pe a n) := by
      show upd x f (tr (pe a n) ++ x f) f = _
      rw [upd_same, xf, app_nil'']
    have hPa : P xa := pre_upd B N n (f + 1) x hp1 f (Nat.lt_succ_self f) (ne_symm' f B hfB) (ne_symm' f N hfN) _
    have LP := loop_inv f (fun _ => ecost b n) (fun z => upd z D (tr (pe b n) ++ z D)) P prog o' L (o' + (L + 2))
      i0 i1 hbody hkeep hP1 hP2 (tr (pe a n)) xa hxa hPa
    have LP2 := runs_cnt prog _ _ _ _ _ _ (steps_const f (ecost b n) _ (pe a n) xa) LP
    have hll : (appI (appI [.pop f (L + 2) 1 1] (mapI (shift 1) (comp B N b D (f + 1)))) [.jmp 0]).length = L + 2 := by
      rw [len_appI, hl]
      show 1 + L + 1 = L + 2
      rw [Nat.add_comm 1 L]
    have LP3 := runs_len prog _ _ _ _ _ _ hll.symm LP2
    have r := seq_runs prog o _ _ _ _ x xa _ ra LP3
    refine runs_post prog _ _ _ _ _ _ r (fun i => ?_)
    rw [mul_iter D f (pe b n) hDf hfD (pe a n) xa hxa i]
    have exD : xa D = x D := upd_other x f D _ hDf
    rw [exD]
    show selR (Nat.beq i D) _ (upd xa f [] i) = selR (Nat.beq i D) _ (x i)
    rw [upd_upd, upd_self x f [] xf i]
    rfl
end

end Found.Pnp36

#print axioms Found.Pnp36.lt_beq
#print axioms Found.Pnp36.gt_beq
#print axioms Found.Pnp36.upd_self
#print axioms Found.Pnp36.upd_congr
#print axioms Found.Pnp36.tr_app'
#print axioms Found.Pnp36.runs_post
#print axioms Found.Pnp36.runs_cnt
#print axioms Found.Pnp36.steps_const
#print axioms Found.Pnp36.pre_upd
#print axioms Found.Pnp36.mul_iter
#print axioms Found.Pnp36.comp_run
