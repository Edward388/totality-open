/-
  lib/IntRing.lean — T46 공용 라이브러리, 주기 5: 코어의 `Int` 를 공리 없이 가환환으로 (agent2 요청 #3).

  코어의 Int.add_assoc, Int.mul_comm, Int.mul_add, Int.mul_eq_zero … 는 모두 propext 에 의존한다.
  여기서는 모든 정수를 x = subNatNat (pos x) (ng x) 로 적고, 덧셈·곱셈·부호를 그 표현의 공식으로 바꾼 뒤
  자연수 등식 (lib_nat) 으로 돌린다.
      sNN_eq     m + n' = m' + n → subNatNat m n = subNatNat m' n'
      add_sNN    subNatNat a b + subNatNat c d = subNatNat (a+c) (b+d)
      mul_sNN    subNatNat a b * subNatNat c d = subNatNat (ac+bd) (ad+bc)
      neg_sNN    −subNatNat a b = subNatNat b a
      intR : DetChain.CRing Int        (add := Int.add, mul := Int.mul, neg := Int.neg, 0, 1)
      int_noZD : DetChain.NoZD intR    (ab = 0 → a = 0 ∨ b = 0)
      lib_int    전술: Int 목표 (+, −, ·, 부호, 숫자, LibRing.pw intR x n) 를 LibRing 정규화기로 닫는다.
  코어의 `x ^ n` (Int.pow) 은 부호별로 `n % 2` 로 정의되어 반복 곱과 정의상 같지 않고 Int.pow_succ 등은 propext 이다.
  주기 69 부터 lib_int 는 숫자 지수 k 마다 ∀ y, y ^ k = pw intR y k 를 cases y <;> rfl (계산) 로 세워 목표를 먼저 고쳐 쓴다 —
  그래서 `x ^ 2`, `(a + b) ^ 3` 같은 식을 그대로 쓸 수 있다 (지수는 숫자여야 함).

  쓰는 법: `import lib.IntRing` 뒤 `by lib_int`, 또는 CRing 이 필요한 정리에 `LibInt.intR` 를 넘긴다.

  Lean 4 코어, 손증명, 공리 없음.
-/
import W2.lib.RingTac
import W2.lib.Semi

namespace LibInt
open Int

/-! ## 자연수 보조정리 (공리 없이) -/

theorem nsub_succ_succ (a : Nat) : ∀ b, (a + 1) - (b + 1) = a - b
  | 0 => rfl
  | b + 1 => congrArg Nat.pred (nsub_succ_succ a b)

theorem nsub_add_add (m n : Nat) : ∀ k, (m + k) - (n + k) = m - n
  | 0 => rfl
  | k + 1 => (nsub_succ_succ (m + k) (n + k)).trans (nsub_add_add m n k)

theorem nzero_sub : ∀ n : Nat, 0 - n = 0
  | 0 => rfl
  | n + 1 => congrArg Nat.pred (nzero_sub n)

theorem nadd_right_cancel {a b : Nat} : ∀ k, a + k = b + k → a = b
  | 0, h => h
  | k + 1, h => nadd_right_cancel k (congrArg Nat.pred h)

/-! ## subNatNat 표현 -/

def pos : Int → Nat
  | ofNat n => n
  | negSucc _ => 0

def ng : Int → Nat
  | ofNat _ => 0
  | negSucc n => n + 1

theorem sNN_zero (a : Nat) : subNatNat a 0 = ofNat a := by
  show (match (0 - a : Nat) with | 0 => ofNat (a - 0) | Nat.succ k => negSucc k) = ofNat a
  rw [nzero_sub]; rfl

theorem sNN_zero_left (b : Nat) : subNatNat 0 (b + 1) = negSucc b := rfl

theorem sNN_add_k (m n k : Nat) : subNatNat (m + k) (n + k) = subNatNat m n := by
  show (match (n + k - (m + k) : Nat) with | 0 => ofNat (m + k - (n + k)) | Nat.succ j => negSucc j)
    = (match (n - m : Nat) with | 0 => ofNat (m - n) | Nat.succ j => negSucc j)
  rw [nsub_add_add, nsub_add_add]

theorem sNN_eq {m n m' n' : Nat} (h : m + n' = m' + n) : subNatNat m n = subNatNat m' n' := by
  rw [← sNN_add_k m n n', h, show n + n' = n' + n by lib_nat, sNN_add_k]

theorem repr (x : Int) : x = subNatNat (pos x) (ng x) := by
  cases x with
  | ofNat n => exact (sNN_zero n).symm
  | negSucc n => rfl

/-- 불변량: pos (a ⊖ b) + b = a + ng (a ⊖ b). -/
theorem sNN_inv : ∀ a b : Nat, pos (subNatNat a b) + b = a + ng (subNatNat a b)
  | a, 0 => by rw [sNN_zero]; show a + 0 = a + 0; rfl
  | 0, b + 1 => by rw [sNN_zero_left]; show 0 + (b + 1) = 0 + (b + 1); rfl
  | a + 1, b + 1 => by
    rw [sNN_add_k a b 1]
    have := sNN_inv a b
    rw [show pos (subNatNat a b) + (b + 1) = (pos (subNatNat a b) + b) + 1 by lib_nat, this]
    lib_nat

theorem negOfNat_eq : ∀ k : Nat, negOfNat k = subNatNat 0 k
  | 0 => (sNN_zero 0).symm
  | _ + 1 => rfl

/-! ## 덧셈, 곱셈, 부호 -/

theorem add_pn (x y : Int) : x + y = subNatNat (pos x + pos y) (ng x + ng y) := by
  cases x with
  | ofNat m => cases y with
    | ofNat n => show ofNat (m + n) = subNatNat (m + n) (0 + 0); rw [sNN_zero]
    | negSucc n => show subNatNat m (n + 1) = subNatNat (m + 0) (0 + (n + 1)); exact sNN_eq (by lib_nat)
  | negSucc m => cases y with
    | ofNat n => show subNatNat n (m + 1) = subNatNat (0 + n) ((m + 1) + 0); exact sNN_eq (by lib_nat)
    | negSucc n =>
      show negSucc (m + n + 1) = subNatNat (0 + 0) ((m + 1) + (n + 1))
      rw [show (m + 1) + (n + 1) = (m + n + 1) + 1 by lib_nat]; rfl

theorem add_sNN (a b c d : Nat) : subNatNat a b + subNatNat c d = subNatNat (a + c) (b + d) := by
  rw [add_pn]
  apply sNN_eq
  have h1 := sNN_inv a b
  have h2 := sNN_inv c d
  rw [show pos (subNatNat a b) + pos (subNatNat c d) + (b + d)
      = (pos (subNatNat a b) + b) + (pos (subNatNat c d) + d) by lib_nat, h1, h2]
  lib_nat

theorem mul_pn (x y : Int) :
    x * y = subNatNat (pos x * pos y + ng x * ng y) (pos x * ng y + ng x * pos y) := by
  cases x with
  | ofNat m => cases y with
    | ofNat n =>
      show ofNat (m * n) = subNatNat (m * n + 0 * 0) (m * 0 + 0 * n)
      rw [show m * n + 0 * 0 = m * n by lib_nat, show m * 0 + 0 * n = 0 by lib_nat, sNN_zero]
    | negSucc n =>
      show negOfNat (m * (n + 1)) = subNatNat (m * 0 + 0 * (n + 1)) (m * (n + 1) + 0 * 0)
      rw [negOfNat_eq]; exact sNN_eq (by lib_nat)
  | negSucc m => cases y with
    | ofNat n =>
      show negOfNat ((m + 1) * n) = subNatNat (0 * n + (m + 1) * 0) (0 * 0 + (m + 1) * n)
      rw [negOfNat_eq]; exact sNN_eq (by lib_nat)
    | negSucc n =>
      show ofNat ((m + 1) * (n + 1)) = subNatNat (0 * 0 + (m + 1) * (n + 1)) (0 * (n + 1) + (m + 1) * 0)
      rw [← sNN_zero]; exact sNN_eq (by lib_nat)

theorem mul_sNN (a b c d : Nat) :
    subNatNat a b * subNatNat c d = subNatNat (a * c + b * d) (a * d + b * c) := by
  rw [mul_pn]
  apply sNN_eq
  -- p₁ + b = a + n₁, p₂ + d = c + n₂
  generalize hp1 : pos (subNatNat a b) = p1
  generalize hn1 : ng (subNatNat a b) = n1
  generalize hp2 : pos (subNatNat c d) = p2
  generalize hn2 : ng (subNatNat c d) = n2
  have E1 : p1 + b = a + n1 := by rw [← hp1, ← hn1]; exact sNN_inv a b
  have E2 : p2 + d = c + n2 := by rw [← hp2, ← hn2]; exact sNN_inv c d
  have i1 : p1 * p2 + b * p2 = a * p2 + n1 * p2 := by
    rw [show p1 * p2 + b * p2 = (p1 + b) * p2 by lib_nat, E1]; lib_nat
  have i2 : a * n2 + n1 * n2 = p1 * n2 + b * n2 := by
    rw [show p1 * n2 + b * n2 = (p1 + b) * n2 by lib_nat, E1]; lib_nat
  have i3 : a * p2 + a * d = a * c + a * n2 := by
    rw [show a * p2 + a * d = a * (p2 + d) by lib_nat, E2]; lib_nat
  have i4 : b * c + b * n2 = b * p2 + b * d := by
    rw [show b * p2 + b * d = b * (p2 + d) by lib_nat, E2]; lib_nat
  apply nadd_right_cancel (b * p2 + a * n2 + a * p2 + b * n2)
  calc p1 * p2 + n1 * n2 + (a * d + b * c) + (b * p2 + a * n2 + a * p2 + b * n2)
      = (p1 * p2 + b * p2) + (a * n2 + n1 * n2) + (a * p2 + a * d) + (b * c + b * n2) := by lib_nat
    _ = (a * p2 + n1 * p2) + (p1 * n2 + b * n2) + (a * c + a * n2) + (b * p2 + b * d) := by
        rw [i1, i2, i3, i4]
    _ = a * c + b * d + (p1 * n2 + n1 * p2) + (b * p2 + a * n2 + a * p2 + b * n2) := by lib_nat

theorem neg_pn (x : Int) : -x = subNatNat (ng x) (pos x) := by
  cases x with
  | ofNat n => show negOfNat n = subNatNat 0 n; exact negOfNat_eq n
  | negSucc n => show ofNat (n + 1) = subNatNat (n + 1) 0; exact (sNN_zero _).symm

theorem neg_sNN (a b : Nat) : -subNatNat a b = subNatNat b a := by
  rw [neg_pn]
  apply sNN_eq
  have h := sNN_inv a b
  rw [show ng (subNatNat a b) + a = a + ng (subNatNat a b) by lib_nat, ← h]
  lib_nat

/-! ## 환 법칙 -/

theorem i_add_assoc (x y z : Int) : x + y + z = x + (y + z) := by
  rw [repr x, repr y, repr z, add_sNN, add_sNN, add_sNN, add_sNN]
  exact sNN_eq (by lib_nat)

theorem i_add_comm (x y : Int) : x + y = y + x := by
  rw [repr x, repr y, add_sNN, add_sNN]
  exact sNN_eq (by lib_nat)

theorem i_zero_add (x : Int) : 0 + x = x := by
  rw [repr x, show (0 : Int) = subNatNat 0 0 from (sNN_zero 0).symm, add_sNN]
  exact sNN_eq (by lib_nat)

theorem i_add_neg (x : Int) : x + -x = 0 := by
  rw [repr x, neg_sNN, add_sNN, show (0 : Int) = subNatNat 0 0 from (sNN_zero 0).symm]
  exact sNN_eq (by lib_nat)

theorem i_mul_assoc (x y z : Int) : x * y * z = x * (y * z) := by
  rw [repr x, repr y, repr z, mul_sNN, mul_sNN, mul_sNN, mul_sNN]
  exact sNN_eq (by lib_nat)

theorem i_mul_comm (x y : Int) : x * y = y * x := by
  rw [repr x, repr y, mul_sNN, mul_sNN]
  exact sNN_eq (by lib_nat)

theorem i_one_mul (x : Int) : 1 * x = x := by
  rw [repr x, show (1 : Int) = subNatNat 1 0 from (sNN_zero 1).symm, mul_sNN]
  exact sNN_eq (by lib_nat)

theorem i_distrib (x y z : Int) : x * (y + z) = x * y + x * z := by
  rw [repr x, repr y, repr z, add_sNN, mul_sNN, mul_sNN, mul_sNN, add_sNN]
  exact sNN_eq (by lib_nat)

/-- **정수의 가환환 구조** (공리 없음). -/
def intR : DetChain.CRing Int where
  add := Int.add
  mul := Int.mul
  neg := Int.neg
  zero := 0
  one := 1
  add_assoc := i_add_assoc
  add_comm := i_add_comm
  zero_add := i_zero_add
  add_neg := i_add_neg
  mul_assoc := i_mul_assoc
  mul_comm := i_mul_comm
  one_mul := i_one_mul
  distrib := i_distrib

/-! ## 영인자 없음 -/

theorem negOfNat_zero : ∀ k : Nat, negOfNat k = 0 → k = 0
  | 0, _ => rfl
  | _ + 1, h => Int.noConfusion h

theorem nat_mul_zero : ∀ m n : Nat, m * n = 0 → m = 0 ∨ n = 0
  | 0, _, _ => Or.inl rfl
  | _, 0, _ => Or.inr rfl
  | m + 1, n + 1, h => by
    rw [show (m + 1) * (n + 1) = (m * n + m + n) + 1 by lib_nat] at h
    exact Nat.noConfusion h

theorem int_noZD : DetChain.NoZD intR := by
  intro x y h
  change x * y = 0 at h
  cases x with
  | ofNat m => cases y with
    | ofNat n =>
      have h' : m * n = 0 := Int.ofNat.inj h
      cases nat_mul_zero m n h' with
      | inl h1 => exact Or.inl (congrArg ofNat h1)
      | inr h2 => exact Or.inr (congrArg ofNat h2)
    | negSucc n =>
      have h' := negOfNat_zero _ h
      cases nat_mul_zero m (n + 1) h' with
      | inl h1 => exact Or.inl (congrArg ofNat h1)
      | inr h2 => exact Nat.noConfusion h2
  | negSucc m => cases y with
    | ofNat n =>
      have h' := negOfNat_zero _ h
      cases nat_mul_zero (m + 1) n h' with
      | inl h1 => exact Nat.noConfusion h1
      | inr h2 => exact Or.inr (congrArg ofNat h2)
    | negSucc n =>
      have h' : (m + 1) * (n + 1) = 0 := Int.ofNat.inj h
      cases nat_mul_zero _ _ h' with
      | inl h1 => exact Nat.noConfusion h1
      | inr h2 => exact Nat.noConfusion h2

/-! ## 전술 `lib_int` -/

namespace Tac
open Lean Meta Elab Tactic LibRing

partial def readInt? (e : Expr) : MetaM (Option Int) := do
  if let some n ← getIntValue? e then return some n
  match e.getAppFnArgs with
  | (``OfNat.ofNat, #[_, n, _]) => return n.rawNatLit?.map Int.ofNat
  | (``Int.ofNat, #[n]) => return (← (evalNat n).run).map Int.ofNat
  | _ => return none

partial def reify (e : Expr) : StateT (Array Expr) MetaM (E × Expr) := do
  let e ← instantiateMVars e
  let atom : StateT (Array Expr) MetaM (E × Expr) := do
    let as ← get
    let i ← match as.findIdx? (· == e) with
      | some i => pure i
      | none => do set (as.push e); pure as.size
    return (.var i, mkApp (mkConst ``E.var) (mkNatLit i))
  let bin (f : E → E → E) (n : Name) (a b : Expr) : StateT (Array Expr) MetaM (E × Expr) := do
    let (x, ex) ← reify a
    let (y, ey) ← reify b
    return (f x y, mkApp2 (mkConst n) ex ey)
  match ← liftM (m := MetaM) (readInt? e) with
  | some k => return (.const k, mkApp (mkConst ``E.const) (toExpr k))
  | none =>
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Int.add, #[a, b]) => bin .add ``E.add a b
  | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Int.mul, #[a, b]) => bin .mul ``E.mul a b
  | (``HSub.hSub, #[_, _, _, _, a, b]) | (``Int.sub, #[a, b]) => bin .sub ``E.sub a b
  | (``Neg.neg, #[_, _, a]) | (``Int.neg, #[a]) => do
    let (x, ex) ← reify a
    return (.neg x, mkApp (mkConst ``E.neg) ex)
  | (``Int.ofNat, #[x]) =>
    -- ofNat (a + b) = ofNat a + ofNat b, ofNat (a · b) = ofNat a · ofNat b (정의상 같음)
    match x.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) | (``Nat.add, #[a, b]) =>
      bin .add ``E.add (mkApp (mkConst ``Int.ofNat) a) (mkApp (mkConst ``Int.ofNat) b)
    | (``HMul.hMul, #[_, _, _, _, a, b]) | (``Nat.mul, #[a, b]) =>
      bin .mul ``E.mul (mkApp (mkConst ``Int.ofNat) a) (mkApp (mkConst ``Int.ofNat) b)
    | _ => atom
  | (``LibRing.pw, #[_, _, a, n]) => do
    match ← liftM (m := MetaM) (evalNat n).run with
    | some k =>
      let (x, ex) ← reify a
      return (.pow x k, mkApp2 (mkConst ``E.pow) ex (mkNatLit k))
    | none => atom
  | _ => atom

/-- 목표 안의 정수 거듭제곱 x ^ k (k 숫자) 를 모은다. -/
partial def collectPows (e : Expr) (acc : Array (Expr × Nat)) : MetaM (Array (Expr × Nat)) := do
  let mut acc := acc
  match e.getAppFnArgs with
  | (``HPow.hPow, #[ty, nt, _, _, x, n]) =>
    if (← isDefEq ty (mkConst ``Int)) && (← isDefEq nt (mkConst ``Nat)) then
      if let some k ← (evalNat n).run then
        unless acc.any (fun p => p.1 == x && p.2 == k) do acc := acc.push (x, k)
    acc ← collectPows x acc
  | _ =>
    for a in e.getAppArgs do acc ← collectPows a acc
  return acc

/-- x ^ k = pw intR x k 를 (∀ y 로 세워 cases 로) 증명해 목표를 고쳐 쓴다. -/
def rewritePows (g : MVarId) : TacticM MVarId := do
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let pows ← collectPows t #[]
  let mut goal := g
  for (x, k) in pows do
    let stmt ← withLocalDeclD `y (mkConst ``Int) fun y => do
      let lhs ← mkAppM ``HPow.hPow #[y, mkNatLit k]
      let rhs := mkApp3 (mkConst ``LibRing.pw) (mkConst ``Int) (mkConst ``intR) y |>.app (mkNatLit k)
      mkForallFVars #[y] (← mkEq lhs rhs)
    let hm ← mkFreshExprSyntheticOpaqueMVar stmt
    let _ ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Tactic.run hm.mvarId!
      (evalTactic (← `(tactic| (intro y; cases y <;> rfl)))))
    let pf := mkApp hm x
    let r ← goal.rewrite (← goal.getType) pf
    goal ← goal.replaceTargetEq r.eNew r.eqProof
  return goal

/-- `lib_int`: 정수 등식 (+, −, ·, 부호, 숫자, `x ^ 숫자`, `LibRing.pw intR x n`) 을 정규형 비교로 닫는다. -/
elab "lib_int" : tactic => withMainContext do
  let g0 ← getMainGoal
  let g ← rewritePows g0
  g.withContext do
  let t := (← zetaReduce (← instantiateMVars (← g.getType))).consumeMData
  let some (ty, lhs, rhs) := t.eq? | throwError "lib_int: 목표가 등식이 아니다"
  unless ← isDefEq ty (mkConst ``Int) do throwError "lib_int: Int 등식이 아니다"
  let ((a, ea), as1) ← (reify lhs).run #[]
  let ((b, eb), as2) ← (reify rhs).run as1
  unless decide (nf a = nf b) do throwError "lib_int: 정규형이 다르다"
  let intT := mkConst ``Int
  let K := mkConst ``intR
  let lst ← mkListLit intT as2.toList
  let ρ := mkApp3 (mkConst ``LibRing.asg) intT K lst
  let nfa := mkApp (mkConst ``LibRing.nf) ea
  let nfb := mkApp (mkConst ``LibRing.nf) eb
  let h ← mkExpectedTypeHint (← mkEqRefl nfa) (← mkEq nfa nfb)
  let pf := mkAppN (mkConst ``LibRing.sound) #[intT, K, ρ, ea, eb, h]
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []

end Tac

/-! ## 시험 -/

theorem ex1 (x y : Int) : (x - y) * (x + y) = x * x - y * y := by lib_int

theorem ex2 (a b c d : Int) : (a * a + b * b) * (c * c + d * d) = (a * c - b * d) * (a * c - b * d) + (a * d + b * c) * (a * d + b * c) := by
  lib_int

theorem ex3 (x : Int) : 2 * x - 5 * x + 3 * x = 0 := by lib_int

theorem ex4 (x y : Int) : -(x - 3) * y = 3 * y - x * y := by lib_int

theorem ex5 (f : Nat → Int) (n : Nat) :
    LibRing.pw intR (f n + 1) 3 = LibRing.pw intR (f n) 3 + 3 * (f n * f n) + 3 * f n + 1 := by lib_int

/-- `x ^ 숫자` 도 읽는다 (주기 69; cases 로 다리를 놓는다). -/
theorem ex6 (x y : Int) : x ^ 2 * (y - 1) + x ^ 2 = y * x ^ 2 := by lib_int

theorem ex7 (x y : Int) : (x - y) * (x + y) = x ^ 2 - y ^ 2 := by lib_int

/-- ofNat 안의 자연수 + · 도 펼친다 (주기 74). -/
theorem ex9 (a b : Nat) (x : Int) : x * Int.ofNat (a * b + 1) = x * Int.ofNat a * Int.ofNat b + x := by lib_int

theorem ex8 (a b : Int) : (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 := by lib_int

end LibInt

#print axioms LibInt.intR
#print axioms LibInt.int_noZD
#print axioms LibInt.ex1
#print axioms LibInt.ex2
#print axioms LibInt.ex3
#print axioms LibInt.ex4
#print axioms LibInt.ex5
#print axioms LibInt.ex6
#print axioms LibInt.ex7
#print axioms LibInt.ex8
#print axioms LibInt.ex9
