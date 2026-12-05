/-
  lib/RingTac.lean — T46 공용 라이브러리, 주기 2: `lib_ring` 전술 (lib/Ring 정규화기를 자동으로 부른다).

  목표 `lhs = rhs` 의 양변을 읽어 (reify) LibRing.E 로 바꾸고, 정규형이 같은지 미리 계산한 뒤
  증명 항  LibRing.sound K (LibRing.asg K [원자들]) eₗ eᵣ (Eq.refl _)  을 직접 만든다.
  알아보는 연산 (K : DetChain.CRing R):
      K.add, K.mul, K.neg, K.zero, K.one, LibRing.sub K, LibRing.pw K a n (n 은 숫자),
      LibRing.castZ K c (c 는 정수 숫자), LibRing.castN K n (n 은 숫자).
  그 밖의 부분식은 원자 (변수) 로 본다 (구조적으로 같은 원자는 같은 변수).
  증명의 정당성은 커널이 다시 확인한다 (`sound` + `nf` 의 계산), 따라서 전술은 공리를 늘리지 않는다.

  쓰는 법:  `import lib.RingTac`  그리고
      example (K : CRing R) (x y : R) : K.mul (LibRing.sub K x y) (K.add x y) = LibRing.sub K (K.mul x x) (K.mul y y) := by
        lib_ring
  정의로 감싼 식 (det2 등) 은 먼저 `unfold` 하거나 `show` 로 펼친다.

  Lean 4 코어 (메타프로그래밍은 `import Lean`), 공리 없음.
-/
import W3.lib.Ring
import Lean

namespace LibRing.Tac
open Lean Meta Elab Tactic

/-- 정수 숫자 읽기: `OfNat.ofNat n`, `Int.ofNat n`, `-x`, `Int.negSucc n`. -/
partial def readInt? (e : Expr) : MetaM (Option Int) := do
  let e ← instantiateMVars e
  if let some n ← getIntValue? e then return some n
  if let some n ← getNatValue? e then return some (Int.ofNat n)
  match e.getAppFnArgs with
  | (``Neg.neg, #[_, _, x]) => return (← readInt? x).map (fun n => -n)
  | (``Int.ofNat, #[x]) => return (← (evalNat x).run).map Int.ofNat
  | (``Int.negSucc, #[x]) => return (← (evalNat x).run).map Int.negSucc
  | (``OfNat.ofNat, #[_, x, _]) => return (← (evalNat x).run).map Int.ofNat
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
  match e.getAppFnArgs with
  | (``DetChain.CRing.add, #[_, _, a, b]) => bin .add ``E.add a b
  | (``DetChain.CRing.mul, #[_, _, a, b]) => bin .mul ``E.mul a b
  | (``LibRing.sub, #[_, _, a, b]) => bin .sub ``E.sub a b
  | (``DetChain.CRing.neg, #[_, _, a]) => do
    let (x, ex) ← reify a
    return (.neg x, mkApp (mkConst ``E.neg) ex)
  | (``DetChain.CRing.zero, #[_, _]) => return (.zero, mkConst ``E.zero)
  | (``DetChain.CRing.one, #[_, _]) => return (.one, mkConst ``E.one)
  | (``LibRing.pw, #[_, _, a, n]) => do
    match ← liftM (m := MetaM) (evalNat n).run with
    | some k =>
      let (x, ex) ← reify a
      return (.pow x k, mkApp2 (mkConst ``E.pow) ex (mkNatLit k))
    | none => atom
  | (``LibRing.castZ, #[_, _, c]) => do
    match ← readInt? c with
    | some k => return (.const k, mkApp (mkConst ``E.const) (toExpr k))
    | none => atom
  | (``LibRing.castN, #[_, _, c]) => do
    match ← liftM (m := MetaM) (evalNat c).run with
    | some k => return (.const (Int.ofNat k), mkApp (mkConst ``E.const) (toExpr (Int.ofNat k)))
    | none => atom
  | _ => atom

/-- 식 안에서 처음 만나는 CRing 연산의 (R, K). -/
partial def findK (e : Expr) : Option (Expr × Expr) :=
  match e.getAppFnArgs with
  | (``DetChain.CRing.add, #[r, k, _, _]) | (``DetChain.CRing.mul, #[r, k, _, _])
  | (``DetChain.CRing.neg, #[r, k, _]) | (``DetChain.CRing.zero, #[r, k])
  | (``DetChain.CRing.one, #[r, k]) | (``LibRing.sub, #[r, k, _, _])
  | (``LibRing.pw, #[r, k, _, _]) | (``LibRing.castZ, #[r, k, _])
  | (``LibRing.castN, #[r, k, _]) => some (r, k)
  | _ => none

/-- `lib_ring`: 가환환 (DetChain.CRing) 등식을 정규형 비교로 닫는다. -/
elab "lib_ring" : tactic => withMainContext do
  let g ← getMainGoal
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (_, lhs, rhs) := t.eq? | throwError "lib_ring: 목표가 등식이 아니다"
  let some (R, K) := (findK lhs).orElse (fun _ => findK rhs)
    | throwError "lib_ring: CRing 연산을 찾지 못했다"
  let ((a, ea), as1) ← (reify lhs).run #[]
  let ((b, eb), as2) ← (reify rhs).run as1
  unless decide (nf a = nf b) do
    throwError "lib_ring: 정규형이 다르다 (정수 계수 다항식으로 같지 않음)"
  let _ := as1
  let lst ← mkListLit R as2.toList
  let ρ := mkApp3 (mkConst ``LibRing.asg) R K lst
  let nfa := mkApp (mkConst ``LibRing.nf) ea
  let nfb := mkApp (mkConst ``LibRing.nf) eb
  let h ← mkExpectedTypeHint (← mkEqRefl nfa) (← mkEq nfa nfb)
  let pf := mkAppN (mkConst ``LibRing.sound) #[R, K, ρ, ea, eb, h]
  g.assign (← mkExpectedTypeHint pf t)
  replaceMainGoal []

end LibRing.Tac

/-! ## 시험 -/
section Tests
open DetChain LibRing
variable {R : Type} (K : CRing R)

theorem LibRing.tac_ex1 (x y : R) :
    K.mul (sub K x y) (K.add x y) = sub K (K.mul x x) (K.mul y y) := by lib_ring

theorem LibRing.tac_ex2 (a b c d : R) :
    K.mul (K.add (pw K a 2) (pw K b 2)) (K.add (pw K c 2) (pw K d 2))
      = K.add (pw K (sub K (K.mul a c) (K.mul b d)) 2) (pw K (K.add (K.mul a d) (K.mul b c)) 2) := by lib_ring

theorem LibRing.tac_ex3 (x : R) :
    K.add (sub K (K.mul (castZ K 2) x) (K.mul (castZ K 5) x)) (K.mul (castZ K 3) x) = K.zero := by lib_ring

/-- det 2×2 의 곱셈성. -/
theorem LibRing.tac_ex4 (a b c d e g h i : R) :
    K.mul (sub K (K.mul a d) (K.mul b c)) (sub K (K.mul e i) (K.mul g h))
      = sub K (K.mul (K.add (K.mul a e) (K.mul b h)) (K.add (K.mul c g) (K.mul d i)))
              (K.mul (K.add (K.mul a g) (K.mul b i)) (K.add (K.mul c e) (K.mul d h))) := by lib_ring

theorem LibRing.tac_ex5 (f : Nat → R) :
    K.neg (K.neg (K.add (f 0) (K.mul (f 1) K.one))) = K.add (f 1) (K.add (f 0) K.zero) := by lib_ring

/-- 원자: 함수 값 f 0, f 1 도 변수로. -/
example (f : Nat → R) : K.add (f 0) (f 1) = K.add (f 1) (f 0) := by lib_ring

/-- 거짓 등식은 거부한다. -/
example (x y : R) : True := by
  have : K.mul x y = K.add x y ∨ True := by
    fail_if_success (apply Or.inl; lib_ring)
    exact Or.inr trivial
  trivial

end Tests

#print axioms LibRing.tac_ex1
#print axioms LibRing.tac_ex2
#print axioms LibRing.tac_ex3
#print axioms LibRing.tac_ex4
#print axioms LibRing.tac_ex5
