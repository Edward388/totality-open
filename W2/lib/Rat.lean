/-
  lib/Rat.lean — T46 공용 라이브러리, 주기 74: ℚ 는 `=` 기반 가환환 (공리 없음).

  LibRat.Q (기약분수) 위에서
    addQ, mulQ, negQ, zeroQ, oneQ        normQ 로 정의 (분모는 곱)
    self_norm                            x = normQ x.num x.den
    of_lin                               p = q, X − Y = c·(p − q) ⇒ X = Y        (가설을 쓰는 정수 등식)
    add_norm_l, mul_norm_l, …            정규화한 입력에 연산 = 날 연산을 정규화
    ratR : DetChain.CRing Q              8 법칙 모두 (교차곱 + lib_int)
  (agent3 의 실수 요청으로 가는 셋째 단계; 다음은 역원·순서.)

  Lean 4 코어, 손증명, 공리 없음.
-/
import W2.lib.RatBase

namespace LibRat
open LibInt

theorem mul_pos' {a b : Nat} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := LibOrd.pos_mul ha hb

theorem of_lin {p q X Y c : Int} (h : p = q) (e : X - Y = c * (p - q)) : X = Y := by
  calc X = (X - Y) + Y := by lib_int
    _ = c * (p - q) + Y := by rw [e]
    _ = c * (q - q) + Y := by rw [h]
    _ = Y := by lib_int

def addQ (x y : Q) : Q := normQ (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) (x.den * y.den) (mul_pos' x.den_pos y.den_pos)
def mulQ (x y : Q) : Q := normQ (x.num * y.num) (x.den * y.den) (mul_pos' x.den_pos y.den_pos)
def negQ (x : Q) : Q := normQ (-x.num) x.den x.den_pos
def zeroQ : Q := normQ 0 1 (Nat.succ_le_succ (Nat.zero_le 0))
def oneQ : Q := normQ 1 1 (Nat.succ_le_succ (Nat.zero_le 0))

theorem self_norm (x : Q) : x = normQ x.num x.den x.den_pos := by
  have c := normQ_cross x.num x.den x.den_pos
  have ⟨u1, u2⟩ := red_unique x.num (normQ x.num x.den x.den_pos).num x.den (normQ x.num x.den x.den_pos).den
    x.den_pos (normQ x.num x.den x.den_pos).den_pos x.red (normQ x.num x.den x.den_pos).red c
  exact Q_ext u1 u2

theorem of_lin2 {p1 q1 p2 q2 X Y c1 c2 : Int} (h1 : p1 = q1) (h2 : p2 = q2)
    (e : X - Y = c1 * (p1 - q1) + c2 * (p2 - q2)) : X = Y := by
  calc X = (X - Y) + Y := by lib_int
    _ = c1 * (p1 - q1) + c2 * (p2 - q2) + Y := by rw [e]
    _ = c1 * (q1 - q1) + c2 * (q2 - q2) + Y := by rw [h1, h2]
    _ = Y := by lib_int

/-- 두 입력이 정규화된 덧셈. -/
theorem add_nn (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    addQ (normQ a b hb) (normQ c d hd) = normQ (a * Int.ofNat d + c * Int.ofNat b) (b * d) (mul_pos' hb hd) := by
  unfold addQ
  apply (normQ_eq_iff _ _ _ _ _ _).2
  have cu := normQ_cross a b hb
  have cv := normQ_cross c d hd
  generalize normQ a b hb = u at cu ⊢
  generalize normQ c d hd = v at cv ⊢
  show (u.num * Int.ofNat v.den + v.num * Int.ofNat u.den) * (Int.ofNat b * Int.ofNat d)
    = (a * Int.ofNat d + c * Int.ofNat b) * (Int.ofNat u.den * Int.ofNat v.den)
  apply of_lin2 cu cv (c1 := -(Int.ofNat v.den * Int.ofNat d)) (c2 := -(Int.ofNat u.den * Int.ofNat b))
  lib_int

/-- 두 입력이 정규화된 곱셈. -/
theorem mul_nn (a c : Int) (b d : Nat) (hb : 0 < b) (hd : 0 < d) :
    mulQ (normQ a b hb) (normQ c d hd) = normQ (a * c) (b * d) (mul_pos' hb hd) := by
  unfold mulQ
  apply (normQ_eq_iff _ _ _ _ _ _).2
  have cu := normQ_cross a b hb
  have cv := normQ_cross c d hd
  generalize normQ a b hb = u at cu ⊢
  generalize normQ c d hd = v at cv ⊢
  show (u.num * v.num) * (Int.ofNat b * Int.ofNat d) = (a * c) * (Int.ofNat u.den * Int.ofNat v.den)
  apply of_lin2 cu cv (c1 := -(v.num * Int.ofNat d)) (c2 := -(a * Int.ofNat u.den))
  lib_int

theorem neg_n (a : Int) (b : Nat) (hb : 0 < b) : negQ (normQ a b hb) = normQ (-a) b hb := by
  unfold negQ
  apply (normQ_eq_iff _ _ _ _ _ _).2
  have cu := normQ_cross a b hb
  generalize normQ a b hb = u at cu ⊢
  show -u.num * Int.ofNat b = -a * Int.ofNat u.den
  apply of_lin cu (c := 1)
  lib_int

/-- 법칙들 (정규화된 입력에서 먼저, 그다음 self_norm 으로 아무 입력에). -/
def ratR : DetChain.CRing Q where
  add := addQ
  mul := mulQ
  neg := negQ
  zero := zeroQ
  one := oneQ
  add_assoc x y z := by
    rw [self_norm x, self_norm y, self_norm z]
    show addQ (addQ (normQ _ _ _) (normQ _ _ _)) (normQ _ _ _) = addQ (normQ _ _ _) (addQ (normQ _ _ _) (normQ _ _ _))
    rw [add_nn, add_nn, add_nn, add_nn]; apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) = _ * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den)
    lib_int
  add_comm x y := by
    rw [self_norm x, self_norm y, add_nn, add_nn]; apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * (Int.ofNat y.den * Int.ofNat x.den) = _ * (Int.ofNat x.den * Int.ofNat y.den)
    lib_int
  zero_add x := by
    show addQ (normQ 0 1 _) x = x
    conv => lhs; rw [self_norm x]
    rw [add_nn]
    conv => rhs; rw [self_norm x]
    apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * Int.ofNat x.den = _ * (1 * Int.ofNat x.den)
    lib_int
  add_neg x := by
    rw [self_norm x]
    show addQ (normQ _ _ _) (negQ (normQ _ _ _)) = normQ 0 1 _
    rw [neg_n, add_nn]; apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * 1 = 0 * (Int.ofNat x.den * Int.ofNat x.den)
    lib_int
  mul_assoc x y z := by
    rw [self_norm x, self_norm y, self_norm z]
    show mulQ (mulQ (normQ _ _ _) (normQ _ _ _)) (normQ _ _ _) = mulQ (normQ _ _ _) (mulQ (normQ _ _ _) (normQ _ _ _))
    rw [mul_nn, mul_nn, mul_nn, mul_nn]; apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den)) = _ * (Int.ofNat x.den * Int.ofNat y.den * Int.ofNat z.den)
    lib_int
  mul_comm x y := by
    rw [self_norm x, self_norm y, mul_nn, mul_nn]; apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * (Int.ofNat y.den * Int.ofNat x.den) = _ * (Int.ofNat x.den * Int.ofNat y.den)
    lib_int
  one_mul x := by
    show mulQ (normQ 1 1 _) x = x
    conv => lhs; rw [self_norm x]
    rw [mul_nn]
    conv => rhs; rw [self_norm x]
    apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * Int.ofNat x.den = _ * (1 * Int.ofNat x.den)
    lib_int
  distrib x y z := by
    rw [self_norm x, self_norm y, self_norm z]
    show mulQ (normQ _ _ _) (addQ (normQ _ _ _) (normQ _ _ _)) = addQ (mulQ (normQ _ _ _) (normQ _ _ _)) (mulQ (normQ _ _ _) (normQ _ _ _))
    rw [add_nn, mul_nn, mul_nn, mul_nn, add_nn]; apply (normQ_eq_iff _ _ _ _ _ _).2
    show _ * (Int.ofNat x.den * Int.ofNat y.den * (Int.ofNat x.den * Int.ofNat z.den))
      = _ * (Int.ofNat x.den * (Int.ofNat y.den * Int.ofNat z.den))
    lib_int

end LibRat

#print axioms LibRat.self_norm
#print axioms LibRat.add_nn
#print axioms LibRat.mul_nn
#print axioms LibRat.ratR
