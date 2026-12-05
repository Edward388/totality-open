/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 181. found/Owf181 -- a polynomial bound on the decoder's step count (T332L, the
  Goldreich--Levin law, 14).

  When every query has length at most X, every counter value h j has j <= X, and the lengths of
  D, F, the clock m and the register bounds maxR IP + 17, maxR IF + 17 are at most X, the exact
  step count costS of the interpreter (Owf177) on a token list toks is at most
  (|toks| + 1) * U X with U X = 64 (X + 1)^2, provided the counter starts at length at most X and
  the candidate stack plus the remaining tokens have length at most X.
    * TokIn, AllIn: the size condition on tokens;
    * revQ_len, tl2_len: lengths;
    * q_le, h_le, e_le: one token;
    * cost_le: the bound.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf180

namespace Found.Owf181

open Found.Pnp20 (Ins revApp)
open Found.Pnp23 (tr)
open Found.Owf127 (maxR)
open Found.Owf147 (len_revApp_nil tr_len)
open Found.Owf168 (Tok tl2 isNil)
open Found.Owf172 (revQ qpB)
open Found.Owf173 (q2B)
open Found.Owf171 (hB)
open Found.Owf174 (epB)
open Found.Owf175 (e2B)
open Found.Owf170 (callB)
open Found.Owf177 (pbM okM costS)
open Found.Owf7 (xb)

def TokIn (X : Nat) : Tok -> Prop
  | Tok.q w _ => w.length <= X
  | Tok.h j => j <= X
  | Tok.eb => True
  | Tok.ec => True

def AllIn (X : Nat) : List Tok -> Prop
  | [] => True
  | t :: ts => TokIn X t /\ AllIn X ts

def U (X : Nat) : Nat := 64 * ((X + 1) * (X + 1))

theorem revQ_len : forall (l m : List Bool), (revQ l m).length = 4 * l.length + m.length
  | [], m => by
    show m.length = 4 * 0 + m.length
    rw [Nat.mul_zero, Nat.zero_add]
  | b :: l, m => by
    show (revQ l (false :: false :: false :: b :: m)).length = 4 * (l.length + 1) + m.length
    rw [revQ_len l]
    show 4 * l.length + (m.length + 4) = 4 * (l.length + 1) + m.length
    generalize l.length = a
    generalize m.length = c
    lib_nat

theorem tl2_len : forall k : List Bool, (tl2 k).length <= k.length
  | [] => Nat.le_refl _
  | [_] => Nat.zero_le _
  | _ :: _ :: _ => Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)

theorem qpB_eq (W Dl Fl Nl : Nat) : qpB W Dl Fl Nl = 10 * W + 7 * Dl + 10 * Fl + 7 * Nl + 9 := by
  show (4 * W + 2) + (Dl * (2 + 2) + 1) + (3 * Dl + 1) + (W * (4 + 2) + 1) + (Fl * (5 + 2) + 1) + (3 * Fl + 1) +
    (Nl * (2 + 2) + 1) + (3 * Nl + 1) = _
  lib_nat

theorem callB_eq (Y m K : Nat) : callB Y m K = 8 * m + 4 + (Y + 3 * m + 3) * (K + 1) := by
  show (m + m + 2) + ((3 * m + 1) + (3 * m + 1)) + (Y + m + (m + m + 2) + 1) * (K + 1) = _
  rw [show Y + m + (m + m + 2) + 1 = Y + 3 * m + 3 by lib_nat]
  lib_nat

theorem epB_eq (Dl Cl Nl : Nat) : epB Dl Cl Nl = 7 * Dl + 10 * Cl + 7 * Nl + 6 := by
  show (Dl * (2 + 2) + 1) + (3 * Dl + 1) + (Cl * (5 + 2) + 1) + (3 * Cl + 1) + (Nl * (2 + 2) + 1) + (3 * Nl + 1) = _
  lib_nat

theorem e2B_eq (Yl m K Fl Cl : Nat) : e2B Yl m K Fl Cl = callB Yl m K + (9 * Fl + 8 * m + 3 * Cl + 19) := by
  show callB Yl m K + ((Fl * (2 + 2) + 1) + (3 * Fl + 1) + (m + m + 4) +
    ((m + Fl + (m + m + 4)) + 1 + ((m + Fl + (m + m + 4)) + 1 + 0)) + 1 + ((3 * Cl + 1) + 1)) = _
  rw [show (Fl * (2 + 2) + 1) + (3 * Fl + 1) + (m + m + 4) +
    ((m + Fl + (m + m + 4)) + 1 + ((m + Fl + (m + m + 4)) + 1 + 0)) + 1 + ((3 * Cl + 1) + 1) =
      9 * Fl + 8 * m + 3 * Cl + 19 by lib_nat]

theorem m_le {a b : Nat} (c : Nat) (h : a <= b) : c * a <= c * b := Nat.mul_le_mul_left c h

theorem callB_le (Y m K X Z : Nat) (hY : Y <= Z) (hm : m <= X) (hK : K <= X) :
    callB Y m K <= 8 * X + 4 + (Z + 3 * X + 3) * (X + 1) := by
  rw [callB_eq]
  exact Nat.add_le_add (Nat.add_le_add_right (m_le 8 hm) 4)
    (Nat.mul_le_mul (Nat.add_le_add_right (Nat.add_le_add hY (m_le 3 hm)) 3) (Nat.add_le_add_right hK 1))

theorem q_le (W Dl Fl m K X : Nat) (hW : W <= X) (hD : Dl <= X) (hF : Fl <= X) (hm : m <= X) (hK : K <= X) :
    2 + qpB W Dl Fl m + q2B (4 * Fl + (4 * W + Dl)) m K <= U X := by
  have h1 : qpB W Dl Fl m <= 10 * X + 7 * X + 10 * X + 7 * X + 9 := by
    rw [qpB_eq]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (m_le 10 hW) (m_le 7 hD))
      (m_le 10 hF)) (m_le 7 hm)) 9
  have hY : 4 * Fl + (4 * W + Dl) <= 4 * X + (4 * X + X) :=
    Nat.add_le_add (m_le 4 hF) (Nat.add_le_add (m_le 4 hW) hD)
  have h2 : q2B (4 * Fl + (4 * W + Dl)) m K <= (8 * X + 4 + ((4 * X + (4 * X + X)) + 3 * X + 3) * (X + 1)) + (X + 8) := by
    show callB _ m K + (3 + (m + 1) + 4) <= _
    rw [show 3 + (m + 1) + 4 = m + 8 by lib_nat]
    exact Nat.add_le_add (callB_le _ m K X _ hY hm hK) (Nat.add_le_add_right hm 8)
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left h1 2) h2) (Nat.le.intro (k := 52 * (X * X) + 70 * X + 38) ?_)
  show _ = 64 * ((X + 1) * (X + 1))
  lib_nat

theorem h_le (j c X : Nat) (hj : j <= X) (hc : c <= X) : 2 + hB j c <= U X := by
  show 2 + ((4 * j + 2) + (c + 1) + (3 * j + 1) + 1) <= _
  rw [show 2 + ((4 * j + 2) + (c + 1) + (3 * j + 1) + 1) = 7 * j + c + 7 by lib_nat]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (m_le 7 hj) hc) 7)
    (Nat.le.intro (k := 64 * (X * X) + 120 * X + 57) ?_)
  show _ = 64 * ((X + 1) * (X + 1))
  lib_nat

theorem eb_le (X : Nat) : 2 + 4 <= U X :=
  Nat.le.intro (k := 64 * (X * X) + 128 * X + 58) (by show _ = 64 * ((X + 1) * (X + 1)); lib_nat)

theorem e_le (Dl Cl m K Fl X : Nat) (hD : Dl <= X) (hC : Cl <= X) (hm : m <= X) (hK : K <= X) (hF : Fl <= X) :
    2 + epB Dl Cl m + e2B (4 * Cl + Dl) m K Fl Cl <= U X := by
  have h1 : epB Dl Cl m <= 7 * X + 10 * X + 7 * X + 6 := by
    rw [epB_eq]
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (m_le 7 hD) (m_le 10 hC)) (m_le 7 hm)) 6
  have h2 : e2B (4 * Cl + Dl) m K Fl Cl <=
      (8 * X + 4 + ((4 * X + X) + 3 * X + 3) * (X + 1)) + (9 * X + 8 * X + 3 * X + 19) := by
    rw [e2B_eq]
    exact Nat.add_le_add (callB_le _ m K X _ (Nat.add_le_add (m_le 4 hC) hD) hm hK)
      (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (m_le 9 hF) (m_le 8 hm)) (m_le 3 hC)) 19)
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_left h1 2) h2) (Nat.le.intro (k := 56 * (X * X) + 65 * X + 30) ?_)
  show _ = 64 * ((X + 1) * (X + 1))
  lib_nat

theorem step_add (a c L u : Nat) (ha : a <= u) (hc : c <= (L + 1) * u) : a + c <= (L + 1 + 1) * u := by
  rw [Nat.succ_mul (L + 1) u, Nat.add_comm ((L + 1) * u) u]
  exact Nat.add_le_add ha hc

theorem cost_le (IP IF : List Ins) (m : Nat) (D F : List Bool) (X : Nat)
    (hD : D.length <= X) (hF : F.length <= X) (hm : m <= X) (hP : maxR IP + 17 <= X) (hI : maxR IF + 17 <= X) :
    forall (toks : List Tok) (k cb : List Bool), AllIn X toks -> k.length <= X -> cb.length + toks.length <= X ->
      costS IP IF m D F toks k cb <= (toks.length + 1) * U X
  | [], _, _, _, _, _ => by
    show 1 <= (0 + 1) * U X
    rw [Nat.zero_add, Nat.one_mul]
    exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le 5)) (eb_le X)
  | Tok.q w c :: t, k, cb, hA, hk, hc => by
    show 2 + qpB w.length D.length F.length (tr m).length +
      q2B (revQ F (revQ (revApp w []) (revApp D []))).length m (maxR IP + 17) +
      costS IP IF m D F t (cond (xb (pbM IP m D F w) c) (tl2 k) k) cb <= (t.length + 1 + 1) * U X
    rw [revQ_len, revQ_len, len_revApp_nil, len_revApp_nil, tr_len]
    have hk' : (cond (xb (pbM IP m D F w) c) (tl2 k) k).length <= X := by
      cases xb (pbM IP m D F w) c with
      | true => exact Nat.le_trans (tl2_len k) hk
      | false => exact hk
    have hc' : cb.length + t.length <= X := Nat.le_trans (Nat.le_succ _) hc
    exact step_add _ _ _ _ (q_le _ _ _ _ _ X hA.1 hD hF hm hP)
      (cost_le IP IF m D F X hD hF hm hP hI t _ cb hA.2 hk' hc')
  | Tok.h j :: t, k, cb, hA, hk, hc => by
    show 2 + hB j k.length + costS IP IF m D F t (tr j) cb <= (t.length + 1 + 1) * U X
    have hj : (tr j).length <= X := by rw [tr_len]; exact hA.1
    exact step_add _ _ _ _ (h_le j k.length X hA.1 hk)
      (cost_le IP IF m D F X hD hF hm hP hI t _ cb hA.2 hj (Nat.le_trans (Nat.le_succ _) hc))
  | Tok.eb :: t, k, cb, hA, hk, hc => by
    show 2 + 4 + costS IP IF m D F t k (isNil k :: cb) <= (t.length + 1 + 1) * U X
    have hc' : (isNil k :: cb).length + t.length <= X := by
      show cb.length + 1 + t.length <= X
      rw [Nat.add_assoc, Nat.add_comm 1 t.length]
      exact hc
    exact step_add _ _ _ _ (eb_le X) (cost_le IP IF m D F X hD hF hm hP hI t k _ hA.2 hk hc')
  | Tok.ec :: t, k, cb, hA, hk, hc => by
    show 2 + epB D.length cb.length (tr m).length +
      e2B (revQ cb (revApp D [])).length m (maxR IF + 17) F.length cb.length +
      cond (okM IF m D F (revApp cb [])) 0 (costS IP IF m D F t k []) <= (t.length + 1 + 1) * U X
    rw [revQ_len, len_revApp_nil, tr_len]
    have hcb : cb.length <= X := Nat.le_trans (Nat.le_add_right _ _) hc
    have hc' : ([] : List Bool).length + t.length <= X :=
      Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.le_succ _)) (Nat.le_trans (Nat.le_add_left _ _) hc)
    have hr : cond (okM IF m D F (revApp cb [])) 0 (costS IP IF m D F t k []) <= (t.length + 1) * U X := by
      cases okM IF m D F (revApp cb []) with
      | true => exact Nat.zero_le _
      | false => exact cost_le IP IF m D F X hD hF hm hP hI t k [] hA.2 hk hc'
    exact step_add _ _ _ _ (e_le _ _ _ _ _ X hD hcb hm hI hF) hr

end Found.Owf181

#print axioms Found.Owf181.revQ_len
#print axioms Found.Owf181.q_le
#print axioms Found.Owf181.h_le
#print axioms Found.Owf181.e_le
#print axioms Found.Owf181.cost_le
