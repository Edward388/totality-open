/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 183. found/Owf183 -- the decoder's clock and fuel as polynomials (T332L, the
  Goldreich--Levin law, 16).

  For a predictor bound e, an f-bound cf, stage counts kP, kF and register bounds cP, cI:
    * cgOf, cLOf, gKE, mEOf: the test clock, the input-length bound, glK as a polynomial, the
      call clock m;
    * TE, XE, eAOf: the token count bound, the size bound X, the decoder fuel;
    * cnt_len, sel_le, toks_le: the stream has at most pe TE n tokens when 2^l <= 2 glK;
    * glB_le: the decoder step count glB is at most 12 X + 6 + (X + 1) U X when all sizes are
      at most X;
    * sof_len: |Sof a n| = 2 |a| + 6 + n.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf182

namespace Found.Owf183

open Found.Pnp3 (PE pe)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins revApp)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Owf1 (count)
open Found.Owf8 (len_allBits)
open Found.Owf14 (splits len_splits)
open Found.Owf24 (sel count_filt_le)
open Found.Owf27 (glK)
open Found.Owf127 (maxR)
open Found.Owf140 (lenB_app dbl_len)
open Found.Owf147 (len_revApp_nil tr_len)
open Found.Owf168 (Tok glStream)
open Found.Owf178 (glB)
open Found.Owf179 (Sof)
open Found.Owf181 (AllIn U cost_le)
open Found.Owf182 (glStream_len)

def cgOf (cf : PE) : PE := .add (.add cf (.mul (.c 7) .x)) (.c 3)

def cLOf (e cf : PE) : PE := .add (.mul (.c 2) (.add (.add .x cf) .x)) (.add e (.c 3))

def gKE (e : PE) : PE := .add (.mul (.mul .x (.mul (.add e (.c 2)) (.add e (.c 2)))) (.c 2)) (.c 1)

theorem gKE_pe (e : PE) (n : Nat) : pe (gKE e) n = glK e n := rfl

def mEOf (e cf : PE) (kP kF : Nat) : PE :=
  .add (Found.Owf132.bP kP e (cLOf e cf)) (Found.Owf132.bP kF (cgOf cf) (cLOf e cf))

def G2E (e : PE) : PE := .add (gKE e) (gKE e)

def TE (e : PE) : PE :=
  .mul (.mul (.mul (.c 2) (.add .x (.c 1))) (G2E e)) (.add (.mul .x (.add (G2E e) (.c 2))) (.c 1))

def SE (e : PE) : PE := .add (.add (.mul (.c 2) (.add e (.c 3))) (.c 2)) .x

def XE (e cf : PE) (kP kF cP cI : Nat) : PE :=
  .add (.add (.add (.add (.add (.add (.add .x (.add (G2E e) (.c 1))) (SE e)) (.add cf .x)) (mEOf e cf kP kF))
    (.c cP)) (.c cI)) (TE e)

def eAOf (e X : PE) : PE :=
  .add (.add e (.c 1)) (.add (.add (.mul (.c 12) X) (.c 6))
    (.mul (.add X (.c 1)) (.mul (.c 64) (.mul (.add X (.c 1)) (.add X (.c 1))))))

/-! ## Lengths -/

theorem cnt_len : forall A : List (List Bool), count (fun _ => true) A = A.length
  | [] => rfl
  | _ :: A => by
    show count (fun _ => true) A + 1 = A.length + 1
    rw [cnt_len A]

theorem sel_le (l : Nat) : (sel l).length <= pow2 l := by
  rw [<- cnt_len, <- len_allBits l]
  exact count_filt_le _ _ (allBits l)

theorem sof_len (a : List Bool) (n : Nat) : (Sof a n).length = 2 * a.length + 6 + n := by
  show (dbl (true :: true :: a) ++ true :: true :: tr n).length = _
  rw [lenB_app, dbl_len]
  show a.length + 1 + 1 + (a.length + 1 + 1) + ((tr n).length + 1 + 1) = _
  rw [tr_len]
  generalize a.length = c
  lib_nat

theorem toks_le (e : PE) (Wq : List Bool -> List Bool) (n l : Nat) (seeds : List Bool)
    (hl : pow2 l <= glK e n + glK e n) : (glStream Wq n l seeds).length <= pe (TE e) n := by
  rw [glStream_len, len_splits, show (allBits l).length = pow2 l from (cnt_len _).symm.trans (len_allBits l)]
  show _ <= (2 * (n + 1) * (glK e n + glK e n)) * (n * ((glK e n + glK e n) + 2) + 1)
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hl)
    (Nat.add_le_add_right (Nat.mul_le_mul_left n (Nat.add_le_add_right (Nat.le_trans (sel_le l) hl) 2)) 1)

/-! ## The fuel -/

theorem glB_le (IP IF : List Ins) (m : Nat) (fx S : List Bool) (toks : List Tok) (X : Nat)
    (hfx : fx.length <= X) (hm : m <= X) (hS : S.length <= X) (hP : maxR IP + 17 <= X) (hI : maxR IF + 17 <= X)
    (hA : AllIn X toks) (ht : toks.length <= X) :
    glB IP IF m fx S toks <= (12 * X + 6) + (X + 1) * U X := by
  have hc := cost_le IP IF m (revApp S []) (revApp fx []) X (by rw [len_revApp_nil]; exact hS)
    (by rw [len_revApp_nil]; exact hfx) hm hP hI toks [] [] hA (Nat.zero_le _)
    (by show 0 + toks.length <= X; rw [Nat.zero_add]; exact ht)
  show (4 * fx.length + 2) + (4 * (tr m).length + 2) + (4 * S.length + 2) +
    Found.Owf177.costS IP IF m (revApp S []) (revApp fx []) toks [] [] <= _
  rw [tr_len]
  have h1 : (4 * fx.length + 2) + (4 * m + 2) + (4 * S.length + 2) <= (4 * X + 2) + (4 * X + 2) + (4 * X + 2) :=
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hfx) 2)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hm) 2)) (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hS) 2)
  have e1 : (4 * X + 2) + (4 * X + 2) + (4 * X + 2) = 12 * X + 6 := by lib_nat
  rw [e1] at h1
  exact Nat.add_le_add h1 (Nat.le_trans hc (Nat.mul_le_mul_right _ (Nat.add_le_add_right ht 1)))

theorem eA_ge (e X : PE) (n : Nat) : (12 * pe X n + 6) + (pe X n + 1) * U (pe X n) <= pe (eAOf e X) n :=
  Nat.le_add_left _ _

theorem eA_e (e X : PE) (n : Nat) : pe e n + 1 <= pe (eAOf e X) n := Nat.le_add_right _ _

end Found.Owf183

#print axioms Found.Owf183.cnt_len
#print axioms Found.Owf183.sel_le
#print axioms Found.Owf183.sof_len
#print axioms Found.Owf183.toks_le
#print axioms Found.Owf183.glB_le
#print axioms Found.Owf183.eA_ge
#print axioms Found.Owf183.eA_e
