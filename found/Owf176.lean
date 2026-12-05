/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 176. found/Owf176 -- the token code and the layout of the decoder program
  (T332L, the Goldreich--Levin law, 9).

  The token stream sits in register 13 with a two-bit tag per token: 00 q (then enc w (c :: rest)),
  01 h (then enc (1^m) rest), 10 eb, 11 ec; the empty stream is the empty list.  The program
  GP L0 pre IP IF is pre (of length L0), the dispatcher at L0 (three pops of 13; an empty stream
  jumps to the end H), then the h, eb, q and ec handlers; the q handler calls IP, the ec handler
  calls IF.
    * encT: the token code;
    * callC, xOf, callC_len, callC_parts: the clocked call block of Owf170 as one list;
    * GP and its offsets; gp_parts: every piece sits where the handlers expect it.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf175

namespace Found.Owf176

open Found.Pnp20 (Ins move)
open Found.Pnp21 (Frag shift)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Pnp67 (relocP)
open Found.Owf127 (maxR)
open Found.Owf129 (Sub sub_app_l sub_app_r sub_frag)
open Found.Owf162 (blkF blkF_len)
open Found.Owf168 (Tok)
open Found.Owf169 (clrA clrA_len rng rng_len)
open Found.Owf170 (e1)
open Found.Owf171 (ebA)
open Found.Owf172 (qP)
open Found.Owf173 (qT)
open Found.Owf174 (eP)
open Found.Owf175 (eT)

def encT : List Tok -> List Bool
  | [] => []
  | Tok.q w c :: t => false :: false :: enc w (c :: encT t)
  | Tok.h m :: t => false :: true :: enc (tr m) (encT t)
  | Tok.eb :: t => true :: false :: encT t
  | Tok.ec :: t => true :: true :: encT t

/-! ## The call block -/

def callC (o : Nat) (I : List Ins) : List Ins :=
  blkF o 3 (relocP 14 I).length (e1 o 14 I + 10) 0 (relocP 14 I) ++
    ((move (16 + 14) 6).map (shift (e1 o 14 I)) ++ ((move 6 12).map (shift (e1 o 14 I + 5)) ++
      clrA (e1 o 14 I + 10) (3 :: rng 14 (maxR I + 17))))

def xOf (o : Nat) (I : List Ins) : Nat := e1 o 14 I + 10 + (maxR I + 17 + 1)

theorem callC_len (o : Nat) (I : List Ins) : o + (callC o I).length = xOf o I := by
  show o + (blkF o 3 (relocP 14 I).length (e1 o 14 I + 10) 0 (relocP 14 I) ++ _).length = _
  rw [Found.Owf130.len_app, blkF_len, Found.Owf130.len_app, Found.Owf130.len_app, clrA_len]
  show o + ((relocP 14 I).length + (relocP 14 I).length + 2 + (5 + (5 + ((rng 14 (maxR I + 17)).length + 1)))) = _
  rw [rng_len]
  show _ = o + ((relocP 14 I).length + (relocP 14 I).length) + 2 + 10 + (maxR I + 17 + 1)
  lib_nat

theorem callC_parts (prog : List Ins) (o : Nat) (I : List Ins) (h : Sub prog o (callC o I)) :
    Sub prog o (blkF o 3 (relocP 14 I).length (e1 o 14 I + 10) 0 (relocP 14 I)) /\
    Frag prog (e1 o 14 I) (move (16 + 14) 6) /\ Frag prog (e1 o 14 I + 5) (move 6 12) /\
    Sub prog (e1 o 14 I + 10) (clrA (e1 o 14 I + 10) (3 :: rng 14 (maxR I + 17))) := by
  have r0 := sub_app_r _ _ _ _ h
  rw [blkF_len] at r0
  refine And.intro (sub_app_l _ _ _ _ h) (And.intro ?_ (And.intro ?_ ?_))
  · exact sub_frag _ _ _ (sub_app_l _ _ _ _ r0)
  · exact sub_frag _ _ _ (sub_app_l _ _ _ _ (sub_app_r _ _ _ _ r0))
  · exact sub_app_r _ _ _ _ (sub_app_r _ _ _ _ r0)

/-! ## The program -/

def disp (L0 H E : Nat) : List Ins :=
  [.pop 13 H (L0 + 1) (L0 + 2), .pop 13 H (L0 + 26) (L0 + 3), .pop 13 H (L0 + 17) E]

def hC (a L0 : Nat) : List Ins :=
  (Found.Pnp71.unencP 13 11).map (shift a) ++ (clrA (a + 7) [7] ++ ((move 11 7).map (shift (a + 8)) ++ [.jmp L0]))

def qA (L0 : Nat) : Nat := L0 + 26
def xq (L0 : Nat) (IP : List Ins) : Nat := xOf (qA L0 + 60) IP
def eA (L0 : Nat) (IP : List Ins) : Nat := xq L0 IP + 13
def xe (L0 : Nat) (IP IF : List Ins) : Nat := xOf (eA L0 IP + 42) IF
def hE (L0 : Nat) (IP IF : List Ins) : Nat := xe L0 IP IF + 30

def body (L0 : Nat) (IP IF : List Ins) : List Ins :=
  disp L0 (hE L0 IP IF) (eA L0 IP) ++ (hC (L0 + 3) L0 ++ (ebA (L0 + 17) L0 ++ (qP (qA L0) ++ (callC (qA L0 + 60) IP ++
    (qT (xq L0 IP) L0 ++ (eP (eA L0 IP) ++ (callC (eA L0 IP + 42) IF ++ eT (xe L0 IP IF) L0 (hE L0 IP IF))))))))

def GP (L0 : Nat) (pre IP IF : List Ins) : List Ins := pre ++ body L0 IP IF

structure Parts (prog : List Ins) (L0 : Nat) (IP IF : List Ins) : Prop where
  d : Sub prog L0 (disp L0 (hE L0 IP IF) (eA L0 IP))
  h : Sub prog (L0 + 3) (hC (L0 + 3) L0)
  eb : Sub prog (L0 + 17) (ebA (L0 + 17) L0)
  q1 : Sub prog (qA L0) (qP (qA L0))
  qc : Sub prog (qA L0 + 60) (callC (qA L0 + 60) IP)
  q2 : Sub prog (xq L0 IP) (qT (xq L0 IP) L0)
  e1' : Sub prog (eA L0 IP) (eP (eA L0 IP))
  ec : Sub prog (eA L0 IP + 42) (callC (eA L0 IP + 42) IF)
  e2 : Sub prog (xe L0 IP IF) (eT (xe L0 IP IF) L0 (hE L0 IP IF))

theorem body_parts (prog : List Ins) (L0 : Nat) (IP IF : List Ins) (hs : Sub prog L0 (body L0 IP IF)) :
    Parts prog L0 IP IF := by
  have r0 := sub_app_r _ _ _ _ hs
  have r1 := sub_app_r _ _ _ _ r0
  have r2 := sub_app_r _ _ _ _ r1
  have r3 : Sub prog (qA L0 + 60) (callC (qA L0 + 60) IP ++
      (qT (xq L0 IP) L0 ++ (eP (eA L0 IP) ++ (callC (eA L0 IP + 42) IF ++ eT (xe L0 IP IF) L0 (hE L0 IP IF))))) :=
    sub_app_r _ _ _ _ r2
  have r4 := sub_app_r _ _ _ _ r3
  rw [callC_len] at r4
  have r5 := sub_app_r _ _ _ _ r4
  have r6 : Sub prog (eA L0 IP + 42) (callC (eA L0 IP + 42) IF ++ eT (xe L0 IP IF) L0 (hE L0 IP IF)) :=
    sub_app_r _ _ _ _ r5
  have r7 := sub_app_r _ _ _ _ r6
  rw [callC_len] at r7
  exact Parts.mk (sub_app_l _ _ _ _ hs) (sub_app_l _ _ _ _ r0) (sub_app_l _ _ _ _ r1) (sub_app_l _ _ _ _ r2)
    (sub_app_l _ _ _ _ r3) (sub_app_l _ _ _ _ r4) (sub_app_l _ _ _ _ r5) (sub_app_l _ _ _ _ r6) r7

theorem gp_parts (L0 : Nat) (pre IP IF : List Ins) (hl : pre.length = L0) : Parts (GP L0 pre IP IF) L0 IP IF := by
  have h0 : Sub (GP L0 pre IP IF) 0 (GP L0 pre IP IF) := fun i ins hi => by rw [Nat.zero_add]; exact hi
  have r := sub_app_r _ _ _ _ h0
  rw [Nat.zero_add, hl] at r
  exact body_parts _ L0 IP IF r

theorem body_len (L0 : Nat) (IP IF : List Ins) : L0 + (body L0 IP IF).length = hE L0 IP IF := by
  show L0 + (disp L0 (hE L0 IP IF) (eA L0 IP) ++ _).length = _
  rw [Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app,
    Found.Owf130.len_app, Found.Owf130.len_app, Found.Owf130.len_app]
  have a1 := callC_len (qA L0 + 60) IP
  have a2 := callC_len (eA L0 IP + 42) IF
  show L0 + (3 + (14 + (9 + (60 + ((callC (qA L0 + 60) IP).length + (13 + (42 + ((callC (eA L0 IP + 42) IF).length +
    30)))))))) = xOf (eA L0 IP + 42) IF + 30
  rw [<- a2]
  show L0 + (3 + (14 + (9 + (60 + ((callC (qA L0 + 60) IP).length + (13 + (42 + ((callC (eA L0 IP + 42) IF).length +
    30)))))))) = xOf (qA L0 + 60) IP + 13 + 42 + (callC (eA L0 IP + 42) IF).length + 30
  rw [<- a1]
  show L0 + (3 + (14 + (9 + (60 + ((callC (qA L0 + 60) IP).length + (13 + (42 + ((callC (eA L0 IP + 42) IF).length +
    30)))))))) = L0 + 26 + 60 + (callC (qA L0 + 60) IP).length + 13 + 42 + (callC (eA L0 IP + 42) IF).length + 30
  lib_nat

theorem gp_len (L0 : Nat) (pre IP IF : List Ins) (hl : pre.length = L0) : (GP L0 pre IP IF).length = hE L0 IP IF := by
  show (pre ++ body L0 IP IF).length = _
  rw [Found.Owf130.len_app, hl, body_len]

end Found.Owf176

#print axioms Found.Owf176.callC_len
#print axioms Found.Owf176.callC_parts
#print axioms Found.Owf176.body_parts
#print axioms Found.Owf176.gp_parts
#print axioms Found.Owf176.body_len
#print axioms Found.Owf176.gp_len
