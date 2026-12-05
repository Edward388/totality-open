/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 272. found/Owf272 -- the candidate loop as a state map (T332L, P5e computability).

  The state xst N t1 m1 m2 C K0 l acc rest is the 9-tuple <1^N, 1^t1, 1^m1, 1^m2, 1^C, 1^K0, 1^l,
  acc, rest>; pk k reads field k.  One step gX F runs candidate m2 (parameters
  pc N t1 m1 m2 (m1 C) K0, Owf245) on the next block of length m1 C + (K0 + m2 K0), XORs its l
  output bits into acc, drops the block, and moves to m1 - 1, m2 + 1 (gX_val).  From
  m1 = K0 + 1, m2 = 0, acc = 0^l, j steps give m1 = subR j K0 (subR_succ), m2 = j, the running XOR
  of the first j candidate outputs and the rest of the seed (it_gX).
    * subR_succ, tl_tr, xst, pk, p0_xst .. p8_xst, gX, gX_val, iterL_snoc, dpS_snoc, Gc, it_gX.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf271

namespace Found.Owf272

open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf9 (Gk tl)
open Found.Owf19 (xorL)
open Found.Owf20 (zs)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (fE sE fE_enc sE_enc)
open Found.Owf226 (sEk)
open Found.Owf243 (padT)
open Found.Owf245 (pc GCf)
open Found.Owf252 (outs)
open Found.Owf255 (subR lsFrom)
open Found.Owf270 (foldX)
open Found.Owf271 (dpS outs_snoc foldX_snoc lsFrom_snoc)

theorem subR_succ : forall (i K : Nat), subR (i + 1) K = subR i K - 1
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | i + 1, K + 1 => subR_succ i K

theorem tl_tr : forall m : Nat, tl (tr m) = tr (m - 1)
  | 0 => rfl
  | _ + 1 => rfl

def xst (N t1 m1 m2 C K0 l : Nat) (acc rest : List Bool) : List Bool :=
  enc (tr N) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr C) (enc (tr K0) (enc (tr l) (enc (acc) (enc (rest) []))))))))

def pk (k : Nat) (z : List Bool) : List Bool := fE (sEk k z)

theorem p0_xst (N t1 m1 m2 C K0 l : Nat) (acc rest : List Bool) :
    pk 0 (xst N t1 m1 m2 C K0 l acc rest) = tr N := by
  show fE (xst N t1 m1 m2 C K0 l acc rest) = _
  unfold xst
  rw [fE_enc]

theorem p1_xst (N t1 m1 m2 C K0 l : Nat) (acc rest : List Bool) :
    pk 1 (xst N t1 m1 m2 C K0 l acc rest) = tr t1 := by
  show fE (sE ((xst N t1 m1 m2 C K0 l acc rest))) = _
  unfold xst
  rw [sE_enc, fE_enc]

theorem p2_xst (N t1 m1 m2 C K0 l : Nat) (acc rest : List Bool) :
    pk 2 (xst N t1 m1 m2 C K0 l acc rest) = tr m1 := by
  show fE (sE (sE ((xst N t1 m1 m2 C K0 l acc rest)))) = _
  unfold xst
  rw [sE_enc, sE_enc, fE_enc]

theorem p3_xst (N t1 m1 m2 C K0 l : Nat) (acc rest : List Bool) :
    pk 3 (xst N t1 m1 m2 C K0 l acc rest) = tr m2 := by
  show fE (sE (sE (sE ((xst N t1 m1 m2 C K0 l acc rest))))) = _
  unfold xst
  rw [sE_enc, sE_enc, sE_enc, fE_enc]

theorem p4_xst (N t1 m1 m2 C K0 l : Nat) (acc rest : List Bool) :
    pk 4 (xst N t1 m1 m2 C K0 l acc rest) = tr C := by
  show fE (sE (sE (sE (sE ((xst N t1 m1 m2 C K0 l acc rest)))))) = _
  unfold xst
  rw [sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]

theorem p5_xst (N t1 m1 m2 C K0 l : Nat) (acc rest : List Bool) :
    pk 5 (xst N t1 m1 m2 C K0 l acc rest) = tr K0 := by
  show fE (sE (sE (sE (sE (sE ((xst N t1 m1 m2 C K0 l acc rest))))))) = _
  unfold xst
  rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]

theorem p6_xst (N t1 m1 m2 C K0 l : Nat) (acc rest : List Bool) :
    pk 6 (xst N t1 m1 m2 C K0 l acc rest) = tr l := by
  show fE (sE (sE (sE (sE (sE (sE ((xst N t1 m1 m2 C K0 l acc rest)))))))) = _
  unfold xst
  rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]

theorem p7_xst (N t1 m1 m2 C K0 l : Nat) (acc rest : List Bool) :
    pk 7 (xst N t1 m1 m2 C K0 l acc rest) = acc := by
  show fE (sE (sE (sE (sE (sE (sE (sE ((xst N t1 m1 m2 C K0 l acc rest))))))))) = _
  unfold xst
  rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]

theorem p8_xst (N t1 m1 m2 C K0 l : Nat) (acc rest : List Bool) :
    pk 8 (xst N t1 m1 m2 C K0 l acc rest) = rest := by
  show fE (sE (sE (sE (sE (sE (sE (sE (sE ((xst N t1 m1 m2 C K0 l acc rest)))))))))) = _
  unfold xst
  rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]

/-- One step of the candidate loop. -/
def gX (F : List Bool -> List Bool) (z : List Bool) : List Bool :=
  enc (pk 0 z) (enc (pk 1 z) (enc (tl (pk 2 z)) (enc (true :: pk 3 z) (enc (pk 4 z) (enc (pk 5 z) (enc (pk 6 z)
    (enc (xorL (Gk (padT (GCf F) (pc (pk 0 z).length (pk 1 z).length (pk 2 z).length (pk 3 z).length
        ((pk 2 z).length * (pk 4 z).length) (pk 5 z).length)) (pk 6 z).length
        (tk ((pk 2 z).length * (pk 4 z).length + ((pk 5 z).length + (pk 3 z).length * (pk 5 z).length)) (pk 8 z)))
      (pk 7 z))
    (enc (dp ((pk 2 z).length * (pk 4 z).length + ((pk 5 z).length + (pk 3 z).length * (pk 5 z).length)) (pk 8 z))
      []))))))))

theorem gX_val (F : List Bool -> List Bool) (N t1 m1 m2 C K0 l : Nat) (acc rest : List Bool) :
    gX F (xst N t1 m1 m2 C K0 l acc rest) =
      xst N t1 (m1 - 1) (m2 + 1) C K0 l
        (xorL (Gk (padT (GCf F) (pc N t1 m1 m2 (m1 * C) K0)) l (tk (m1 * C + (K0 + m2 * K0)) rest)) acc)
        (dp (m1 * C + (K0 + m2 * K0)) rest) := by
  unfold gX
  rw [p0_xst, p1_xst, p2_xst, p3_xst, p4_xst, p5_xst, p6_xst, p7_xst, p8_xst, tr_len, tr_len, tr_len, tr_len,
    tr_len, tr_len, tr_len, tl_tr]
  all_goals rfl

theorem iterL_snoc (g : List Bool -> List Bool) : forall (j : Nat) (x : List Bool),
    iterL g (j + 1) x = g (iterL g j x)
  | 0, _ => rfl
  | j + 1, x => iterL_snoc g j (g x)

theorem dpS_snoc (n : Nat) : forall (ls : List Nat) (w : List Bool), dpS (ls ++ [n]) w = dp n (dpS ls w)
  | [], _ => rfl
  | m :: ls, w => dpS_snoc n ls (dp m w)

/-- Candidate i of the loop. -/
def Gc (F : List Bool -> List Bool) (N t1 C K0 l : Nat) (i : Nat) (s : List Bool) : List Bool :=
  Gk (padT (GCf F) (pc N t1 (subR i K0) i (subR i K0 * C) K0)) l s

theorem it_gX (F : List Bool -> List Bool) (N t1 C K0 l : Nat) (w : List Bool) : forall j : Nat,
    iterL (gX F) j (xst N t1 (K0 + 1) 0 C K0 l (zs l) w) =
      xst N t1 (subR j K0) j C K0 l (foldX (zs l) (outs (Gc F N t1 C K0 l) 0 (lsFrom C K0 K0 0 j) w))
        (dpS (lsFrom C K0 K0 0 j) w)
  | 0 => rfl
  | j + 1 => by
    rw [iterL_snoc, it_gX F N t1 C K0 l w j, gX_val, lsFrom_snoc, outs_snoc, foldX_snoc, <- subR_succ,
      Found.Owf255.len_lsFrom, Nat.zero_add]
    have e : dpS (lsFrom C K0 K0 0 j ++ [Found.Owf255.slen C K0 K0 j]) w =
        dp (subR j K0 * C + (K0 + j * K0)) (dpS (lsFrom C K0 K0 0 j) w) := dpS_snoc _ _ _
    rw [e]
    all_goals rfl

end Found.Owf272

#print axioms Found.Owf272.subR_succ
#print axioms Found.Owf272.tl_tr
#print axioms Found.Owf272.p0_xst
#print axioms Found.Owf272.p1_xst
#print axioms Found.Owf272.p2_xst
#print axioms Found.Owf272.p3_xst
#print axioms Found.Owf272.p4_xst
#print axioms Found.Owf272.p5_xst
#print axioms Found.Owf272.p6_xst
#print axioms Found.Owf272.p7_xst
#print axioms Found.Owf272.p8_xst
#print axioms Found.Owf272.gX_val
#print axioms Found.Owf272.iterL_snoc
#print axioms Found.Owf272.dpS_snoc
#print axioms Found.Owf272.it_gX
