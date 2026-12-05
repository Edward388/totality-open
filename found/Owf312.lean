/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 312. found/Owf312 -- the decider loop (T332L, Liu--Pass backward, 21).

  The decider tries i = 0, 1, ..., N and answers the first i whose test succeeds (N + 1 when
  none does).  The loop state lst z0 q a c i keeps the input z0, the B-bit binary q of i, an
  alive bit a, the count c of failures while alive, and i; one step reads a test bit s from
  the state, sets a := (1 - s) a, c := c + a, increments q and i.  After N + 1 steps from
  (zs B, 1, 0, 0) the count is the answer.
    * scan: the first success (the shape of Owf293.decL); scan_decL;
    * lst, IsL, p0_l .. p4_l, cf_pkL, dp_trU, dp_one;
    * lstep, cf_lstep, lstep_val: one step;
    * it_dead, it_alive: the iteration; it_scan: the count after D steps is scan T D 0 D.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf311

namespace Found.Owf312

open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf195 (tr_app)
open Found.Owf215 (iterL)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_ext)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk iterL_snoc)
open Found.Owf274 (cf_cons2 cf_app2 cf_one cf_mul2)
open Found.Owf275 (cf_dp2)
open Found.Owf292 (succI)
open Found.Owf293 (decL)
open Found.Owf305 (bitv)
open Found.Owf308 (inc binB cf_inc)

/-! ## The first success -/

def scan (T : Nat -> Bool) (D : Nat) : Nat -> Nat -> Nat
  | _, 0 => D
  | i, c + 1 =>
    match T i with
    | true => i
    | false => scan T D (i + 1) c

theorem scan_decL (R : List Bool -> Option (List Bool)) (inv : Nat -> List Bool -> Option (List Bool))
    (D : Nat) (x : List Bool) : forall c i, decL R inv D x i c = scan (fun l => succI R inv l x) D i c
  | 0, _ => rfl
  | c + 1, i => by
    show (match succI R inv i x with | true => i | false => decL R inv D x (i + 1) c) =
      (match succI R inv i x with | true => i | false => scan (fun l => succI R inv l x) D (i + 1) c)
    rw [scan_decL R inv D x c (i + 1)]

theorem scan_le (T : Nat -> Bool) (D : Nat) : forall c i, i + c = D -> scan T D i c <= D
  | 0, _, _ => Nat.le_refl D
  | c + 1, i, h => by
    show (match T i with | true => i | false => scan T D (i + 1) c) <= D
    cases T i with
    | true =>
      rw [<- h]
      exact Nat.le_add_right i (c + 1)
    | false =>
      refine scan_le T D c (i + 1) ?_
      rw [Found.Owf255.add_succ_r i c]
      exact h

/-! ## The state -/

def lst (z0 q : List Bool) (a c i : Nat) : List Bool :=
  enc z0 (enc q (enc (tr a) (enc (tr c) (enc (tr i) []))))

def IsL (z : List Bool) : Prop :=
  Exists fun z0 => Exists fun q => Exists fun a => Exists fun c => Exists fun i => z = lst z0 q a c i

theorem p0_l (z0 q : List Bool) (a c i : Nat) : pk 0 (lst z0 q a c i) = z0 := by
  show fE (lst z0 q a c i) = _
  unfold lst
  rw [fE_enc]

theorem p1_l (z0 q : List Bool) (a c i : Nat) : pk 1 (lst z0 q a c i) = q := by
  show fE (sE (lst z0 q a c i)) = _
  unfold lst
  rw [sE_enc, fE_enc]

theorem p2_l (z0 q : List Bool) (a c i : Nat) : pk 2 (lst z0 q a c i) = tr a := by
  show fE (sE (sE (lst z0 q a c i))) = _
  unfold lst
  rw [sE_enc, sE_enc, fE_enc]

theorem p3_l (z0 q : List Bool) (a c i : Nat) : pk 3 (lst z0 q a c i) = tr c := by
  show fE (sE (sE (sE (lst z0 q a c i)))) = _
  unfold lst
  rw [sE_enc, sE_enc, sE_enc, fE_enc]

theorem p4_l (z0 q : List Bool) (a c i : Nat) : pk 4 (lst z0 q a c i) = tr i := by
  show fE (sE (sE (sE (sE (lst z0 q a c i))))) = _
  unfold lst
  rw [sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]

theorem tup5 (z0 q : List Bool) (a c i : Nat) : IsTupF 5 (lst z0 q a c i) :=
  Found.Owf276.tup_enc 4 _ _ (Found.Owf276.tup_enc 3 _ _ (Found.Owf276.tup_enc 2 _ _
    (Found.Owf276.tup_enc 1 _ _ (Found.Owf276.tup_enc 0 _ _ True.intro))))

theorem cf_pkL (k d : Nat) (hkd : (k + 1) + d = 5) : CompF IsL (pk k) :=
  Found.Owf219.cf_mono (IsTupF (k + 1)) IsL (pk k) (cf_proj k) (fun z h => by
    have ⟨z0, q, a, c, i, hz⟩ := h
    have h5 := tup5 z0 q a c i
    rw [<- hkd, <- hz] at h5
    exact Found.Owf227.tup_down d (k + 1) z h5)

theorem dp_trU : forall (a b : Nat), dp a (tr b) = tr (dp a (tr b)).length
  | 0, 0 => rfl
  | 0, b + 1 => by
    show tr (b + 1) = tr (tr (b + 1)).length
    rw [tr_len]
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => dp_trU a b

theorem dp_one (b : Bool) : (dp (bitv b) (tr 1)).length = bitv (!b) := by
  cases b <;> rfl

/-! ## One step -/

section
variable (tst : List Bool -> List Bool)

def aN (st : List Bool) : List Bool := tr ((dp (tst st).length (tr 1)).length * (pk 2 st).length)

def lstep (st : List Bool) : List Bool :=
  enc (pk 0 st) (enc (inc (pk 1 st)) (enc (aN tst st) (enc (pk 3 st ++ aN tst st) (enc (pk 4 st ++ tr 1) []))))

set_option maxHeartbeats 0 in
theorem cf_lstep (S : List Bool -> Prop) (hS : forall st, S st -> IsL st) (ct : CompF S tst)
    (htst : forall st, S st -> tst st = tr (tst st).length) :
    CompF S (lstep tst) := by
  have cpk : forall k d, (k + 1) + d = 5 -> CompF S (pk k) := fun k d hkd =>
    Found.Owf219.cf_mono _ S _ (cf_pkL k d hkd) hS
  have c0 := cpk 0 4 rfl
  have c1 : CompF S (fun st => inc (pk 1 st)) :=
    cf_comp S (fun _ => True) (pk 1) inc (cpk 1 3 rfl) (cf_inc _) (fun _ _ => True.intro)
  have c2 := cpk 2 2 rfl
  have c3 := cpk 3 1 rfl
  have c4 := cpk 4 0 rfl
  have cD : CompF S (fun st => dp (tst st).length (tr 1)) :=
    cf_dp2 S tst (fun _ => tr 1) ct (cf_one S) (fun st => (tst st).length) htst
  have cA : CompF S (aN tst) :=
    cf_mul2 S (pk 2) _ c2 cD (fun st => (pk 2 st).length) (fun st => (dp (tst st).length (tr 1)).length)
      (fun st h => by
        have ⟨z0, q, a, c, i, hz⟩ := hS st h
        rw [hz, p2_l, tr_len])
      (fun st _ => dp_trU _ _)
  exact cf_cons2 S _ _ c0 (cf_cons2 S _ _ c1 (cf_cons2 S _ _ cA
    (cf_cons2 S _ _ (cf_app2 S _ _ c3 cA) (cf_cons2 S _ _ (cf_app2 S _ _ c4 (cf_one S))
      (Found.Owf222.cf_nil S)))))

theorem lstep_val (z0 q : List Bool) (a c i : Nat) (s : Bool) (h : tst (lst z0 q a c i) = tr (bitv s)) :
    lstep tst (lst z0 q a c i) = lst z0 (inc q) (bitv (!s) * a) (c + bitv (!s) * a) (i + 1) := by
  have hA : aN tst (lst z0 q a c i) = tr (bitv (!s) * a) := by
    unfold aN
    rw [h, tr_len, p2_l, tr_len, dp_one]
  unfold lstep
  rw [hA, p0_l, p1_l, p3_l, p4_l, tr_app, tr_app]
  try rfl

/-! ## The iteration -/

variable (z0 : List Bool) (B : Nat)

theorem binB_succ (i : Nat) : inc (binB B i) = binB B (i + 1) :=
  (iterL_snoc inc i (Found.Owf20.zs B)).symm

theorem it_dead (T : Nat -> Bool) (hT : forall a c i, tst (lst z0 (binB B i) a c i) = tr (bitv (T i))) : forall k c i, iterL (lstep tst) k (lst z0 (binB B i) 0 c i) = lst z0 (binB B (i + k)) 0 c (i + k)
  | 0, _, _ => rfl
  | k + 1, c, i => by
    show iterL (lstep tst) k (lstep tst (lst z0 (binB B i) 0 c i)) = _
    rw [lstep_val tst z0 _ 0 c i (T i) (hT 0 c i), binB_succ]
    show iterL (lstep tst) k (lst z0 (binB B (i + 1)) 0 c (i + 1)) = _
    rw [it_dead T hT k c (i + 1), Found.Owf255.add_succ_r i k]

theorem add_one_cancel (a b : Nat) (h : a + 1 = b + 1) : a = b := Nat.succ.inj h

theorem it_alive (T : Nat -> Bool) (hT : forall a c i, tst (lst z0 (binB B i) a c i) = tr (bitv (T i))) (D : Nat) : forall k c i, i + k = D ->
    Exists fun a' => Exists fun c' =>
      iterL (lstep tst) k (lst z0 (binB B i) 1 c i) = lst z0 (binB B (i + k)) a' c' (i + k) /\
      c' + i = c + scan T D i k /\ a' <= 1
  | 0, c, i, hk => by
    refine Exists.intro 1 (Exists.intro c (And.intro rfl (And.intro ?_ (Nat.le_refl 1))))
    show c + i = c + D
    rw [<- hk]
    try rfl
  | k + 1, c, i, hk => by
    have e1 : iterL (lstep tst) (k + 1) (lst z0 (binB B i) 1 c i) =
        iterL (lstep tst) k (lstep tst (lst z0 (binB B i) 1 c i)) := rfl
    rw [e1, lstep_val tst z0 _ 1 c i (T i) (hT 1 c i), binB_succ]
    have e2 : scan T D i (k + 1) = (match T i with | true => i | false => scan T D (i + 1) k) := rfl
    rw [e2]
    cases hTi : T i with
    | true =>
      refine Exists.intro 0 (Exists.intro c (And.intro ?_ (And.intro rfl (Nat.zero_le 1))))
      show iterL (lstep tst) k (lst z0 (binB B (i + 1)) 0 (c + 0) (i + 1)) = _
      rw [Nat.add_zero c, it_dead tst z0 B T hT k c (i + 1), Found.Owf255.add_succ_r i k]
    | false =>
      have hk' : i + 1 + k = D := by rw [Found.Owf255.add_succ_r i k]; exact hk
      have ⟨a', c', h1, h2, h3⟩ := it_alive T hT D k (c + 1) (i + 1) hk'
      refine Exists.intro a' (Exists.intro c' (And.intro ?_ (And.intro ?_ h3)))
      · show iterL (lstep tst) k (lst z0 (binB B (i + 1)) 1 (c + 1) (i + 1)) = _
        rw [h1, Found.Owf255.add_succ_r i k]
        try rfl
      · show c' + i = c + scan T D (i + 1) k
        refine add_one_cancel _ _ ?_
        have e3 : c' + i + 1 = c' + (i + 1) := rfl
        rw [e3, h2]
        generalize scan T D (i + 1) k = S
        lib_nat

theorem it_scan (T : Nat -> Bool) (hT : forall a c i, tst (lst z0 (binB B i) a c i) = tr (bitv (T i))) (D : Nat) :
    pk 3 (iterL (lstep tst) D (lst z0 (binB B 0) 1 0 0)) = tr (scan T D 0 D) := by
  have ⟨a', c', h1, h2, _⟩ := it_alive tst z0 B T hT D D 0 0 (Nat.zero_add D)
  rw [h1, p3_l]
  have e : c' = scan T D 0 D := by
    have h2' : c' + 0 = 0 + scan T D 0 D := h2
    rw [Nat.add_zero, Nat.zero_add] at h2'
    exact h2'
  rw [e]

end

end Found.Owf312

#print axioms Found.Owf312.scan_decL
#print axioms Found.Owf312.scan_le
#print axioms Found.Owf312.p0_l
#print axioms Found.Owf312.p1_l
#print axioms Found.Owf312.p2_l
#print axioms Found.Owf312.p3_l
#print axioms Found.Owf312.p4_l
#print axioms Found.Owf312.tup5
#print axioms Found.Owf312.cf_pkL
#print axioms Found.Owf312.dp_trU
#print axioms Found.Owf312.dp_one
#print axioms Found.Owf312.cf_lstep
#print axioms Found.Owf312.lstep_val
#print axioms Found.Owf312.binB_succ
#print axioms Found.Owf312.it_dead
#print axioms Found.Owf312.add_one_cancel
#print axioms Found.Owf312.it_alive
#print axioms Found.Owf312.it_scan
