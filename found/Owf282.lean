/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 282. found/Owf282 -- the split point nOf L k as a computed map (T332L, P5e
  computability, C4).

  If 1^n |-> 1^(L n) is computed on unary inputs, so is 1^k |-> 1^(nOf L k).  The state
  st k j b = <1^k, 1^j, 1^b> runs j = 0 .. k with b = go L k j: one step computes 1^(L (j+1)),
  the indicators c = tk 1 (dp (L (j+1)) 1^(k+1)) (one bit iff L (j+1) <= k) and
  c' = tk 1 (dp k 1^(L (j+1))) (one bit iff L (j+1) > k), and the new b as
  1^((j+1) |c|) ++ 1^(b |c'|) (sel_val), which is the recursion of go (Owf48).  No branching
  stage is needed.
    * dp_tr_le, tk_trU, dp_trU, tkdp_U, app_nil, sel_val, st, IsSt, gN, gN_val, it_gN, go_le_j, len_st,
      cf_gN, cf_nOf.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf281

namespace Found.Owf282

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf go ble_t ble_f)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf195 (tr_app)
open Found.Owf215 (iterL)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_mono cf_ext)
open Found.Owf220 (IsU)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk iterL_snoc)
open Found.Owf274 (cf_cons2 cf_app2 cf_one cf_mul2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf276 (tup_enc)
open Found.Owf281 (dp_tr)

theorem dp_tr_le : forall (a b : Nat), b <= a -> dp a (tr b) = []
  | 0, 0, _ => rfl
  | 0, _ + 1, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, 0, _ => rfl
  | a + 1, b + 1, h => dp_tr_le a b (Nat.le_of_succ_le_succ h)

theorem tk_trU : forall (a b : Nat), tk a (tr b) = tr (tk a (tr b)).length
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => congrArg (List.cons true) (tk_trU a b)

theorem dp_trU : forall (a b : Nat), dp a (tr b) = tr (dp a (tr b)).length
  | 0, 0 => rfl
  | 0, b + 1 => by
    show true :: tr b = tr ((tr b).length + 1)
    rw [tr_len]
    rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => dp_trU a b

theorem tkdp_U (a n : Nat) : tk 1 (dp a (tr n)) = tr (tk 1 (dp a (tr n))).length := by
  rw [dp_trU a n]
  exact tk_trU 1 _

theorem app_nil : forall l : List Bool, l ++ [] = l
  | [] => rfl
  | b :: l => congrArg (List.cons b) (app_nil l)

theorem tk0 : forall l : List Bool, tk 0 l = []
  | [] => rfl
  | _ :: _ => rfl

theorem tk1_tr (d : Nat) : (tk 1 (tr (d + 1))).length = 1 := by
  show (true :: tk 0 (tr d)).length = 1
  rw [tk0]
  try rfl

/-- The selection by the two indicators. -/
theorem sel_val (k x j b : Nat) :
    tr (j * (tk 1 (dp x (true :: tr k))).length) ++ tr (b * (tk 1 (dp k (tr x))).length) =
      tr (match Nat.ble x k with | true => j | false => b) := by
  show tr (j * (tk 1 (dp x (tr (k + 1)))).length) ++ tr (b * (tk 1 (dp k (tr x))).length) = _
  cases e : Nat.ble x k with
  | true =>
    have hx := ble_t x k e
    have ⟨d, hd⟩ := Found.Owf10.exists_add _ _ hx
    have h1 : k + 1 = (d + 1) + x := by
      rw [<- hd]
      lib_nat
    rw [h1, dp_tr, dp_tr_le k x hx, tk1_tr]
    show tr (j * 1) ++ tr (b * 0) = tr j
    exact (congrArg (fun m => tr m ++ tr (b * 0)) (Nat.mul_one j)).trans
      ((congrArg (fun m => tr j ++ tr m) (Nat.mul_zero b)).trans (app_nil (tr j)))
  | false =>
    have hx := ble_f x k e
    have ⟨d, hd⟩ := Found.Owf10.exists_add _ _ hx
    have h1 : x = (d + 1) + k := by
      rw [<- hd]
      lib_nat
    rw [dp_tr_le x (k + 1) hx, h1, dp_tr, tk1_tr]
    show tr (j * 0) ++ tr (b * 1) = tr b
    exact (congrArg (fun m => tr m ++ tr (b * 1)) (Nat.mul_zero j)).trans (congrArg tr (Nat.mul_one b))

def st (k j b : Nat) : List Bool := enc (tr k) (enc (tr j) (enc (tr b) []))

def IsSt (z : List Bool) : Prop := Exists fun k => Exists fun j => Exists fun b => z = st k j b

theorem q0 (k j b : Nat) : pk 0 (st k j b) = tr k := by
  show fE (st k j b) = _
  unfold st
  rw [fE_enc]

theorem q1 (k j b : Nat) : pk 1 (st k j b) = tr j := by
  show fE (sE (st k j b)) = _
  unfold st
  rw [sE_enc, fE_enc]

theorem q2 (k j b : Nat) : pk 2 (st k j b) = tr b := by
  show fE (sE (sE (st k j b))) = _
  unfold st
  rw [sE_enc, sE_enc, fE_enc]

/-- One step, given the map lz = 1^(L (j+1)) of the state. -/
def cI (lz : List Bool -> List Bool) (z : List Bool) : List Bool := tk 1 (dp (lz z).length (true :: pk 0 z))
def cJ (lz : List Bool -> List Bool) (z : List Bool) : List Bool := tk 1 (dp (pk 0 z).length (lz z))
def gN (lz : List Bool -> List Bool) (z : List Bool) : List Bool :=
  enc (pk 0 z) (enc (true :: pk 1 z) (enc (tr (((pk 1 z).length + 1) * (cI lz z).length) ++
    tr ((pk 2 z).length * (cJ lz z).length)) []))

def lzOf (L : Nat -> Nat) (z : List Bool) : List Bool := tr (L ((pk 1 z).length + 1))

theorem gN_val (L : Nat -> Nat) (k j : Nat) :
    gN (lzOf L) (st k j (go L k j)) = st k (j + 1) (go L k (j + 1)) := by
  unfold gN cI cJ lzOf
  rw [q0, q1, q2, tr_len, tr_len, tr_len, tr_len, sel_val]
  rfl

theorem it_gN (L : Nat -> Nat) (k : Nat) : forall j : Nat, iterL (gN (lzOf L)) j (st k 0 0) = st k j (go L k j)
  | 0 => rfl
  | j + 1 => by
    rw [iterL_snoc, it_gN L k j, gN_val]

theorem go_le_j (L : Nat -> Nat) (k : Nat) : forall j : Nat, go L k j <= j
  | 0 => Nat.le_refl 0
  | j + 1 => by
    show (match Nat.ble (L (j + 1)) k with | true => j + 1 | false => go L k j) <= j + 1
    cases Nat.ble (L (j + 1)) k with
    | true => exact Nat.le_refl _
    | false => exact Nat.le_trans (go_le_j L k j) (Nat.le_succ j)

theorem len_st (k j b : Nat) : (st k j b).length = (k + k + 2) + ((j + j + 2) + ((b + b + 2) + 0)) := by
  unfold st
  rw [enc_len, enc_len, enc_len, tr_len, tr_len, tr_len]
  rfl

theorem tupS (z : List Bool) (h : IsSt z) : IsTupF 3 z := by
  have ⟨k, j, b, hz⟩ := h
  rw [hz]
  exact tup_enc 2 _ _ (tup_enc 1 _ _ (tup_enc 0 _ _ True.intro))

theorem cf_pkS (k d : Nat) (hkd : (k + 1) + d = 3) : CompF IsSt (pk k) :=
  cf_mono (IsTupF (k + 1)) IsSt (pk k) (cf_proj k) (fun z h => by
    have h3 := tupS z h
    rw [<- hkd] at h3
    exact Found.Owf227.tup_down d (k + 1) z h3)

theorem pk_trS (z : List Bool) (h : IsSt z) :
    pk 0 z = tr (pk 0 z).length /\ pk 1 z = tr (pk 1 z).length /\ pk 2 z = tr (pk 2 z).length := by
  have ⟨k, j, b, hz⟩ := h
  rw [hz, q0, q1, q2, tr_len, tr_len, tr_len]
  exact And.intro rfl (And.intro rfl rfl)

set_option maxHeartbeats 0 in
theorem cf_gN (L : Nat -> Nat) (hL : CompF IsU (fun y => tr (L y.length))) : CompF IsSt (gN (lzOf L)) := by
  have c0 := cf_pkS 0 2 rfl
  have c1 := cf_pkS 1 1 rfl
  have c2 := cf_pkS 2 0 rfl
  have cT0 : CompF IsSt (fun z => true :: pk 0 z) :=
    cf_ext IsSt _ _ (cf_app2 IsSt _ _ (cf_one IsSt) c0) (fun _ _ => rfl)
  have cT1 : CompF IsSt (fun z => true :: pk 1 z) :=
    cf_ext IsSt _ _ (cf_app2 IsSt _ _ (cf_one IsSt) c1) (fun _ _ => rfl)
  have cL : CompF IsSt (lzOf L) :=
    cf_ext IsSt _ _ (cf_comp IsSt IsU _ _ cT1 hL (fun z h => Exists.intro ((pk 1 z).length + 1)
      (congrArg (List.cons true) (pk_trS z h).2.1))) (fun _ _ => rfl)
  have cD1 := cf_dp2 IsSt (lzOf L) _ cL cT0 (fun z => (lzOf L z).length) (fun z _ => by
    unfold lzOf
    rw [tr_len])
  have cC := cf_tk2 IsSt (fun _ => tr 1) _ (cf_one IsSt) cD1 (fun _ => 1) (fun _ _ => rfl)
  have cD2 := cf_dp2 IsSt (pk 0) _ c0 cL (fun z => (pk 0 z).length) (fun z h => (pk_trS z h).1)
  have cC' := cf_tk2 IsSt (fun _ => tr 1) _ (cf_one IsSt) cD2 (fun _ => 1) (fun _ _ => rfl)
  have hCu : forall z, IsSt z -> cI (lzOf L) z = tr (cI (lzOf L) z).length := fun z h => by
    unfold cI
    rw [(pk_trS z h).1]
    exact tkdp_U _ ((pk 0 z).length + 1)
  have hCu' : forall z, IsSt z -> cJ (lzOf L) z = tr (cJ (lzOf L) z).length := fun z _ => by
    unfold cJ lzOf
    exact tkdp_U _ _
  have cM1 := cf_mul2 IsSt (cI (lzOf L)) _ cC cT1 (fun z => (cI (lzOf L) z).length) (fun z => (pk 1 z).length + 1)
    hCu (fun z h => congrArg (List.cons true) (pk_trS z h).2.1)
  have cM2 := cf_mul2 IsSt (cJ (lzOf L)) _ cC' c2 (fun z => (cJ (lzOf L) z).length) (fun z => (pk 2 z).length)
    hCu' (fun z h => (pk_trS z h).2.2)
  have cT := cf_cons2 IsSt _ _ c0 (cf_cons2 IsSt _ _ cT1 (cf_cons2 IsSt _ _ (cf_app2 IsSt _ _ cM1 cM2)
    (Found.Owf222.cf_nil IsSt)))
  exact cf_ext IsSt _ _ cT (fun _ _ => rfl)

/-- The state bound 3 (2x + 2). -/
def sB : PE := .add (.add (.add .x .x) (.c 2)) (.add (.add (.add .x .x) (.c 2)) (.add (.add (.add .x .x) (.c 2)) (.c 0)))

set_option maxHeartbeats 0 in
theorem cf_nOf (L : Nat -> Nat) (hL : CompF IsU (fun y => tr (L y.length))) :
    CompF IsU (fun z => tr (nOf L z.length)) := by
  have cX : CompF IsU (fun z => enc z (enc [] (enc [] []))) :=
    cf_cons2 IsU _ _ (Found.Owf219.cf_id IsU) (cf_cons2 IsU _ _ (Found.Owf222.cf_nil IsU)
      (cf_cons2 IsU _ _ (Found.Owf222.cf_nil IsU) (Found.Owf222.cf_nil IsU)))
  have hx : forall z, IsU z -> enc z (enc [] (enc [] [])) = st z.length 0 0 := fun z h => by
    have ⟨n, hn⟩ := h
    rw [hn, tr_len]
    rfl
  have cIt := Found.Owf229.cf_iterG IsU IsSt (gN (lzOf L)) (fun z => enc z (enc [] (enc [] []))) (fun z => z)
    (fun z => z.length) (cf_gN L hL) cX (Found.Owf219.cf_id IsU) (fun z h => by
      have ⟨n, hn⟩ := h
      show z = tr z.length
      rw [hn, tr_len]) sB (fun z h i hi => by
      rw [hx z h, it_gN]
      refine And.intro (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))) ?_
      rw [len_st]
      have hi' : i <= z.length := Nat.le_of_lt hi
      have hb : go L z.length i <= z.length := Nat.le_trans (go_le_j L z.length i) hi'
      show _ <= (z.length + z.length + 2) + ((z.length + z.length + 2) + ((z.length + z.length + 2) + 0))
      exact Nat.add_le_add_left (Nat.add_le_add (Found.Owf277.two_le hi')
        (Nat.add_le_add_right (Found.Owf277.two_le hb) 0)) _)
  have c2 := cf_comp IsU IsSt _ (pk 2) cIt (cf_pkS 2 0 rfl) (fun z h => by
    show IsSt (iterL (gN (lzOf L)) z.length (enc z (enc [] (enc [] []))))
    rw [hx z h, it_gN]
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
  refine cf_ext IsU _ _ c2 (fun z h => ?_)
  show tr (go L z.length z.length) = pk 2 (iterL (gN (lzOf L)) z.length (enc z (enc [] (enc [] []))))
  rw [hx z h, it_gN, q2]

end Found.Owf282

#print axioms Found.Owf282.dp_tr_le
#print axioms Found.Owf282.tk_trU
#print axioms Found.Owf282.dp_trU
#print axioms Found.Owf282.tkdp_U
#print axioms Found.Owf282.app_nil
#print axioms Found.Owf282.tk0
#print axioms Found.Owf282.tk1_tr
#print axioms Found.Owf282.sel_val
#print axioms Found.Owf282.q0
#print axioms Found.Owf282.q1
#print axioms Found.Owf282.q2
#print axioms Found.Owf282.gN_val
#print axioms Found.Owf282.it_gN
#print axioms Found.Owf282.go_le_j
#print axioms Found.Owf282.len_st
#print axioms Found.Owf282.tupS
#print axioms Found.Owf282.cf_pkS
#print axioms Found.Owf282.pk_trS
#print axioms Found.Owf282.cf_gN
#print axioms Found.Owf282.cf_nOf
