/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 283. found/Owf283 -- selection without branching, and the easy field from a computed
  map (T332L, P5e computability, C5).

  For unary 1^x, 1^k the indicators cA = tk 1 (dp x 1^(k+1)) and cB = tk 1 (dp k 1^x) have
  lengths 1, 0 when x <= k and 0, 1 otherwise (ind_val); so
  tk (|X| |cA|) X ++ tk (|Y| |cB|) Y is X when x <= k and Y otherwise (selS_val), and it is a
  computed map when X, Y, 1^x, 1^k are (cf_selS).  A total computed map gives an RMN program
  (identity stage first) with polynomial fuel (comp_easy).
    * ind_val, tk_self, selS_val, cf_selS, comp_easy.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf282

namespace Found.Owf283

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf48 (ble_t ble_f)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf219 (CompF cf_ext)
open Found.Owf274 (cf_app2 cf_one cf_mul2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf281 (dp_tr)
open Found.Owf282 (dp_tr_le app_nil tkdp_U)

theorem ind_val (x k : Nat) :
    (tk 1 (dp x (true :: tr k))).length = (match Nat.ble x k with | true => 1 | false => 0) /\
    (tk 1 (dp k (tr x))).length = (match Nat.ble x k with | true => 0 | false => 1) := by
  show (tk 1 (dp x (tr (k + 1)))).length = _ /\ _
  cases e : Nat.ble x k with
  | true =>
    have hx := ble_t x k e
    have ⟨d, hd⟩ := Found.Owf10.exists_add _ _ hx
    have h1 : k + 1 = (d + 1) + x := by
      rw [<- hd]
      lib_nat
    rw [h1, dp_tr, dp_tr_le k x hx, Found.Owf282.tk1_tr]
    exact And.intro rfl rfl
  | false =>
    have hx := ble_f x k e
    have ⟨d, hd⟩ := Found.Owf10.exists_add _ _ hx
    have h1 : x = (d + 1) + k := by
      rw [<- hd]
      lib_nat
    rw [dp_tr_le x (k + 1) hx, h1, dp_tr, Found.Owf282.tk1_tr]
    exact And.intro rfl rfl

theorem tk_self : forall l : List Bool, tk l.length l = l
  | [] => rfl
  | b :: l => congrArg (List.cons b) (tk_self l)

theorem tk_zero : forall l : List Bool, tk 0 l = []
  | [] => rfl
  | _ :: _ => rfl

theorem selS_val (x k : Nat) (X Y : List Bool) :
    tk (X.length * (tk 1 (dp x (true :: tr k))).length) X ++ tk (Y.length * (tk 1 (dp k (tr x))).length) Y =
      (match Nat.ble x k with | true => X | false => Y) := by
  have ⟨e1, e2⟩ := ind_val x k
  rw [e1, e2]
  cases Nat.ble x k with
  | true =>
    show tk (X.length * 1) X ++ tk (Y.length * 0) Y = X
    rw [Nat.mul_one, Nat.mul_zero, tk_self]
    exact (congrArg (fun l => X ++ l) (tk_zero Y)).trans (app_nil X)
  | false =>
    show tk (X.length * 0) X ++ tk (Y.length * 1) Y = Y
    rw [Nat.mul_one, Nat.mul_zero, tk_self]
    exact congrArg (fun l => l ++ Y) (tk_zero X)

set_option maxHeartbeats 0 in
theorem cf_selS (P : List Bool -> Prop) (X Y : List Bool -> List Bool) (x k : List Bool -> Nat)
    (cX : CompF P X) (cY : CompF P Y) (cx : CompF P (fun z => tr (x z))) (ck : CompF P (fun z => tr (k z))) :
    CompF P (fun z => tk ((X z).length * (tk 1 (dp (x z) (true :: tr (k z)))).length) (X z) ++
      tk ((Y z).length * (tk 1 (dp (k z) (tr (x z)))).length) (Y z)) := by
  have cK1 : CompF P (fun z => true :: tr (k z)) :=
    cf_ext P _ _ (cf_app2 P _ _ (cf_one P) ck) (fun _ _ => rfl)
  have cA := cf_tk2 P (fun _ => tr 1) _ (cf_one P) (cf_dp2 P _ _ cx cK1 x (fun _ _ => rfl)) (fun _ => 1) (fun _ _ => rfl)
  have cB := cf_tk2 P (fun _ => tr 1) _ (cf_one P) (cf_dp2 P _ _ ck cx k (fun _ _ => rfl)) (fun _ => 1) (fun _ _ => rfl)
  have cLX := Found.Owf219.cf_comp P (fun _ => True) X (fun y => tr y.length) cX (Found.Owf222.cf_len _)
    (fun _ _ => True.intro)
  have cLY := Found.Owf219.cf_comp P (fun _ => True) Y (fun y => tr y.length) cY (Found.Owf222.cf_len _)
    (fun _ _ => True.intro)
  have mA := cf_mul2 P _ _ cA cLX (fun z => (tk 1 (dp (x z) (true :: tr (k z)))).length) (fun z => (X z).length)
    (fun z _ => tkdp_U (x z) (k z + 1)) (fun _ _ => rfl)
  have mB := cf_mul2 P _ _ cB cLY (fun z => (tk 1 (dp (k z) (tr (x z)))).length) (fun z => (Y z).length)
    (fun z _ => tkdp_U (k z) (x z)) (fun _ _ => rfl)
  exact cf_app2 P _ _ (cf_tk2 P _ X mA cX _ (fun _ _ => rfl)) (cf_tk2 P _ Y mB cY _ (fun _ _ => rfl))

theorem comp_easy (g : List Bool -> List Bool) (hg : Comp g) :
    Exists fun pf : RMN.Prog => Exists fun e : PE => forall x, RMN.run pf (pe e x.length) x = some (g x) := by
  have ⟨Fs, cf, hF⟩ := hg
  refine Exists.intro (Found.Owf228.IdS, Fs) (Exists.intro
    (.add cf (.add (.add (.mul (.c 3) .x) (.c 1)) (.add (.mul (.c 3) .x) (.c 1)))) (fun x => ?_))
  show Found.Owf124.pick (Found.Owf4.resRM Found.Owf228.IdS
      (pe cf x.length + ((3 * x.length + 1) + (3 * x.length + 1))) x)
    (Found.Owf125.frun Fs (pe cf x.length + ((3 * x.length + 1) + (3 * x.length + 1)))) none = some (g x)
  rw [Found.Owf228.id_res x _ (Nat.le_add_left _ _)]
  exact Found.Owf139.frun_le Fs _ _ x (g x) (hF x) (Nat.le_add_right _ _)

end Found.Owf283

#print axioms Found.Owf283.ind_val
#print axioms Found.Owf283.tk_self
#print axioms Found.Owf283.tk_zero
#print axioms Found.Owf283.selS_val
#print axioms Found.Owf283.cf_selS
#print axioms Found.Owf283.comp_easy
