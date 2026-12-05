/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 389. found/Owf389 -- the seed interleaving jn is a computed map
  (T332, Liu--Pass forward for general one-way functions, C2e (b4) 1).

  The step distinguisher rebuilds the hybrid seed with JA (Owf374), made of jn steps; jn m x a r
  depends on x only through its length.  jnT m n a r is the same interleaving by counts, with
  take 1 r for the vector bit.  The loop state js m acc a r = <1^m, acc, a, r> moves one chunk
  (take m a ++ take 1 r) to acc; n steps from <1^m, [], a, r> give acc = jnT m n a r:
    * jnT, jn_eq: jn m x a r = jnT m |x| a r when |r| = |x|;
    * js, IsJs, jstep, jstep_val, cf_jstep, js_iter, js_traj;
    * jIn, IsJIn, cf_jnT: <1^m, 1^n, a, r> |-> jnT m n a r is computed.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf388

namespace Found.Owf389

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf13 (app_assoc')
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len lenB_app)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2 cf_one)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf276 (tup_enc)
open Found.Owf324 (take_tk drop_dp)
open Found.Owf325 (pk0 pkS)
open Found.Owf326 (tk_le_n)
open Found.Owf373 (jn)

def jnT (m : Nat) : Nat -> List Bool -> List Bool -> List Bool
  | 0, _, _ => []
  | n + 1, a, r => List.take m a ++ (List.take 1 r ++ jnT m n (List.drop m a) (List.drop 1 r))

theorem jn_eq (m : Nat) : forall (x a r : List Bool), r.length = x.length -> jn m x a r = jnT m x.length a r
  | [], _, _, _ => rfl
  | _ :: t, a, r, h => by
    cases r with
    | nil => exact Nat.noConfusion h
    | cons c r' =>
      show List.take m a ++ (c :: jn m t (List.drop m a) r') =
        List.take m a ++ (c :: jnT m t.length (List.drop m a) r')
      rw [jn_eq m t (List.drop m a) r' (Nat.succ.inj h)]

def js (m : Nat) (acc a r : List Bool) : List Bool := enc (tr m) (enc acc (enc a (enc r [])))

def IsJs (z : List Bool) : Prop :=
  Exists fun m => Exists fun acc => Exists fun a => Exists fun r => z = js m acc a r

theorem j0 (m : Nat) (acc a r : List Bool) : pk 0 (js m acc a r) = tr m := pk0 _ _
theorem j1 (m : Nat) (acc a r : List Bool) : pk 1 (js m acc a r) = acc := by
  unfold js
  rw [pkS, pk0]
theorem j2 (m : Nat) (acc a r : List Bool) : pk 2 (js m acc a r) = a := by
  unfold js
  rw [pkS, pkS, pk0]
theorem j3 (m : Nat) (acc a r : List Bool) : pk 3 (js m acc a r) = r := by
  unfold js
  rw [pkS, pkS, pkS, pk0]

theorem cf_pkJ (k d : Nat) (hkd : (k + 1) + d = 4) : CompF IsJs (pk k) :=
  cf_mono (IsTupF (k + 1)) IsJs (pk k) (cf_proj k) (fun z h => by
    have ⟨m, acc, a, r, hz⟩ := h
    have h4 : IsTupF 4 (js m acc a r) := tup_enc 3 _ _ (tup_enc 2 _ _ (tup_enc 1 _ _ (tup_enc 0 _ _ True.intro)))
    rw [<- hz, <- hkd] at h4
    exact Found.Owf227.tup_down d (k + 1) z h4)

def jstep (z : List Bool) : List Bool :=
  enc (pk 0 z) (enc (pk 1 z ++ (tk (pk 0 z).length (pk 2 z) ++ tk 1 (pk 3 z)))
    (enc (dp (pk 0 z).length (pk 2 z)) (enc (dp 1 (pk 3 z)) [])))

theorem jstep_val (m : Nat) (acc a r : List Bool) :
    jstep (js m acc a r) = js m (acc ++ (List.take m a ++ List.take 1 r)) (List.drop m a) (List.drop 1 r) := by
  unfold jstep
  rw [j0, j1, j2, j3, tr_len, take_tk, take_tk, drop_dp, drop_dp]
  try rfl

theorem cf_jstep : CompF IsJs jstep := by
  have c0 := cf_pkJ 0 3 rfl
  have c1 := cf_pkJ 1 2 rfl
  have c2 := cf_pkJ 2 1 rfl
  have c3 := cf_pkJ 3 0 rfl
  have h0 : forall z, IsJs z -> pk 0 z = tr (pk 0 z).length := fun z h => by
    have ⟨m, acc, a, r, hz⟩ := h
    rw [hz, j0, tr_len]
  have cO := cf_one IsJs
  have cTa := cf_tk2 IsJs (pk 0) (pk 2) c0 c2 (fun z => (pk 0 z).length) h0
  have cDa := cf_dp2 IsJs (pk 0) (pk 2) c0 c2 (fun z => (pk 0 z).length) h0
  have cTr := cf_tk2 IsJs (fun _ => tr 1) (pk 3) cO c3 (fun _ => 1) (fun _ _ => rfl)
  have cDr := cf_dp2 IsJs (fun _ => tr 1) (pk 3) cO c3 (fun _ => 1) (fun _ _ => rfl)
  have cA := cf_app2 IsJs _ _ c1 (cf_app2 IsJs _ _ cTa cTr)
  exact cf_cons2 IsJs _ _ c0 (cf_cons2 IsJs _ _ cA (cf_cons2 IsJs _ _ cDa
    (cf_cons2 IsJs _ _ cDr (Found.Owf222.cf_nil IsJs))))

theorem js_iter (m : Nat) : forall (n : Nat) (acc a r : List Bool),
    pk 1 (iterL jstep n (js m acc a r)) = acc ++ jnT m n a r
  | 0, acc, a, r => by
    show pk 1 (js m acc a r) = acc ++ []
    rw [j1]
    exact (Found.Owf318.app_nil' acc).symm
  | n + 1, acc, a, r => by
    show pk 1 (iterL jstep n (jstep (js m acc a r))) =
      acc ++ (List.take m a ++ (List.take 1 r ++ jnT m n (List.drop m a) (List.drop 1 r)))
    rw [jstep_val, js_iter m n, app_assoc', app_assoc']

theorem take_le (k : Nat) (l : List Bool) : (List.take k l).length <= k := by
  rw [take_tk]
  exact tk_le_n k l

theorem js_traj (m : Nat) : forall (j : Nat) (acc a r : List Bool), Exists fun acc' => Exists fun a' => Exists fun r' =>
    iterL jstep j (js m acc a r) = js m acc' a' r' /\ acc'.length <= acc.length + j * (m + 1) /\
      a'.length <= a.length /\ r'.length <= r.length
  | 0, acc, a, r => Exists.intro acc (Exists.intro a (Exists.intro r
      (And.intro rfl (And.intro (Nat.le_add_right _ _) (And.intro (Nat.le_refl _) (Nat.le_refl _))))))
  | j + 1, acc, a, r => by
    show Exists fun acc' => Exists fun a' => Exists fun r' => iterL jstep j (jstep (js m acc a r)) = js m acc' a' r' /\ _
    rw [jstep_val]
    have ⟨c', a', r', e, hc, ha, hr⟩ := js_traj m j (acc ++ (List.take m a ++ List.take 1 r)) (List.drop m a) (List.drop 1 r)
    refine Exists.intro c' (Exists.intro a' (Exists.intro r' (And.intro e (And.intro ?_ (And.intro ?_ ?_)))))
    · rw [lenB_app, lenB_app] at hc
      refine Nat.le_trans hc (Nat.le_trans (Nat.add_le_add_right
        (Nat.add_le_add_left (Nat.add_le_add (take_le m a) (take_le 1 r)) _) _) (Nat.le_of_eq ?_))
      rw [Found.Owf327.succ_mul']
      lib_nat
    · refine Nat.le_trans ha ?_
      rw [drop_dp]
      exact Found.Owf192.len_dp_le m a
    · refine Nat.le_trans hr ?_
      rw [drop_dp]
      exact Found.Owf192.len_dp_le 1 r

def jIn (m n : Nat) (a r : List Bool) : List Bool := enc (tr m) (enc (tr n) (enc a (enc r [])))

def IsJIn (z : List Bool) : Prop :=
  Exists fun m => Exists fun n => Exists fun a => Exists fun r => z = jIn m n a r

theorem i0 (m n : Nat) (a r : List Bool) : pk 0 (jIn m n a r) = tr m := pk0 _ _
theorem i1 (m n : Nat) (a r : List Bool) : pk 1 (jIn m n a r) = tr n := by
  unfold jIn
  rw [pkS, pk0]
theorem i2 (m n : Nat) (a r : List Bool) : pk 2 (jIn m n a r) = a := by
  unfold jIn
  rw [pkS, pkS, pk0]
theorem i3 (m n : Nat) (a r : List Bool) : pk 3 (jIn m n a r) = r := by
  unfold jIn
  rw [pkS, pkS, pkS, pk0]

theorem cf_pkI4 (k d : Nat) (hkd : (k + 1) + d = 4) : CompF IsJIn (pk k) :=
  cf_mono (IsTupF (k + 1)) IsJIn (pk k) (cf_proj k) (fun z h => by
    have ⟨m, n, a, r, hz⟩ := h
    have h4 : IsTupF 4 (jIn m n a r) := tup_enc 3 _ _ (tup_enc 2 _ _ (tup_enc 1 _ _ (tup_enc 0 _ _ True.intro)))
    rw [<- hz, <- hkd] at h4
    exact Found.Owf227.tup_down d (k + 1) z h4)

def jx0 (z : List Bool) : List Bool := enc (pk 0 z) (enc [] (enc (pk 2 z) (enc (pk 3 z) [])))

theorem jx0_val (m n : Nat) (a r : List Bool) : jx0 (jIn m n a r) = js m [] a r := by
  unfold jx0
  rw [i0, i2, i3]
  try rfl

def JB : PE :=
  .add (.add (.mul (.c 2) .x) (.c 2)) (.add (.add (.mul (.c 2) (.mul .x (.add .x (.c 1)))) (.c 2))
    (.add (.add (.mul (.c 2) .x) (.c 2)) (.add (.mul (.c 2) .x) (.c 2))))

theorem jb_atom (m A a r Z : Nat) (hm : m <= Z) (hA : A <= Z * (Z + 1)) (ha : a <= Z) (hr : r <= Z) :
    (m + m + 2) + ((A + A + 2) + ((a + a + 2) + ((r + r + 2) + 0))) <=
      (2 * Z + 2) + ((2 * (Z * (Z + 1)) + 2) + ((2 * Z + 2) + (2 * Z + 2))) := by
  have e1 : forall q : Nat, q + q = 2 * q := fun q => (Nat.two_mul q).symm
  rw [e1 m, e1 A, e1 a, e1 r, Nat.add_zero]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hm) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hA) 2)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 2)
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hr) 2)))

theorem jIn_len (m n : Nat) (a r : List Bool) :
    (jIn m n a r).length = (m + m + 2) + ((n + n + 2) + ((a.length + a.length + 2) + ((r.length + r.length + 2) + 0))) := by
  unfold jIn
  rw [enc_len, enc_len, enc_len, enc_len, tr_len, tr_len]
  try rfl

theorem js_len (m : Nat) (acc a r : List Bool) :
    (js m acc a r).length = (m + m + 2) + ((acc.length + acc.length + 2) + ((a.length + a.length + 2) +
      ((r.length + r.length + 2) + 0))) := by
  unfold js
  rw [enc_len, enc_len, enc_len, enc_len, tr_len]
  try rfl

theorem le4 (p q s t : Nat) :
    p <= (p + p + 2) + ((q + q + 2) + ((s + s + 2) + ((t + t + 2) + 0))) /\
    q <= (p + p + 2) + ((q + q + 2) + ((s + s + 2) + ((t + t + 2) + 0))) /\
    s <= (p + p + 2) + ((q + q + 2) + ((s + s + 2) + ((t + t + 2) + 0))) /\
    t <= (p + p + 2) + ((q + q + 2) + ((s + s + 2) + ((t + t + 2) + 0))) := by
  have a : forall y : Nat, y <= y + y + 2 := fun y => Nat.le_trans (Nat.le_add_right y y) (Nat.le_add_right _ 2)
  refine And.intro (Nat.le_trans (a p) (Nat.le_add_right _ _)) (And.intro ?_ (And.intro ?_ ?_))
  · exact Nat.le_trans (Nat.le_trans (a q) (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  · exact Nat.le_trans (Nat.le_trans (Nat.le_trans (a s) (Nat.le_add_right _ _)) (Nat.le_add_left _ _))
      (Nat.le_add_left _ _)
  · refine Nat.le_trans (Nat.le_trans (a t) (Nat.le_add_right _ 0)) ?_
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))

set_option maxHeartbeats 1000000 in
theorem cf_jnT : CompF IsJIn (fun z => jnT (pk 0 z).length (pk 1 z).length (pk 2 z) (pk 3 z)) := by
  have c0 := cf_pkI4 0 3 rfl
  have c1 := cf_pkI4 1 2 rfl
  have c2 := cf_pkI4 2 1 rfl
  have c3 := cf_pkI4 3 0 rfl
  have cx0 : CompF IsJIn jx0 :=
    cf_cons2 IsJIn _ _ c0 (cf_cons2 IsJIn _ _ (Found.Owf222.cf_nil IsJIn) (cf_cons2 IsJIn _ _ c2
      (cf_cons2 IsJIn _ _ c3 (Found.Owf222.cf_nil IsJIn))))
  have cL := Found.Owf229.cf_iterG IsJIn IsJs jstep jx0 (pk 1) (fun z => (pk 1 z).length)
    cf_jstep cx0 c1
    (fun z h => by
      have ⟨m, n, a, r, hz⟩ := h
      rw [hz, i1, tr_len])
    JB
    (fun z h i hi => by
      have ⟨m, n, a, r, hz⟩ := h
      rw [hz, i1, tr_len] at hi
      rw [hz, jx0_val]
      have ⟨c', a', r', e, hc, ha, hr⟩ := js_traj m i [] a r
      rw [e]
      refine And.intro (Exists.intro m (Exists.intro c' (Exists.intro a' (Exists.intro r' rfl)))) ?_
      have ⟨pm, pn, pa, pr⟩ := le4 m n a.length r.length
      rw [<- jIn_len m n a r] at pm pn pa pr
      rw [js_len]
      generalize hZ : (jIn m n a r).length = Z at pm pn pa pr
      have hA : c'.length <= Z * (Z + 1) := by
        refine Nat.le_trans hc ?_
        show 0 + i * (m + 1) <= Z * (Z + 1)
        rw [Nat.zero_add]
        exact Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt hi) pn) (Nat.add_le_add_right pm 1)
      exact jb_atom m c'.length a'.length r'.length Z pm hA (Nat.le_trans ha pa) (Nat.le_trans hr pr))
  have cP := cf_comp IsJIn IsJs (fun z => iterL jstep (pk 1 z).length (jx0 z)) (pk 1) cL (cf_pkJ 1 2 rfl)
    (fun z h => by
      have ⟨m, n, a, r, hz⟩ := h
      rw [hz, jx0_val]
      have ⟨c', a', r', e, _⟩ := js_traj m (pk 1 (jIn m n a r)).length [] a r
      rw [e]
      exact Exists.intro m (Exists.intro c' (Exists.intro a' (Exists.intro r' rfl))))
  exact cf_ext IsJIn _ _ cP (fun z h => by
    have ⟨m, n, a, r, hz⟩ := h
    rw [hz]
    show jnT (pk 0 (jIn m n a r)).length (pk 1 (jIn m n a r)).length (pk 2 (jIn m n a r)) (pk 3 (jIn m n a r)) =
      pk 1 (iterL jstep (pk 1 (jIn m n a r)).length (jx0 (jIn m n a r)))
    rw [jx0_val, js_iter, i0, i2, i3, tr_len]
    try rfl)

end Found.Owf389

#print axioms Found.Owf389.jn_eq
#print axioms Found.Owf389.cf_jstep
#print axioms Found.Owf389.js_iter
#print axioms Found.Owf389.js_traj
#print axioms Found.Owf389.cf_jnT
