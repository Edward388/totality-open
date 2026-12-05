/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 278. found/Owf278 -- the combined generator as a computed map (T332L, P5e
  computability).

  On the inputs inp N t C l w = <1^N, 1^t, 1^C, 1^l, w>, the map
  z |-> acc (gX F^(K+2) (x0 z)) with K = (t+1)(N+N) is computed (cf_loop): the start state
  x0 z = <1^N, 1^(t+1), 1^(K+1), [], 1^C, 1^K, 1^l, 0^l, w> is built from projections, a unary
  product and the XOR of 1^l with itself (x0_val), and the iterates stay in IsXst with length at
  most a quadratic bound in |z| (Owf277.traj_gX, Owf229.cf_iterG).  With
  F = FG (kfG lgC) f and C = Cc f N t the value is the combined generator Gfin f N t l w
  (loop_val, Owf273.gfin_loop).
    * xorL_tr, inp, IsIn, p0_inp .. p4_inp, kz, cf_kz, x0, x0_val, cf_x0, len_inp, bndX_mono, qB, cf_loop,
      loop_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf277

namespace Found.Owf278

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf19 (xorL)
open Found.Owf20 (zs)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf195 (tr_app)
open Found.Owf215 (iterL)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_mono cf_ext)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf238 (xorP QX xorP_val cf_xorP)
open Found.Owf272 (xst pk gX)
open Found.Owf274 (cf_cons2 cf_app2 cf_one cf_mul2)
open Found.Owf276 (IsXst tup_enc cf_gX cf_pkX)
open Found.Owf277 (bndX isX_it traj_gX)

theorem xorL_tr : forall l : Nat, xorL (tr l) (tr l) = zs l
  | 0 => rfl
  | l + 1 => congrArg (List.cons false) (xorL_tr l)

def inp (N t C l : Nat) (w : List Bool) : List Bool :=
  enc (tr N) (enc (tr t) (enc (tr C) (enc (tr l) (enc w []))))

def IsIn (z : List Bool) : Prop :=
  Exists fun N => Exists fun t => Exists fun C => Exists fun l => Exists fun w => z = inp N t C l w

theorem p0_inp (N t C l : Nat) (w : List Bool) : pk 0 (inp N t C l w) = tr N := by
  show fE (inp N t C l w) = _
  unfold inp
  rw [fE_enc]

theorem p1_inp (N t C l : Nat) (w : List Bool) : pk 1 (inp N t C l w) = tr t := by
  show fE (sE (inp N t C l w)) = _
  unfold inp
  rw [sE_enc, fE_enc]

theorem p2_inp (N t C l : Nat) (w : List Bool) : pk 2 (inp N t C l w) = tr C := by
  show fE (sE (sE (inp N t C l w))) = _
  unfold inp
  rw [sE_enc, sE_enc, fE_enc]

theorem p3_inp (N t C l : Nat) (w : List Bool) : pk 3 (inp N t C l w) = tr l := by
  show fE (sE (sE (sE (inp N t C l w)))) = _
  unfold inp
  rw [sE_enc, sE_enc, sE_enc, fE_enc]

theorem p4_inp (N t C l : Nat) (w : List Bool) : pk 4 (inp N t C l w) = w := by
  show fE (sE (sE (sE (sE (inp N t C l w))))) = _
  unfold inp
  rw [sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]

theorem tupI (z : List Bool) (h : IsIn z) : IsTupF 5 z := by
  have ⟨N, t, C, l, w, hz⟩ := h
  rw [hz]
  exact tup_enc 4 _ _ (tup_enc 3 _ _ (tup_enc 2 _ _ (tup_enc 1 _ _ (tup_enc 0 _ _ True.intro))))

theorem cf_pkI (k d : Nat) (hkd : (k + 1) + d = 5) : CompF IsIn (pk k) :=
  cf_mono (IsTupF (k + 1)) IsIn (pk k) (cf_proj k) (fun z h => by
    have h5 := tupI z h
    rw [<- hkd] at h5
    exact Found.Owf227.tup_down d (k + 1) z h5)

/-- The loop count K = (t+1)(N+N) in unary. -/
def kz (z : List Bool) : List Bool := tr (((pk 1 z).length + 1) * ((pk 0 z).length + (pk 0 z).length))

/-- The start state. -/
def x0 (z : List Bool) : List Bool :=
  enc (pk 0 z) (enc (true :: pk 1 z) (enc (true :: kz z) (enc [] (enc (pk 2 z) (enc (kz z) (enc (pk 3 z)
    (enc (xorP (enc (pk 3 z) (enc (pk 3 z) []))) (enc (pk 4 z) []))))))))

theorem x0_val (N t C l : Nat) (w : List Bool) :
    x0 (inp N t C l w) = xst N (t + 1) ((t + 1) * (N + N) + 1) 0 C ((t + 1) * (N + N)) l (zs l) w := by
  unfold x0 kz
  rw [p0_inp, p1_inp, p2_inp, p3_inp, p4_inp, tr_len, tr_len, xorP_val _ _ rfl, xorL_tr]
  rfl

set_option maxHeartbeats 0 in
theorem cf_kz : CompF IsIn kz := by
  have c0 := cf_pkI 0 4 rfl
  have c1 := cf_pkI 1 3 rfl
  have e0 : forall z, IsIn z -> pk 0 z = tr (pk 0 z).length := fun z h => by
    have ⟨N, t, C, l, w, hz⟩ := h
    rw [hz, p0_inp, tr_len]
  have e1 : forall z, IsIn z -> pk 1 z = tr (pk 1 z).length := fun z h => by
    have ⟨N, t, C, l, w, hz⟩ := h
    rw [hz, p1_inp, tr_len]
  have cT1 : CompF IsIn (fun z => true :: pk 1 z) :=
    cf_ext IsIn _ _ (cf_app2 IsIn _ _ (cf_one IsIn) c1) (fun _ _ => rfl)
  have cNN : CompF IsIn (fun z => pk 0 z ++ pk 0 z) := cf_app2 IsIn _ _ c0 c0
  exact cf_mul2 IsIn (fun z => pk 0 z ++ pk 0 z) (fun z => true :: pk 1 z) cNN cT1
      (fun z => (pk 0 z).length + (pk 0 z).length) (fun z => (pk 1 z).length + 1)
      (fun z h => by
        show pk 0 z ++ pk 0 z = tr ((pk 0 z).length + (pk 0 z).length)
        rw [<- tr_app, <- e0 z h])
      (fun z h => by
        show true :: pk 1 z = true :: tr (pk 1 z).length
        rw [<- e1 z h])

set_option maxHeartbeats 0 in
theorem cf_x0 : CompF IsIn x0 := by
  have c0 := cf_pkI 0 4 rfl
  have c1 := cf_pkI 1 3 rfl
  have c2 := cf_pkI 2 2 rfl
  have c3 := cf_pkI 3 1 rfl
  have c4 := cf_pkI 4 0 rfl
  have cK := cf_kz
  have cT1 : CompF IsIn (fun z => true :: pk 1 z) :=
    cf_ext IsIn _ _ (cf_app2 IsIn _ _ (cf_one IsIn) c1) (fun _ _ => rfl)
  have cTK : CompF IsIn (fun z => true :: kz z) :=
    cf_ext IsIn _ _ (cf_app2 IsIn _ _ (cf_one IsIn) cK) (fun _ _ => rfl)
  have cZ : CompF IsIn (fun z => xorP (enc (pk 3 z) (enc (pk 3 z) []))) :=
    cf_comp IsIn QX _ xorP (cf_cons2 IsIn _ _ c3 (cf_cons2 IsIn _ _ c3 (Found.Owf222.cf_nil IsIn))) cf_xorP
      (fun z _ => Exists.intro _ (Exists.intro _ (And.intro rfl rfl)))
  have cT := cf_cons2 IsIn _ _ c0 (cf_cons2 IsIn _ _ cT1 (cf_cons2 IsIn _ _ cTK
    (cf_cons2 IsIn _ _ (Found.Owf222.cf_nil IsIn) (cf_cons2 IsIn _ _ c2 (cf_cons2 IsIn _ _ cK
    (cf_cons2 IsIn _ _ c3 (cf_cons2 IsIn _ _ cZ (cf_cons2 IsIn _ _ c4 (Found.Owf222.cf_nil IsIn)))))))))
  exact cf_ext IsIn _ _ cT (fun _ _ => rfl)

theorem len_inp (N t C l : Nat) (w : List Bool) :
    (inp N t C l w).length = (N + N + 2) + ((t + t + 2) + ((C + C + 2) + ((l + l + 2) + ((w.length + w.length + 2) + 0)))) := by
  unfold inp
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, tr_len, tr_len, tr_len, tr_len]
  rfl

theorem bndX_mono {N t1 C K0 l W Q : Nat} (h1 : N <= Q) (h2 : t1 <= Q) (h3 : C <= Q) (h4 : K0 <= Q) (h5 : l <= Q)
    (h6 : W <= Q) : bndX N t1 C K0 l W <= bndX Q Q Q Q Q Q := by
  unfold bndX
  have k1 : K0 + 1 <= Q + 1 := Nat.succ_le_succ h4
  exact Nat.add_le_add (Found.Owf277.two_le h1) (Nat.add_le_add (Found.Owf277.two_le h2)
    (Nat.add_le_add (Found.Owf277.two_le k1) (Nat.add_le_add (Found.Owf277.two_le k1)
    (Nat.add_le_add (Found.Owf277.two_le h3) (Nat.add_le_add (Found.Owf277.two_le h4)
    (Nat.add_le_add (Found.Owf277.two_le h5) (Nat.add_le_add (Found.Owf277.two_le h5)
    (Nat.add_le_add (Found.Owf277.two_le h6) (Nat.le_refl 0)))))))))

/-- The quadratic state bound as a polynomial. -/
def qQ : PE := .mul (.add .x (.c 1)) (.add .x (.c 1))
def tw (a : PE) : PE := .add (.add a a) (.c 2)
def qB : PE :=
  .add (tw qQ) (.add (tw qQ) (.add (tw (.add qQ (.c 1))) (.add (tw (.add qQ (.c 1))) (.add (tw qQ)
    (.add (tw qQ) (.add (tw qQ) (.add (tw qQ) (.add (tw qQ) (.c 0)))))))))

theorem qB_val (L : Nat) : pe qB L = bndX ((L + 1) * (L + 1)) ((L + 1) * (L + 1)) ((L + 1) * (L + 1))
    ((L + 1) * (L + 1)) ((L + 1) * (L + 1)) ((L + 1) * (L + 1)) := rfl

theorem le_sq (L : Nat) : L <= (L + 1) * (L + 1) :=
  Nat.le.intro (k := L * L + L + 1) (by lib_nat)

theorem fields_le (N t C l : Nat) (w : List Bool) :
    N + N <= (inp N t C l w).length /\ t + 1 <= (inp N t C l w).length /\ C <= (inp N t C l w).length /\
    l <= (inp N t C l w).length /\ w.length <= (inp N t C l w).length := by
  rw [len_inp]
  generalize w.length = W
  refine And.intro (Nat.le.intro (k := 2 + ((t + t + 2) + ((C + C + 2) + ((l + l + 2) + ((W + W + 2) + 0))))) (by lib_nat))
    (And.intro (Nat.le.intro (k := N + N + 2 + t + 1 + ((C + C + 2) + ((l + l + 2) + ((W + W + 2) + 0)))) (by lib_nat))
    (And.intro (Nat.le.intro (k := N + N + 2 + (t + t + 2) + C + 2 + ((l + l + 2) + ((W + W + 2) + 0))) (by lib_nat))
    (And.intro (Nat.le.intro (k := N + N + 2 + (t + t + 2) + (C + C + 2) + l + 2 + ((W + W + 2) + 0)) (by lib_nat))
    (Nat.le.intro (k := N + N + 2 + (t + t + 2) + (C + C + 2) + (l + l + 2) + W + 2) (by lib_nat)))))

/-- The loop count in unary. -/
def jf (z : List Bool) : List Bool := true :: true :: kz z

def jl (z : List Bool) : Nat := ((pk 1 z).length + 1) * ((pk 0 z).length + (pk 0 z).length) + 2

theorem jl_val (N t C l : Nat) (w : List Bool) : jl (inp N t C l w) = (t + 1) * (N + N) + 2 := by
  unfold jl
  rw [p0_inp, p1_inp, tr_len, tr_len]

set_option maxHeartbeats 0 in
theorem cf_loopS (F : List Bool -> List Bool) (hF : Comp F) (cF : PE)
    (hFl : forall x : List Bool, (F x).length <= pe cF x.length) :
    CompF IsIn (fun z => iterL (gX F) (jl z) (x0 z)) := by
  have cJ : CompF IsIn jf :=
    cf_ext IsIn _ _ (cf_app2 IsIn _ _ (cf_one IsIn) (cf_app2 IsIn _ _ (cf_one IsIn) cf_kz)) (fun _ _ => rfl)
  exact Found.Owf229.cf_iterG IsIn IsXst (gX F) x0 jf jl (cf_gX F hF cF hFl) cf_x0 cJ
    (fun _ _ => rfl) qB (fun z h i hi => by
      have ⟨N, t, C, l, w, hz⟩ := h
      rw [hz] at hi
      rw [hz, x0_val]
      rw [jl_val] at hi
      have hj : i <= (t + 1) * (N + N) + 1 := Nat.le_of_lt_succ hi
      have ⟨hX, hL⟩ := traj_gX F N (t + 1) C ((t + 1) * (N + N)) l w i hj
      refine And.intro hX (Nat.le_trans hL ?_)
      rw [qB_val]
      have ⟨fN, ft, fC, fl, fw⟩ := fields_le N t C l w
      generalize (inp N t C l w).length = L at fN ft fC fl fw ⊢
      have sq := le_sq L
      have hK : (t + 1) * (N + N) <= (L + 1) * (L + 1) :=
        Nat.mul_le_mul (Nat.le_trans ft (Nat.le_succ L)) (Nat.le_trans fN (Nat.le_succ L))
      exact bndX_mono (Nat.le_trans (Nat.le_trans (Nat.le_add_right N N) fN) sq) (Nat.le_trans ft sq)
        (Nat.le_trans fC sq) hK (Nat.le_trans fl sq) (Nat.le_trans fw sq))


theorem isX_loop (F : List Bool -> List Bool) (z : List Bool) (h : IsIn z) : IsXst (iterL (gX F) (jl z) (x0 z)) := by
  have ⟨N, t, C, l, w, hz⟩ := h
  rw [hz, x0_val]
  exact isX_it F N (t + 1) C ((t + 1) * (N + N)) l w _

set_option maxHeartbeats 0 in
theorem cf_loop (F : List Bool -> List Bool) (hF : Comp F) (cF : PE)
    (hFl : forall x : List Bool, (F x).length <= pe cF x.length) :
    CompF IsIn (fun z => pk 7 (iterL (gX F) (jl z) (x0 z))) :=
  cf_comp IsIn IsXst _ (pk 7) (cf_loopS F hF cF hFl) (cf_pkX 7 1 rfl) (fun z h => isX_loop F z h)


theorem loop_val (f : List Bool -> List Bool) (N t l : Nat) (w : List Bool) :
    pk 7 (iterL (gX (Found.Owf91.FG (Found.Owf110.kfG Found.Owf123.lgC) f))
        (jl (inp N t (Found.Owf256.Cc f N t) l w)) (x0 (inp N t (Found.Owf256.Cc f N t) l w))) =
      Found.Owf256.Gfin f N t l w := by
  have e := Found.Owf273.gfin_loop f N t l w
  unfold Found.Owf256.K0 at e
  rw [Found.Owf256.bl_mul] at e
  rw [jl_val, x0_val]
  exact e

end Found.Owf278

#print axioms Found.Owf278.xorL_tr
#print axioms Found.Owf278.p0_inp
#print axioms Found.Owf278.p1_inp
#print axioms Found.Owf278.p2_inp
#print axioms Found.Owf278.p3_inp
#print axioms Found.Owf278.p4_inp
#print axioms Found.Owf278.tupI
#print axioms Found.Owf278.cf_pkI
#print axioms Found.Owf278.x0_val
#print axioms Found.Owf278.cf_kz
#print axioms Found.Owf278.cf_x0
#print axioms Found.Owf278.len_inp
#print axioms Found.Owf278.bndX_mono
#print axioms Found.Owf278.qB_val
#print axioms Found.Owf278.le_sq
#print axioms Found.Owf278.fields_le
#print axioms Found.Owf278.jl_val
#print axioms Found.Owf278.cf_loopS
#print axioms Found.Owf278.isX_loop
#print axioms Found.Owf278.cf_loop
#print axioms Found.Owf278.loop_val
