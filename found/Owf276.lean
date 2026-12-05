/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 276. found/Owf276 -- one step of the candidate loop is computed (T332L, P5e
  computability).

  On the states IsXst (Owf272.xst with |acc| = l) the step gX F is a computed map when F is
  computed with a polynomial length bound (cf_gX): every field is a projection, the block length
  m1 C + (K0 + m2 K0) is built from unary products and concatenation (Owf274), the block and the
  rest come from take and drop (Owf275), the candidate output from the iterated padded family
  (Owf244.cf_GkFP with Owf246.cf_GCfPad), and the new accumulator from the XOR stage (Owf238).
    * IsXst, tup_enc, tupX, cf_pkX, pk_trX, pk_lenX, gval, cf_gX.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf275

namespace Found.Owf276

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf9 (Gk tl)
open Found.Owf19 (xorL)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf195 (tr_app)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_mono cf_ext)
open Found.Owf221 (sndF)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf227 (thr thr_val)
open Found.Owf238 (xorP QX xorP_val cf_xorP)
open Found.Owf243 (padT padT_len)
open Found.Owf244 (IsJ3P cf_GkFP)
open Found.Owf245 (pc GCf WfP)
open Found.Owf272 (xst pk gX p0_xst p1_xst p2_xst p3_xst p4_xst p5_xst p6_xst p7_xst p8_xst)
open Found.Owf274 (cf_cons2 cf_app2 cf_one cf_mul2)
open Found.Owf275 (cf_tk2 cf_dp2 cf_tl2)

def IsXst (z : List Bool) : Prop :=
  Exists fun N => Exists fun t1 => Exists fun m1 => Exists fun m2 => Exists fun C => Exists fun K0 =>
    Exists fun l => Exists fun acc => Exists fun rest => z = xst N t1 m1 m2 C K0 l acc rest /\ acc.length = l

theorem tup_enc (k : Nat) (a r : List Bool) (h : IsTupF k r) : IsTupF (k + 1) (enc a r) :=
  Exists.intro a (Exists.intro r (And.intro rfl h))

theorem tupX (z : List Bool) (h : IsXst z) : IsTupF 9 z := by
  have ⟨N, t1, m1, m2, C, K0, l, acc, rest, hz, _⟩ := h
  rw [hz]
  exact tup_enc 8 _ _ (tup_enc 7 _ _ (tup_enc 6 _ _ (tup_enc 5 _ _ (tup_enc 4 _ _ (tup_enc 3 _ _
    (tup_enc 2 _ _ (tup_enc 1 _ _ (tup_enc 0 _ _ True.intro))))))))

set_option maxHeartbeats 0 in
theorem cf_pkX (k d : Nat) (hkd : (k + 1) + d = 9) : CompF IsXst (pk k) :=
  cf_mono (IsTupF (k + 1)) IsXst (pk k) (cf_proj k) (fun z h => by
    have h9 := tupX z h
    rw [<- hkd] at h9
    exact Found.Owf227.tup_down d (k + 1) z h9)

/-- The unary fields read back as their lengths. -/
theorem pk_trX (z : List Bool) (h : IsXst z) :
    pk 0 z = tr (pk 0 z).length /\ pk 1 z = tr (pk 1 z).length /\ pk 2 z = tr (pk 2 z).length /\
    pk 3 z = tr (pk 3 z).length /\ pk 4 z = tr (pk 4 z).length /\ pk 5 z = tr (pk 5 z).length /\
    pk 6 z = tr (pk 6 z).length := by
  have ⟨N, t1, m1, m2, C, K0, l, acc, rest, hz, _⟩ := h
  rw [hz, p0_xst, p1_xst, p2_xst, p3_xst, p4_xst, p5_xst, p6_xst, tr_len, tr_len, tr_len, tr_len, tr_len,
    tr_len, tr_len]
  exact And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl (And.intro rfl rfl)))))

theorem pk_lenX (z : List Bool) (h : IsXst z) : (pk 7 z).length = (pk 6 z).length := by
  have ⟨N, t1, m1, m2, C, K0, l, acc, rest, hz, hl⟩ := h
  rw [hz, p7_xst, p6_xst, tr_len]
  exact hl

theorem gval (Gf : List Bool -> List Bool -> List Bool) (p a s : List Bool) :
    Gk (Gf (fE (enc p (enc a (enc s []))))) (sndF (enc p (enc a (enc s [])))).length
      (thr (enc p (enc a (enc s [])))) = Gk (Gf p) a.length s := by
  show Gk (Gf (fE (enc p (enc a (enc s []))))) (fE (sE (enc p (enc a (enc s []))))).length
      (thr (enc p (enc a (enc s [])))) = _
  rw [fE_enc, sE_enc, fE_enc, thr_val]

set_option maxHeartbeats 0 in
theorem cf_gX (F : List Bool -> List Bool) (hF : Comp F) (cF : PE)
    (hFl : forall x : List Bool, (F x).length <= pe cF x.length) : CompF IsXst (gX F) := by
  have c0 := cf_pkX 0 8 rfl
  have c1 := cf_pkX 1 7 rfl
  have c2 := cf_pkX 2 6 rfl
  have c3 := cf_pkX 3 5 rfl
  have c4 := cf_pkX 4 4 rfl
  have c5 := cf_pkX 5 3 rfl
  have c6 := cf_pkX 6 2 rfl
  have c7 := cf_pkX 7 1 rfl
  have c8 := cf_pkX 8 0 rfl
  -- unary products
  have cA : CompF IsXst (fun z => tr ((pk 2 z).length * (pk 4 z).length)) :=
    cf_mul2 IsXst (pk 4) (pk 2) c4 c2 (fun z => (pk 4 z).length) (fun z => (pk 2 z).length)
      (fun z h => (pk_trX z h).2.2.2.2.1) (fun z h => (pk_trX z h).2.2.1)
  have cB : CompF IsXst (fun z => tr ((pk 3 z).length * (pk 5 z).length)) :=
    cf_mul2 IsXst (pk 5) (pk 3) c5 c3 (fun z => (pk 5 z).length) (fun z => (pk 3 z).length)
      (fun z h => (pk_trX z h).2.2.2.2.2.1) (fun z h => (pk_trX z h).2.2.2.1)
  -- the block length
  have cX0 := cf_app2 IsXst _ _ cA (cf_app2 IsXst _ _ c5 cB)
  have cX : CompF IsXst (fun z => tr ((pk 2 z).length * (pk 4 z).length +
      ((pk 5 z).length + (pk 3 z).length * (pk 5 z).length))) := by
    refine cf_ext IsXst _ _ cX0 (fun z h => ?_)
    show tr ((pk 2 z).length * (pk 4 z).length + ((pk 5 z).length + (pk 3 z).length * (pk 5 z).length)) =
      tr ((pk 2 z).length * (pk 4 z).length) ++ (pk 5 z ++ tr ((pk 3 z).length * (pk 5 z).length))
    rw [<- tr_app, <- tr_app, <- (pk_trX z h).2.2.2.2.2.1]
  have hX : forall z, IsXst z -> tr ((pk 2 z).length * (pk 4 z).length +
      ((pk 5 z).length + (pk 3 z).length * (pk 5 z).length)) =
      tr ((pk 2 z).length * (pk 4 z).length + ((pk 5 z).length + (pk 3 z).length * (pk 5 z).length)) :=
    fun _ _ => rfl
  have cS := cf_tk2 IsXst _ (pk 8) cX c8 _ hX
  have cR := cf_dp2 IsXst _ (pk 8) cX c8 _ hX
  -- the parameter string
  have cP0 := cf_cons2 IsXst _ _ c0 (cf_cons2 IsXst _ _ c1 (cf_cons2 IsXst _ _ c2 (cf_cons2 IsXst _ _ c3
    (cf_cons2 IsXst _ _ cA (cf_cons2 IsXst _ _ c5 (Found.Owf222.cf_nil IsXst))))))
  have cP : CompF IsXst (fun z => pc (pk 0 z).length (pk 1 z).length (pk 2 z).length (pk 3 z).length
      ((pk 2 z).length * (pk 4 z).length) (pk 5 z).length) := by
    refine cf_ext IsXst _ _ cP0 (fun z h => ?_)
    have ⟨e0, e1, e2, e3, _, e5, _⟩ := pk_trX z h
    show enc (tr (pk 0 z).length) (enc (tr (pk 1 z).length) (enc (tr (pk 2 z).length) (enc (tr (pk 3 z).length)
      (enc (tr ((pk 2 z).length * (pk 4 z).length)) (enc (tr (pk 5 z).length) []))))) =
      enc (pk 0 z) (enc (pk 1 z) (enc (pk 2 z) (enc (pk 3 z)
      (enc (tr ((pk 2 z).length * (pk 4 z).length)) (enc (pk 5 z) [])))))
    rw [<- e0, <- e1, <- e2, <- e3, <- e5]
  -- the candidate output
  have cJ := cf_cons2 IsXst _ _ cP (cf_cons2 IsXst _ _ c6 (cf_cons2 IsXst _ _ cS (Found.Owf222.cf_nil IsXst)))
  have cG := cf_GkFP WfP (padT (GCf F)) (Found.Owf246.cf_GCfPad F hF cF hFl) (padT_len (GCf F))
  have cO0 := cf_comp IsXst (IsJ3P WfP) _ _ cJ cG (fun z h =>
    Exists.intro _ (Exists.intro (pk 6 z).length (Exists.intro _ (And.intro
      (congrArg (fun q => enc _ (enc q (enc _ []))) (pk_trX z h).2.2.2.2.2.2)
      (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))))))))))
  have cO : CompF IsXst (fun z => Gk (padT (GCf F) (pc (pk 0 z).length (pk 1 z).length (pk 2 z).length
      (pk 3 z).length ((pk 2 z).length * (pk 4 z).length) (pk 5 z).length)) (pk 6 z).length
      (tk ((pk 2 z).length * (pk 4 z).length + ((pk 5 z).length + (pk 3 z).length * (pk 5 z).length)) (pk 8 z))) :=
    cf_ext IsXst _ _ cO0 (fun z _ => (gval (padT (GCf F)) _ _ _).symm)
  -- the new accumulator
  have cY0 := cf_comp IsXst QX _ xorP (cf_cons2 IsXst _ _ c7 (cf_cons2 IsXst _ _ cO (Found.Owf222.cf_nil IsXst)))
    cf_xorP (fun z h => Exists.intro _ (Exists.intro _ (And.intro rfl
      ((pk_lenX z h).trans (Found.Owf11.Gk_len _ _ _).symm))))
  have cY : CompF IsXst (fun z => xorL (Gk (padT (GCf F) (pc (pk 0 z).length (pk 1 z).length (pk 2 z).length
      (pk 3 z).length ((pk 2 z).length * (pk 4 z).length) (pk 5 z).length)) (pk 6 z).length
      (tk ((pk 2 z).length * (pk 4 z).length + ((pk 5 z).length + (pk 3 z).length * (pk 5 z).length)) (pk 8 z)))
      (pk 7 z)) :=
    cf_ext IsXst _ _ cY0 (fun z h => (xorP_val _ _ ((pk_lenX z h).trans (Found.Owf11.Gk_len _ _ _).symm)).symm)
  -- the counters
  have cM1 := cf_tl2 IsXst (pk 2) c2
  have cM2 : CompF IsXst (fun z => true :: pk 3 z) :=
    cf_ext IsXst _ _ (cf_app2 IsXst _ _ (cf_one IsXst) c3) (fun _ _ => rfl)
  -- the new state
  have cT := cf_cons2 IsXst _ _ c0 (cf_cons2 IsXst _ _ c1 (cf_cons2 IsXst _ _ cM1 (cf_cons2 IsXst _ _ cM2
    (cf_cons2 IsXst _ _ c4 (cf_cons2 IsXst _ _ c5 (cf_cons2 IsXst _ _ c6 (cf_cons2 IsXst _ _ cY
    (cf_cons2 IsXst _ _ cR (Found.Owf222.cf_nil IsXst)))))))))
  exact cf_ext IsXst _ _ cT (fun _ _ => rfl)

end Found.Owf276

#print axioms Found.Owf276.tup_enc
#print axioms Found.Owf276.tupX
#print axioms Found.Owf276.cf_pkX
#print axioms Found.Owf276.pk_trX
#print axioms Found.Owf276.pk_lenX
#print axioms Found.Owf276.gval
#print axioms Found.Owf276.cf_gX
