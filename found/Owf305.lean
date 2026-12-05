/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 305. found/Owf305 -- the binary value in unary, computed (T332L, Liu--Pass
  backward, 14).

  The state vst r v W = enc r (enc (1^v) (enc (1^W) [])) reads the bits r from the front; one
  step adds W to v when the first bit is 1 (Owf304.cf_popc of the first bit), doubles W and
  drops the bit.  On inputs enc q (1^(2^|q|)) every state has length O(|z|):
    * bitv, vstep, cf_vstep, vstep_cons: the step;
    * it_val: |q| steps from vst q v W give vst [] (v + W val q) (W 2^|q|);
    * VInv, vinv_step, vinv_all: the states along the way;
    * cf_val: enc q (1^(2^|q|)) |-> 1^(val q) is computed.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf304

namespace Found.Owf305

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf9 (tl)
open Found.Owf37 (tk)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf195 (tr_app)
open Found.Owf215 (iterL)
open Found.Owf219 (fE sE fE_enc sE_enc CompF IsE cf_fst cf_comp cf_mono cf_ext)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2 cf_one cf_mul2)
open Found.Owf275 (cf_tk2 cf_tl2)
open Found.Owf295 (val)
open Found.Owf304 (popc cf_popc)

def bitv : Bool -> Nat
  | false => 0
  | true => 1

def vst (r : List Bool) (v W : Nat) : List Bool := enc r (enc (tr v) (enc (tr W) []))

def IsV (z : List Bool) : Prop := Exists fun r => Exists fun v => Exists fun W => z = vst r v W

theorem p0_v (r : List Bool) (v W : Nat) : pk 0 (vst r v W) = r := by
  show fE (vst r v W) = _
  unfold vst
  rw [fE_enc]

theorem p1_v (r : List Bool) (v W : Nat) : pk 1 (vst r v W) = tr v := by
  show fE (sE (vst r v W)) = _
  unfold vst
  rw [sE_enc, fE_enc]

theorem p2_v (r : List Bool) (v W : Nat) : pk 2 (vst r v W) = tr W := by
  show fE (sE (sE (vst r v W))) = _
  unfold vst
  rw [sE_enc, sE_enc, fE_enc]

theorem cf_pkV (k d : Nat) (hkd : (k + 1) + d = 3) : CompF IsV (pk k) :=
  cf_mono (IsTupF (k + 1)) IsV (pk k) (cf_proj k) (fun z h => by
    have ⟨r, v, W, hz⟩ := h
    have h3 : IsTupF 3 z := by
      rw [hz]
      exact Found.Owf276.tup_enc 2 _ _ (Found.Owf276.tup_enc 1 _ _ (Found.Owf276.tup_enc 0 _ _ True.intro))
    rw [<- hkd] at h3
    exact Found.Owf227.tup_down d (k + 1) z h3)

def hB (z : List Bool) : List Bool := tr (popc (tk 1 (pk 0 z)))

def vstep (z : List Bool) : List Bool :=
  enc (tl (pk 0 z)) (enc (pk 1 z ++ tr ((hB z).length * (pk 2 z).length)) (enc (pk 2 z ++ pk 2 z) []))

set_option maxHeartbeats 0 in
theorem cf_vstep : CompF IsV vstep := by
  have c0 := cf_pkV 0 2 rfl
  have c1 := cf_pkV 1 1 rfl
  have c2 := cf_pkV 2 0 rfl
  have cH : CompF IsV hB :=
    cf_comp IsV (fun _ => True) _ (fun y => tr (popc y))
      (cf_tk2 IsV (fun _ => tr 1) (pk 0) (cf_one IsV) c0 (fun _ => 1) (fun _ _ => rfl)) (cf_popc _) (fun _ _ => True.intro)
  have hP : forall z, IsV z -> pk 2 z = tr (pk 2 z).length := by
    intro z hz
    have ⟨r, v, W, e⟩ := hz
    rw [e, p2_v, tr_len]
  have hH : forall z, IsV z -> hB z = tr (hB z).length := fun z _ => by
    show tr (popc (tk 1 (pk 0 z))) = tr (tr (popc (tk 1 (pk 0 z)))).length
    rw [tr_len]
  have cM := cf_mul2 IsV (pk 2) hB c2 cH (fun z => (pk 2 z).length) (fun z => (hB z).length) hP hH
  exact cf_cons2 IsV _ _ (cf_tl2 IsV _ c0) (cf_cons2 IsV _ _ (cf_app2 IsV _ _ c1 cM)
    (cf_cons2 IsV _ _ (cf_app2 IsV _ _ c2 c2) (Found.Owf222.cf_nil IsV)))

theorem vstep_cons (b : Bool) (r : List Bool) (v W : Nat) :
    vstep (vst (b :: r) v W) = vst r (v + bitv b * W) (W + W) := by
  unfold vstep
  rw [p0_v, p1_v, p2_v, tr_len, tr_app, tr_app]
  have e : (hB (vst (b :: r) v W)).length = bitv b := by
    unfold hB
    rw [p0_v, tr_len]
    cases b <;> cases r <;> rfl
  rw [e]
  rfl

theorem it_val : forall (q : List Bool) (v W : Nat),
    iterL vstep q.length (vst q v W) = vst [] (v + W * val q) (W * pow2 q.length)
  | [], v, W => by
    show vst [] v W = vst [] (v + W * 0) (W * 1)
    rw [Nat.mul_one]
    rfl
  | b :: q, v, W => by
    show iterL vstep q.length (vstep (vst (b :: q) v W)) = _
    rw [vstep_cons, it_val q]
    have e2 : (W + W) * pow2 q.length = W * pow2 (q.length + 1) := by
      show (W + W) * pow2 q.length = W * (pow2 q.length + pow2 q.length)
      generalize pow2 q.length = X
      lib_nat
    rw [e2]
    cases b with
    | false =>
      have e1 : v + bitv false * W + (W + W) * val q = v + W * val (false :: q) := by
        show v + 0 * W + (W + W) * val q = v + W * (val q + val q)
        rw [Found.Pnp97.zero_mul']
        generalize val q = X
        lib_nat
      rw [e1]
      try rfl
    | true =>
      have e1 : v + bitv true * W + (W + W) * val q = v + W * val (true :: q) := by
        show v + 1 * W + (W + W) * val q = v + W * (val q + val q + 1)
        rw [Found.Pnp115.one_mul']
        generalize val q = X
        lib_nat
      rw [e1]
      try rfl

/-! ## The states along the way -/

def VInv (q : List Bool) (i : Nat) (z : List Bool) : Prop :=
  Exists fun r => Exists fun v => z = vst r v (pow2 i) /\ r.length + i = q.length /\ v + 1 <= pow2 i

theorem vinv_step (q : List Bool) (i : Nat) (z : List Bool) (h : VInv q i z) (hi : i + 1 <= q.length) :
    VInv q (i + 1) (vstep z) := by
  have ⟨r, v, hz, hl, hv⟩ := h
  rw [hz]
  cases r with
  | nil =>
    have h' : i + 1 <= i := by
      have a : 0 + i = q.length := hl
      rw [Nat.zero_add] at a
      rw [<- a] at hi
      exact hi
    exact False.elim (Found.Owf293.not_succ_le i h')
  | cons b r =>
    rw [vstep_cons]
    refine Exists.intro r (Exists.intro (v + bitv b * pow2 i) (And.intro rfl (And.intro ?_ ?_)))
    · rw [<- hl]
      exact (Found.Owf255.add_succ_r r.length i).symm
    · show v + bitv b * pow2 i + 1 <= pow2 i + pow2 i
      have hb : bitv b * pow2 i <= pow2 i := by
        cases b with
        | false => exact Nat.le_trans (Nat.le_of_eq (Found.Pnp97.zero_mul' _)) (Nat.zero_le _)
        | true => exact Nat.le_of_eq (Found.Pnp115.one_mul' _)
      have a := Nat.add_le_add hv hb
      refine Nat.le_trans (Nat.le_of_eq ?_) a
      generalize bitv b * pow2 i = Y
      lib_nat

theorem vinv_all (q : List Bool) : forall i, i <= q.length -> VInv q i (iterL vstep i (vst q 0 1))
  | 0, _ => Exists.intro q (Exists.intro 0 (And.intro rfl (And.intro rfl (Nat.le_refl 1))))
  | i + 1, h => by
    rw [Found.Owf272.iterL_snoc]
    exact vinv_step q i _ (vinv_all q i (Nat.le_trans (Nat.le_succ i) h)) h

theorem vst_len (r : List Bool) (v W : Nat) :
    (vst r v W).length = (r.length + r.length + 2) + ((v + v + 2) + ((W + W + 2) + 0)) := by
  unfold vst
  rw [enc_len, enc_len, enc_len, tr_len, tr_len]
  try rfl

/-! ## The computation -/

def IsQ (z : List Bool) : Prop := Exists fun q => z = enc q (tr (pow2 q.length))

def valB : PE := .add (.mul (.c 6) .x) (.c 6)

set_option maxHeartbeats 0 in
theorem cf_val : CompF IsQ (fun z => tr (val (fE z))) := by
  have cF : CompF IsQ fE := cf_mono IsE IsQ fE cf_fst (fun z h => by
    have ⟨q, hz⟩ := h
    exact Exists.intro q (Exists.intro _ hz))
  have cx0 : CompF IsQ (fun z => vst (fE z) 0 1) :=
    cf_cons2 IsQ _ _ cF (cf_cons2 IsQ _ _ (Found.Owf222.cf_nil IsQ)
      (cf_cons2 IsQ _ _ (cf_one IsQ) (Found.Owf222.cf_nil IsQ)))
  have cJ : CompF IsQ (fun z => tr (fE z).length) :=
    cf_comp IsQ (fun _ => True) fE (fun y => tr y.length) cF (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  have c := Found.Owf229.cf_iterG IsQ IsV vstep (fun z => vst (fE z) 0 1) (fun z => tr (fE z).length)
    (fun z => (fE z).length) cf_vstep cx0 cJ (fun _ _ => rfl) valB
    (fun z hz i hi => by
      have ⟨q, e⟩ := hz
      have hq : fE z = q := by rw [e, fE_enc]
      rw [hq]
      rw [hq] at hi
      have ⟨r, v, hs, hl, hv⟩ := vinv_all q i (Nat.le_of_succ_le hi)
      rw [hs]
      refine And.intro (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))) ?_
      rw [vst_len]
      have hzl : z.length = q.length + q.length + 2 + pow2 q.length := by
        rw [e, enc_len, tr_len]
      have hr : r.length <= q.length := Nat.le_trans (Nat.le_add_right _ i) (Nat.le_of_eq hl)
      have hpi : pow2 i <= pow2 q.length := Found.Owf5.pow2_mono _ _ (Nat.le_of_succ_le hi)
      have hvq : v <= pow2 q.length := Nat.le_trans (Nat.le_of_succ_le hv) hpi
      show _ <= 6 * z.length + 6
      rw [hzl]
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hr hr) 2)
        (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hvq hvq) 2)
          (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hpi hpi) 2) 0))) ?_
      generalize q.length = A
      generalize pow2 A = P
      refine Nat.le.intro (k := 10 * A + 2 * P + 12) ?_
      lib_nat)
  have c2 : CompF IsQ (fun z => pk 1 (iterL vstep (fE z).length (vst (fE z) 0 1))) :=
    cf_comp IsQ IsV _ (pk 1) c (cf_pkV 1 1 rfl) (fun z hz => by
      have ⟨q, e⟩ := hz
      have hq : fE z = q := by rw [e, fE_enc]
      show IsV (iterL vstep (fE z).length (vst (fE z) 0 1))
      rw [hq, it_val]
      exact Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
  refine cf_ext IsQ _ _ c2 (fun z _ => ?_)
  show tr (val (fE z)) = pk 1 (iterL vstep (fE z).length (vst (fE z) 0 1))
  rw [it_val, p1_v, Nat.zero_add, Found.Pnp115.one_mul']

end Found.Owf305

#print axioms Found.Owf305.bitv
#print axioms Found.Owf305.p0_v
#print axioms Found.Owf305.p1_v
#print axioms Found.Owf305.p2_v
#print axioms Found.Owf305.cf_pkV
#print axioms Found.Owf305.cf_vstep
#print axioms Found.Owf305.vstep_cons
#print axioms Found.Owf305.it_val
#print axioms Found.Owf305.vinv_step
#print axioms Found.Owf305.vinv_all
#print axioms Found.Owf305.vst_len
#print axioms Found.Owf305.cf_val
