/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 306. found/Owf306 -- the marked decoder output, computed (T332L, Liu--Pass
  backward, 15).

  For an instruction list I and a clock polynomial Q the map enc (1^m) d |-> mark (o) with
  o = optL (resRM I (pe Q m) (enc d (1^m))) is computed: the stages build
  enc (1^m) (enc d (enc [] [])), run EvalO Q I (Owf301.evo_RI), project o and keep it exactly
  when its first bit is 1 (tk (h |o|) o with h = popc of the first bit).
    * F3, cf_F3: EvalO as a computed map on its input shape;
    * mark_tk: mark o = tk (popc (tk 1 o) * |o|) o;
    * decOut, cf_decOut; dec_some: the match on Rdec is decOut.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf305

namespace Found.Owf306

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf4 (resRM)
open Found.Owf37 (tk)
open Found.Owf147 (tr_len)
open Found.Owf170 (optL)
open Found.Owf187 (CompR)
open Found.Owf188 (compR_mono)
open Found.Owf219 (fE sE fE_enc sE_enc CompF IsE cf_fst cf_drop cf_comp cf_mono cf_ext)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_mul2)
open Found.Owf275 (cf_tk2)
open Found.Owf301 (Rdec mark R3 evo_RI)
open Found.Owf304 (popc cf_popc)

def IsPre (z : List Bool) : Prop :=
  Exists fun n => Exists fun u => Exists fun u' => Exists fun p => z = enc (tr n) (enc u (enc u' p))

def F3 (I : List Ins) (Q : PE) (z : List Bool) : List Bool :=
  enc (fE z) (enc (fE (sE (sE z))) (enc (optL (resRM I (pe Q (fE z).length) (enc (fE (sE z)) (fE z))))
    (sE (sE (sE z)))))

theorem cf_F3 (I : List Ins) (Q : PE) : CompF IsPre (F3 I Q) :=
  compR_mono _ _ (evo_RI I Q) (fun z y h => by
    have ⟨⟨n, u, u', p, hz⟩, hy⟩ := h
    refine Exists.intro n (Exists.intro u (Exists.intro u' (Exists.intro p (And.intro hz ?_))))
    rw [hy, hz]
    unfold F3
    repeat (first | rw [fE_enc] | rw [sE_enc])
    rw [tr_len])

def pre (z : List Bool) : List Bool := enc (fE z) (enc (sE z) (enc [] []))

def IsM (z : List Bool) : Prop := Exists fun m => Exists fun d => z = enc (tr m) d

theorem cf_pre : CompF IsM pre := by
  have cF : CompF IsM fE := cf_mono IsE IsM fE cf_fst (fun z h => by
    have ⟨m, d, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ hz))
  have cS : CompF IsM sE := cf_mono IsE IsM sE cf_drop (fun z h => by
    have ⟨m, d, hz⟩ := h
    exact Exists.intro _ (Exists.intro _ hz))
  exact cf_cons2 IsM _ _ cF (cf_cons2 IsM _ _ cS (cf_cons2 IsM _ _ (Found.Owf222.cf_nil IsM) (Found.Owf222.cf_nil IsM)))

def oOf (I : List Ins) (Q : PE) (z : List Bool) : List Bool := optL (resRM I (pe Q (fE z).length) (enc (sE z) (fE z)))

theorem pre_F3 (I : List Ins) (Q : PE) (z : List Bool) (h : IsM z) :
    pk 2 (F3 I Q (pre z)) = oOf I Q z := by
  have ⟨m, d, hz⟩ := h
  rw [hz]
  show fE (sE (sE (F3 I Q (pre (enc (tr m) d))))) = _
  unfold F3 pre oOf
  repeat (first | rw [fE_enc] | rw [sE_enc])
  try rfl

theorem tup3_F3 (I : List Ins) (Q : PE) (z : List Bool) : IsTupF 3 (F3 I Q z) :=
  Found.Owf276.tup_enc 2 _ _ (Found.Owf276.tup_enc 1 _ _ (Found.Owf276.tup_enc 0 _ _ True.intro))

set_option maxHeartbeats 0 in
theorem cf_oOf (I : List Ins) (Q : PE) : CompF IsM (oOf I Q) := by
  have c1 : CompF IsM (fun z => F3 I Q (pre z)) := cf_comp IsM IsPre pre (F3 I Q) cf_pre (cf_F3 I Q) (fun z h => by
    have ⟨m, d, hz⟩ := h
    rw [hz]
    unfold pre
    rw [fE_enc, sE_enc]
    exact Exists.intro m (Exists.intro d (Exists.intro [] (Exists.intro [] rfl))))
  have c2 : CompF IsM (fun z => pk 2 (F3 I Q (pre z))) :=
    cf_comp IsM (IsTupF 3) _ (pk 2) c1 (cf_proj 2) (fun z _ => tup3_F3 I Q (pre z))
  exact cf_ext IsM _ _ c2 (fun z h => (pre_F3 I Q z h).symm)

theorem mark_tk : forall o : List Bool, mark o = tk (popc (tk 1 o) * o.length) o
  | [] => rfl
  | false :: x => by
    have e : popc (tk 1 (false :: x)) = 0 := by cases x <;> rfl
    show [] = _
    rw [e, Found.Pnp97.zero_mul']
    rfl
  | true :: x => by
    have e : popc (tk 1 (true :: x)) = 1 := by cases x <;> rfl
    show true :: x = _
    rw [e, Found.Pnp115.one_mul']
    exact (Found.Owf41.tk_app (true :: x) []).symm.trans (congrArg (tk (x.length + 1)) (Found.Owf125.app_nil' _))

def decOut (I : List Ins) (Q : PE) (z : List Bool) : List Bool := mark (oOf I Q z)

set_option maxHeartbeats 0 in
theorem cf_decOut (I : List Ins) (Q : PE) : CompF IsM (decOut I Q) := by
  have cO := cf_oOf I Q
  have cH : CompF IsM (fun z => tr (popc (tk 1 (oOf I Q z)))) :=
    cf_comp IsM (fun _ => True) _ (fun y => tr (popc y))
      (cf_tk2 IsM (fun _ => tr 1) (oOf I Q) (Found.Owf274.cf_one IsM) cO (fun _ => 1) (fun _ _ => rfl))
      (cf_popc _) (fun _ _ => True.intro)
  have cL : CompF IsM (fun z => tr (oOf I Q z).length) :=
    cf_comp IsM (fun _ => True) _ (fun y => tr y.length) cO (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  have cM := cf_mul2 IsM _ _ cL cH (fun z => (oOf I Q z).length) (fun z => popc (tk 1 (oOf I Q z)))
    (fun _ _ => rfl) (fun _ _ => rfl)
  have cT := cf_tk2 IsM _ (oOf I Q) cM cO (fun z => popc (tk 1 (oOf I Q z)) * (oOf I Q z).length) (fun _ _ => rfl)
  exact cf_ext IsM _ _ cT (fun z _ => mark_tk (oOf I Q z))

theorem dec_some (I : List Ins) (Q : PE) (m : Nat) (d : List Bool) :
    (match Rdec I Q m d with | none => [] | some x => true :: x) = decOut I Q (enc (tr m) d) := by
  unfold decOut oOf Rdec
  rw [fE_enc, sE_enc, tr_len]
  cases optL (resRM I (pe Q m) (enc d (tr m))) with
  | nil => rfl
  | cons b x =>
    cases b with
    | false => rfl
    | true => rfl

end Found.Owf306

#print axioms Found.Owf306.cf_F3
#print axioms Found.Owf306.cf_pre
#print axioms Found.Owf306.pre_F3
#print axioms Found.Owf306.tup3_F3
#print axioms Found.Owf306.cf_oOf
#print axioms Found.Owf306.mark_tk
#print axioms Found.Owf306.cf_decOut
#print axioms Found.Owf306.dec_some
