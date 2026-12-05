/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 227. found/Owf227 -- the candidate generator is computed (T332L, the general
  generator, P5b 13).

  On the tuple gcI = <1^n, 1^t1, 1^m1, 1^m2, 1^A, 1^B, s> the stages split s at A and the rest
  at B (W the middle part), compute Gt (gR F n) (n + n) t1 W (Owf225), the two block XORs
  rT m1 (..) (tk A s) and rT m2 W (dp B ..) (Owf224) and append (gcO).  With A, B, t1 the
  values used by the candidate generator GC (Owf121) and |s| >= A + B, gcO is GC (gc_eq).
    * gcI, gcO, cf_gc: CompF of the tuple to gcO;
    * gc_eq: gcO = GC on long enough seeds.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf226

namespace Found.Owf227

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp len_tk len_dp)
open Found.Owf20 (rT)
open Found.Owf83 (bl)
open Found.Owf94 (Gt)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_pair cf_mono cf_ext IsE cf_fst IsE2 cf_app IsSp cf_split)
open Found.Owf221 (IsE3 cf_third sndF appF splitF)
open Found.Owf222 (IsP cf_cons cf_nil)
open Found.Owf223 (IsGt gtF)
open Found.Owf224 (IsRT cf_rT)
open Found.Owf225 (gR cf_GtR gt_eq)
open Found.Owf226 (IsTupF cf_proj)

def gcI (n t1 m1 m2 A B : Nat) (s : List Bool) : List Bool :=
  enc (tr n) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr A) (enc (tr B) (enc s []))))))

def gcO (F : List Bool -> List Bool) (n t1 m1 m2 A B : Nat) (s : List Bool) : List Bool :=
  (tk A s ++ rT m1 (Gt (gR F n) (n + n) t1 (tk B (dp A s))) (tk A s)) ++
    (dp B (dp A s) ++ rT m2 (tk B (dp A s)) (dp B (dp A s)))

def IsGC (z : List Bool) : Prop :=
  Exists fun n => Exists fun t1 => Exists fun m1 => Exists fun m2 => Exists fun A => Exists fun B => Exists fun s =>
    z = gcI n t1 m1 m2 A B s

def p0 (z : List Bool) : List Bool := fE z
def p1 (z : List Bool) : List Bool := fE (sE z)
def p2 (z : List Bool) : List Bool := fE (sE (sE z))
def p3 (z : List Bool) : List Bool := fE (sE (sE (sE z)))
def p4 (z : List Bool) : List Bool := fE (sE (sE (sE (sE z))))
def p5 (z : List Bool) : List Bool := fE (sE (sE (sE (sE (sE z)))))
def p6 (z : List Bool) : List Bool := fE (sE (sE (sE (sE (sE (sE z))))))
def thr (w : List Bool) : List Bool := fE (sE (sE w))
def cA (z : List Bool) : List Bool := splitF (enc (p4 z) (enc (p6 z) []))
def sA (z : List Bool) : List Bool := fE (cA z)
def rA (z : List Bool) : List Bool := thr (cA z)
def cB (z : List Bool) : List Bool := splitF (enc (p5 z) (enc (rA z) []))
def wW (z : List Bool) : List Bool := fE (cB z)
def s2 (z : List Bool) : List Bool := thr (cB z)
def consF (w : List Bool) : List Bool := enc (fE w) (fE (sE w))
def gIn (z : List Bool) : List Bool := consF (enc (p0 z) (enc (enc (p1 z) (enc (wW z) [])) []))
def gO (F : List Bool -> List Bool) (z : List Bool) : List Bool := gtF (gR F) (gIn z)
def x1In (F : List Bool -> List Bool) (z : List Bool) : List Bool :=
  consF (enc (p2 z) (enc (enc (gO F z) (enc (sA z) [])) []))
def x1 (F : List Bool -> List Bool) (z : List Bool) : List Bool :=
  rT (fE (x1In F z)).length (fE (sE (x1In F z))) (fE (sE (sE (x1In F z))))
def x2In (z : List Bool) : List Bool := consF (enc (p3 z) (enc (enc (wW z) (enc (s2 z) [])) []))
def x2 (z : List Bool) : List Bool := rT (fE (x2In z)).length (fE (sE (x2In z))) (fE (sE (sE (x2In z))))
def lft (F : List Bool -> List Bool) (z : List Bool) : List Bool := appF (enc (sA z) (enc (x1 F z) []))
def rgt (z : List Bool) : List Bool := appF (enc (s2 z) (enc (x2 z) []))
def gcF (F : List Bool -> List Bool) (z : List Bool) : List Bool := appF (enc (lft F z) (enc (rgt z) []))

theorem tup7 (z : List Bool) (h : IsGC z) : IsTupF 7 z := by
  have ⟨n, t1, m1, m2, A, B, s, hz⟩ := h
  rw [hz]
  exact Exists.intro _ (Exists.intro _ (And.intro rfl (Exists.intro _ (Exists.intro _ (And.intro rfl
    (Exists.intro _ (Exists.intro _ (And.intro rfl (Exists.intro _ (Exists.intro _ (And.intro rfl
    (Exists.intro _ (Exists.intro _ (And.intro rfl (Exists.intro _ (Exists.intro _ (And.intro rfl
    (Exists.intro _ (Exists.intro _ (And.intro rfl True.intro))))))))))))))))))))

theorem tup_down : forall (d k : Nat) (z : List Bool), IsTupF (k + d) z -> IsTupF k z
  | 0, _, _, h => h
  | d + 1, k, z, h => tup_down d k z (Found.Owf226.tup_mono (k + d) z h)

set_option maxHeartbeats 0 in
theorem cf_gcF (F : List Bool -> List Bool) (hF : Comp F) (cF : PE)
    (hFl : forall x : List Bool, (F x).length <= pe cF x.length) : CompF IsGC (gcF F) := by
  have pj : forall k d, (forall z, IsGC z -> IsTupF ((k + 1) + d) z) -> CompF IsGC (fun z => fE (Found.Owf226.sEk k z)) :=
    fun k d hk => cf_mono (IsTupF (k + 1)) IsGC _ (cf_proj k) (fun z h => tup_down d (k + 1) z (hk z h))
  have c0 : CompF IsGC p0 := pj 0 6 tup7
  have c1 : CompF IsGC p1 := pj 1 5 tup7
  have c2 : CompF IsGC p2 := pj 2 4 tup7
  have c3 : CompF IsGC p3 := pj 3 3 tup7
  have c4 : CompF IsGC p4 := pj 4 2 tup7
  have c5 : CompF IsGC p5 := pj 5 1 tup7
  have c6 : CompF IsGC p6 := pj 6 0 tup7
  have u4 : forall z, IsGC z -> Exists fun a => p4 z = tr a := fun z h => by
    have ⟨n, t1, m1, m2, A, B, s, hz⟩ := h
    refine Exists.intro A ?_
    rw [hz]
    show fE (sE (sE (sE (sE (gcI n t1 m1 m2 A B s))))) = _
    show fE (sE (sE (sE (sE (enc (tr n) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr A) (enc (tr B) (enc s []))))))))))) = _
    rw [sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]
  have u5 : forall z, IsGC z -> Exists fun a => p5 z = tr a := fun z h => by
    have ⟨n, t1, m1, m2, A, B, s, hz⟩ := h
    refine Exists.intro B ?_
    rw [hz]
    show fE (sE (sE (sE (sE (sE (enc (tr n) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr A) (enc (tr B) (enc s [])))))))))))) = _
    rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]
  have sp : forall (P : List Bool -> Prop) (a b : List Bool -> List Bool), CompF P a -> CompF P b ->
      (forall z, P z -> Exists fun k => a z = tr k) -> CompF P (fun z => splitF (enc (a z) (enc (b z) []))) :=
    fun P a b ca cb ha => cf_comp P IsSp (fun z => enc (a z) (enc (b z) [])) splitF (cf_pair P a b ca cb) cf_split
      (fun z h => by
        have ⟨k, hk⟩ := ha z h
        show Exists fun n => Exists fun w => enc (a z) (enc (b z) []) = enc (tr n) (enc w [])
        rw [hk]
        exact Exists.intro k (Exists.intro _ rfl))
  have fst3 : forall (P : List Bool -> Prop) (a : List Bool -> List Bool), CompF P a -> (forall z, IsE (a z)) ->
      CompF P (fun z => fE (a z)) := fun P a ca h => cf_comp P IsE a fE ca cf_fst (fun z _ => h z)
  have thr3 : forall (P : List Bool -> Prop) (a : List Bool -> List Bool), CompF P a -> (forall z, IsE3 (a z)) ->
      CompF P (fun z => thr (a z)) := fun P a ca h => cf_comp P IsE3 a _ ca cf_third (fun z _ => h z)
  have isE_sp : forall w, IsE (splitF w) := fun w => Exists.intro _ (Exists.intro _ rfl)
  have isE3_sp : forall w, IsE3 (splitF w) :=
    fun w => Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  have ccA : CompF IsGC cA := sp IsGC p4 p6 c4 c6 u4
  have csA : CompF IsGC sA := fst3 IsGC cA ccA (fun z => isE_sp _)
  have crA : CompF IsGC rA := thr3 IsGC cA ccA (fun z => isE3_sp _)
  have ccB : CompF IsGC cB := sp IsGC p5 rA c5 crA u5
  have cW : CompF IsGC wW := fst3 IsGC cB ccB (fun z => isE_sp _)
  have cs2 : CompF IsGC s2 := thr3 IsGC cB ccB (fun z => isE3_sp _)
  have cons3 : forall (P : List Bool -> Prop) (a b c : List Bool -> List Bool), CompF P a -> CompF P b -> CompF P c ->
      CompF P (fun z => consF (enc (a z) (enc (enc (b z) (enc (c z) [])) []))) :=
    fun P a b c ca cb cc => cf_comp P IsP _ consF (cf_pair P a _ ca (cf_pair P b c cb cc)) cf_cons
      (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have cgIn : CompF IsGC gIn := cons3 IsGC p0 p1 wW c0 c1 cW
  have pgIn : forall z, IsGC z -> IsGt (gIn z) := fun z h => by
    have ⟨n, t1, m1, m2, A, B, s, hz⟩ := h
    have e0 : p0 z = tr n := by
      rw [hz]
      exact fE_enc _ _
    have e1 : p1 z = tr t1 := by
      rw [hz]
      show fE (sE (enc (tr n) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr A) (enc (tr B) (enc s [])))))))) = _
      rw [sE_enc, fE_enc]
    refine Exists.intro n (Exists.intro t1 (Exists.intro (wW z) ?_))
    show enc (fE (enc (p0 z) (enc (enc (p1 z) (enc (wW z) [])) []))) (fE (sE (enc (p0 z) (enc (enc (p1 z) (enc (wW z) [])) [])))) = _
    rw [fE_enc, sE_enc, fE_enc, e0, e1]
  have cgO : CompF IsGC (gO F) := cf_comp IsGC IsGt gIn _ cgIn (cf_GtR F hF cF hFl) pgIn
  have isRT_c : forall (a b c : List Bool), (Exists fun k => a = tr k) -> IsRT (consF (enc a (enc (enc b (enc c [])) []))) :=
    fun a b c h => by
      have ⟨k, hk⟩ := h
      refine Exists.intro k (Exists.intro b (Exists.intro c ?_))
      show enc (fE (enc a (enc (enc b (enc c [])) []))) (fE (sE (enc a (enc (enc b (enc c [])) [])))) = _
      rw [fE_enc, sE_enc, fE_enc, hk]
  have u2 : forall z, IsGC z -> Exists fun a => p2 z = tr a := fun z h => by
    have ⟨n, t1, m1, m2, A, B, s, hz⟩ := h
    refine Exists.intro m1 ?_
    rw [hz]
    show fE (sE (sE (enc (tr n) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr A) (enc (tr B) (enc s []))))))))) = _
    rw [sE_enc, sE_enc, fE_enc]
  have u3 : forall z, IsGC z -> Exists fun a => p3 z = tr a := fun z h => by
    have ⟨n, t1, m1, m2, A, B, s, hz⟩ := h
    refine Exists.intro m2 ?_
    rw [hz]
    show fE (sE (sE (sE (enc (tr n) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr A) (enc (tr B) (enc s [])))))))))) = _
    rw [sE_enc, sE_enc, sE_enc, fE_enc]
  have cx1 : CompF IsGC (x1 F) := cf_comp IsGC IsRT (x1In F) _ (cons3 IsGC p2 (gO F) sA c2 cgO csA) cf_rT
    (fun z h => isRT_c _ _ _ (u2 z h))
  have cx2 : CompF IsGC x2 := cf_comp IsGC IsRT x2In _ (cons3 IsGC p3 wW s2 c3 cW cs2) cf_rT
    (fun z h => isRT_c _ _ _ (u3 z h))
  have app2 : forall (P : List Bool -> Prop) (a b : List Bool -> List Bool), CompF P a -> CompF P b ->
      CompF P (fun z => appF (enc (a z) (enc (b z) []))) :=
    fun P a b ca cb => cf_comp P IsE2 _ appF (cf_pair P a b ca cb) cf_app
      (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  exact app2 IsGC (lft F) rgt (app2 IsGC sA (x1 F) csA cx1) (app2 IsGC s2 x2 cs2 cx2)


theorem splitF_val (k : Nat) (w : List Bool) :
    splitF (enc (tr k) (enc w [])) = enc (tk k w) (enc (tr k) (enc (dp k w) [])) := by
  show enc (tk (fE (enc (tr k) (enc w []))).length (fE (sE (enc (tr k) (enc w []))))) (enc (fE (enc (tr k) (enc w [])))
    (enc (dp (fE (enc (tr k) (enc w []))).length (fE (sE (enc (tr k) (enc w []))))) [])) = _
  rw [fE_enc, sE_enc, fE_enc, tr_len]

theorem thr_val (a b c r : List Bool) : thr (enc a (enc b (enc c r))) = c := by
  show fE (sE (sE (enc a (enc b (enc c r))))) = c
  rw [sE_enc, sE_enc, fE_enc]

theorem appF_val (a b r : List Bool) : appF (enc a (enc b r)) = a ++ b := by
  show fE (enc a (enc b r)) ++ fE (sE (enc a (enc b r))) = a ++ b
  rw [fE_enc, sE_enc, fE_enc]

theorem consF_val (a b r : List Bool) : consF (enc a (enc b r)) = enc a b := by
  show enc (fE (enc a (enc b r))) (fE (sE (enc a (enc b r)))) = enc a b
  rw [fE_enc, sE_enc, fE_enc]

theorem rtF_val (m : Nat) (w s : List Bool) :
    rT (fE (enc (tr m) (enc w (enc s [])))).length (fE (sE (enc (tr m) (enc w (enc s [])))))
      (fE (sE (sE (enc (tr m) (enc w (enc s [])))))) = rT m w s := by
  rw [fE_enc, sE_enc, fE_enc, sE_enc, fE_enc, tr_len]

theorem gtF_val (G : Nat -> List Bool -> List Bool) (n t : Nat) (w : List Bool) :
    gtF G (enc (tr n) (enc (tr t) (enc w []))) = Gt (G n) (n + n) t w := by
  show Gt (G (fE (enc (tr n) (enc (tr t) (enc w [])))).length)
    ((fE (enc (tr n) (enc (tr t) (enc w [])))).length + (fE (enc (tr n) (enc (tr t) (enc w [])))).length)
    (fE (sE (enc (tr n) (enc (tr t) (enc w []))))).length (fE (sE (sE (enc (tr n) (enc (tr t) (enc w [])))))) = _
  rw [fE_enc, sE_enc, fE_enc, sE_enc, fE_enc, tr_len, tr_len]

theorem gcF_val (F : List Bool -> List Bool) (n t1 m1 m2 A B : Nat) (s : List Bool) :
    gcF F (gcI n t1 m1 m2 A B s) = gcO F n t1 m1 m2 A B s := by
  let z := gcI n t1 m1 m2 A B s
  have e0 : p0 z = tr n := fE_enc _ _
  have e1 : p1 z = tr t1 := by
    show fE (sE (enc (tr n) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr A) (enc (tr B) (enc s [])))))))) = _
    rw [sE_enc, fE_enc]
  have e2 : p2 z = tr m1 := by
    show fE (sE (sE (enc (tr n) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr A) (enc (tr B) (enc s []))))))))) = _
    rw [sE_enc, sE_enc, fE_enc]
  have e3 : p3 z = tr m2 := by
    show fE (sE (sE (sE (enc (tr n) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr A) (enc (tr B) (enc s [])))))))))) = _
    rw [sE_enc, sE_enc, sE_enc, fE_enc]
  have e4 : p4 z = tr A := by
    show fE (sE (sE (sE (sE (enc (tr n) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr A) (enc (tr B) (enc s []))))))))))) = _
    rw [sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]
  have e5 : p5 z = tr B := by
    show fE (sE (sE (sE (sE (sE (enc (tr n) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr A) (enc (tr B) (enc s [])))))))))))) = _
    rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]
  have e6 : p6 z = s := by
    show fE (sE (sE (sE (sE (sE (sE (enc (tr n) (enc (tr t1) (enc (tr m1) (enc (tr m2) (enc (tr A) (enc (tr B) (enc s []))))))))))))) = _
    rw [sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, sE_enc, fE_enc]
  have hcA : cA z = enc (tk A s) (enc (tr A) (enc (dp A s) [])) := by
    show splitF (enc (p4 z) (enc (p6 z) [])) = _
    rw [e4, e6, splitF_val]
  have hsA : sA z = tk A s := by
    show fE (cA z) = _
    rw [hcA, fE_enc]
  have hrA : rA z = dp A s := by
    show thr (cA z) = _
    rw [hcA, thr_val]
  have hcB : cB z = enc (tk B (dp A s)) (enc (tr B) (enc (dp B (dp A s)) [])) := by
    show splitF (enc (p5 z) (enc (rA z) [])) = _
    rw [e5, hrA, splitF_val]
  have hW : wW z = tk B (dp A s) := by
    show fE (cB z) = _
    rw [hcB, fE_enc]
  have hs2 : s2 z = dp B (dp A s) := by
    show thr (cB z) = _
    rw [hcB, thr_val]
  have hgIn : gIn z = enc (tr n) (enc (tr t1) (enc (tk B (dp A s)) [])) := by
    show consF (enc (p0 z) (enc (enc (p1 z) (enc (wW z) [])) [])) = _
    rw [consF_val, e0, e1, hW]
  have hgO : gO F z = Gt (gR F n) (n + n) t1 (tk B (dp A s)) := by
    show gtF (gR F) (gIn z) = _
    rw [hgIn, gtF_val]
  have hx1 : x1 F z = rT m1 (Gt (gR F n) (n + n) t1 (tk B (dp A s))) (tk A s) := by
    show rT (fE (x1In F z)).length (fE (sE (x1In F z))) (fE (sE (sE (x1In F z)))) = _
    have ex : x1In F z = enc (tr m1) (enc (Gt (gR F n) (n + n) t1 (tk B (dp A s))) (enc (tk A s) [])) := by
      show consF (enc (p2 z) (enc (enc (gO F z) (enc (sA z) [])) [])) = _
      rw [consF_val, e2, hgO, hsA]
    rw [ex, rtF_val]
  have hx2 : x2 z = rT m2 (tk B (dp A s)) (dp B (dp A s)) := by
    show rT (fE (x2In z)).length (fE (sE (x2In z))) (fE (sE (sE (x2In z)))) = _
    have ex : x2In z = enc (tr m2) (enc (tk B (dp A s)) (enc (dp B (dp A s)) [])) := by
      show consF (enc (p3 z) (enc (enc (wW z) (enc (s2 z) [])) [])) = _
      rw [consF_val, e3, hW, hs2]
    rw [ex, rtF_val]
  show appF (enc (lft F z) (enc (rgt z) [])) = _
  rw [appF_val]
  show appF (enc (sA z) (enc (x1 F z) [])) ++ appF (enc (s2 z) (enc (x2 z) [])) = _
  rw [appF_val, appF_val, hsA, hx1, hs2, hx2]
  rfl

/-- On long enough seeds the computed map is the candidate generator. -/
theorem gc_eq (F : List Bool -> List Bool) (LF : Nat -> Nat) (n t m1 m2 d : Nat) (s : List Bool)
    (hs : s.length = m1 * ((t + 1) * (LF n + (n + 1))) + (bl (n + n) (t + 1) + d)) :
    gcO F n (t + 1) m1 m2 (m1 * ((t + 1) * (LF n + (n + 1)))) (bl (n + n) (t + 1)) s =
      Found.Owf121.GC F LF n t m1 m2 s := by
  have h1 := len_dp (m1 * ((t + 1) * (LF n + (n + 1)))) (bl (n + n) (t + 1) + d) s hs
  have h2 := len_tk (bl (n + n) (t + 1)) d _ h1
  unfold gcO Found.Owf121.GC
  rw [gt_eq F n (t + 1) _ h2]

theorem cf_gc (F : List Bool -> List Bool) (hF : Comp F) (cF : PE)
    (hFl : forall x : List Bool, (F x).length <= pe cF x.length) :
    CompF IsGC (fun z => gcF F z) := cf_gcF F hF cF hFl

end Found.Owf227

#print axioms Found.Owf227.tup7
#print axioms Found.Owf227.tup_down
#print axioms Found.Owf227.cf_gcF
#print axioms Found.Owf227.splitF_val
#print axioms Found.Owf227.thr_val
#print axioms Found.Owf227.appF_val
#print axioms Found.Owf227.consF_val
#print axioms Found.Owf227.rtF_val
#print axioms Found.Owf227.gtF_val
#print axioms Found.Owf227.gcF_val
#print axioms Found.Owf227.gc_eq
#print axioms Found.Owf227.cf_gc
