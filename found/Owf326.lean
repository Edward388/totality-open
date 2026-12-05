/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 326. found/Owf326 -- the Yao search loop is computed (T332L, weak to strong, 9;
  YaoLawB in RMN, Y3).

  The input of the search program is yIn n y aB L = <y, 1^n, aB, 1^|L|, codeT L>, where codeT L
  writes the triples of L one after the other (Owf325.yc).  When every triple has a unary first
  component and an inverter input of length at most pe c n (OkL), the loop ystep runs |L| times
  from ys n y aB [] (codeT L), every state on the way is a loop state of length at most 2 |z|,
  and the answer field of the last state is yRun ... L [] (Owf324).
    * codeT, yIn, IsYIn, OkL;
    * loop_val: |L| steps of ystep give ys n y aB (yRun ... L ans) [];
    * loop_traj: the states before the end are loop states, of bounded length;
    * cf_yloop, yloop_val: the answer of the loop is a computed map on IsYIn c.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf325

namespace Found.Owf326

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2)
open Found.Owf276 (tup_enc)
open Found.Owf324 (yAns yRun)
open Found.Owf325 (ys yc IsYs pk0 pkS ystep ystep_val cf_ystep)

def codeT : List (List Bool × List Bool × List Bool) -> List Bool
  | [] => []
  | t :: L => yc t.1 t.2.1 t.2.2 (codeT L)

def OkL (c : PE) (n : Nat) (y aB : List Bool) (L : List (List Bool × List Bool × List Bool)) : Prop :=
  forall t, t ∈ L -> Exists fun k => t.1 = tr k /\ (enc (t.2.1 ++ (y ++ t.2.2)) aB).length <= pe c n

def yIn (n : Nat) (y aB : List Bool) (L : List (List Bool × List Bool × List Bool)) : List Bool :=
  enc y (enc (tr n) (enc aB (enc (tr L.length) (enc (codeT L) []))))

def IsYIn (c : PE) (z : List Bool) : Prop :=
  Exists fun n => Exists fun y => Exists fun aB => Exists fun L => z = yIn n y aB L /\ OkL c n y aB L

theorem tk_le_n : forall (n : Nat) (w : List Bool), (tk n w).length <= n
  | 0, [] => Nat.le_refl 0
  | 0, _ :: _ => Nat.le_refl 0
  | _ + 1, [] => Nat.zero_le _
  | n + 1, _ :: w => Nat.succ_le_succ (tk_le_n n w)

section
variable (f : List Bool -> List Bool) (B : RMN.Prog) (e : PE) (n : Nat) (y aB : List Bool)

theorem yAns_le (q pre suf ans : List Bool) (h : ans.length <= n) :
    (yAns f B e n y aB q pre suf ans).length <= n := by
  unfold yAns
  generalize Found.Owf1.beqL (f (tk n (dp q.length (Found.Owf170.optL
    (RMN.run B (pe e n) (enc (pre ++ (y ++ suf)) aB)))))) y = b
  cases b with
  | true => exact tk_le_n n _
  | false => exact h

theorem loop_val : forall (L : List (List Bool × List Bool × List Bool)) (ans : List Bool),
    (forall t, t ∈ L -> Exists fun k => t.1 = tr k) ->
    iterL (ystep f B e) L.length (ys n y aB ans (codeT L)) = ys n y aB (yRun f B e n y aB L ans) []
  | [], _, _ => rfl
  | t :: L, ans, h => by
    have ⟨k, hk⟩ := h t (List.Mem.head _)
    have e1 : ys n y aB ans (codeT (t :: L)) = ys n y aB ans (yc (tr k) t.2.1 t.2.2 (codeT L)) := by
      show ys n y aB ans (yc t.1 t.2.1 t.2.2 (codeT L)) = _
      rw [hk]
    show iterL (ystep f B e) L.length (ystep f B e (ys n y aB ans (codeT (t :: L)))) = _
    rw [e1, ystep_val]
    have e2 : yRun f B e n y aB (t :: L) ans = yRun f B e n y aB L (yAns f B e n y aB (tr k) t.2.1 t.2.2 ans) := by
      show yRun f B e n y aB L (yAns f B e n y aB t.1 t.2.1 t.2.2 ans) = _
      rw [hk]
    rw [e2]
    exact loop_val L _ (fun t' ht' => h t' (List.Mem.tail _ ht'))

theorem codeT_len (t : List Bool × List Bool × List Bool) (L : List (List Bool × List Bool × List Bool)) :
    (codeT L).length <= (codeT (t :: L)).length := by
  show _ <= (enc t.1 (enc t.2.1 (enc t.2.2 (codeT L)))).length
  rw [enc_len, enc_len, enc_len]
  exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _))

theorem ys_len (ans R : List Bool) :
    (ys n y aB ans R).length = (n + n + 2) + ((y.length + y.length + 2) + ((aB.length + aB.length + 2) +
      ((ans.length + ans.length + 2) + R.length))) := by
  unfold ys
  rw [enc_len, enc_len, enc_len, enc_len, tr_len]

theorem yIn_len (L : List (List Bool × List Bool × List Bool)) :
    (yIn n y aB L).length = (y.length + y.length + 2) + ((n + n + 2) + ((aB.length + aB.length + 2) +
      ((L.length + L.length + 2) + ((codeT L).length + (codeT L).length + 2 + 0)))) := by
  unfold yIn
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, tr_len, tr_len]
  rfl

theorem bound_atom (N Y A K R C J : Nat) (hK : K <= N) (hR : R <= C) :
    (N + N + 2) + ((Y + Y + 2) + ((A + A + 2) + ((K + K + 2) + R))) <=
      2 * ((Y + Y + 2) + ((N + N + 2) + ((A + A + 2) + ((J + J + 2) + (C + C + 2 + 0))))) := by
  have h1 : (N + N + 2) + ((Y + Y + 2) + ((A + A + 2) + ((K + K + 2) + R))) <=
      (N + N + 2) + ((Y + Y + 2) + ((A + A + 2) + ((N + N + 2) + C))) :=
    Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hK hK) 2) hR) _) _) _
  refine Nat.le_trans h1 (Nat.le_trans (Nat.le_add_right _ (2 * Y + 2 * A + 4 * J + 3 * C + 12)) (Nat.le_of_eq ?_))
  lib_nat

theorem loop_traj (c : PE) (Cm Z : Nat) (hZ : forall (ans : List Bool) (R : List Bool), ans.length <= n ->
    R.length <= Cm -> (ys n y aB ans R).length <= Z) :
    forall (L : List (List Bool × List Bool × List Bool)) (ans : List Bool) (i : Nat),
      OkL c n y aB L -> ans.length <= n -> (codeT L).length <= Cm -> i < L.length ->
      IsYs c (iterL (ystep f B e) i (ys n y aB ans (codeT L))) /\
        (iterL (ystep f B e) i (ys n y aB ans (codeT L))).length <= Z
  | [], _, _, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | t :: L, ans, 0, hok, ha, hC, _ => by
    have ⟨k, hk, hb⟩ := hok t (List.Mem.head _)
    have e1 : ys n y aB ans (codeT (t :: L)) = ys n y aB ans (yc (tr k) t.2.1 t.2.2 (codeT L)) := by
      show ys n y aB ans (yc t.1 t.2.1 t.2.2 (codeT L)) = _
      rw [hk]
    refine And.intro ?_ (hZ ans _ ha hC)
    show IsYs c (ys n y aB ans (codeT (t :: L)))
    rw [e1]
    exact Exists.intro n (Exists.intro y (Exists.intro aB (Exists.intro ans (Exists.intro k
      (Exists.intro t.2.1 (Exists.intro t.2.2 (Exists.intro (codeT L) (And.intro rfl hb))))))))
  | t :: L, ans, i + 1, hok, ha, hC, hi => by
    have ⟨k, hk, _⟩ := hok t (List.Mem.head _)
    have e1 : ys n y aB ans (codeT (t :: L)) = ys n y aB ans (yc (tr k) t.2.1 t.2.2 (codeT L)) := by
      show ys n y aB ans (yc t.1 t.2.1 t.2.2 (codeT L)) = _
      rw [hk]
    show IsYs c (iterL (ystep f B e) i (ystep f B e (ys n y aB ans (codeT (t :: L))))) /\
      (iterL (ystep f B e) i (ystep f B e (ys n y aB ans (codeT (t :: L))))).length <= Z
    rw [e1, ystep_val]
    exact loop_traj c Cm Z hZ L _ i (fun t' ht' => hok t' (List.Mem.tail _ ht'))
      (yAns_le f B e n y aB _ _ _ ans ha) (Nat.le_trans (codeT_len t L) hC) (Nat.lt_of_succ_lt_succ hi)

end

/-- The start state and the projections of the input. -/
def x0 (z : List Bool) : List Bool := enc (pk 1 z) (enc (pk 0 z) (enc (pk 2 z) (enc [] (pk 4 z))))

section
variable (n : Nat) (y aB : List Bool) (L : List (List Bool × List Bool × List Bool))

theorem q0 : pk 0 (yIn n y aB L) = y := pk0 _ _
theorem q1 : pk 1 (yIn n y aB L) = tr n := by
  unfold yIn
  rw [pkS, pk0]
theorem q2 : pk 2 (yIn n y aB L) = aB := by
  unfold yIn
  rw [pkS, pkS, pk0]
theorem q3 : pk 3 (yIn n y aB L) = tr L.length := by
  unfold yIn
  rw [pkS, pkS, pkS, pk0]
theorem q4 : pk 4 (yIn n y aB L) = codeT L := by
  unfold yIn
  rw [pkS, pkS, pkS, pkS, pk0]

theorem x0_val : x0 (yIn n y aB L) = ys n y aB [] (codeT L) := by
  unfold x0
  rw [q0, q1, q2, q4]
  rfl

theorem tup_yIn : IsTupF 5 (yIn n y aB L) :=
  tup_enc 4 _ _ (tup_enc 3 _ _ (tup_enc 2 _ _ (tup_enc 1 _ _ (tup_enc 0 _ _ True.intro))))

end

theorem p3_end (n : Nat) (y aB ans : List Bool) : pk 3 (ys n y aB ans []) = ans := by
  unfold ys
  rw [pkS, pkS, pkS, pk0]

theorem tup_end (n : Nat) (y aB ans : List Bool) : IsTupF 4 (ys n y aB ans []) :=
  tup_enc 3 _ _ (tup_enc 2 _ _ (tup_enc 1 _ _ (tup_enc 0 _ _ True.intro)))

theorem cf_pkI (c : PE) (k d : Nat) (hkd : (k + 1) + d = 5) : CompF (IsYIn c) (pk k) :=
  cf_mono (IsTupF (k + 1)) (IsYIn c) (pk k) (cf_proj k) (fun z h => by
    have ⟨n, y, aB, L, hz, _⟩ := h
    have h5 := tup_yIn n y aB L
    rw [<- hz, <- hkd] at h5
    exact Found.Owf227.tup_down d (k + 1) z h5)

/-- The search answer computed from the input. -/
def yOut (f : List Bool -> List Bool) (B : RMN.Prog) (e : PE) (z : List Bool) : List Bool :=
  pk 3 (iterL (ystep f B e) (pk 3 z).length (x0 z))

theorem yloop_val (f : List Bool -> List Bool) (B : RMN.Prog) (e : PE) (n : Nat) (y aB : List Bool)
    (L : List (List Bool × List Bool × List Bool)) (hL : forall t, t ∈ L -> Exists fun k => t.1 = tr k) :
    yOut f B e (yIn n y aB L) = yRun f B e n y aB L [] := by
  unfold yOut
  rw [q3, tr_len, x0_val, loop_val f B e n y aB L [] hL, p3_end]

set_option maxHeartbeats 1000000 in
theorem cf_yloop (f : List Bool -> List Bool) (hf : Comp f) (B : RMN.Prog) (e c : PE) :
    CompF (IsYIn c) (yOut f B e) := by
  let P := IsYIn c
  have c0 := cf_pkI c 0 4 rfl
  have c1 := cf_pkI c 1 3 rfl
  have c2 := cf_pkI c 2 2 rfl
  have c3 := cf_pkI c 3 1 rfl
  have c4 := cf_pkI c 4 0 rfl
  have cx0 : CompF P x0 :=
    cf_cons2 P _ _ c1 (cf_cons2 P _ _ c0 (cf_cons2 P _ _ c2 (cf_cons2 P _ _ (Found.Owf222.cf_nil P) c4)))
  have cL := Found.Owf229.cf_iterG P (IsYs c) (ystep f B e) x0 (pk 3) (fun z => (pk 3 z).length)
    (cf_ystep f hf B e c) cx0 c3
    (fun z h => by
      have ⟨n, y, aB, L, hz, _⟩ := h
      rw [hz, q3, tr_len])
    (.mul (.c 2) .x)
    (fun z h i hi => by
      have ⟨n, y, aB, L, hz, hok⟩ := h
      rw [hz, q3, tr_len] at hi
      rw [hz, x0_val]
      refine loop_traj f B e n y aB c (codeT L).length (pe (.mul (.c 2) .x) (yIn n y aB L).length)
        (fun ans R ha hR => ?_) L [] i hok (Nat.zero_le n) (Nat.le_refl _) hi
      rw [ys_len, yIn_len]
      exact bound_atom n y.length aB.length ans.length R.length (codeT L).length L.length ha hR)
  have cO := cf_comp P (IsTupF 4) _ (pk 3) cL (cf_proj 3) (fun z h => by
    have ⟨n, y, aB, L, hz, hok⟩ := h
    show IsTupF 4 (iterL (ystep f B e) (pk 3 z).length (x0 z))
    rw [hz, q3, tr_len, x0_val, loop_val f B e n y aB L [] (fun t ht => by
      have ⟨k, hk, _⟩ := hok t ht
      exact Exists.intro k hk)]
    exact tup_end n y aB _)
  exact cf_ext P _ _ cO (fun _ _ => rfl)

end Found.Owf326

#print axioms Found.Owf326.tk_le_n
#print axioms Found.Owf326.yAns_le
#print axioms Found.Owf326.loop_val
#print axioms Found.Owf326.codeT_len
#print axioms Found.Owf326.ys_len
#print axioms Found.Owf326.yIn_len
#print axioms Found.Owf326.bound_atom
#print axioms Found.Owf326.loop_traj
#print axioms Found.Owf326.q0
#print axioms Found.Owf326.q1
#print axioms Found.Owf326.q2
#print axioms Found.Owf326.q3
#print axioms Found.Owf326.q4
#print axioms Found.Owf326.x0_val
#print axioms Found.Owf326.tup_yIn
#print axioms Found.Owf326.p3_end
#print axioms Found.Owf326.tup_end
#print axioms Found.Owf326.cf_pkI
#print axioms Found.Owf326.yloop_val
#print axioms Found.Owf326.cf_yloop
