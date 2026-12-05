/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 307. found/Owf307 -- the Liu--Pass candidate is computed (T332L, Liu--Pass
  backward, 16).

  With the clocked decoder Rf m = Rdec I Q m and the split (BF, NF) = spl, every part of
  fAll w = enc (1^|w|) (enc q (inner q P)), q = tk B w, P = dp B w, is a computed map:
  the split (Owf303), q and P (tk, dp), val q in unary (Owf305), the two tests as unary 0/1
  indicators tk 1 (dp a (1^b)) = 1^[a < b], and the decoder output (Owf306).
    * ind_eq, beq_tk: the tests;
    * inner_eq: inner = tk (|D| * (t2 * t1)) D with D the marked decoder output;
    * comp_of_cf: a map computed on every string is Comp;
    * cf_fAll, comp_fAll.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf306

namespace Found.Owf307

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf195 (tr_app)
open Found.Owf219 (fE fE_enc CompF cf_comp cf_ext cf_id)
open Found.Owf222 (cf_len)
open Found.Owf274 (cf_cons2 cf_app2 cf_one cf_mul2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf292 (ltB)
open Found.Owf295 (val)
open Found.Owf296 (inner fLP)
open Found.Owf298 (fAll)
open Found.Owf300 (spl spl_inv BFs NFs)
open Found.Owf301 (Rdec)
open Found.Owf302 (sst IsS p0_s p1_s p2_s)
open Found.Owf305 (bitv IsQ cf_val)
open Found.Owf306 (IsM decOut cf_decOut dec_some)

theorem ind_eq : forall a b : Nat, tk 1 (dp a (tr b)) = tr (bitv (ltB a b))
  | 0, 0 => rfl
  | 0, b + 1 => by cases b <;> rfl
  | a + 1, 0 => rfl
  | a + 1, b + 1 => by
    show tk 1 (dp a (tr b)) = tr (bitv (ltB a b))
    exact ind_eq a b

theorem beq_tk : forall (l : Nat) (P : List Bool), Nat.beq (tk l P).length l = ltB l (P.length + 1)
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | l + 1, [] => (Found.Owf292.ltB_zero l).symm
  | l + 1, _ :: P => by
    show Nat.beq ((tk l P).length + 1) (l + 1) = ltB l (P.length + 1)
    exact beq_tk l P

theorem tk0 : forall l : List Bool, tk 0 l = []
  | [] => rfl
  | _ :: _ => rfl

theorem tk_self (D : List Bool) : tk D.length D = D :=
  (congrArg (tk D.length) (Found.Owf125.app_nil' D)).symm.trans (Found.Owf41.tk_app D [])

def Dout (I : List Ins) (Q : PE) (m : Nat) (q P : List Bool) : List Bool :=
  decOut I Q (enc (tr m) (tk (val q) P))

theorem inner_eq (I : List Ins) (Q : PE) (m N : Nat) (q P : List Bool) :
    inner (Rdec I Q m) N q P =
      tk ((Dout I Q m q P).length * (bitv (ltB (val q) (P.length + 1)) * bitv (ltB (val q) (N + 1))))
        (Dout I Q m q P) := by
  unfold inner
  rw [beq_tk]
  have hd := dec_some I Q m (tk (val q) P)
  unfold Dout
  rw [<- hd]
  generalize ltB (val q) (N + 1) = c1
  generalize ltB (val q) (P.length + 1) = c2
  cases c1 <;> cases c2
  · exact (tk0 _).symm
  · exact (tk0 _).symm
  · exact (tk0 _).symm
  · show _ = tk (_ * 1) _
    rw [Nat.mul_one, tk_self]
    try rfl

theorem comp_of_cf (h : List Bool -> List Bool) (c : CompF (fun _ => True) h) : Comp h := by
  have ⟨Fs, cf, hF⟩ := c
  exact Exists.intro Fs (Exists.intro cf (fun z => hF z (h z) (And.intro True.intro rfl)))

section
variable (I : List Ins) (Q : PE)

def P0 : List Bool -> Prop := fun _ => True

def Sw (w : List Bool) : List Bool := sst (spl w.length).1 (spl w.length).2 (pow2 (spl w.length).1)

theorem b_le (w : List Bool) : (spl w.length).1 <= w.length :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (spl_inv w.length).1)

def qw (w : List Bool) : List Bool := tk (spl w.length).1 w
def Pw (w : List Bool) : List Bool := dp (spl w.length).1 w
def lw (w : List Bool) : Nat := val (qw w)

def t1 (w : List Bool) : List Bool := tk 1 (dp (lw w) (Found.Owf272.pk 1 (Sw w) ++ tr 1))
def t2 (w : List Bool) : List Bool := tk 1 (dp (lw w) (tr (Pw w).length ++ tr 1))
def Dw (w : List Bool) : List Bool := Dout I Q w.length (qw w) (Pw w)

set_option maxHeartbeats 0 in
theorem cf_fAll : CompF P0 (fAll (fun m => Rdec I Q m) BFs NFs) := by
  have cS : CompF P0 Sw := Found.Owf303.cf_spl
  have cpk : forall k d, (k + 1) + d = 3 -> CompF P0 (fun w => Found.Owf272.pk k (Sw w)) := fun k d hkd =>
    cf_comp P0 IsS Sw _ cS (Found.Owf302.cf_pkS k d hkd)
      (fun w _ => Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
  have hB : forall w, P0 w -> Found.Owf272.pk 0 (Sw w) = tr (spl w.length).1 := fun w _ => p0_s _ _ _
  have cq : CompF P0 qw := cf_tk2 P0 _ (fun w => w) (cpk 0 2 rfl) (cf_id P0) _ hB
  have cP : CompF P0 Pw := cf_dp2 P0 _ (fun w => w) (cpk 0 2 rfl) (cf_id P0) _ hB
  have cQin : CompF P0 (fun w => enc (qw w) (Found.Owf272.pk 2 (Sw w))) := cf_cons2 P0 _ _ cq (cpk 2 0 rfl)
  have cL0 := cf_comp P0 IsQ _ (fun z => tr (val (fE z))) cQin cf_val (fun w _ => by
    refine Exists.intro (qw w) ?_
    show enc (qw w) (Found.Owf272.pk 2 (Sw w)) = _
    unfold Sw
    rw [p2_s]
    unfold qw
    rw [Found.Owf243.tk_len_ge _ _ (b_le w)])
  have cL : CompF P0 (fun w => tr (lw w)) := cf_ext P0 _ _ cL0 (fun w _ => by
    show tr (val (qw w)) = tr (val (fE (enc (qw w) _)))
    rw [fE_enc])
  have hL : forall w, P0 w -> tr (lw w) = tr (lw w) := fun _ _ => rfl
  have cd : CompF P0 (fun w => tk (lw w) (Pw w)) := cf_tk2 P0 _ _ cL cP lw hL
  have cDin : CompF P0 (fun w => enc (tr w.length) (tk (lw w) (Pw w))) := cf_cons2 P0 _ _ (cf_len P0) cd
  have cD : CompF P0 (Dw I Q) := cf_comp P0 IsM _ (decOut I Q) cDin (cf_decOut I Q)
    (fun w _ => Exists.intro _ (Exists.intro _ rfl))
  have c1 : CompF P0 t1 := cf_tk2 P0 _ _ (cf_one P0)
    (cf_dp2 P0 _ _ cL (cf_app2 P0 _ _ (cpk 1 1 rfl) (cf_one P0)) lw hL) (fun _ => 1) (fun _ _ => rfl)
  have cPl : CompF P0 (fun w => tr (Pw w).length) := cf_comp P0 P0 Pw _ cP (cf_len P0) (fun _ _ => True.intro)
  have c2 : CompF P0 t2 := cf_tk2 P0 _ _ (cf_one P0)
    (cf_dp2 P0 _ _ cL (cf_app2 P0 _ _ cPl (cf_one P0)) lw hL) (fun _ => 1) (fun _ _ => rfl)
  have h1 : forall w, P0 w -> t1 w = tr (bitv (ltB (lw w) ((spl w.length).2 + 1))) := fun w _ => by
    unfold t1 Sw
    rw [p1_s, tr_app, ind_eq]
  have h2 : forall w, P0 w -> t2 w = tr (bitv (ltB (lw w) ((Pw w).length + 1))) := fun w _ => by
    unfold t2
    rw [tr_app, ind_eq]
  have cM1 := cf_mul2 P0 t1 t2 c1 c2 _ _ h1 h2
  have cDl : CompF P0 (fun w => tr (Dw I Q w).length) := cf_comp P0 P0 _ _ cD (cf_len P0) (fun _ _ => True.intro)
  have cM2 := cf_mul2 P0 _ _ cM1 cDl _ (fun w => (Dw I Q w).length) (fun _ _ => rfl) (fun _ _ => rfl)
  have cIn := cf_tk2 P0 _ _ cM2 cD _ (fun _ _ => rfl)
  have cOut := cf_cons2 P0 _ _ (cf_len P0) (cf_cons2 P0 _ _ cq cIn)
  refine cf_ext P0 _ _ cOut (fun w _ => ?_)
  unfold fAll fLP
  rw [inner_eq]
  rfl

theorem comp_fAll : Comp (fAll (fun m => Rdec I Q m) BFs NFs) := comp_of_cf _ (cf_fAll I Q)

end

end Found.Owf307

#print axioms Found.Owf307.ind_eq
#print axioms Found.Owf307.beq_tk
#print axioms Found.Owf307.tk0
#print axioms Found.Owf307.tk_self
#print axioms Found.Owf307.inner_eq
#print axioms Found.Owf307.comp_of_cf
#print axioms Found.Owf307.b_le
#print axioms Found.Owf307.cf_fAll
#print axioms Found.Owf307.comp_fAll
