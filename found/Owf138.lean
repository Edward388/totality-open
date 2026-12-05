/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 138. found/Owf138 -- the inversion-test law proved in the register model
  (T332L, DistLaw, 2).

    * DistLawB M G: for an inverter inv and budget e there are D and b' with
      acc M D (pe b' n) u = outHit G u (M.run inv (pe e n) u) for every u of length n + 1
      (the bounded form; Owf3.DistLaw asks it at the same budget, which a step-counting
      model cannot give);
    * prg_owfB: a PRG with DistLawB is a one-way function (Owf1.OneWay2);
    * bndP_mono, refB_mono, eqB_mono and the polynomials prepP, bndPP, refP, eqP1, budP;
    * dist_rmf: DistLawB holds in RMF for every G computed by an RMF program within a
      polynomial budget whose outputs are one bit longer;
    * prg_owf_rmf: in RMF every PRG is a one-way function, with no law as a premise.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf137
import found.Owf3

namespace Found.Owf138

open Found.Pnp3 (OM PE pe pe_mono comp pe_comp)
open Found.Pnp8 (allBits)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf1 (beqL count succN invOut OneWay2)
open Found.Owf2 (beqL_eq count_le_one image_count)
open Found.Owf3 (acc cntG cntU PRG outHit count_ext count_ext_len add_cancel_le half_le add_mul' beq_self and_true' e2)
open Found.Owf4 (resRM)
open Found.Owf124 (pick)
open Found.Owf125 (frun RMF)
open Found.Owf136 (CompP bndP optP compP_eq)
open Found.Owf137 (Prep Ref EqS prepB refB eqB prep_res ref_res eqs_res)

/-! ## The bounded law and the abstract theorem -/

def DistLawB (M : OM) (G : List Bool -> List Bool) : Prop :=
  forall (inv : M.Prog) (e : PE), Exists fun D : M.Prog => Exists fun b' : PE =>
    forall n u, u.length = n + 1 -> acc M D (pe b' n) u = outHit G u (M.run inv (pe e n) u)

theorem prg_owfB (M : OM) (G : List Bool -> List Bool) (hp : PRG M G) (hl : DistLawB M G) : OneWay2 M G := by
  refine OneWay2.mk hp.easy ?_
  intro inv e
  cases hl inv e with
  | intro D hD' =>
    cases hD' with
    | intro b' hD =>
    cases hp.fool D b' (e2 e) with
    | intro n0 hn =>
      refine Exists.intro n0 (fun n hn0 => ?_)
      have hG : cntG M G D b' n = succN M G inv e n := by
        refine count_ext_len n _ _ (fun s hs => ?_)
        show acc M D (pe b' n) (G s) = invOut G s (M.run inv (pe e n) (G s))
        have hl : (G s).length = n + 1 := by rw [hp.stretch s, hs]
        rw [hD n (G s) hl]
        cases M.run inv (pe e n) (G s) with
        | none => rfl
        | some y => rfl
      have hU : cntU M D b' n <= succN M G inv e n := by
        have h1 : cntU M D b' n =
            count (fun u => acc M D (pe b' n) u && Nat.beq u.length (n + 1)) (allBits (n + 1)) :=
          count_ext_len (n + 1) _ _ (fun x hx => by rw [hx, beq_self, and_true'])
        have h2 := image_count G (fun u => acc M D (pe b' n) u && Nat.beq u.length (n + 1)) n (allBits (n + 1))
          (fun v => count_le_one (n + 1) v)
          (fun u hu => by
            have ha := Found.Owf2.and_left hu
            have hlen : u.length = n + 1 := Found.Pnp2.beq_eq _ _ (Found.Owf2.and_right hu)
            rw [hD n u hlen] at ha
            cases hr : M.run inv (pe e n) u with
            | none =>
              rw [hr] at ha
              exact Bool.noConfusion ha
            | some y =>
              rw [hr] at ha
              have hy : G y = u := beqL_eq (G y) u ha
              refine Exists.intro y (And.intro ?_ hy)
              have hs := hp.stretch y
              rw [hy, hlen] at hs
              exact (Nat.succ.inj hs).symm)
        have h3 : count (fun s => acc M D (pe b' n) (G s) && Nat.beq (G s).length (n + 1)) (allBits n) =
            cntG M G D b' n :=
          count_ext_len n _ _ (fun x hx => by rw [hp.stretch x, hx, beq_self, and_true'])
        rw [h1]
        refine Nat.le_trans h2 (Nat.le_of_eq (h3.trans hG))
      have hb := hn n hn0
      rw [hG] at hb
      have hb2 : (succN M G inv e n + succN M G inv e n) * (pe (e2 e) n + 2) <=
          succN M G inv e n * (pe (e2 e) n + 2) + pow2 (n + 1) :=
        Nat.le_trans hb (Nat.add_le_add_right (Nat.mul_le_mul hU (Nat.le_refl _)) _)
      rw [add_mul'] at hb2
      have hc := add_cancel_le _ _ _ hb2
      have hx : succN M G inv e n * (pe (e2 e) n + 2) =
          succN M G inv e n * (pe e n + 2) + succN M G inv e n * (pe e n + 2) := by
        show succN M G inv e n * ((pe e n + 2) + (pe e n + 2)) = _
        rw [Nat.left_distrib]
      rw [hx] at hc
      exact half_le _ (pow2 n) hc

/-! ## Monotone bounds -/

theorem ec_mono (e : PE) (n m : Nat) (h : n <= m) : Found.Pnp36.ecost e n <= Found.Pnp36.ecost e m := by
  rw [← Found.Pnp42.ecP_pe n e, ← Found.Pnp42.ecP_pe m e]
  exact pe_mono n m h _

theorem bndP_mono (k : Nat) (e : PE) (n U P m : Nat) (h1 : n <= m) (h2 : U <= m) (h3 : P <= m) :
    bndP k e n U P <= bndP k e m m m := by
  have pe1 := pe_mono n m h1 e
  have q := Nat.add_le_add pe1 h2
  unfold bndP
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h1) 2) (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h2) 2))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h3) 1)) (Nat.mul_le_mul_left k (ec_mono e n m h1)))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h2) 1))
    (Nat.mul_le_mul_left k (Nat.add_le_add_right (Nat.mul_le_mul_left 8 pe1) 3)))
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 3 q) 1)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h3) 1)) (Nat.le_refl 2))
      (Nat.add_le_add_right (Nat.mul_le_mul_right 4 q) 1))

theorem refB_mono (Y U m : Nat) (h1 : Y <= m) (h2 : U <= m) : refB Y U <= refB m m := by
  have a4 := Nat.add_le_add_right (Nat.mul_le_mul_right (2 + 2) h1) 1
  unfold refB
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h1) 2) a4)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h1) 1)) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h2) 1))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h2) 1)) (Nat.le_refl 2)) a4) (Nat.le_refl 2)) a4

theorem eqB_mono (Z U m m' : Nat) (h1 : Z <= m) (h2 : U <= m') : eqB Z U <= eqB m m' := by
  unfold eqB
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 h1) 2) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h2) 1))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h1) 1)) (Nat.add_le_add_right (Nat.mul_le_mul_left 3 h2) 1))
    (Nat.add_le_add_right (Nat.add_le_add h1 h1) 4)

/-! ## The polynomials -/

def K (k : Nat) : PE := .c k
def X : PE := .x
def ad (a b : PE) : PE := .add a b
def mu (a b : PE) : PE := .mul a b

def prepP : PE :=
  ad (ad (ad (ad (ad (ad (ad (mu (ad X (K 1)) (ad (K 3) (K 2))) (K 1)) (K 1)) (ad (mu (K 3) (ad X (K 1))) (K 1))) (K 2)) (ad (mu (ad X (K 1)) (ad (K 2) (K 2))) (K 1))) (K 2)) (ad (mu X (ad (K 2) (K 2))) (K 1))

theorem prepP_pe (m : Nat) : pe prepP m = prepB m := rfl

def bndPP (k : Nat) (e : PE) : PE :=
  ad (ad (ad (ad (ad (ad (ad (mu (K 4) X) (K 2)) (ad (mu (K 4) X) (K 2))) (ad (mu (K 3) X) (K 1)))
    (mu (K k) (Found.Pnp42.ecP e))) (ad (mu (K 3) X) (K 1))) (mu (K k) (ad (mu (K 8) e) (K 3))))
    (ad (ad (ad (ad (mu (K 3) (ad e X)) (K 1)) (ad (mu (K 3) X) (K 1))) (K 2)) (ad (mu (ad e X) (K 4)) (K 1)))

theorem bndPP_pe (k : Nat) (e : PE) (m : Nat) : pe (bndPP k e) m = bndP k e m m m := by
  unfold bndP
  rw [← Found.Pnp42.ecP_pe m e]
  rfl

def refP : PE :=
  ad (ad (ad (ad (ad (ad (ad (ad (ad (mu (K 4) X) (K 2)) (ad (mu X (ad (K 2) (K 2))) (K 1))) (ad (mu (K 3) X) (K 1)))
    (ad (mu (K 3) X) (K 1))) (ad (mu (K 3) X) (K 1))) (K 2)) (ad (mu X (ad (K 2) (K 2))) (K 1))) (K 2))
    (ad (mu X (ad (K 2) (K 2))) (K 1))

theorem refP_pe (m : Nat) : pe refP m = refB m m := rfl

def eqP1 : PE :=
  ad (ad (ad (ad (ad (mu (K 4) (ad X (K 1))) (K 2)) (ad (mu (K 3) X) (K 1))) (ad (mu (K 3) (ad X (K 1))) (K 1)))
    (ad (mu (K 3) X) (K 1))) (ad (ad (ad X (K 1)) (ad X (K 1))) (K 4))

theorem eqP1_pe (m : Nat) : pe eqP1 m = eqB (m + 1) m := rfl

def sumP (ki kp : Nat) (e eG : PE) : PE := ad (ad (ad (ad prepP (bndPP ki e)) refP) (bndPP kp eG)) eqP1

def Yp (e : PE) : PE := ad (ad e X) (K 1)

def budP (ki kp : Nat) (e eG : PE) : PE := comp (sumP ki kp e eG) (Yp e)

theorem bud_pe (ki kp : Nat) (e eG : PE) (n : Nat) :
    pe (budP ki kp e eG) n = prepB (pe e n + n + 1) + bndP ki e (pe e n + n + 1) (pe e n + n + 1) (pe e n + n + 1) +
      refB (pe e n + n + 1) (pe e n + n + 1) + bndP kp eG (pe e n + n + 1) (pe e n + n + 1) (pe e n + n + 1) +
      eqB (pe e n + n + 1 + 1) (pe e n + n + 1) := by
  unfold budP
  rw [pe_comp]
  show pe prepP _ + pe (bndPP ki e) _ + pe refP _ + pe (bndPP kp eG) _ + pe eqP1 _ = _
  rw [bndPP_pe, bndPP_pe]
  rfl

/-! ## The law in RMF -/


theorem p1 (a b c d e : Nat) : a <= a + b + c + d + e :=
  Nat.le_trans (Nat.le_add_right a b) (Nat.le_trans (Nat.le_add_right (a + b) c)
    (Nat.le_trans (Nat.le_add_right (a + b + c) d) (Nat.le_add_right (a + b + c + d) e)))
theorem p2 (a b c d e : Nat) : b <= a + b + c + d + e :=
  Nat.le_trans (Nat.le_add_left b a) (Nat.le_trans (Nat.le_add_right (a + b) c)
    (Nat.le_trans (Nat.le_add_right (a + b + c) d) (Nat.le_add_right (a + b + c + d) e)))
theorem p3 (a b c d e : Nat) : c <= a + b + c + d + e :=
  Nat.le_trans (Nat.le_add_left c (a + b))
    (Nat.le_trans (Nat.le_add_right (a + b + c) d) (Nat.le_add_right (a + b + c + d) e))
theorem p4 (a b c d e : Nat) : d <= a + b + c + d + e :=
  Nat.le_trans (Nat.le_add_left d (a + b + c)) (Nat.le_add_right (a + b + c + d) e)
theorem p5 (a b c d e : Nat) : e <= a + b + c + d + e := Nat.le_add_left e (a + b + c + d)

theorem le_y (n Y : Nat) (h : n + 1 <= Y) : n <= Y := Nat.le_trans (Nat.le_succ n) h

theorem dist_rmf (G : List Bool -> List Bool) (pf : List (List Ins)) (eG : PE)
    (hpf : forall x, frun pf (pe eG x.length) x = some (G x)) (hst : forall s, (G s).length = s.length + 1) :
    DistLawB RMF G := by
  intro inv e
  refine Exists.intro [Prep, CompP inv e, Ref, CompP pf eG, EqS]
    (Exists.intro (budP inv.length pf.length e eG) ?_)
  intro n u hu
  let Y := pe e n + n + 1
  let t := pe (budP inv.length pf.length e eG) n
  have hB : t = prepB Y + bndP inv.length e Y Y Y + refB Y Y + bndP pf.length eG Y Y Y + eqB (Y + 1) Y :=
    bud_pe inv.length pf.length e eG n
  have nY : n + 1 <= Y := Nat.add_le_add_right (Nat.le_add_left n (pe e n)) 1
  have b1 : prepB n <= t := by
    rw [hB, ← prepP_pe, ← prepP_pe]
    exact Nat.le_trans (pe_mono n Y (le_y n Y nY) prepP) (p1 _ _ _ _ _)
  have b2 : bndP inv.length e n u.length u.length <= t := by
    rw [hB, hu]
    exact Nat.le_trans (bndP_mono _ e n (n + 1) (n + 1) Y (le_y n Y nY) nY nY)
      (p2 _ _ _ _ _)
  show Found.Owf3.bitOut (frun [Prep, CompP inv e, Ref, CompP pf eG, EqS] t u) = outHit G u (frun inv (pe e n) u)
  show Found.Owf3.bitOut (pick (resRM Prep t u) (frun [CompP inv e, Ref, CompP pf eG, EqS] t) none) = _
  rw [prep_res u n hu t b1]
  show Found.Owf3.bitOut (pick (resRM (CompP inv e) t (enc (tr n) (enc u u))) (frun [Ref, CompP pf eG, EqS] t) none) = _
  rw [compP_eq inv e n u u t b2]
  cases hy : frun inv (pe e n) u with
  | none => rfl
  | some y =>
    have yl : y.length <= Y := by
      have a := Found.Owf125.frun_len inv (pe e n) u y hy
      rw [hu] at a
      show y.length <= pe e n + n + 1
      exact a
    have b3 : refB y.length u.length <= t := by
      rw [hB, hu]
      exact Nat.le_trans (refB_mono y.length (n + 1) Y yl nY)
        (p3 _ _ _ _ _)
    have b4 : bndP pf.length eG y.length y.length u.length <= t := by
      rw [hB, hu]
      exact Nat.le_trans (bndP_mono _ eG y.length y.length (n + 1) Y yl yl nY)
        (p4 _ _ _ _ _)
    have b5 : eqB (G y).length u.length <= t := by
      rw [hB, hu, hst y]
      exact Nat.le_trans (eqB_mono (y.length + 1) (n + 1) (Y + 1) Y (Nat.add_le_add_right yl 1) nY)
        (p5 _ _ _ _ _)
    show Found.Owf3.bitOut (pick (resRM Ref t (enc y u)) (frun [CompP pf eG, EqS] t) none) = beqL (G y) u
    rw [ref_res y u t b3]
    show Found.Owf3.bitOut (pick (resRM (CompP pf eG) t (enc (tr y.length) (enc y u))) (frun [EqS] t) none) = beqL (G y) u
    rw [compP_eq pf eG y.length y u t b4, hpf y]
    show Found.Owf3.bitOut (pick (resRM EqS t (enc (G y) u)) (frun [] t) none) = beqL (G y) u
    rw [eqs_res (G y) u t b5]
    rfl

theorem prg_owf_rmf (G : List Bool -> List Bool) (hp : PRG RMF G) : OneWay2 RMF G := by
  cases hp.easy with
  | intro pf h =>
    cases h with
    | intro eG hpf => exact prg_owfB RMF G hp (dist_rmf G pf eG hpf hp.stretch)

end Found.Owf138

#print axioms Found.Owf138.prg_owfB
#print axioms Found.Owf138.ec_mono
#print axioms Found.Owf138.bndP_mono
#print axioms Found.Owf138.refB_mono
#print axioms Found.Owf138.eqB_mono
#print axioms Found.Owf138.prepP_pe
#print axioms Found.Owf138.bndPP_pe
#print axioms Found.Owf138.refP_pe
#print axioms Found.Owf138.eqP1_pe
#print axioms Found.Owf138.bud_pe
#print axioms Found.Owf138.p1
#print axioms Found.Owf138.p2
#print axioms Found.Owf138.p3
#print axioms Found.Owf138.p4
#print axioms Found.Owf138.p5
#print axioms Found.Owf138.le_y
#print axioms Found.Owf138.dist_rmf
#print axioms Found.Owf138.prg_owf_rmf
