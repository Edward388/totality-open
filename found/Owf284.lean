/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 284. found/Owf284 -- the padded generator is computed (T332L, P5e computability, C5).

  For a computed f with polynomial output lengths, Gpad f (Owf267) is a computed map on all
  inputs (cf_Gpad) and hence an RMN program with polynomial fuel (easy_Gpad): from 1^|w| compute
  n = nOf (lenF f) |w| (Owf282, with lenF from Owf279/281), N = Nb n, t = tOf N, C = Cc f N t,
  S = lenF f n, run the candidate loop on <1^N, 1^t, 1^C, 1^(S+1), tk S w> (Owf278), append
  dp S w, and select against w ++ [false] by lenF f 0 <= |w| (Owf283).
    * cf_lenFU, cf_Gpad, comp_Gpad, easy_Gpad.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf283

namespace Found.Owf284

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf20 (zs)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf)
open Found.Owf91 (FG)
open Found.Owf110 (kfG)
open Found.Owf123 (lgC)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf214 (Nb)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf220 (IsU)
open Found.Owf222 (cf_len cf_nil)
open Found.Owf256 (Cc Gfin)
open Found.Owf262 (tOf)
open Found.Owf266 (lenF)
open Found.Owf267 (Gpad)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2 cf_one)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf278 (inp IsIn jl x0 cf_loop loop_val)

set_option maxHeartbeats 0 in
theorem cf_lenFU (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n) :
    CompF IsU (fun z => tr (lenF f z.length)) := by
  have c := cf_comp IsU IsU _ _ Found.Owf279.cf_NbU (Found.Owf281.cf_SU f hf Lf hlf cf hLf)
    (fun z _ => Exists.intro _ rfl)
  refine cf_ext IsU _ _ c (fun z _ => ?_)
  show tr (lenF f z.length) = tr (Found.Owf252.sumN (Found.Owf256.lsAll f (tr (Nb z.length)).length
    (tOf (tr (Nb z.length)).length)))
  rw [tr_len]
  rfl

theorem tr_succ (n : Nat) : tr (n + 1) = true :: tr n := rfl

theorem len_nil : ([] : List Bool).length = 0 := rfl

theorem one_app (l : List Bool) : tr 1 ++ l = true :: l := rfl

/-- Pieces of the computation of Gpad f w. -/
def nW (f : List Bool -> List Bool) (w : List Bool) : Nat := nOf (lenF f) w.length
def NW (f : List Bool -> List Bool) (w : List Bool) : Nat := Nb (nW f w)
def inW (f : List Bool -> List Bool) (w : List Bool) : List Bool :=
  inp (NW f w) (tOf (NW f w)) (Cc f (NW f w) (tOf (NW f w))) (lenF f (nW f w) + 1) (tk (lenF f (nW f w)) w)
def XW (f : List Bool -> List Bool) (w : List Bool) : List Bool :=
  pk 7 (Found.Owf215.iterL (Found.Owf272.gX (FG (kfG lgC) f)) (jl (inW f w)) (x0 (inW f w))) ++
    dp (lenF f (nW f w)) w

theorem XW_val (f : List Bool -> List Bool) (w : List Bool) :
    XW f w = Gfin f (Nb (nOf (lenF f) w.length)) (tOf (Nb (nOf (lenF f) w.length)))
      (lenF f (nOf (lenF f) w.length) + 1) (tk (lenF f (nOf (lenF f) w.length)) w) ++
      dp (lenF f (nOf (lenF f) w.length)) w := by
  unfold XW inW NW nW
  rw [loop_val]

theorem GpadL_eq (L0 : Nat) (f : List Bool -> List Bool) (w : List Bool) :
    Found.Owf267.GpadL L0 f w =
      tk ((XW f w).length * (tk 1 (dp L0 (true :: tr w.length))).length) (XW f w) ++
        tk ((w ++ [false]).length * (tk 1 (dp w.length (tr L0))).length) (w ++ [false]) := by
  rw [Found.Owf283.selS_val L0 w.length, XW_val]
  unfold Found.Owf267.GpadL
  cases Nat.ble L0 w.length with
  | true => rfl
  | false => rfl

set_option maxHeartbeats 0 in
theorem cf_Gpad (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n) :
    CompF (fun _ => True) (Gpad f) := by
  let P : List Bool -> Prop := fun _ => True
  have hL := cf_lenFU f hf Lf hlf cf hLf
  have cU : CompF P (fun w => tr w.length) := cf_len P
  have uU : forall w, P w -> IsU (tr w.length) := fun w _ => Exists.intro _ rfl
  -- 1^n, 1^N, 1^t, 1^C, 1^S
  have cn : CompF P (fun w => tr (nW f w)) :=
    cf_ext P _ _ (cf_comp P IsU _ _ cU (Found.Owf282.cf_nOf (lenF f) hL) uU) (fun w _ => by
      show tr (nOf (lenF f) w.length) = tr (nOf (lenF f) (tr w.length).length)
      rw [tr_len])
  have un : forall w, P w -> IsU (tr (nW f w)) := fun w _ => Exists.intro _ rfl
  have cN : CompF P (fun w => tr (NW f w)) :=
    cf_ext P _ _ (cf_comp P IsU _ _ cn Found.Owf279.cf_NbU un) (fun w _ => by
      show tr (Nb (nW f w)) = tr (Nb (tr (nW f w)).length)
      rw [tr_len])
  have uN : forall w, P w -> IsU (tr (NW f w)) := fun w _ => Exists.intro _ rfl
  have ct : CompF P (fun w => tr (tOf (NW f w))) :=
    cf_ext P _ _ (cf_comp P IsU _ _ cN Found.Owf280.cf_tU uN) (fun w _ => by
      show tr (tOf (NW f w)) = tr (tOf (tr (NW f w)).length)
      rw [tr_len])
  have cC : CompF P (fun w => tr (Cc f (NW f w) (tOf (NW f w)))) :=
    cf_ext P _ _ (cf_comp P IsU _ _ cN (Found.Owf280.cf_CcU f hf) uN) (fun w _ => by
      show tr (Cc f (NW f w) (tOf (NW f w))) = tr (Cc f (tr (NW f w)).length (tOf (tr (NW f w)).length))
      rw [tr_len])
  have cS : CompF P (fun w => tr (lenF f (nW f w))) :=
    cf_ext P _ _ (cf_comp P IsU _ _ cn hL un) (fun w _ => by
      show tr (lenF f (nW f w)) = tr (lenF f (tr (nW f w)).length)
      rw [tr_len])
  have cl : CompF P (fun w => tr (lenF f (nW f w) + 1)) :=
    cf_ext P (fun w => tr 1 ++ tr (lenF f (nW f w))) _ (cf_app2 P _ _ (cf_one P) cS)
      (fun w _ => (tr_succ _).trans (one_app _).symm)
  have cs : CompF P (fun w => tk (lenF f (nW f w)) w) :=
    cf_tk2 P (fun w => tr (lenF f (nW f w))) (fun w => w) cS (Found.Owf219.cf_id P)
      (fun w => lenF f (nW f w)) (fun _ _ => rfl)
  have cr : CompF P (fun w => dp (lenF f (nW f w)) w) :=
    cf_dp2 P (fun w => tr (lenF f (nW f w))) (fun w => w) cS (Found.Owf219.cf_id P)
      (fun w => lenF f (nW f w)) (fun _ _ => rfl)
  -- the loop
  have cIn : CompF P (inW f) :=
    cf_ext P _ _ (cf_cons2 P _ _ cN (cf_cons2 P _ _ ct (cf_cons2 P _ _ cC (cf_cons2 P _ _ cl
      (cf_cons2 P _ _ cs (cf_nil P)))))) (fun _ _ => rfl)
  have cO := cf_comp P IsIn (inW f) _ cIn
    (cf_loop (FG (kfG lgC) f) (Found.Owf200.comp_FG f hf) (Found.Owf152.cFG cf) (Found.Owf281.fgB f Lf hlf cf hLf))
    (fun w _ => Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))))
  have cX : CompF P (XW f) := cf_app2 P _ _ cO cr
  -- the short branch
  have cF1 : CompF P (fun _ => [false]) := by
    have c := cf_comp P IsU _ (fun z => zs z.length) (cf_one P) Found.Owf280.cf_zsU (fun _ _ => Exists.intro 1 rfl)
    exact cf_ext P _ _ c (fun _ _ => rfl)
  have cY : CompF P (fun w => w ++ [false]) := cf_app2 P _ _ (Found.Owf219.cf_id P) cF1
  -- 1^(lenF f 0)
  have c0 : CompF P (fun _ => tr (lenF f 0)) :=
    cf_ext P (fun _ => tr (lenF f ([] : List Bool).length)) _
      (cf_comp P IsU (fun _ => []) (fun z => tr (lenF f z.length)) (cf_nil P) hL (fun _ _ => Exists.intro 0 rfl))
      (fun _ _ => congrArg (fun k => tr (lenF f k)) len_nil.symm)
  have cSel : CompF P (fun w => tk ((XW f w).length * (tk 1 (dp (lenF f 0) (true :: tr w.length))).length) (XW f w) ++
      tk ((w ++ [false]).length * (tk 1 (dp w.length (tr (lenF f 0)))).length) (w ++ [false])) :=
    Found.Owf283.cf_selS P (XW f) (fun w => w ++ [false]) (fun _ => lenF f 0) (fun w => w.length) cX cY c0 cU
  exact cf_ext P _ _ cSel (fun w _ => GpadL_eq (lenF f 0) f w)

theorem comp_Gpad (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n) :
    Comp (Gpad f) :=
  Found.Owf187.comp_of_R _ (Found.Owf188.compR_mono _ _ (cf_Gpad f hf Lf hlf cf hLf)
    (fun _ _ h => And.intro True.intro h))

theorem easy_Gpad (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n) :
    Exists fun pf : RMN.Prog => Exists fun e : PE => forall x, RMN.run pf (pe e x.length) x = some (Gpad f x) :=
  Found.Owf283.comp_easy _ (comp_Gpad f hf Lf hlf cf hLf)

end Found.Owf284

#print axioms Found.Owf284.cf_lenFU
#print axioms Found.Owf284.tr_succ
#print axioms Found.Owf284.len_nil
#print axioms Found.Owf284.one_app
#print axioms Found.Owf284.XW_val
#print axioms Found.Owf284.GpadL_eq
#print axioms Found.Owf284.cf_Gpad
#print axioms Found.Owf284.comp_Gpad
#print axioms Found.Owf284.easy_Gpad
