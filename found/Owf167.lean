/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 167. found/Owf167 -- the prediction law with unbounded advice, proved in RMN
  (T332L, the prediction law, 5).

    * PredLawU: Owf28.PredLaw where only |y ++ r| <= pe c n is required (the advice is
      arbitrary and carries 1^n: encPn n b0 adv = enc (1^n) (enc [b0] (enc [] adv)));
    * pred_law_n: PredLawU holds in RMN: P = PrepS (Owf166: the two inputs cut to their first
      pe b n + 1 bits), EvalG twice (Owf165: D clocked as CompN inside a block with a timeout
      exit, a timeout counts as 0), FinS (Owf164).  D reads no further bits (frun_local), and
      CompN gives exactly D's run (Owf132.compN_eq).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf166

namespace Found.Owf167

open Found.Pnp3 (OM PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Owf3 (acc bitOut)
open Found.Owf4 (resRM)
open Found.Owf7 (xb)
open Found.Owf27 (predBit)
open Found.Owf125 (frun)
open Found.Owf132 (CompN bndN compN_eq)
open Found.Owf155 (RMN)
open Found.Owf160 (ad mu K g4 g3 f4 f3)
open Found.Owf164 (FinS finB fins_res)
open Found.Owf165 (EvalG evB evg_res)
open Found.Owf166 (PrepS prB prep_res pfx_eq lb_eq otk_len)
open Found.Owf37 (tk)

def PredLawU (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encPn : Nat -> Bool -> List Bool -> List Bool) (c : PE) : Prop :=
  forall (D : M.Prog) (b : PE), Exists fun P : M.Prog => Exists fun eP : PE =>
    forall e' : PE, (forall n, pe eP n <= pe e' n) -> forall (n : Nat) (adv : List Bool) (b0 : Bool) (y r : List Bool),
      (y ++ r).length <= pe c n ->
      predBit (M.run P (pe e' n) (encA (encPn n b0 adv) (y ++ r))) =
        cond (xb (acc M D (pe b n) (encA adv (y ++ (r ++ [false])))) (acc M D (pe b n) (encA adv (y ++ (r ++ [true])))))
          (acc M D (pe b n) (encA adv (y ++ (r ++ [true])))) b0

def encPn (n : Nat) (b0 : Bool) (adv : List Bool) : List Bool := enc (tr n) (enc [b0] (enc [] adv))

theorem fcs (I : List Ins) (ps : List (List Ins)) (t : Nat) (x y : List Bool) (h : resRM I t x = some y) :
    frun (I :: ps) t x = frun ps t y := by
  show Found.Owf124.pick (resRM I t x) (frun ps t) none = _
  rw [h]
  rfl

/-! ## Bounds -/

theorem h4m {a b : Nat} (h : a <= b) : a * (2 + 2) + 1 <= b * (2 + 2) + 1 :=
  Nat.add_le_add_right (Nat.mul_le_mul_right _ h) 1

theorem prB_mono (W W' n Kb E : Nat) (h : W <= W') : prB W n Kb E <= prB W' n Kb E := by
  unfold prB
  have B1 := Nat.add_le_add (f4 h) (h4m h)
  have B2 := Nat.add_le_add B1 (Nat.le_refl (4 * n + 2))
  have B3 := Nat.add_le_add B2 (Nat.le_refl 6)
  have B4 := Nat.add_le_add B3 (Nat.le_refl E)
  have B5 := Nat.add_le_add B4 (Nat.le_refl E)
  have B6 := Nat.add_le_add B5 (Nat.le_refl E)
  have B7 := Nat.add_le_add B6 (Nat.le_refl 3)
  have B8 := Nat.add_le_add B7 (Nat.le_refl (10 * Kb + 7))
  have B9 := Nat.add_le_add B8 (Nat.le_refl (Kb * (2 + 2) + 1))
  have B10 := Nat.add_le_add B9 (Nat.le_refl 4)
  have B11 := Nat.add_le_add B10 (Nat.le_refl 4)
  have B12 := Nat.add_le_add B11 (f3 h)
  have B13 := Nat.add_le_add B12 (h4m h)
  have B14 := Nat.add_le_add B13 (f3 h)
  have B15 := Nat.add_le_add B14 (h4m h)
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    B15 _) _) _) _) _) _) _) _) _) _

theorem evB_mono (n U U' V V' P m E : Nat) (hU : U <= U') (hV : V <= V') : evB n U V P m E <= evB n U' V' P m E := by
  unfold Found.Owf165.evB
  have B1 := Nat.add_le_add (Nat.add_le_add (Nat.le_refl (4 * n + 2)) (f4 hU)) (f4 hV)
  have B2 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right B1 (3 * P + 1)) E)
    (n * (2 + 2) + 1)) 2
  have B3 := Nat.add_le_add B2 (h4m hU)
  have B4 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    B3 (m + m + 5)) (3 * P + 1)) 2) (1 * (2 + 2) + 1)) 2
  have B5 := Nat.add_le_add B4 (h4m hV)
  exact Nat.add_le_add_right (Nat.add_le_add_right B5 2) _

theorem bndN_mono (k : Nat) (e : PE) (n L L' : Nat) (h : L <= L') : bndN k e n L <= bndN k e n L' := by
  unfold bndN
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right (f4 h) _) (f3 h)) _

def h4 (X : PE) : PE := ad (mu X (ad (K 2) (K 2))) (K 1)

def prBP (W n Kb E : PE) : PE :=
  ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad
    (g4 W) (h4 W)) (g4 n)) (K 6)) E) E) E) (K 3)) (ad (mu (K 10) Kb) (K 7))) (h4 Kb)) (K 4)) (K 4)) (g3 W)) (h4 W))
    (g3 W)) (h4 W)) (g4 Kb)) (g4 Kb)) (K 2)) (h4 (K 1))) (K 2)) (h4 Kb)) (K 2)) (h4 Kb)) (K 2)) (h4 n)

theorem prBP_pe (W n Kb E : PE) (m : Nat) : pe (prBP W n Kb E) m = prB (pe W m) (pe n m) (pe Kb m) (pe E m) := rfl

def evBP (n U U' P m E : PE) : PE :=
  ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (g4 n) (g4 U)) (g4 U')) (g3 P)) E) (h4 n)) (K 2)) (h4 U))
    (ad (ad m m) (K 5))) (g3 P)) (K 2)) (h4 (K 1))) (K 2)) (h4 U')) (K 2)) (h4 n)

theorem evBP_pe (n U U' P m E : PE) (j : Nat) :
    pe (evBP n U U' P m E) j = evB (pe n j) (pe U j) (pe U' j) (pe P j) (pe m j) (pe E j) := rfl

def finBP : PE := ad (ad (ad (ad (g4 .x) (K 6)) (K 6)) (K 6)) (K 5)

theorem finBP_pe (j : Nat) : pe finBP j = finB j := rfl

def bQ (k : Nat) (b cu : PE) : PE :=
  ad (ad (ad (g4 cu) (mu (K k) (Found.Pnp42.ecP b))) (g3 cu)) (mu (K k) (ad (mu (K 8) b) (K 3)))

theorem bQ_pe (k : Nat) (b cu : PE) (n : Nat) : pe (bQ k b cu) n = bndN k b n (pe cu n) := by
  show (4 * pe cu n + 2) + k * pe (Found.Pnp42.ecP b) n + (3 * pe cu n + 1) + k * (8 * pe b n + 3) = _
  rw [Found.Pnp42.ecP_pe]
  rfl

def Kb1 (b : PE) : PE := ad b (K 1)

def S1 (c b : PE) : PE := prBP c .x (Kb1 b) (Found.Pnp42.ecP b)
def S2 (b Q : PE) : PE := evBP .x (Kb1 b) (Kb1 b) (K 4) Q (Found.Pnp42.ecP Q)
def S3 (b Q : PE) : PE := evBP .x (Kb1 b) (K 1) (K 4) Q (Found.Pnp42.ecP Q)

def eP (c b Q : PE) : PE := ad (ad (ad (S1 c b) (S2 b Q)) (S3 b Q)) finBP

theorem eP_1 (c b Q : PE) (n : Nat) : pe (S1 c b) n <= pe (eP c b Q) n :=
  Nat.le_trans (Nat.le_add_right _ (pe (S2 b Q) n)) (Nat.le_trans (Nat.le_add_right _ (pe (S3 b Q) n))
    (Nat.le_add_right _ (pe finBP n)))

theorem eP_2 (c b Q : PE) (n : Nat) : pe (S2 b Q) n <= pe (eP c b Q) n :=
  Nat.le_trans (Nat.le_add_left _ (pe (S1 c b) n)) (Nat.le_trans (Nat.le_add_right _ (pe (S3 b Q) n))
    (Nat.le_add_right _ (pe finBP n)))

theorem eP_3 (c b Q : PE) (n : Nat) : pe (S3 b Q) n <= pe (eP c b Q) n :=
  Nat.le_trans (Nat.le_add_left _ (pe (S1 c b) n + pe (S2 b Q) n)) (Nat.le_add_right _ (pe finBP n))

theorem eP_4 (c b Q : PE) (n : Nat) : pe finBP n <= pe (eP c b Q) n := Nat.le_add_left _ _

/-! ## The law -/

theorem pred_law_n (c : PE) : PredLawU RMN (fun a u => enc u a) encPn c := by
  intro D b
  let As := D.1 :: D.2
  let Q := bQ As.length b (Kb1 b)
  let I := CompN As b
  refine Exists.intro (PrepS b, [EvalG Q I, EvalG Q I, FinS]) (Exists.intro (eP c b Q) ?_)
  intro e' he n adv b0 y r hw
  let t := pe e' n
  let w := y ++ r
  let Kb := pe b n + 1
  let a' := Found.Owf141.tk Kb adv
  let uu : Bool -> List Bool := fun cc => tk Kb (dbl w ++ (false :: cc :: true :: true :: a'))
  let m := pe Q n
  have hu : forall cc, (uu cc).length <= Kb := fun cc => otk_len Kb _
  have hv : forall cc, bitOut (resRM I m (enc (uu cc) (tr n))) = bitOut (frun As (pe b n) (enc (y ++ (r ++ [cc])) adv)) := by
    intro cc
    have hb : bndN As.length b n (uu cc).length <= m := by
      show _ <= pe (bQ As.length b (Kb1 b)) n
      rw [bQ_pe]
      exact bndN_mono _ _ _ _ _ (hu cc)
    rw [compN_eq As b n (uu cc) m hb]
    have eu : uu cc = tk Kb (enc (w ++ [cc]) adv) := by
      show tk Kb (dbl w ++ (false :: cc :: true :: true :: a')) = _
      rw [lb_eq w cc a']
      exact pfx_eq Kb adv (w ++ [cc])
    have loc : frun As (pe b n) (uu cc) = frun As (pe b n) (enc (w ++ [cc]) adv) := by
      apply Found.Owf141.frun_local D.1 D.2 (pe b n)
      rw [eu, ← Found.Owf158.tk_eq]
      exact Found.Owf143.tk_tk _ _
    rw [loc, Found.Owf140.app_assoc' y r [cc]]
  have hE : forall n' (e : PE), pe (Found.Pnp42.ecP e) n' = Found.Pnp36.ecost e n' := fun n' e => Found.Pnp42.ecP_pe n' e
  have t1 : prB w.length n Kb (Found.Pnp36.ecost b n) <= t := by
    refine Nat.le_trans ?_ (Nat.le_trans (eP_1 c b Q n) (he n))
    show _ <= pe (prBP c .x (Kb1 b) (Found.Pnp42.ecP b)) n
    rw [prBP_pe, hE]
    exact prB_mono _ _ _ _ _ hw
  have t2 : evB n (uu false).length (uu true).length (enc [b0] []).length m (Found.Pnp36.ecost Q n) <= t := by
    refine Nat.le_trans ?_ (Nat.le_trans (eP_2 c b Q n) (he n))
    show _ <= pe (evBP .x (Kb1 b) (Kb1 b) (K 4) Q (Found.Pnp42.ecP Q)) n
    rw [evBP_pe, hE]
    exact evB_mono _ _ _ _ _ _ _ _ (hu false) (hu true)
  let v0 := bitOut (resRM I m (enc (uu false) (tr n)))
  have t3 : evB n (uu true).length [v0].length (enc [b0] []).length m (Found.Pnp36.ecost Q n) <= t := by
    refine Nat.le_trans ?_ (Nat.le_trans (eP_3 c b Q n) (he n))
    show _ <= pe (evBP .x (Kb1 b) (K 1) (K 4) Q (Found.Pnp42.ecP Q)) n
    rw [evBP_pe, hE]
    exact evB_mono _ _ _ _ _ _ _ _ (hu true) (Nat.le_refl 1)
  let v1 := bitOut (resRM I m (enc (uu true) (tr n)))
  have t4 : finB n <= t := Nat.le_trans (eP_4 c b Q n) (he n)
  have hp := prep_res b n w adv b0 t t1
  have h1 := evg_res Q I n (uu false) (uu true) (enc [b0] []) t t2
  have h2 := evg_res Q I n (uu true) [v0] (enc [b0] []) t t3
  have h3 := fins_res n v0 v1 b0 [] t t4
  show predBit (frun (PrepS b :: [EvalG Q I, EvalG Q I, FinS]) t (enc w (enc (tr n) (enc [b0] (enc [] adv))))) =
    cond (xb (bitOut (frun As (pe b n) (enc (y ++ (r ++ [false])) adv))) (bitOut (frun As (pe b n) (enc (y ++ (r ++ [true])) adv))))
      (bitOut (frun As (pe b n) (enc (y ++ (r ++ [true])) adv))) b0
  rw [fcs _ _ t _ _ hp, fcs _ _ t _ _ h1, fcs _ _ t _ _ h2, fcs _ _ t _ _ h3, ← hv false, ← hv true]
  rfl

end Found.Owf167

#print axioms Found.Owf167.fcs
#print axioms Found.Owf167.h4m
#print axioms Found.Owf167.prB_mono
#print axioms Found.Owf167.evB_mono
#print axioms Found.Owf167.bndN_mono
#print axioms Found.Owf167.prBP_pe
#print axioms Found.Owf167.evBP_pe
#print axioms Found.Owf167.finBP_pe
#print axioms Found.Owf167.bQ_pe
#print axioms Found.Owf167.eP_1
#print axioms Found.Owf167.eP_2
#print axioms Found.Owf167.eP_3
#print axioms Found.Owf167.eP_4
#print axioms Found.Owf167.pred_law_n
