/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 160. found/Owf160 -- the regular law with unbounded advice, proved in RMN
  (T332L, the run laws, 6).

    * RegLawU: Owf59.RegLaw where only |z|, |s1| and kf n are bounded by pe c n (the advice
      is arbitrary and carries 1^N, 1^K, the marker 1^n 0, s1 and 1^n: encRn);
    * reg_law_n: RegLawU holds in RMN for every kf: A' = the stage RS (Owf159: it builds
      W = 1^n 0 ++ ((tk K z ++ s1) ++ dp K z) and streams the first pe b N + 1 bits of enc W adv),
      then A clocked at pe b N carrying 1^n (Owf136.CompP), then the prefix stage TKS (Owf157);
      A reads no further bits (Owf141.frun_local), and A' runs forever exactly when A does
      not finish (compP_none).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf159

namespace Found.Owf160

open Found.Pnp3 (OM PE pe comp pe_comp pe_mono)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf4 (resRM)
open Found.Owf125 (frun frun_len)
open Found.Owf136 (CompP bndP compP_some compP_none)
open Found.Owf37 (tk dp len_app)
open Found.Owf58 (ones Nl)
open Found.Owf155 (RMN)
open Found.Owf157 (TKS tkB tks_res)
open Found.Owf159 (encRS RS rsB rs_res)

def RegLawU (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encRn : (Nat -> Nat) -> Nat -> List Bool -> List Bool -> List Bool) (kf : Nat -> Nat) (c : PE) : Prop :=
  forall (A : M.Prog) (b : PE), Exists fun A' : M.Prog => Exists fun eP : PE =>
    forall e' : PE, (forall n, pe eP n <= pe e' n) -> forall (n : Nat) (s1 adv z : List Bool),
      z.length <= pe c n -> s1.length <= pe c n -> kf n <= pe c n ->
      M.run A' (pe e' n) (encA (encRn kf n s1 adv) z) =
        Option.map (tk n) (M.run A (pe b (Nl kf n + s1.length))
          (encA adv (ones n ++ false :: ((tk ((kf n + 1) * n) z ++ s1) ++ dp ((kf n + 1) * n) z))))

def encRn (kf : Nat -> Nat) (n : Nat) (s1 adv : List Bool) : List Bool :=
  encRS (Nl kf n + s1.length) ((kf n + 1) * n) n (ones n ++ [false]) s1 adv

theorem ones_fc : forall (n : Nat) (Y : List Bool), (ones n ++ [false]) ++ Y = ones n ++ false :: Y
  | 0, _ => rfl
  | n + 1, Y => congrArg (true :: ·) (ones_fc n Y)

theorem ones_len : forall n : Nat, (ones n).length = n
  | 0 => rfl
  | n + 1 => congrArg (· + 1) (ones_len n)

/-! ## Bounds -/

def bndQ (k N U P pb E : Nat) : Nat :=
  (4 * N + 2) + (4 * U + 2) + (3 * P + 1) + k * E + (3 * U + 1) + k * (8 * pb + 3) +
    (3 * (pb + U) + 1 + (3 * P + 1) + 2 + ((pb + U) * 4 + 1))

theorem bndP_eq (k : Nat) (e : PE) (N U P : Nat) :
    bndP k e N U P = bndQ k N U P (pe e N) (Found.Pnp36.ecost e N) := rfl

theorem f4 {a b : Nat} (h : a <= b) : 4 * a + 2 <= 4 * b + 2 := Nat.add_le_add_right (Nat.mul_le_mul_left 4 h) 2
theorem f3 {a b : Nat} (h : a <= b) : 3 * a + 1 <= 3 * b + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 h) 1

theorem bndQ_mono (k N N' U U' P P' pb pb' E E' : Nat) (hN : N <= N') (hU : U <= U') (hP : P <= P')
    (hpb : pb <= pb') (hE : E <= E') : bndQ k N U P pb E <= bndQ k N' U' P' pb' E' := by
  unfold bndQ
  have hpU := Nat.add_le_add hpb hU
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (f4 hN) (f4 hU))
    (f3 hP)) (Nat.mul_le_mul_left k hE)) (f3 hU)) (Nat.mul_le_mul_left k (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hpb) 3)))
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (f3 hpU) (f3 hP)) (Nat.le_refl 2))
      (Nat.add_le_add_right (Nat.mul_le_mul_right 4 hpU) 1))

theorem tkB_mono (Y Y' n : Nat) (h : Y <= Y') : tkB Y n <= tkB Y' n := by
  unfold tkB
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (f4 h) (f3 h)) _) _

theorem rsB_mono (Z Z' P S S' K K' n N N' Kb Kb' E E' : Nat) (hZ : Z <= Z') (hS : S <= S') (hK : K <= K')
    (hN : N <= N') (hKb : Kb <= Kb') (hE : E <= E') : rsB Z P S K n N Kb E <= rsB Z' P S' K' n N' Kb' E' := by
  unfold rsB
  have B1 := Nat.add_le_add (f4 hZ) (f3 hZ)
  have B2 := Nat.add_le_add B1 (f4 hN)
  have B3 := Nat.add_le_add B2 (f4 hK)
  have B4 := Nat.add_le_add B3 (Nat.le_refl (4 * P + 2))
  have B5 := Nat.add_le_add B4 (f4 hS)
  have B6 := Nat.add_le_add B5 (Nat.le_refl (4 * n + 2))
  have B7 := Nat.add_le_add B6 (Nat.le_refl (3 * P + 1))
  have B8 := Nat.add_le_add B7 (f4 hK)
  have B9 := Nat.add_le_add B8 (f3 hS)
  have B10 := Nat.add_le_add B9 (f3 hZ)
  have B11 := Nat.add_le_add B10 (f3 (Nat.add_le_add_left (Nat.add_le_add hS hZ) P))
  have B12 := Nat.add_le_add B11 hE
  have B13 := Nat.add_le_add B12 (Nat.le_refl 1)
  have B14 := Nat.add_le_add B13 (Nat.add_le_add_right (Nat.mul_le_mul_left 10 hKb) 7)
  have B15 := Nat.add_le_add B14 (Nat.le_refl (3 * n + 1))
  have B16 := Nat.add_le_add B15 (Nat.le_refl 2)
  have B17 := Nat.add_le_add B16 (Nat.add_le_add_right (Nat.mul_le_mul_right (2 + 2) hKb) 1)
  have B18 := Nat.add_le_add B17 (Nat.le_refl 2)
  exact Nat.add_le_add B18 (Nat.add_le_add_right (Nat.mul_le_mul_right (2 + 2) hN) 1)

/-! ## Polynomial bounds -/

def ad (u v : PE) : PE := .add u v
def mu (u v : PE) : PE := .mul u v
def K (k : Nat) : PE := .c k
def g4 (X : PE) : PE := ad (mu (K 4) X) (K 2)
def g3 (X : PE) : PE := ad (mu (K 3) X) (K 1)

def rsP (Z P S Kc n N Kb E : PE) : PE :=
  ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (ad (g4 Z) (g3 Z)) (g4 N)) (g4 Kc)) (g4 P))
    (g4 S)) (g4 n)) (g3 P)) (g4 Kc)) (g3 S)) (g3 Z)) (g3 (ad P (ad S Z)))) E) (K 1)) (ad (mu (K 10) Kb) (K 7)))
    (g3 n)) (K 2)) (ad (mu Kb (ad (K 2) (K 2))) (K 1))) (K 2)) (ad (mu N (ad (K 2) (K 2))) (K 1))

theorem rsP_pe (Z P S Kc n N Kb E : PE) (m : Nat) :
    pe (rsP Z P S Kc n N Kb E) m = rsB (pe Z m) (pe P m) (pe S m) (pe Kc m) (pe n m) (pe N m) (pe Kb m) (pe E m) := rfl

def bndQP (k : Nat) (N U P pb E : PE) : PE :=
  ad (ad (ad (ad (ad (ad (g4 N) (g4 U)) (g3 P)) (mu (K k) E)) (g3 U)) (mu (K k) (ad (mu (K 8) pb) (K 3))))
    (ad (ad (ad (g3 (ad pb U)) (g3 P)) (K 2)) (ad (mu (ad pb U) (K 4)) (K 1)))

theorem bndQP_pe (k : Nat) (N U P pb E : PE) (m : Nat) :
    pe (bndQP k N U P pb E) m = bndQ k (pe N m) (pe U m) (pe P m) (pe pb m) (pe E m) := rfl

def tkP (Y n : PE) : PE := ad (ad (ad (g4 Y) (g3 Y)) (g4 n)) (g3 n)

theorem tkP_pe (Y n : PE) (m : Nat) : pe (tkP Y n) m = tkB (pe Y m) (pe n m) := rfl

def QN (c : PE) : PE := ad (ad .x (mu (ad c (K 1)) .x)) c
def QK (c : PE) : PE := mu (ad c (K 1)) .x
def PB (c b : PE) : PE := comp b (QN c)
def PEc (c b : PE) : PE := comp (Found.Pnp42.ecP b) (QN c)

def R1 (c b : PE) : PE := rsP c (ad .x (K 1)) c (QK c) .x (QN c) (ad (PB c b) (K 1)) (PEc c b)
def R2 (c b : PE) (k : Nat) : PE := bndQP k (QN c) (ad (PB c b) (K 1)) .x (PB c b) (PEc c b)
def R3 (c b : PE) : PE := tkP (ad (PB c b) (ad (PB c b) (K 1))) .x

def eP (c b : PE) (k : Nat) : PE := ad (ad (R1 c b) (R2 c b k)) (R3 c b)

theorem eP_1 (c b : PE) (k n : Nat) : pe (R1 c b) n <= pe (eP c b k) n :=
  Nat.le_trans (Nat.le_add_right (pe (R1 c b) n) (pe (R2 c b k) n))
    (Nat.le_add_right (pe (R1 c b) n + pe (R2 c b k) n) (pe (R3 c b) n))

theorem eP_2 (c b : PE) (k n : Nat) : pe (R2 c b k) n <= pe (eP c b k) n :=
  Nat.le_trans (Nat.le_add_left (pe (R2 c b k) n) (pe (R1 c b) n))
    (Nat.le_add_right (pe (R1 c b) n + pe (R2 c b k) n) (pe (R3 c b) n))

theorem eP_3 (c b : PE) (k n : Nat) : pe (R3 c b) n <= pe (eP c b k) n :=
  Nat.le_add_left (pe (R3 c b) n) (pe (R1 c b) n + pe (R2 c b k) n)

/-! ## The law -/

theorem reg_law_n (kf : Nat -> Nat) (c : PE) : RegLawU RMN (fun a u => enc u a) encRn kf c := by
  intro A b
  refine Exists.intro (RS b, [CompP (A.1 :: A.2) b, TKS]) (Exists.intro (eP c b (A.1 :: A.2).length) ?_)
  intro e' he n s1 adv z hz hs hk
  have hN : Nl kf n + s1.length <= pe (QN c) n := by
    show (n + (kf n + 1) * n) + s1.length <= (n + (pe c n + 1) * n) + pe c n
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right n (Nat.add_le_add_right hk 1)) n) hs
  have hK : (kf n + 1) * n <= pe (QK c) n := Nat.mul_le_mul_right n (Nat.add_le_add_right hk 1)
  show frun (RS b :: [CompP (A.1 :: A.2) b, TKS]) (pe e' n)
      (enc z (encRS (Nl kf n + s1.length) ((kf n + 1) * n) n (ones n ++ [false]) s1 adv)) =
    Option.map (tk n) (frun (A.1 :: A.2) (pe b (Nl kf n + s1.length))
      (enc (ones n ++ false :: ((tk ((kf n + 1) * n) z ++ s1) ++ dp ((kf n + 1) * n) z)) adv))
  rw [← ones_fc n ((tk ((kf n + 1) * n) z ++ s1) ++ dp ((kf n + 1) * n) z)]
  generalize Nl kf n + s1.length = N at hN ⊢
  generalize (kf n + 1) * n = Kk at hK ⊢
  have hpb : pe b N <= pe (PB c b) n := by
    show pe b N <= pe (comp b (QN c)) n
    rw [pe_comp]
    exact pe_mono _ _ hN b
  have hE : Found.Pnp36.ecost b N <= pe (PEc c b) n := by
    show _ <= pe (comp (Found.Pnp42.ecP b) (QN c)) n
    rw [pe_comp, ← Found.Pnp42.ecP_pe N b]
    exact pe_mono _ _ hN _
  have hPl : (ones n ++ [false]).length = n + 1 := by rw [len_app, ones_len]; rfl
  have h1 : rsB z.length (ones n ++ [false]).length s1.length Kk n N (pe b N + 1) (Found.Pnp36.ecost b N) <= pe e' n := by
    rw [hPl]
    refine Nat.le_trans ?_ (Nat.le_trans (eP_1 c b _ n) (he n))
    rw [R1, rsP_pe]
    exact rsB_mono _ _ _ _ _ _ _ _ _ _ _ _ _ _ hz hs hK hN (Nat.add_le_add_right hpb 1) hE
  have rs := rs_res b N Kk n (ones n ++ [false]) s1 adv z (pe e' n) h1
  generalize ((ones n ++ [false]) ++ ((tk Kk z ++ s1) ++ dp Kk z)) = W0 at rs ⊢
  show Found.Owf124.pick (resRM (RS b) (pe e' n) (enc z (encRS N Kk n (ones n ++ [false]) s1 adv)))
    (frun [CompP (A.1 :: A.2) b, TKS] (pe e' n)) none = _
  rw [rs]
  show Found.Owf124.pick (resRM (CompP (A.1 :: A.2) b) (pe e' n) (enc (tr N) (enc (tk (pe b N + 1) (enc W0 adv)) (tr n))))
    (frun [TKS] (pe e' n)) none = Option.map (tk n) (frun (A.1 :: A.2) (pe b N) (enc W0 adv))
  have loc : frun (A.1 :: A.2) (pe b N) (tk (pe b N + 1) (enc W0 adv)) = frun (A.1 :: A.2) (pe b N) (enc W0 adv) :=
    Found.Owf141.frun_local A.1 A.2 (pe b N) _ _ (by rw [← Found.Owf158.tk_eq]; exact Found.Owf143.tk_tk _ _)
  rw [← loc]
  cases hy : frun (A.1 :: A.2) (pe b N) (tk (pe b N + 1) (enc W0 adv)) with
  | none =>
    rw [compP_none _ b N _ (tr n) hy (pe e' n)]
    rfl
  | some y =>
    have hu : (tk (pe b N + 1) (enc W0 adv)).length <= pe (PB c b) n + 1 := by
      rw [← Found.Owf158.tk_eq]
      exact Nat.le_trans (Found.Owf143.tk_len _ _) (Nat.add_le_add_right hpb 1)
    have hb : bndP (A.1 :: A.2).length b N (tk (pe b N + 1) (enc W0 adv)).length (tr n).length <= pe e' n := by
      rw [bndP_eq]
      refine Nat.le_trans ?_ (Nat.le_trans (eP_2 c b _ n) (he n))
      rw [R2, bndQP_pe]
      exact bndQ_mono _ _ _ _ _ _ _ _ _ _ _ hN hu (Nat.le_of_eq (Found.Pnp23.tr_len n)) hpb hE
    rw [compP_some _ b N _ (tr n) y (pe e' n) hb hy]
    have hyl : y.length <= pe (PB c b) n + (pe (PB c b) n + 1) :=
      Nat.le_trans (frun_len _ _ _ _ hy) (Nat.add_le_add hpb hu)
    have ht : tkB y.length n <= pe e' n := by
      refine Nat.le_trans ?_ (Nat.le_trans (eP_3 c b _ n) (he n))
      rw [R3, tkP_pe]
      exact tkB_mono _ _ n hyl
    show Found.Owf124.pick (resRM TKS (pe e' n) (enc y (tr n))) (frun [] (pe e' n)) none = _
    rw [tks_res n y (pe e' n) ht, Found.Owf158.tk_eq]
    rfl

end Found.Owf160

#print axioms Found.Owf160.ones_fc
#print axioms Found.Owf160.ones_len
#print axioms Found.Owf160.bndP_eq
#print axioms Found.Owf160.f4
#print axioms Found.Owf160.f3
#print axioms Found.Owf160.bndQ_mono
#print axioms Found.Owf160.tkB_mono
#print axioms Found.Owf160.rsB_mono
#print axioms Found.Owf160.rsP_pe
#print axioms Found.Owf160.bndQP_pe
#print axioms Found.Owf160.tkP_pe
#print axioms Found.Owf160.eP_1
#print axioms Found.Owf160.eP_2
#print axioms Found.Owf160.eP_3
#print axioms Found.Owf160.reg_law_n
