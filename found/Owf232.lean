/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 232. found/Owf232 -- the bounded hybrid law holds in RMN (T332L, the general
  generator, P5c 5).

  The advice for D' is encRN n j r a = <1^n, [], [], enc 1^j (enc r a)>.  The first stage TrS
  (Owf143) cuts the input to enc (tk K (enc u (enc 1^j (enc r a)))) 1^n with K = pe b0 n + 1
  large enough that only a is cut.  Then a CompF map (cf_hOut) builds
  enc (tk (pe b n + 1) (enc (r ++ (tk 1 u ++ Gk G j (dp 1 u))) a')) 1^n, and CompN runs D
  (Owf139.pre_acc); D at budget pe b n reads only the first pe b n + 1 bits (Owf141.acc_local).
    * tk_zero, tkk, tkA, tkP, tk_enc, tk_tail: prefix facts;
    * zH, QH, the map hOut and its value v_out, cf_hOut;
    * hyb_law_n: HybLawN RMN for every computable G stretching by one bit.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf230
import found.Owf231

namespace Found.Owf232

open Found.Pnp3 (PE pe pe_mono pe_comp)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Owf4 (resRM)
open Found.Owf9 (Gk hd tl)
open Found.Owf125 (frun app_nil')
open Found.Owf139 (frun_le preB pre_acc)
open Found.Owf141 (tk acc_local)
open Found.Owf143 (TrS rU rU_pe trB_mono trs_res encPQu)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_pair cf_mono IsE cf_fst cf_drop IsE2 cf_app IsSp cf_split)
open Found.Owf220 (IsU cf_poly)
open Found.Owf221 (IsE3 cf_third sndF appF splitF appA)
open Found.Owf222 (IsP cf_cons cf_len)
open Found.Owf227 (thr consF splitF_val thr_val appF_val consF_val)
open Found.Owf230 (IsJS cf_Gk)
open Found.Owf231 (HybLawN)

/-! ## Prefix facts (Owf141.tk) -/

theorem tk_zero : forall l : List Bool, tk 0 l = []
  | [] => rfl
  | _ :: _ => rfl

theorem tkk : forall (m K : Nat) (l : List Bool), m <= K -> tk m (tk K l) = tk m l
  | 0, _, l, _ => (tk_zero _).trans (tk_zero l).symm
  | m + 1, 0, _, h => absurd h (Nat.not_succ_le_zero m)
  | _ + 1, _ + 1, [], _ => rfl
  | m + 1, K + 1, b :: l, h => congrArg (b :: ·) (tkk m K l (Nat.le_of_succ_le_succ h))

theorem tkA (K : Nat) (a : List Bool) :
    forall (X : List Bool) (m : Nat), m <= K + X.length -> tk m (X ++ tk K a) = tk m (X ++ a)
  | [], m, h => tkk m K a h
  | _ :: _, 0, _ => (tk_zero _).trans (tk_zero _).symm
  | x :: X, m + 1, h => congrArg (x :: ·) (tkA K a X m (Nat.le_of_succ_le_succ h))

theorem tkP : forall (l w : List Bool) (k : Nat), tk (l.length + k) (l ++ w) = l ++ tk k w
  | [], w, k => by
    show tk (0 + k) w = tk k w
    rw [Nat.zero_add]
  | x :: l, w, k => by
    show tk (l.length + 1 + k) (x :: (l ++ w)) = x :: (l ++ tk k w)
    have e : l.length + 1 + k = (l.length + k) + 1 := by
      generalize l.length = L
      lib_nat
    rw [e]
    exact congrArg (x :: ·) (tkP l w k)

theorem tk_enc (x w : List Bool) (m k : Nat) (hm : x.length = m) :
    tk (m + m + 2 + k) (enc x w) = enc x (tk k w) := by
  show tk (m + m + 2 + k) (dbl x ++ (true :: true :: w)) = dbl x ++ (true :: true :: tk k w)
  have e : m + m + 2 + k = (dbl x).length + (k + 2) := by
    rw [Found.Owf140.dbl_len, hm]
    lib_nat
  rw [e, tkP]
  rfl

theorem tk_tail (Y a : List Bool) (m K : Nat) (h : m <= K) : tk m (enc Y (tk K a)) = tk m (enc Y a) := by
  show tk m (dbl Y ++ ([true, true] ++ tk K a)) = tk m (dbl Y ++ ([true, true] ++ a))
  rw [<- appA, <- appA]
  exact tkA K a _ m (Nat.le_trans h (Nat.le_add_right _ _))

/-! ## The hybrid map -/

def zH (u : List Bool) (j : Nat) (r t : List Bool) (n : Nat) : List Bool :=
  enc (enc u (enc (tr j) (enc r t))) (tr n)

def QH (z : List Bool) : Prop :=
  Exists fun u => Exists fun j => Exists fun r => Exists fun t => Exists fun n => z = zH u j r t n

def hT (z : List Bool) : List Bool := fE z
def hN (z : List Bool) : List Bool := sE z
def hU (z : List Bool) : List Bool := fE (hT z)
def hR1 (z : List Bool) : List Bool := sE (hT z)
def hJ (z : List Bool) : List Bool := fE (hR1 z)
def hR2 (z : List Bool) : List Bool := sE (hR1 z)
def hRr (z : List Bool) : List Bool := fE (hR2 z)
def hTt (z : List Bool) : List Bool := sE (hR2 z)
def hOne (z : List Bool) : List Bool := tr (pe (.c 1) (tr z.length).length)
def hSp (z : List Bool) : List Bool := splitF (enc (hOne z) (enc (hU z) []))
def hH1 (z : List Bool) : List Bool := fE (hSp z)
def hTl (z : List Bool) : List Bool := thr (hSp z)
def hGin (z : List Bool) : List Bool := enc (hJ z) (enc (hTl z) [])
def hGq (G : List Bool -> List Bool) (z : List Bool) : List Bool := Gk G (fE (hGin z)).length (sndF (hGin z))
def hY1 (G : List Bool -> List Bool) (z : List Bool) : List Bool := appF (enc (hH1 z) (enc (hGq G z) []))
def hY (G : List Bool -> List Bool) (z : List Bool) : List Bool := appF (enc (hRr z) (enc (hY1 G z) []))
def hW (G : List Bool -> List Bool) (z : List Bool) : List Bool := consF (enc (hY G z) (enc (hTt z) []))
def hK (B : PE) (z : List Bool) : List Bool := tr (pe B (hN z).length)
def hSp2 (G : List Bool -> List Bool) (B : PE) (z : List Bool) : List Bool := splitF (enc (hK B z) (enc (hW G z) []))
def hO (G : List Bool -> List Bool) (B : PE) (z : List Bool) : List Bool := fE (hSp2 G B z)
def hOut (G : List Bool -> List Bool) (B : PE) (z : List Bool) : List Bool := consF (enc (hO G B z) (enc (hN z) []))

section
variable (u : List Bool) (j : Nat) (r t : List Bool) (n : Nat)

theorem vT : hT (zH u j r t n) = enc u (enc (tr j) (enc r t)) := fE_enc _ _
theorem vN : hN (zH u j r t n) = tr n := sE_enc _ _
theorem vU : hU (zH u j r t n) = u := by
  show fE (hT (zH u j r t n)) = u
  rw [vT, fE_enc]
theorem vR1 : hR1 (zH u j r t n) = enc (tr j) (enc r t) := by
  show sE (hT (zH u j r t n)) = _
  rw [vT, sE_enc]
theorem vJ : hJ (zH u j r t n) = tr j := by
  show fE (hR1 (zH u j r t n)) = _
  rw [vR1, fE_enc]
theorem vR2 : hR2 (zH u j r t n) = enc r t := by
  show sE (hR1 (zH u j r t n)) = _
  rw [vR1, sE_enc]
theorem vRr : hRr (zH u j r t n) = r := by
  show fE (hR2 (zH u j r t n)) = _
  rw [vR2, fE_enc]
theorem vTt : hTt (zH u j r t n) = t := by
  show sE (hR2 (zH u j r t n)) = _
  rw [vR2, sE_enc]
theorem vSp : hSp (zH u j r t n) = enc (Found.Owf37.tk 1 u) (enc (tr 1) (enc (Found.Owf37.dp 1 u) [])) := by
  show splitF (enc (tr 1) (enc (hU (zH u j r t n)) [])) = _
  rw [vU, splitF_val]
theorem vGin : hGin (zH u j r t n) = enc (tr j) (enc (Found.Owf37.dp 1 u) []) := by
  show enc (hJ (zH u j r t n)) (enc (thr (hSp (zH u j r t n))) []) = _
  rw [vJ, vSp, thr_val]

theorem v_out (G : List Bool -> List Bool) (B : PE) :
    hOut G B (zH u j r t n) =
      enc (Found.Owf37.tk (pe B n) (enc (r ++ (Found.Owf37.tk 1 u ++ Gk G j (Found.Owf37.dp 1 u))) t)) (tr n) := by
  have eGq : hGq G (zH u j r t n) = Gk G j (Found.Owf37.dp 1 u) := by
    show Gk G (fE (hGin (zH u j r t n))).length (fE (sE (hGin (zH u j r t n)))) = _
    rw [vGin, fE_enc, sE_enc, fE_enc, tr_len]
  have eH1 : hH1 (zH u j r t n) = Found.Owf37.tk 1 u := by
    show fE (hSp (zH u j r t n)) = _
    rw [vSp, fE_enc]
  have eY1 : hY1 G (zH u j r t n) = Found.Owf37.tk 1 u ++ Gk G j (Found.Owf37.dp 1 u) := by
    show appF (enc (hH1 (zH u j r t n)) (enc (hGq G (zH u j r t n)) [])) = _
    rw [eH1, eGq, appF_val]
  have eY : hY G (zH u j r t n) = r ++ (Found.Owf37.tk 1 u ++ Gk G j (Found.Owf37.dp 1 u)) := by
    show appF (enc (hRr (zH u j r t n)) (enc (hY1 G (zH u j r t n)) [])) = _
    rw [vRr, eY1, appF_val]
  have eW : hW G (zH u j r t n) = enc (r ++ (Found.Owf37.tk 1 u ++ Gk G j (Found.Owf37.dp 1 u))) t := by
    show consF (enc (hY G (zH u j r t n)) (enc (hTt (zH u j r t n)) [])) = _
    rw [eY, vTt, consF_val]
  have eK : hK B (zH u j r t n) = tr (pe B n) := by
    show tr (pe B (hN (zH u j r t n)).length) = _
    rw [vN, tr_len]
  have eO : hO G B (zH u j r t n) =
      Found.Owf37.tk (pe B n) (enc (r ++ (Found.Owf37.tk 1 u ++ Gk G j (Found.Owf37.dp 1 u))) t) := by
    show fE (splitF (enc (hK B (zH u j r t n)) (enc (hW G (zH u j r t n)) []))) = _
    rw [eK, eW, splitF_val, fE_enc]
  show consF (enc (hO G B (zH u j r t n)) (enc (hN (zH u j r t n)) [])) = _
  rw [eO, vN, consF_val]

end

theorem cf_hOut (G : List Bool -> List Bool) (hG : Comp G) (hG1 : forall s : List Bool, (G s).length = s.length + 1)
    (B : PE) : CompF QH (hOut G B) := by
  have fstC : forall (a : List Bool -> List Bool), CompF QH a -> (forall z, QH z -> IsE (a z)) ->
      CompF QH (fun z => fE (a z)) := fun a ca h => cf_comp QH IsE a fE ca cf_fst h
  have sndC : forall (a : List Bool -> List Bool), CompF QH a -> (forall z, QH z -> IsE (a z)) ->
      CompF QH (fun z => sE (a z)) := fun a ca h => cf_comp QH IsE a sE ca cf_drop h
  have isE_sp : forall w, IsE (splitF w) := fun w => Exists.intro _ (Exists.intro _ rfl)
  have isE3_sp : forall w, IsE3 (splitF w) :=
    fun w => Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  have cZ : CompF QH (fun z => z) := Found.Owf219.cf_id QH
  have cT : CompF QH hT := fstC (fun z => z) cZ (fun z h => by
    have ⟨u, j, r, t, n, hz⟩ := h
    rw [hz]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cN : CompF QH hN := sndC (fun z => z) cZ (fun z h => by
    have ⟨u, j, r, t, n, hz⟩ := h
    rw [hz]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cU : CompF QH hU := fstC hT cT (fun z h => by
    have ⟨u, j, r, t, n, hz⟩ := h
    rw [hz, vT]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cR1 : CompF QH hR1 := sndC hT cT (fun z h => by
    have ⟨u, j, r, t, n, hz⟩ := h
    rw [hz, vT]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cJ : CompF QH hJ := fstC hR1 cR1 (fun z h => by
    have ⟨u, j, r, t, n, hz⟩ := h
    rw [hz, vR1]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cR2 : CompF QH hR2 := sndC hR1 cR1 (fun z h => by
    have ⟨u, j, r, t, n, hz⟩ := h
    rw [hz, vR1]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cRr : CompF QH hRr := fstC hR2 cR2 (fun z h => by
    have ⟨u, j, r, t, n, hz⟩ := h
    rw [hz, vR2]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cTt : CompF QH hTt := sndC hR2 cR2 (fun z h => by
    have ⟨u, j, r, t, n, hz⟩ := h
    rw [hz, vR2]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cOne : CompF QH hOne := cf_comp QH IsU (fun z => tr z.length) _ (cf_len QH) (cf_poly (.c 1))
    (fun z _ => Exists.intro _ rfl)
  have cSp : CompF QH hSp := cf_comp QH IsSp (fun z => enc (hOne z) (enc (hU z) [])) splitF
    (cf_pair QH hOne hU cOne cU) cf_split (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have cH1 : CompF QH hH1 := fstC hSp cSp (fun z _ => isE_sp _)
  have cTl : CompF QH hTl := cf_comp QH IsE3 hSp _ cSp cf_third (fun z _ => isE3_sp _)
  have cGin : CompF QH hGin := cf_pair QH hJ hTl cJ cTl
  have cGq : CompF QH (hGq G) := cf_comp QH IsJS hGin _ cGin (cf_Gk G hG hG1) (fun z h => by
    have ⟨u, j, r, t, n, hz⟩ := h
    rw [hz, vGin]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cY1 : CompF QH (hY1 G) := cf_comp QH IsE2 _ appF (cf_pair QH hH1 (hGq G) cH1 cGq) cf_app
    (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  have cY : CompF QH (hY G) := cf_comp QH IsE2 _ appF (cf_pair QH hRr (hY1 G) cRr cY1) cf_app
    (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  have cW : CompF QH (hW G) := cf_comp QH IsP _ consF (cf_pair QH (hY G) hTt cY cTt) cf_cons
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have cK : CompF QH (hK B) := cf_comp QH IsU hN (fun w => tr (pe B w.length)) cN (cf_poly B) (fun z h => by
    have ⟨u, j, r, t, n, hz⟩ := h
    rw [hz, vN]
    exact Exists.intro _ rfl)
  have cSp2 : CompF QH (hSp2 G B) := cf_comp QH IsSp _ splitF (cf_pair QH (hK B) (hW G) cK cW) cf_split
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have cO : CompF QH (hO G B) := fstC (hSp2 G B) cSp2 (fun z _ => isE_sp _)
  exact cf_comp QH IsP _ consF (cf_pair QH (hO G B) hN cO cN) cf_cons
    (fun z _ => Exists.intro _ (Exists.intro _ rfl))

/-! ## The law -/

def encRN (n j : Nat) (r a : List Bool) : List Bool := encPQu n [] [] (enc (tr j) (enc r a))

theorem y_eq (G : List Bool -> List Bool) (r u : List Bool) (j n : Nat) (hu : u.length = n + 1) :
    r ++ (Found.Owf37.tk 1 u ++ Gk G j (Found.Owf37.dp 1 u)) = r ++ hd u :: Gk G j (tl u) := by
  cases u with
  | nil => exact Nat.noConfusion hu
  | cons x w =>
    cases w with
    | nil => rfl
    | cons y w => rfl

theorem hyb_law_n (G : List Bool -> List Bool) (hG : Comp G) (hG1 : forall s : List Bool, (G s).length = s.length + 1)
    (L : PE) : HybLawN RMN (fun a u => enc u a) G encRN L := by
  intro D b
  have ⟨Fs, cf, hF⟩ := cf_hOut G hG hG1 (.add b (.c 1))
  let b0 : PE := .add (.add (.add (.mul (.c 2) .x) (.mul (.c 2) L)) b) (.c 6)
  let Bd : PE := .add (.add (.mul (.c 2) b0) .x) (.c 4)
  let rP : PE := .add (rU (.add .x (.c 1)) b0) (Found.Pnp3.comp cf Bd)
  refine Exists.intro (TrS b0, Fs ++ [Found.Owf132.CompN (D.1 :: D.2) b])
    (Exists.intro (preB rP (.add b (.c 1)) b (D.1 :: D.2).length) ?_)
  intro n j rr a u hjr hu
  have hK : (u.length + u.length + 2) + ((j + j + 2) + ((rr.length + rr.length + 2) + (pe b n + 1))) <= pe b0 n + 1 := by
    rw [hu]
    have m2 := Nat.mul_le_mul_left 2 hjr
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.add_le_add_right m2 (n + n + pe b n + 7)) (Nat.le_of_eq ?_))
    · generalize rr.length = R
      generalize pe b n = P
      lib_nat
    · show 2 * pe L n + (n + n + pe b n + 7) = 2 * n + 2 * pe L n + pe b n + 6 + 1
      generalize pe L n = Q
      generalize pe b n = P
      lib_nat
  have ⟨d, hdd⟩ := Found.Owf10.exists_add _ _ hK
  have eK : pe b0 n + 1 = (u.length + u.length + 2) + ((j + j + 2) + ((rr.length + rr.length + 2) + (pe b n + 1 + d))) := by
    rw [<- hdd]
    generalize u.length = U
    generalize rr.length = R
    generalize pe b n = P
    lib_nat
  have eT : tk (pe b0 n + 1) (enc u (enc (tr j) (enc rr a))) = enc u (enc (tr j) (enc rr (tk (pe b n + 1 + d) a))) := by
    rw [eK, tk_enc u _ u.length _ rfl, tk_enc (tr j) _ j _ (tr_len j), tk_enc rr _ rr.length _ rfl]
  let Y := rr ++ (Found.Owf37.tk 1 u ++ Gk G j (Found.Owf37.dp 1 u))
  let rho : List Bool -> List Bool := fun _ => Found.Owf37.tk (pe (.add b (.c 1)) n) (enc Y (tk (pe b n + 1 + d) a))
  have hlen : (enc (tk (pe b0 n + 1) (enc u (enc (tr j) (enc rr a)))) (tr n)).length <= pe Bd n := by
    rw [Found.Owf140.enc_len, tr_len]
    have a1 := Found.Owf143.tk_len (pe b0 n + 1) (enc u (enc (tr j) (enc rr a)))
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add a1 a1) 2) n) (Nat.le_of_eq ?_)
    show pe b0 n + 1 + (pe b0 n + 1) + 2 + n = 2 * pe b0 n + n + 4
    generalize pe b0 n = P
    lib_nat
  rw [eT] at hlen
  have hR : forall n' z, (n' = n /\ z = enc u (encRN n j rr a)) ->
      frun (TrS b0 :: Fs) (pe rP n') z = some (enc (rho z) (tr n')) := by
    intro n' z e
    have e1 := e.1
    have e2 := e.2
    rw [e1, e2]
    have ht : Found.Owf143.trB u.length n (pe b0 n + 1) (Found.Pnp36.ecost b0 n) <= pe rP n := by
      have a1 : Found.Owf143.trB u.length n (pe b0 n + 1) (Found.Pnp36.ecost b0 n) <= pe (rU (.add .x (.c 1)) b0) n := by
        rw [rU_pe]
        exact trB_mono _ _ _ _ _ (Nat.le_of_eq hu)
      exact Nat.le_trans a1 (Nat.le_add_right _ _)
    have hres := trs_res b0 n [] [] (enc (tr j) (enc rr a)) u (pe rP n) ht
    show Found.Owf124.pick (resRM (TrS b0) (pe rP n) (enc u (enc (tr n) (enc [] (enc [] (enc (tr j) (enc rr a)))))))
      (frun Fs (pe rP n)) none = _
    rw [hres]
    show frun Fs (pe rP n) (enc (tk (pe b0 n + 1) (enc ([] ++ (u ++ [])) (enc (tr j) (enc rr a)))) (tr n)) = _
    rw [app_nil']
    show frun Fs (pe rP n) (enc (tk (pe b0 n + 1) (enc u (enc (tr j) (enc rr a)))) (tr n)) = _
    rw [eT]
    have hf := hF (zH u j rr (tk (pe b n + 1 + d) a) n) (hOut G (.add b (.c 1)) (zH u j rr (tk (pe b n + 1 + d) a) n))
      (And.intro (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))))) rfl)
    rw [v_out] at hf
    refine frun_le Fs _ _ _ _ hf ?_
    show pe cf (zH u j rr (tk (pe b n + 1 + d) a) n).length <= pe (rU (.add .x (.c 1)) b0) n + pe (Found.Pnp3.comp cf Bd) n
    rw [pe_comp]
    exact Nat.le_trans (pe_mono _ _ hlen cf) (Nat.le_add_left _ _)
  have hl : forall n' z, (n' = n /\ z = enc u (encRN n j rr a)) -> (rho z).length <= pe (.add b (.c 1)) n' := by
    intro n' z e
    rw [e.1]
    show (Found.Owf37.tk (pe b n + 1) (enc Y (tk (pe b n + 1 + d) a))).length <= pe b n + 1
    rw [<- Found.Owf158.tk_eq]
    exact Found.Owf143.tk_len _ _
  have h1 := pre_acc (TrS b0 :: Fs) rP (.add b (.c 1)) rho (fun n' z => n' = n /\ z = enc u (encRN n j rr a)) hR hl
    (D.1 :: D.2) b n (enc u (encRN n j rr a)) (And.intro rfl rfl)
  refine h1.trans ?_
  refine acc_local (D.1 :: D.2) (pe b n) _ _ ?_
  show tk (pe b n + 1) (Found.Owf37.tk (pe b n + 1) (enc (rr ++ (Found.Owf37.tk 1 u ++ Gk G j (Found.Owf37.dp 1 u)))
    (tk (pe b n + 1 + d) a))) = tk (pe b n + 1) (enc (rr ++ hd u :: Gk G j (tl u)) a)
  rw [y_eq G rr u j n hu, <- Found.Owf158.tk_eq, Found.Owf143.tk_tk]
  exact tk_tail _ a _ _ (Nat.le_add_right _ _)

end Found.Owf232

#print axioms Found.Owf232.tk_zero
#print axioms Found.Owf232.tkk
#print axioms Found.Owf232.tkA
#print axioms Found.Owf232.tkP
#print axioms Found.Owf232.tk_enc
#print axioms Found.Owf232.tk_tail
#print axioms Found.Owf232.vT
#print axioms Found.Owf232.vN
#print axioms Found.Owf232.vU
#print axioms Found.Owf232.vR1
#print axioms Found.Owf232.vJ
#print axioms Found.Owf232.vR2
#print axioms Found.Owf232.vRr
#print axioms Found.Owf232.vTt
#print axioms Found.Owf232.vSp
#print axioms Found.Owf232.vGin
#print axioms Found.Owf232.v_out
#print axioms Found.Owf232.cf_hOut
#print axioms Found.Owf232.y_eq
#print axioms Found.Owf232.hyb_law_n
