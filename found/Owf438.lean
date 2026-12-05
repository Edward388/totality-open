/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 438. found/Owf438 -- the decider's test on pairs, with its parameters in the advice
  (T332, Liu--Pass forward for general one-way functions, B6-f 21).

  The test of Owf429.fwd_errs is a computed bit Tg on pairs <x, Wt> for every pair.  The advice
  Wt carries m, the copied tail w (e(m) = N - Np N bits, N = (spl m).2) and the decider's advice
  adv (at most pe b m + 1 bits) through lengths only:
      Wt = 0^(B(m) - e(m)) ++ (w ++ adv),   B = (x + 1) (b + x + 2),
  so |Wt| = B(m) + |adv| and m = nOf B |Wt| (B(m) + pe b m + 1 < B(m + 1)).  Then
      Tg <x, Wt> = testT D b m adv (x ++ w)       (Owf354, the decider's answer is at most N),
  computed by the stage words of Owf354.cf_tD:
    * Bp, mono_B, gap_B, nOf_B, eN, eN_le, Wv, len_Wv, Tg, Tg_val, cf_Tg.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf437

namespace Found.Owf438

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf20 (zs)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf220 (IsU)
open Found.Owf226 (IsTupF)
open Found.Owf272 (pk)
open Found.Owf300 (spl spl_inv)
open Found.Owf305 (bitv)
open Found.Owf325 (pk0 pkS)
open Found.Owf436 (Np)

def Bp (b : PE) : PE := .mul (.add .x (.c 1)) (.add (.add b .x) (.c 2))

theorem mono_B (b : PE) (p q : Nat) (h : p <= q) : pe (Bp b) p <= pe (Bp b) q := pe_mono p q h (Bp b)

theorem id_B (b : PE) (p : Nat) : p <= pe (Bp b) p := by
  show p <= (p + 1) * (pe b p + p + 2)
  refine Nat.le_trans (Nat.le_succ p) (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ ?_))
  exact Nat.le_add_left 1 _

theorem gap_B (b : PE) (p : Nat) : pe (Bp b) p + (pe b p + 1) < pe (Bp b) (p + 1) := by
  show (p + 1) * (pe b p + p + 2) + (pe b p + 1) < (p + 1 + 1) * (pe b (p + 1) + (p + 1) + 2)
  have h1 : pe b p + p + 2 <= pe b (p + 1) + (p + 1) + 2 :=
    Nat.add_le_add_right (Nat.add_le_add (pe_mono _ _ (Nat.le_succ p) b) (Nat.le_succ p)) 2
  refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left _ h1)
  have e : (p + 1 + 1) * (pe b p + p + 2) = (p + 1) * (pe b p + p + 2) + (pe b p + 1) + (p + 1) := by
    generalize pe b p = a
    lib_nat
  rw [e]
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.add_le_add_left (Nat.le_add_left 1 p) _)

theorem nOf_B (b : PE) (p l : Nat) (hl : l <= pe b p + 1) : nOf (pe (Bp b)) (pe (Bp b) p + l) = p :=
  Found.Owf436.nOf_eq (pe (Bp b)) (mono_B b) (id_B b) p _ (Nat.le_add_right _ _)
    (Nat.lt_of_le_of_lt (Nat.add_le_add_left hl _) (gap_B b p))

def eN (m : Nat) : Nat := (spl m).2 - Np (spl m).2

theorem eN_le (b : PE) (m : Nat) : eN m <= pe (Bp b) m :=
  Nat.le_trans (Found.Owf379.sub_le' _ _) (Nat.le_trans (Found.Owf353.N_le m) (id_B b m))

def Wv (b : PE) (m : Nat) (w adv : List Bool) : List Bool := zs (pe (Bp b) m - eN m) ++ (w ++ adv)

theorem len_Wv (b : PE) (m : Nat) (w adv : List Bool) (hw : w.length = eN m) :
    (Wv b m w adv).length = pe (Bp b) m + adv.length := by
  unfold Wv
  rw [Found.Owf37.len_app, Found.Owf37.len_app, Found.Owf20.len_zs, hw, <- Nat.add_assoc,
    Nat.add_comm (pe (Bp b) m - eN m), Found.Owf379.sub_ok _ _ (eN_le b m)]

section
variable (D : RMN.Prog) (b : PE)

def mW (y : List Bool) : Nat := nOf (pe (Bp b)) (pk 1 y).length

def Tg (y : List Bool) : Bool :=
  Found.Owf354.testT D b (mW b y) (dp (pe (Bp b) (mW b y)) (pk 1 y))
    (pk 0 y ++ tk (eN (mW b y)) (dp (pe (Bp b) (mW b y) - eN (mW b y)) (pk 1 y)))

theorem Tg_val (m : Nat) (x w adv : List Bool) (hw : w.length = eN m) (ha : adv.length <= pe b m + 1) :
    Tg D b (enc x (enc (Wv b m w adv) [])) = Found.Owf354.testT D b m adv (x ++ w) := by
  have hp1 : pk 1 (enc x (enc (Wv b m w adv) [])) = Wv b m w adv := by rw [pkS, pk0]
  have hp0 : pk 0 (enc x (enc (Wv b m w adv) [])) = x := pk0 _ _
  have hm : mW b (enc x (enc (Wv b m w adv) [])) = m := by
    unfold mW
    rw [hp1, len_Wv b m w adv hw]
    exact nOf_B b m _ ha
  unfold Tg
  rw [hm, hp1, hp0]
  have hz : (zs (pe (Bp b) m - eN m)).length = pe (Bp b) m - eN m := Found.Owf20.len_zs _
  have h1 : dp (pe (Bp b) m - eN m) (Wv b m w adv) = w ++ adv := Found.Owf44.dp_app' _ _ _ hz
  have h2 : dp (pe (Bp b) m) (Wv b m w adv) = adv := by
    unfold Wv
    rw [<- Found.Owf140.app_assoc']
    refine Found.Owf44.dp_app' _ _ _ ?_
    rw [Found.Owf37.len_app, hz, hw, Nat.add_comm, Found.Owf379.sub_ok _ _ (eN_le b m)]
  rw [h1, h2, Found.Owf44.tk_app' _ w adv hw]

theorem tup2 (y : List Bool) (h : Found.Owf222.IsP y) : IsTupF 2 y := by
  have ⟨a, c, e⟩ := h
  rw [e]
  exact Found.Owf276.tup_enc 1 _ _ (Found.Owf276.tup_enc 0 _ _ True.intro)

theorem cf_pkP (k : Nat) (hk : k + 1 <= 2) : CompF Found.Owf222.IsP (pk k) :=
  cf_mono (IsTupF (k + 1)) Found.Owf222.IsP (pk k) (Found.Owf226.cf_proj k) (fun y h => by
    have ⟨d, hd⟩ := Found.Owf10.exists_add _ _ hk
    have h2 := tup2 y h
    rw [<- hd] at h2
    exact Found.Owf227.tup_down d (k + 1) y h2)

theorem cf_Tg : CompF Found.Owf222.IsP (fun y => tr (bitv (Tg D b y))) := by
  let P := Found.Owf222.IsP
  have c0 : CompF P (pk 0) := cf_pkP 0 (Nat.le_succ 1)
  have c1 : CompF P (pk 1) := cf_pkP 1 (Nat.le_refl 2)
  have cL : CompF P (fun y => tr (pk 1 y).length) :=
    cf_comp P (fun _ => True) (pk 1) _ c1 (Found.Owf222.cf_len _) (fun _ _ => trivial)
  have cm : CompF P (fun y => tr (mW b y)) := by
    have h := cf_comp P IsU _ (fun u => tr (nOf (pe (Bp b)) u.length)) cL
      (Found.Owf282.cf_nOf (pe (Bp b)) (Found.Owf220.cf_poly (Bp b))) (fun _ _ => Exists.intro _ rfl)
    exact cf_ext P _ _ h (fun y _ => by
      show tr (nOf (pe (Bp b)) (pk 1 y).length) = tr (nOf (pe (Bp b)) (tr (pk 1 y).length).length)
      rw [tr_len])
  have cB : CompF P (fun y => tr (pe (Bp b) (mW b y))) := by
    have h := cf_comp P IsU _ (fun u => tr (pe (Bp b) u.length)) cm (Found.Owf220.cf_poly (Bp b))
      (fun _ _ => Exists.intro _ rfl)
    exact cf_ext P _ _ h (fun y _ => by
      show tr (pe (Bp b) (mW b y)) = tr (pe (Bp b) (tr (mW b y)).length)
      rw [tr_len])
  have cN : CompF P (fun y => tr (spl (mW b y)).2) := by
    have cS := cf_comp P (fun _ => True) _ _ cm Found.Owf303.cf_spl (fun _ _ => trivial)
    have h := cf_comp P Found.Owf302.IsS _ (pk 1) cS (Found.Owf302.cf_pkS 1 1 rfl)
      (fun _ _ => Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
    exact cf_ext P _ _ h (fun y _ => by
      show tr (spl (mW b y)).2 = pk 1 (Found.Owf302.sst (spl (tr (mW b y)).length).1 (spl (tr (mW b y)).length).2
        (Found.Pnp9.pow2 (spl (tr (mW b y)).length).1))
      rw [Found.Owf302.p1_s, tr_len])
  have cNp : CompF P (fun y => tr (Np (spl (mW b y)).2)) := by
    have h := cf_comp P (fun _ => True) _ _ cN (Found.Owf436.cf_Np (fun _ => True)) (fun _ _ => trivial)
    exact cf_ext P _ _ h (fun y _ => by
      show tr (Np (spl (mW b y)).2) = tr (Np (tr (spl (mW b y)).2).length)
      rw [tr_len])
  have cE : CompF P (fun y => tr (eN (mW b y))) := by
    have h := Found.Owf275.cf_dp2 P _ _ cNp cN (fun y => Np (spl (mW b y)).2) (fun _ _ => rfl)
    exact cf_ext P _ _ h (fun y _ => by
      show tr ((spl (mW b y)).2 - Np (spl (mW b y)).2) = dp (Np (spl (mW b y)).2) (tr (spl (mW b y)).2)
      rw [Found.Owf391.dp_tr])
  have cBE : CompF P (fun y => tr (pe (Bp b) (mW b y) - eN (mW b y))) := by
    have h := Found.Owf275.cf_dp2 P _ _ cE cB (fun y => eN (mW b y)) (fun _ _ => rfl)
    exact cf_ext P _ _ h (fun y _ => (Found.Owf391.dp_tr _ _).symm)
  have cadv : CompF P (fun y => dp (pe (Bp b) (mW b y)) (pk 1 y)) :=
    Found.Owf275.cf_dp2 P _ _ cB c1 (fun y => pe (Bp b) (mW b y)) (fun _ _ => rfl)
  have cr : CompF P (fun y => dp (pe (Bp b) (mW b y) - eN (mW b y)) (pk 1 y)) :=
    Found.Owf275.cf_dp2 P _ _ cBE c1 (fun y => pe (Bp b) (mW b y) - eN (mW b y)) (fun _ _ => rfl)
  have cw : CompF P (fun y => tk (eN (mW b y)) (dp (pe (Bp b) (mW b y) - eN (mW b y)) (pk 1 y))) :=
    Found.Owf275.cf_tk2 P _ _ cE cr (fun y => eN (mW b y)) (fun _ _ => rfl)
  have cIn : CompF P (fun y => Found.Owf354.dIn (pk 0 y)
      (tk (eN (mW b y)) (dp (pe (Bp b) (mW b y) - eN (mW b y)) (pk 1 y))) (mW b y)
      (dp (pe (Bp b) (mW b y)) (pk 1 y))) :=
    Found.Owf274.cf_cons2 P _ _ c0 (Found.Owf274.cf_cons2 P _ _ cw (Found.Owf274.cf_cons2 P _ _ cm
      (Found.Owf274.cf_cons2 P _ _ cadv (Found.Owf222.cf_nil P))))
  have cT := cf_comp P Found.Owf354.IsDIn _ _ cIn (Found.Owf354.cf_tD D b) (fun y _ =>
    Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))))
  exact cf_ext P _ _ cT (fun y _ => (Found.Owf354.tD_val D b _ _ _ _).symm)

end

end Found.Owf438

#print axioms Found.Owf438.mono_B
#print axioms Found.Owf438.id_B
#print axioms Found.Owf438.gap_B
#print axioms Found.Owf438.nOf_B
#print axioms Found.Owf438.eN_le
#print axioms Found.Owf438.len_Wv
#print axioms Found.Owf438.Tg_val
#print axioms Found.Owf438.tup2
#print axioms Found.Owf438.cf_pkP
#print axioms Found.Owf438.cf_Tg
