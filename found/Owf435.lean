/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 435. found/Owf435 -- the generator Gz is computed
  (T332, Liu--Pass forward for general one-way functions, B6-f 18).

  From w: n = nOf (Nl kI) |w| (Owf282.cf_nOf with the polynomial n + (n+1) n), x = tk n w,
  s = dp n w, lgC n (Owf279.cf_lgU), K = kfG lgC n s (the KV stage Owf197.compR_kv),
  n + 1 - K as dp K 1^(n+1), f x, the products K n and (n + 1 - K) |f x| (Owf274.cf_mul2),
  padTo M l = l ++ 0^(M - |l|), and the two hashes by the RTS stage (Owf224.cf_rT):
    * padTo_zs, IsKV, kvF, cf_kv, the stage words nT .. GzT, KT_val, GzT_eq, nT_u, uK, ud;
    * L_cn .. L_cr2, cf_GzT;
    * comp_Gz: Comp f gives Comp (fun w => true :: Gz f w).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf434

namespace Found.Owf435

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf20 (rT zs)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf)
open Found.Owf58 (Nl)
open Found.Owf81 (kI padTo)
open Found.Owf110 (kfG)
open Found.Owf123 (lgC)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext fE sE fE_enc sE_enc)
open Found.Owf220 (IsU)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2 cf_one cf_mul2)
open Found.Owf325 (pk0 pkS)
open Found.Owf420 (Gz)

theorem padTo_zs : forall (m : Nat) (l : List Bool), padTo m l = l ++ zs (m - l.length)
  | 0, l => by
    show l = l ++ zs (0 - l.length)
    rw [Found.Owf391.zsub]
    exact (Found.Owf198.app_nil' l).symm
  | m + 1, [] => congrArg (false :: ·) (padTo_zs m [])
  | m + 1, b :: l => by
    show b :: padTo m l = b :: (l ++ zs ((m + 1) - (l.length + 1)))
    rw [Found.Owf379.ss, padTo_zs m l]

def IsKV (z : List Bool) : Prop :=
  Exists fun x => Exists fun n => Exists fun s => z = enc (tr (lgC n)) (enc x (enc (tr n) (enc s [])))

def kvF (z : List Bool) : List Bool := enc (tr (kfG lgC (pk 2 z).length (pk 3 z))) (sE z)

theorem cf_kv : CompF IsKV kvF :=
  Found.Owf188.compR_mono _ _ Found.Owf197.compR_kv (fun z y hzy => by
    have ⟨⟨x, n, s, hz⟩, hy⟩ := hzy
    refine Exists.intro x (Exists.intro n (Exists.intro s (And.intro hz ?_)))
    rw [hy, hz]
    unfold kvF
    rw [pkS, pkS, pk0, pkS, pkS, pkS, pk0, sE_enc, tr_len])

section
variable (f : List Bool -> List Bool)

def nT (w : List Bool) : List Bool := tr (nOf (Nl kI) w.length)
def xW (w : List Bool) : List Bool := tk (nT w).length w
def sW (w : List Bool) : List Bool := dp (nT w).length w
def lgT (w : List Bool) : List Bool := tr (lgC (nT w).length)
def inKV (w : List Bool) : List Bool := enc (lgT w) (enc (xW w) (enc (nT w) (enc (sW w) [])))
def KT (w : List Bool) : List Bool := fE (kvF (inKV w))
def dT (w : List Bool) : List Bool := dp (KT w).length (nT w ++ tr 1)
def fxW (w : List Bool) : List Bool := f (xW w)
def lfT (w : List Bool) : List Bool := tr (fxW f w).length
def mT (w : List Bool) : List Bool := tr ((dT w).length * (lfT f w).length)
def KnT (w : List Bool) : List Bool := tr ((KT w).length * (nT w).length)
def s2W (w : List Bool) : List Bool := dp (KnT w).length (sW w)
def zT (w : List Bool) : List Bool := dp (s2W w).length (mT f w)
def pdW (w : List Bool) : List Bool := s2W w ++ zs (zT f w).length
def r1W (w : List Bool) : List Bool := rT (KT w).length (xW w) (sW w)
def r2W (w : List Bool) : List Bool := rT (dT w).length (fxW f w) (pdW f w)
def GzT (w : List Bool) : List Bool := tr 1 ++ (sW w ++ (r1W w ++ r2W f w))

theorem KT_val (w : List Bool) : KT w = tr (kfG lgC (nOf (Nl kI) w.length) (sW w)) := by
  unfold KT kvF inKV
  rw [fE_enc, pkS, pkS, pk0, pkS, pkS, pkS, pk0]
  unfold nT
  rw [tr_len]

theorem GzT_eq (w : List Bool) : GzT f w = true :: Gz f w := by
  have hn : (nT w).length = nOf (Nl kI) w.length := tr_len _
  have hK : (KT w).length = kfG lgC (nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w) := by
    rw [KT_val, tr_len]
    unfold sW
    rw [hn]
  have hd : (dT w).length = nOf (Nl kI) w.length + 1 - kfG lgC (nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w) := by
    unfold dT
    rw [hK]
    unfold nT
    rw [Found.Owf390.tr_succ, Found.Owf391.dp_tr, tr_len]
  have hx : xW w = tk (nOf (Nl kI) w.length) w := by unfold xW; rw [hn]
  have hs : sW w = dp (nOf (Nl kI) w.length) w := by unfold sW; rw [hn]
  have hs2 : s2W w = dp (kfG lgC (nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w) * nOf (Nl kI) w.length)
      (dp (nOf (Nl kI) w.length) w) := by
    unfold s2W KnT
    rw [tr_len, hK, hn, hs]
  have hp : pdW f w = padTo ((nOf (Nl kI) w.length + 1 - kfG lgC (nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w)) *
      (f (tk (nOf (Nl kI) w.length) w)).length) (dp (kfG lgC (nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w) *
        nOf (Nl kI) w.length) (dp (nOf (Nl kI) w.length) w)) := by
    unfold pdW zT mT lfT fxW
    rw [Found.Owf391.dp_tr, tr_len, hd, hs2, hx, padTo_zs, tr_len]
  unfold GzT r1W r2W fxW
  rw [hp, hd, hK, hx, hs]
  rfl

theorem nT_u (w : List Bool) : nT w = tr (nT w).length := by unfold nT; rw [tr_len]

section
variable (P : List Bool -> Prop)

theorem L_cn : CompF P nT := by
  have h := cf_comp P IsU (fun o => tr o.length) (fun u => tr (nOf (Nl kI) u.length))
    (Found.Owf222.cf_len P) (Found.Owf282.cf_nOf (Nl kI) (Found.Owf220.cf_poly Found.Owf279.nlP))
    (fun o _ => Exists.intro _ rfl)
  exact cf_ext P _ _ h (fun o _ => by show tr (nOf (Nl kI) o.length) = tr (nOf (Nl kI) (tr o.length).length); rw [tr_len])

theorem L_cx : CompF P xW :=
  Found.Owf391.cf_tkU P nT _ (L_cn P) (Found.Owf219.cf_id P) (fun w _ => Exists.intro _ (nT_u w))

theorem L_cs : CompF P sW :=
  Found.Owf391.cf_dpU P nT _ (L_cn P) (Found.Owf219.cf_id P) (fun w _ => Exists.intro _ (nT_u w))

theorem L_cl : CompF P lgT :=
  cf_comp P IsU nT (fun u => tr (lgC u.length)) (L_cn P) Found.Owf279.cf_lgU (fun w _ => Exists.intro _ (nT_u w))

theorem L_cIn : CompF P inKV :=
  cf_cons2 P _ _ (L_cl P) (cf_cons2 P _ _ (L_cx P) (cf_cons2 P _ _ (L_cn P)
    (cf_cons2 P _ _ (L_cs P) (Found.Owf222.cf_nil P))))

theorem L_cK : CompF P KT := by
  have cKV : CompF P (fun w => kvF (inKV w)) := cf_comp P IsKV inKV kvF (L_cIn P) cf_kv (fun w _ =>
    Exists.intro (xW w) (Exists.intro (nT w).length (Exists.intro (sW w)
      (congrArg (fun q => enc (lgT w) (enc (xW w) (enc q (enc (sW w) [])))) (nT_u w)))))
  exact cf_comp P Found.Owf219.IsE _ fE cKV Found.Owf219.cf_fst (fun w _ => Exists.intro _ (Exists.intro _ rfl))

theorem uK (w : List Bool) : KT w = tr (KT w).length := by rw [KT_val, tr_len]

theorem L_cd : CompF P dT := by
  have c1 : CompF P (fun w => nT w ++ tr 1) := cf_app2 P nT (fun _ => tr 1) (L_cn P) (cf_one P)
  have c := Found.Owf391.cf_dpU P KT (fun w => nT w ++ tr 1) (L_cK P) c1
    (fun w _ => Exists.intro (KT w).length (uK w))
  exact c

theorem ud (w : List Bool) : dT w = tr (dT w).length := by
  unfold dT nT
  rw [Found.Owf390.tr_succ, Found.Owf391.dp_tr, tr_len]

theorem L_cKn : CompF P KnT :=
  cf_mul2 P nT KT (L_cn P) (L_cK P) (fun w => (nT w).length) (fun w => (KT w).length) (fun w _ => nT_u w) (fun w _ => uK w)

theorem L_cs2 : CompF P s2W :=
  Found.Owf391.cf_dpU P KnT sW (L_cKn P) (L_cs P) (fun _ _ => Exists.intro _ rfl)

theorem L_cr1 : CompF P r1W := by
  have cI3 : CompF P (fun w => Found.Owf391.t3 (KT w) (xW w) (sW w)) :=
    cf_cons2 P _ _ (L_cK P) (cf_cons2 P _ _ (L_cx P) (cf_cons2 P _ _ (L_cs P) (Found.Owf222.cf_nil P)))
  have cR := cf_comp P Found.Owf224.IsRT _ _ cI3 Found.Owf224.cf_rT (fun w _ =>
    Exists.intro (KT w).length (Exists.intro (xW w) (Exists.intro (sW w)
      (congrArg (fun q => enc q (enc (xW w) (enc (sW w) []))) (uK w)))))
  exact cf_ext P _ _ cR (fun w _ => by
    show rT (KT w).length (xW w) (sW w) = rT (fE (Found.Owf391.t3 (KT w) (xW w) (sW w))).length
      (fE (sE (Found.Owf391.t3 (KT w) (xW w) (sW w)))) (fE (sE (sE (Found.Owf391.t3 (KT w) (xW w) (sW w)))))
    unfold Found.Owf391.t3
    rw [sE_enc, sE_enc, fE_enc, fE_enc, fE_enc])

variable (hf : Comp f)
include hf

theorem L_cfx : CompF P (fxW f) :=
  cf_comp P (fun _ => True) xW f (L_cx P) (Found.Owf225.comp_cf _ f hf) (fun _ _ => trivial)

theorem L_cm : CompF P (mT f) := by
  have clf : CompF P (lfT f) := cf_comp P (fun _ => True) (fxW f) (fun z => tr z.length) (L_cfx f P hf)
    (Found.Owf222.cf_len _) (fun _ _ => trivial)
  exact cf_mul2 P (lfT f) dT clf (L_cd P) (fun w => (lfT f w).length) (fun w => (dT w).length)
    (fun w _ => by unfold lfT; rw [tr_len]) (fun w _ => ud w)

theorem L_cpd : CompF P (pdW f) := by
  have cls2 : CompF P (fun w => tr (s2W w).length) := cf_comp P (fun _ => True) s2W (fun z => tr z.length) (L_cs2 P)
    (Found.Owf222.cf_len _) (fun _ _ => trivial)
  have cz : CompF P (zT f) := Found.Owf275.cf_dp2 P _ (mT f) cls2 (L_cm f P hf) (fun w => (s2W w).length) (fun _ _ => rfl)
  have czs : CompF P (fun w => zs (zT f w).length) := cf_comp P IsU (zT f) (fun z => zs z.length) cz
    Found.Owf280.cf_zsU (fun w _ => Exists.intro _ (by unfold zT mT; rw [Found.Owf391.dp_tr]))
  exact cf_app2 P _ _ (L_cs2 P) czs

theorem L_cr2 : CompF P (r2W f) := by
  have cI3 : CompF P (fun w => Found.Owf391.t3 (dT w) (fxW f w) (pdW f w)) :=
    cf_cons2 P _ _ (L_cd P) (cf_cons2 P _ _ (L_cfx f P hf) (cf_cons2 P _ _ (L_cpd f P hf) (Found.Owf222.cf_nil P)))
  have cR := cf_comp P Found.Owf224.IsRT _ _ cI3 Found.Owf224.cf_rT (fun w _ =>
    Exists.intro (dT w).length (Exists.intro (fxW f w) (Exists.intro (pdW f w)
      (congrArg (fun q => enc q (enc (fxW f w) (enc (pdW f w) []))) (ud w)))))
  exact cf_ext P _ _ cR (fun w _ => by
    show rT (dT w).length (fxW f w) (pdW f w) = rT (fE (Found.Owf391.t3 (dT w) (fxW f w) (pdW f w))).length
      (fE (sE (Found.Owf391.t3 (dT w) (fxW f w) (pdW f w)))) (fE (sE (sE (Found.Owf391.t3 (dT w) (fxW f w) (pdW f w)))))
    unfold Found.Owf391.t3
    rw [sE_enc, sE_enc, fE_enc, fE_enc, fE_enc])

theorem cf_GzT : CompF P (GzT f) :=
  cf_app2 P _ _ (cf_one P) (cf_app2 P _ _ (L_cs P) (cf_app2 P _ _ (L_cr1 P) (L_cr2 f P hf)))

end

variable (hf : Comp f)
include hf

theorem comp_Gz : Comp (fun w => true :: Gz f w) :=
  Found.Owf307.comp_of_cf _ (cf_ext _ _ _ (cf_GzT f _ hf) (fun w _ => (GzT_eq f w).symm))

end

end Found.Owf435

#print axioms Found.Owf435.padTo_zs
#print axioms Found.Owf435.cf_kv
#print axioms Found.Owf435.KT_val
#print axioms Found.Owf435.GzT_eq
#print axioms Found.Owf435.nT_u
#print axioms Found.Owf435.L_cK
#print axioms Found.Owf435.uK
#print axioms Found.Owf435.ud
#print axioms Found.Owf435.L_cr1
#print axioms Found.Owf435.L_cr2
#print axioms Found.Owf435.cf_GzT
#print axioms Found.Owf435.comp_Gz
