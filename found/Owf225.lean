/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 225. found/Owf225 -- the block function RBu F n is computed, and so is the block
  map Gt (RBu F n) on full blocks (T332L, the general generator, P5b 11).

  G' F n u = F (tk n u) ++ (dp n u ++ rT 1 (tk n u) (dp n u)) is computed on the inputs
  <1^n, u> from a computable F (split, the RTS stage with m = 1, two appends); it agrees with
  RBu F n u = F w ++ (r ++ [ip w r]) when |u| = n + n (rt1_ip), so on inputs of length
  bl (n + n) t the block maps agree.
    * comp_cf: a computable map is CompF on every set;
    * gR, cf_gR: G' is computed; gR_len: its length bound;
    * gt_eq: Gt (G' F n) and Gt (RBu F n) agree on full blocks;
    * cf_GtR: CompF of (n, t, W) to Gt (G' F n) (n + n) t W.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf224

namespace Found.Owf225

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (tk dp len_tk len_dp len_app)
open Found.Owf20 (rT)
open Found.Owf83 (bl)
open Found.Owf94 (Gt)
open Found.Owf100 (RBu)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_pair cf_mono cf_ext IsE cf_fst IsE2 cf_app IsSp cf_split)
open Found.Owf220 (IsU cf_poly)
open Found.Owf221 (IsE3 cf_third sndF appF splitF IsG)
open Found.Owf222 (IsP cf_cons cf_len)
open Found.Owf223 (IsGt gtF cf_Gt)
open Found.Owf224 (IsRT cf_rT rt1_ip)

theorem comp_cf (P : List Bool -> Prop) (g : List Bool -> List Bool) (hg : Comp g) : CompF P g := by
  have ⟨Fs, cf, hF⟩ := hg
  exact Exists.intro Fs (Exists.intro cf (fun z y h => by rw [h.2]; exact hF z))

/-- The computed block function. -/
def gR (F : List Bool -> List Bool) (n : Nat) (u : List Bool) : List Bool :=
  F (tk n u) ++ (dp n u ++ rT 1 (tk n u) (dp n u))

def qSp (z : List Bool) : List Bool := splitF z
def qA (z : List Bool) : List Bool := fE (qSp z)
def qB (z : List Bool) : List Bool := fE (sE (sE (qSp z)))
def qOne (z : List Bool) : List Bool := tr (pe (.c 1) (tr z.length).length)
def qAB (z : List Bool) : List Bool := enc (qA z) (enc (qB z) [])
def qRin (z : List Bool) : List Bool := enc (fE (enc (qOne z) (enc (qAB z) []))) (fE (sE (enc (qOne z) (enc (qAB z) []))))
def qIp (z : List Bool) : List Bool := rT (fE (qRin z)).length (fE (sE (qRin z))) (fE (sE (sE (qRin z))))
def qTail (z : List Bool) : List Bool := appF (enc (qB z) (enc (qIp z) []))
def qOut (F : List Bool -> List Bool) (z : List Bool) : List Bool := appF (enc (F (qA z)) (enc (qTail z) []))

set_option maxHeartbeats 0 in
theorem cf_qOut (F : List Bool -> List Bool) (hF : Comp F) : CompF IsG (qOut F) := by
  have pSp : forall z, IsG z -> IsSp z := fun z h => h
  have cSp : CompF IsG qSp := cf_mono IsSp IsG _ cf_split pSp
  have cA : CompF IsG qA := cf_comp IsG IsE qSp fE cSp cf_fst (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have cB : CompF IsG qB := cf_comp IsG IsE3 qSp _ cSp cf_third
    (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro [] rfl))))
  have cOne : CompF IsG qOne := cf_comp IsG IsU (fun z => tr z.length) _ (cf_len IsG) (cf_poly (.c 1))
    (fun z _ => Exists.intro _ rfl)
  have cAB : CompF IsG qAB := cf_pair IsG qA qB cA cB
  have cRin : CompF IsG qRin := cf_comp IsG IsP (fun z => enc (qOne z) (enc (qAB z) [])) _ (cf_pair IsG qOne qAB cOne cAB)
    cf_cons (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have pRin : forall z, IsRT (qRin z) := fun z => by
    refine Exists.intro 1 (Exists.intro (qA z) (Exists.intro (qB z) ?_))
    show enc (fE (enc (qOne z) (enc (qAB z) []))) (fE (sE (enc (qOne z) (enc (qAB z) [])))) = _
    rw [fE_enc, sE_enc, fE_enc]
    rfl
  have cIp : CompF IsG qIp := cf_comp IsG IsRT qRin _ cRin cf_rT (fun z _ => pRin z)
  have cTail : CompF IsG qTail := cf_comp IsG IsE2 (fun z => enc (qB z) (enc (qIp z) [])) appF
    (cf_pair IsG qB qIp cB cIp) cf_app (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))
  exact cf_comp IsG IsE2 (fun z => enc (F (qA z)) (enc (qTail z) [])) appF
    (cf_pair IsG (fun z => F (qA z)) qTail (cf_comp IsG (fun _ => True) qA F cA (comp_cf _ F hF) (fun _ _ => True.intro))
      cTail) cf_app (fun z _ => Exists.intro _ (Exists.intro _ (Exists.intro [] rfl)))

theorem qOut_val (F : List Bool -> List Bool) (n : Nat) (u : List Bool) :
    qOut F (enc (tr n) (enc u [])) = gR F n u := by
  let z := enc (tr n) (enc u [])
  have hSp : qSp z = enc (tk n u) (enc (tr n) (enc (dp n u) [])) := by
    show enc (tk (fE z).length (fE (sE z))) (enc (fE z) (enc (dp (fE z).length (fE (sE z))) [])) = _
    show enc (tk (fE (enc (tr n) (enc u []))).length (fE (sE (enc (tr n) (enc u []))))) (enc (fE (enc (tr n) (enc u [])))
      (enc (dp (fE (enc (tr n) (enc u []))).length (fE (sE (enc (tr n) (enc u []))))) [])) = _
    rw [fE_enc, sE_enc, fE_enc, tr_len]
  have hA : qA z = tk n u := by
    show fE (qSp z) = _
    rw [hSp, fE_enc]
  have hB : qB z = dp n u := by
    show fE (sE (sE (qSp z))) = _
    rw [hSp, sE_enc, sE_enc, fE_enc]
  have hRin : qRin z = enc (tr 1) (enc (tk n u) (enc (dp n u) [])) := by
    show enc (fE (enc (qOne z) (enc (qAB z) []))) (fE (sE (enc (qOne z) (enc (qAB z) [])))) = _
    rw [fE_enc, sE_enc, fE_enc]
    show enc (tr 1) (enc (qA z) (enc (qB z) [])) = _
    rw [hA, hB]
  have hIp : qIp z = rT 1 (tk n u) (dp n u) := by
    show rT (fE (qRin z)).length (fE (sE (qRin z))) (fE (sE (sE (qRin z)))) = _
    rw [hRin, fE_enc, sE_enc, fE_enc, sE_enc, fE_enc, tr_len]
  have hTail : qTail z = dp n u ++ rT 1 (tk n u) (dp n u) := by
    show fE (enc (qB z) (enc (qIp z) [])) ++ fE (sE (enc (qB z) (enc (qIp z) []))) = _
    rw [fE_enc, sE_enc, fE_enc, hB, hIp]
  show fE (enc (F (qA z)) (enc (qTail z) [])) ++ fE (sE (enc (F (qA z)) (enc (qTail z) []))) = _
  rw [fE_enc, sE_enc, fE_enc, hA, hTail]
  rfl

theorem cf_gR (F : List Bool -> List Bool) (hF : Comp F) :
    CompF IsG (fun z => gR F (fE z).length (sndF z)) := by
  refine cf_ext IsG _ _ (cf_qOut F hF) (fun z h => ?_)
  have ⟨n, u, hz⟩ := h
  rw [hz, qOut_val]
  show gR F (fE (enc (tr n) (enc u []))).length (fE (sE (enc (tr n) (enc u [])))) = _
  rw [fE_enc, sE_enc, fE_enc, tr_len]

theorem gR_len (F : List Bool -> List Bool) (cF : PE) (hFl : forall x : List Bool, (F x).length <= pe cF x.length)
    (n : Nat) (u : List Bool) (hu : u.length <= n + n) :
    (gR F n u).length <= pe (.add cF (.add (.add .x .x) (.c 1))) n := by
  show (F (tk n u) ++ (dp n u ++ rT 1 (tk n u) (dp n u))).length <= pe cF n + ((n + n) + 1)
  rw [len_app, len_app]
  exact Nat.add_le_add (Nat.le_trans (hFl _) (pe_mono _ _ (Found.Owf197.len_tk_n n u) cF))
    (Nat.add_le_add (Nat.le_trans (Found.Owf192.len_dp_le n u) hu) (Found.Owf146.len_rT_le 1 _ _))

/-- On full blocks the computed block function is RBu. -/
theorem gR_eq (F : List Bool -> List Bool) (n : Nat) (u : List Bool) (hu : u.length = n + n) :
    gR F n u = RBu F n u := by
  show F (tk n u) ++ (dp n u ++ rT 1 (tk n u) (dp n u)) = F (tk n u) ++ (dp n u ++ [Found.Owf19.ip (tk n u) (dp n u)])
  rw [rt1_ip (tk n u) (dp n u) ((len_tk n n u hu).trans (len_dp n n u hu).symm)]

theorem gt_eq (F : List Bool -> List Bool) (n : Nat) :
    forall (t : Nat) (W : List Bool), W.length = bl (n + n) t -> Gt (gR F n) (n + n) t W = Gt (RBu F n) (n + n) t W
  | 0, _, _ => rfl
  | t + 1, W, hW => by
    show gR F n (tk (n + n) W) ++ Gt (gR F n) (n + n) t (dp (n + n) W) =
      RBu F n (tk (n + n) W) ++ Gt (RBu F n) (n + n) t (dp (n + n) W)
    rw [gR_eq F n _ (len_tk (n + n) (bl (n + n) t) W hW),
      gt_eq F n t (dp (n + n) W) (len_dp (n + n) (bl (n + n) t) W hW)]

theorem cf_GtR (F : List Bool -> List Bool) (hF : Comp F) (cF : PE)
    (hFl : forall x : List Bool, (F x).length <= pe cF x.length) :
    CompF IsGt (gtF (gR F)) :=
  cf_Gt (gR F) (cf_gR F hF) _ (gR_len F cF hFl)

end Found.Owf225

#print axioms Found.Owf225.comp_cf
#print axioms Found.Owf225.cf_qOut
#print axioms Found.Owf225.qOut_val
#print axioms Found.Owf225.cf_gR
#print axioms Found.Owf225.gR_len
#print axioms Found.Owf225.gR_eq
#print axioms Found.Owf225.gt_eq
#print axioms Found.Owf225.cf_GtR
