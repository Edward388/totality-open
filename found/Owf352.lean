/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 352. found/Owf352 -- the padded generator is a computed map (T332, Liu--Pass
  forward in average form, 12).

  Halving: Fimg 2 (dp 1) j s keeps the second bit of each full pair of s, so for j >= |s| its
  length is hlen |s|; with Owf335.cf_Fimg this computes 1^(hlen |s|).  Then
  d |-> true :: Gp f d is computed from a computed f: h = hlen |d|, the 2h-bit prefix goes
  through Owf225.gR (which is Ggl f h on 2h-bit strings, Owf224.rt1_ip) and the rest is copied.
    * fimg_half, comp_dp1, cf_half;
    * gR_ggl: gR f n u = Ggl f n u when |u| = n + n;
    * cf_gp, comp_gp: Comp (fun d => true :: Gp f d).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf351

namespace Found.Owf352

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf13 (Fimg)
open Found.Owf37 (tk dp len_tk len_dp)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf219 (CompF cf_comp cf_ext cf_id fE sE fE_enc sE_enc)
open Found.Owf222 (cf_nil cf_len)
open Found.Owf225 (gR cf_gR)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2 cf_one)
open Found.Owf275 (cf_tk2 cf_dp2 cf_tl2 dp_one)
open Found.Owf28 (Ggl)
open Found.Owf29 (Gp hlen rlen hlen_rlen)
open Found.Owf324 (take_tk drop_dp)
open Found.Owf335 (fIn IsFIn cf_Fimg g0 g1 g2)

theorem fimg_half : forall (j : Nat) (s : List Bool), s.length <= j -> (Fimg 2 (dp 1) j s).length = hlen s.length
  | 0, [], _ => rfl
  | 0, _ :: _, h => absurd h (Nat.not_succ_le_zero _)
  | j + 1, [], _ => fimg_half j [] (Nat.zero_le j)
  | j + 1, [_], _ => fimg_half j [] (Nat.zero_le j)
  | j + 1, _ :: b :: r, h => by
    show (b :: Fimg 2 (dp 1) j r).length = hlen r.length + 1
    have hr : r.length <= j := Nat.le_trans (Nat.le_succ _) (Nat.le_of_succ_le_succ h)
    show (Fimg 2 (dp 1) j r).length + 1 = hlen r.length + 1
    rw [fimg_half j r hr]

theorem comp_dp1 : Comp (dp 1) :=
  Found.Owf307.comp_of_cf _ (cf_ext (fun _ => True) _ (fun z => dp 1 z)
    (cf_tl2 (fun _ => True) (fun z => z) (cf_id _)) (fun z _ => dp_one z))

theorem cf_half (P : List Bool -> Prop) : CompF P (fun d => tr (hlen d.length)) := by
  have c2 : CompF P (fun _ => tr 2) := cf_ext P _ _ (cf_app2 P _ _ (cf_one P) (cf_one P)) (fun _ _ => rfl)
  have cB : CompF P (fun d => fIn 2 d.length d) :=
    cf_cons2 P _ _ c2 (cf_cons2 P _ _ (cf_len P) (cf_cons2 P _ _ (cf_id P) (cf_nil P)))
  have cF := cf_comp P IsFIn _ _ cB (cf_Fimg (dp 1) comp_dp1 .x (fun w => Found.Owf192.len_dp_le 1 w))
    (fun d _ => Exists.intro 2 (Exists.intro d.length (Exists.intro d rfl)))
  have cL := cf_comp P (fun _ => True) _ _ cF (cf_len _) (fun _ _ => True.intro)
  refine cf_ext P _ _ cL (fun d _ => ?_)
  show tr (hlen d.length) = tr (Fimg (pk 0 (fIn 2 d.length d)).length (dp 1) (pk 1 (fIn 2 d.length d)).length
    (pk 2 (fIn 2 d.length d))).length
  rw [g0, g1, g2, tr_len, tr_len, fimg_half d.length d (Nat.le_refl _)]

theorem gR_ggl (f : List Bool -> List Bool) (n : Nat) (u : List Bool) (hu : u.length = n + n) :
    gR f n u = Ggl f n u := by
  show f (tk n u) ++ (dp n u ++ Found.Owf20.rT 1 (tk n u) (dp n u)) =
    f (List.take n u) ++ (List.drop n u ++ [Found.Owf19.ip (List.take n u) (List.drop n u)])
  rw [take_tk, drop_dp, Found.Owf224.rt1_ip (tk n u) (dp n u) ((len_tk n n u hu).trans (len_dp n n u hu).symm)]

theorem cf_gp (f : List Bool -> List Bool) (hf : Comp f) (P : List Bool -> Prop) :
    CompF P (fun d => true :: Gp f d) := by
  have cH := cf_half P
  let H : List Bool -> Nat := fun d => hlen d.length
  have hk : forall d, P d -> tr (H d) ++ tr (H d) = tr (H d + H d) := fun d _ => Found.Owf195.tr_app _ _
  have cK := cf_app2 P _ _ cH cH
  have cS := cf_tk2 P _ (fun d => d) cK (cf_id P) (fun d => H d + H d) hk
  have cR := cf_dp2 P _ (fun d => d) cK (cf_id P) (fun d => H d + H d) hk
  have cIn := cf_cons2 P _ _ cH (cf_cons2 P _ _ cS (cf_nil P))
  have cG := cf_comp P Found.Owf221.IsG _ _ cIn (cf_gR f hf)
    (fun d _ => Exists.intro (H d) (Exists.intro (tk (H d + H d) d) rfl))
  have cO := cf_app2 P _ _ (cf_one P) (cf_app2 P _ _ cG cR)
  refine cf_ext P _ _ cO (fun d _ => ?_)
  have hle : H d + H d <= d.length :=
    Nat.le_trans (Nat.le_add_right _ (rlen d.length)) (Nat.le_of_eq (hlen_rlen d.length))
  have ⟨r, hr⟩ := Found.Owf10.exists_add _ _ hle
  have hlt : (tk (H d + H d) d).length = H d + H d := len_tk _ r d hr.symm
  show true :: (Ggl f (H d) (List.take (H d + H d) d) ++ List.drop (H d + H d) d) =
    true :: (gR f (fE (enc (tr (H d)) (enc (tk (H d + H d) d) []))).length
      (Found.Owf221.sndF (enc (tr (H d)) (enc (tk (H d + H d) d) []))) ++ dp (H d + H d) d)
  have e1 : (fE (enc (tr (H d)) (enc (tk (H d + H d) d) []))).length = H d := by rw [fE_enc, tr_len]
  have e2 : Found.Owf221.sndF (enc (tr (H d)) (enc (tk (H d + H d) d) [])) = tk (H d + H d) d := by
    show fE (sE (enc (tr (H d)) (enc (tk (H d + H d) d) []))) = _
    rw [sE_enc, fE_enc]
  rw [e1, e2, gR_ggl f (H d) _ hlt, take_tk, drop_dp]

theorem comp_gp (f : List Bool -> List Bool) (hf : Comp f) : Comp (fun d => true :: Gp f d) :=
  Found.Owf307.comp_of_cf _ (cf_gp f hf _)

end Found.Owf352

#print axioms Found.Owf352.fimg_half
#print axioms Found.Owf352.comp_dp1
#print axioms Found.Owf352.cf_half
#print axioms Found.Owf352.gR_ggl
#print axioms Found.Owf352.cf_gp
#print axioms Found.Owf352.comp_gp
