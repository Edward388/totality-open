/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 156. found/Owf156 -- the inversion law with unbounded seeds and advice, proved in
  RMN (T332L, the run laws, 2).

    * InvLawU: Owf57.InvLaw where only |y| <= pe c n is required (s, v and the advice are
      arbitrary; the advice carries 1^n);
    * inv_law_n: InvLawU holds in RMN: A' = the stage TrS (Owf143: it streams the first
      pe b n + 1 bits of enc (s ++ (y ++ v)) adv) followed by A clocked at pe b n (CompN);
      A reads no further bits (Owf155.run_local), at every fuel above the clock bound
      (Owf155.pre_clock_ge).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf155

namespace Found.Owf156

open Found.Pnp3 (OM PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf4 (resRM)
open Found.Owf125 (frun)
open Found.Owf139 (preB)
open Found.Owf141 (tk frun_local)
open Found.Owf143 (encPQu TrS rU rU_pe trB_mono trs_res tk_len tk_tk)
open Found.Owf155 (RMN pre_clock_ge)

def InvLawU (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSVn : Nat -> List Bool -> List Bool -> List Bool -> List Bool) (c : PE) : Prop :=
  forall (A : M.Prog) (b : PE), Exists fun A' : M.Prog => Exists fun eP : PE =>
    forall e' : PE, (forall n, pe eP n <= pe e' n) -> forall (n : Nat) (s v adv y : List Bool), y.length <= pe c n ->
      M.run A' (pe e' n) (encA (encSVn n s v adv) y) = M.run A (pe b n) (encA adv (s ++ (y ++ v)))

theorem inv_law_n (c : PE) : InvLawU RMN (fun a u => enc u a) encPQu c := by
  intro A b
  refine Exists.intro (TrS b, [Found.Owf132.CompN (A.1 :: A.2) b])
    (Exists.intro (preB (rU c b) (.add b (.c 1)) b (A.1 :: A.2).length) ?_)
  intro e' he n s v adv y hy
  let S := enc (s ++ (y ++ v)) adv
  have h1 := pre_clock_ge [TrS b] (rU c b) (.add b (.c 1)) (fun _ => tk (pe b n + 1) S)
    (fun n' z => n' = n /\ z = enc y (encPQu n s v adv))
    (fun n' z hz => by
      cases hz with
      | intro e1 e2 =>
        rw [e1, e2]
        have hres := trs_res b n s v adv y (pe (rU c b) n) (by rw [rU_pe]; exact trB_mono _ _ _ _ _ hy)
        show Found.Owf124.pick (resRM (TrS b) (pe (rU c b) n) (enc y (enc (tr n) (enc s (enc v adv))))) (frun [] _) none = _
        rw [hres]
        rfl)
    (fun n' z hz => by cases hz with | intro e1 _ => rw [e1]; exact tk_len _ _)
    (A.1 :: A.2) b n (enc y (encPQu n s v adv)) (pe e' n) (And.intro rfl rfl) (he n)
  refine h1.trans ?_
  exact frun_local A.1 A.2 (pe b n) _ S (tk_tk _ S)

end Found.Owf156

#print axioms Found.Owf156.inv_law_n
