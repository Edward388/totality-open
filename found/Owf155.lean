/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 155. found/Owf155 -- the nonempty staged model RMN (T332L, the run laws, 1).

  In RMF the empty stage list is the identity at no cost, so a law of run form ("A' on x gives
  what A gives on rho x") cannot hold for A = [] once the advice is unbounded: the output would
  have to contain the whole advice. RMN is RMF restricted to programs with at least one stage
  (a program is a first stage and a list of further stages); every RMN program sees only the
  first t + 1 input bits at fuel t (Owf141.frun_local).
    * RMN: the model (fuel_mono, out_le, seq_run from RMF);
    * run_local: tk (t + 1) x = tk (t + 1) x' -> RMN.run A t x = RMN.run A t x';
    * pre_clock_ge: Owf139.pre_clock at every fuel above the clock bound;
    * copy_law_n, hash_law_n: CopyLawU and HashLawU hold in RMN.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf148

namespace Found.Owf155

open Found.Pnp3 (OM PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf4 (resRM)
open Found.Owf20 (rT)
open Found.Owf125 (frun RMF frun_len frun_seq)
open Found.Owf132 (CompN clockN_rmf)
open Found.Owf139 (preB bnd_ok frun_app frun_le)
open Found.Owf141 (tk frun_local)
open Found.Owf143 (CopyLawU encPQu TrS rU rU_pe trB_mono trs_res tk_len tk_tk)
open Found.Owf148 (HashLawU encSu HS rH rH_pe hsB_mono hs_res)

/-- Staged register-machine programs with at least one stage. -/
def RMN : OM where
  Prog := List Ins × List (List Ins)
  run := fun p t x => frun (p.1 :: p.2) t x
  seq := fun p q => (p.1, p.2 ++ (q.1 :: q.2))
  fuel_mono := fun p t t' x y h ht => RMF.fuel_mono (p.1 :: p.2) t t' x y h ht
  out_le := fun p t x y h => frun_len (p.1 :: p.2) t x y h
  seq_run := fun p q t s x y z h1 h2 => frun_seq (p.1 :: p.2) (q.1 :: q.2) t s x y z h1 h2

theorem run_local (A : RMN.Prog) (t : Nat) (x x' : List Bool) (h : tk (t + 1) x = tk (t + 1) x') :
    RMN.run A t x = RMN.run A t x' := frun_local A.1 A.2 t x x' h

theorem pre_clock_ge (Rs : List (List Ins)) (r c : PE) (rho : List Bool -> List Bool) (P : Nat -> List Bool -> Prop)
    (hR : forall n x, P n x -> frun Rs (pe r n) x = some (enc (rho x) (tr n)))
    (hl : forall n x, P n x -> (rho x).length <= pe c n) (A : List (List Ins)) (b : PE) :
    forall n x t, P n x -> pe (preB r c b A.length) n <= t -> frun (Rs ++ [CompN A b]) t x = frun A (pe b n) (rho x) := by
  intro n x t hx ht
  have h1 : frun Rs t x = some (enc (rho x) (tr n)) :=
    frun_le Rs _ _ x _ (hR n x hx) (Nat.le_trans (Nat.le_add_right _ _) ht)
  rw [frun_app Rs [CompN A b] _ x _ h1]
  exact clockN_rmf A b n (rho x) _
    (Nat.le_trans (bnd_ok A.length b c n (rho x).length (hl n x hx)) (Nat.le_trans (Nat.le_add_left _ _) ht))

theorem copy_law_n (c : PE) : CopyLawU RMN (fun a u => enc u a) encPQu c := by
  intro D b
  refine Exists.intro (TrS b, [Found.Owf132.CompN (D.1 :: D.2) b])
    (Exists.intro (preB (rU c b) (.add b (.c 1)) b (D.1 :: D.2).length) ?_)
  intro n p q a w hw
  let S := enc (p ++ (w ++ q)) a
  have h1 := Found.Owf139.pre_acc [TrS b] (rU c b) (.add b (.c 1)) (fun _ => tk (pe b n + 1) S)
    (fun n' z => n' = n /\ z = enc w (encPQu n p q a))
    (fun n' z hz => by
      cases hz with
      | intro e1 e2 =>
        rw [e1, e2]
        have hres := trs_res b n p q a w (pe (rU c b) n) (by rw [rU_pe]; exact trB_mono _ _ _ _ _ hw)
        show Found.Owf124.pick (resRM (TrS b) (pe (rU c b) n) (enc w (enc (tr n) (enc p (enc q a))))) (frun [] _) none = _
        rw [hres]
        rfl)
    (fun n' z hz => by cases hz with | intro e1 _ => rw [e1]; exact tk_len _ _)
    (D.1 :: D.2) b n (enc w (encPQu n p q a)) (And.intro rfl rfl)
  refine h1.trans ?_
  exact Found.Owf141.acc_local (D.1 :: D.2) (pe b n) _ S (tk_tk _ S)

theorem hash_law_n (c : PE) : HashLawU RMN (fun a u => enc u a) encSu c := by
  intro D b
  refine Exists.intro (HS b, [Found.Owf132.CompN (D.1 :: D.2) b])
    (Exists.intro (preB (rH c b) (.add b (.c 1)) b (D.1 :: D.2).length) ?_)
  intro n m s a w hs hm hw
  let S := enc (s ++ rT m w s) a
  have h1 := Found.Owf139.pre_acc [HS b] (rH c b) (.add b (.c 1)) (fun _ => tk (pe b n + 1) S)
    (fun n' z => n' = n /\ z = enc w (encSu n m s a))
    (fun n' z hz => by
      cases hz with
      | intro e1 e2 =>
        rw [e1, e2]
        have hres := hs_res b n m s a w (pe (rH c b) n) (by rw [rH_pe]; exact hsB_mono _ _ _ _ _ _ _ _ _ hw hs hm)
        show Found.Owf124.pick (resRM (HS b) (pe (rH c b) n) (enc w (encSu n m s a))) (frun [] _) none = _
        rw [hres]
        rfl)
    (fun n' z hz => by cases hz with | intro e1 _ => rw [e1]; exact tk_len _ _)
    (D.1 :: D.2) b n (enc w (encSu n m s a)) (And.intro rfl rfl)
  refine h1.trans ?_
  exact Found.Owf141.acc_local (D.1 :: D.2) (pe b n) _ S (tk_tk _ S)

end Found.Owf155

#print axioms Found.Owf155.RMN
#print axioms Found.Owf155.run_local
#print axioms Found.Owf155.pre_clock_ge
#print axioms Found.Owf155.copy_law_n
#print axioms Found.Owf155.hash_law_n
