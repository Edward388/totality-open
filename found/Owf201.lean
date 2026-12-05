/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 201. found/Owf201 -- the known-layer seeded function Fvar is strongly one-way under
  the unbounded inverse and regular laws (T332L, plugging the laws, 1).

  Owf81.var_strongP and var_strong_all with Owf57.InvLaw and Owf59.RegLaw replaced by
  Owf156.InvLawU and Owf160.RegLawU (both true in RMN for every bound): the inverse law is used
  on y = f x (|f x| = Lf n <= pe c n), the regular law on z = s ++ f x ++ hV (length
  (n+1) n + Lf n + n + 1), on the extra seed s1 (length r1 <= 2 n + 2, since the total length
  stays below Nl kI (n + 1)) and on kI n = n.
    * var_strongPU, var_strong_allU.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf81
import found.Owf156
import found.Owf160

namespace Found.Owf201

open Found.Pnp3 (OM PE pe comp pe_comp pe_mono)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL invOut)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf20 (rT)
open Found.Owf27 (StrongOWa)
open Found.Owf37 (tk dp len_tk len_dp app_cancel len_app)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf48 (nOf nOf_le nOf_max nOf_ge)
open Found.Owf58 (ones ones_cancel Nl len_rT_ge add_rcancel)
open Found.Owf59 (NlB Nl_bound Nl_ge)
open Found.Owf72 (sumN)
open Found.Owf77 (kv kv_le)
open Found.Owf79 (sumN_mono var_inv)
open Found.Owf80 (sumL_le_mul sumN_le_mul var_fin)
open Found.Owf81 (padTo kI hV Fvar Fvar_eq okVP okVP_inv pt_boundV len_hV)
open Found.Owf156 (InvLawU)
open Found.Owf160 (RegLawU)

/-- Piece 80 with the padded hash. -/
theorem var_strongPU (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSVn : Nat -> List Bool -> List Bool -> List Bool -> List Bool) (f : List Bool -> List Bool)
    (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (c : PE) (hLc : forall n, Lf n <= pe c n)
    (hw : StrongOWa M encA f) (hil : InvLawU M encA encSVn c) (A : M.Prog) (eA : PE) :
    Exists fun n0 => forall n, n0 <= n -> forall adv : List Bool,
      sumL (fun s => sumL (fun x => bv (okVP f n s (f x) (rT (kv f n x) x s)
          (M.run A (pe eA n) (encA adv (s ++ (f x ++ hV f n x s)))))) (allBits n))
          (allBits ((n + 1) * n)) * (pe eA n + 2) <=
        pow2 n * pow2 ((n + 1) * n) := by
  cases hil A eA with
  | intro A' h =>
    cases h with
    | intro eP hA' =>
      let e' : PE := .add eP (.mul (.c 6) (.mul (.add .x (.c 1)) (.mul (.add eA (.c 2)) (.add eA (.c 2)))))
      have hmono : forall n, pe eP n <= pe e' n := fun n => Nat.le_add_right _ _
      cases hw A' e' with
      | intro n0 hn0 =>
        refine Exists.intro n0 (fun n hn adv => ?_)
        let ok : List Bool -> List Bool -> List Bool -> Bool :=
          fun s y v => okVP f n s y v (M.run A (pe eA n) (encA adv (s ++ (y ++ padTo (n + 1) v))))
        have h1 := var_inv f n (Lf n) (hlf n) ok
        have hsv : forall s v, count (fun x => ok s (f x) v) (allBits n) * (pe e' n + 2) <= pow2 n := by
          intro s v
          refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (hn0 n hn (encSVn n s (padTo (n + 1) v) adv))
          rw [← sumL_bv, ← sumL_bv]
          refine sumL_mono _ _ _ (fun x hxm => ?_)
          rw [hA' e' hmono n s (padTo (n + 1) v) adv (f x) (by rw [hlf n x (allBits_len n x hxm)]; exact hLc n)]
          exact okVP_inv f n s v x _
        have hU : sumN (fun j => sumL (fun s => sumL (fun x => count (fun v => ok s (f x) (List.take (j + 1) v))
            (allBits (n + 1))) (allBits n)) (allBits ((n + 1) * n))) n * (pe e' n + 2) <=
            (n + 1) * (pow2 ((n + 1) * n) * (pow2 (n + 1) * pow2 n)) := by
          refine sumN_le_mul _ _ _ n (fun j _ => ?_)
          refine Nat.le_trans (sumL_le_mul _ _ (pow2 (n + 1) * pow2 n) _ (fun s _ => ?_)) ?_
          · rw [sumL_congr _ _ (fun x => (sumL_bv _ _).symm),
              sumL_swap (fun x v => bv (ok s (f x) (List.take (j + 1) v))) (allBits (n + 1)) (allBits n)]
            refine Nat.le_trans (sumL_le_mul _ _ (pow2 n) _ (fun v _ => ?_)) ?_
            · rw [sumL_bv]
              exact hsv s (List.take (j + 1) v)
            · rw [Found.Owf8.len_allBits]
              exact Nat.le_refl _
          · rw [Found.Owf8.len_allBits]
            exact Nat.le_refl _
        have hE : 6 * (n + 1) * ((pe eA n + 2) * (pe eA n + 2)) <= pe e' n + 2 := by
          show 6 * (n + 1) * ((pe eA n + 2) * (pe eA n + 2)) <=
            pe eP n + 6 * ((n + 1) * ((pe eA n + 2) * (pe eA n + 2))) + 2
          rw [Found.Owf10.mul_assoc' 6 (n + 1)]
          exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
        exact var_fin _ _ (pow2 (n + 1)) (pe e' n + 2) (pow2 n) (pow2 ((n + 1) * n)) (pe eA n + 2) n
          (Found.Owf1.pow2_pos (n + 1)) h1 hU hE

/-- A strong one-way function gives the strong one-way function Fvar on every length. -/
theorem var_strong_allU (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSVn : Nat -> List Bool -> List Bool -> List Bool -> List Bool)
    (encRn : (Nat -> Nat) -> Nat -> List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (c cR : PE) (hLc : forall n, Lf n <= pe c n)
    (hz : forall n, (n + 1) * n + (Lf n + (n + 1)) <= pe cR n) (hr : forall n, n + n + 2 <= pe cR n)
    (hk : forall n, n <= pe cR n)
    (hw : StrongOWa M encA f) (hil : InvLawU M encA encSVn c) (hrl : RegLawU M encA encRn kI cR) :
    StrongOWa M encA (Fvar f) := by
  intro A eA
  cases hrl A eA with
  | intro A' h =>
    cases h with
    | intro eP hA' =>
      let e2 : PE := .add eP (comp eA NlB)
      have hmono : forall n, pe eP n <= pe e2 n := fun n => Nat.le_add_right _ _
      cases var_strongPU M encA encSVn f Lf hlf c hLc hw hil A' e2 with
      | intro n0 hn0 =>
        refine Exists.intro (Nl kI n0 + n0 + Nl kI 0) (fun N hN adv => ?_)
        have h0 : Nl kI 0 <= N := Nat.le_trans (Nat.le_add_left _ _) hN
        have hN1 : Nl kI n0 <= N := Nat.le_trans (Nat.le_trans (Nat.le_add_right _ n0) (Nat.le_add_right _ _)) hN
        have hN2 : n0 <= N := Nat.le_trans (Nat.le_trans (Nat.le_add_left n0 _) (Nat.le_add_right _ _)) hN
        have hge := nOf_ge (Nl kI) N n0 hN1 hN2
        have hle := nOf_le (Nl kI) N h0
        have hmax := nOf_max (Nl kI) (Nl_ge kI) N
        generalize hn : nOf (Nl kI) N = n at hge hle hmax
        have ⟨r1, hr1⟩ := Found.Owf10.exists_add _ _ hle
        subst hr1
        have hr1le : r1 <= n + n + 2 := by
          have e1 : Nl kI (n + 1) = Nl kI n + (n + n + 3) := by
            show n + 1 + (n + 1 + 1) * (n + 1) = n + (n + 1) * n + (n + n + 3)
            lib_nat
          have h2 : Nl kI n + (r1 + 1) <= Nl kI n + (n + n + 3) := by
            rw [← e1, ← Nat.add_assoc]
            exact hmax
          exact Nat.le_of_succ_le_succ (Found.Owf3.add_cancel_le _ _ _ h2)
        have hE : pe eA (Nl kI n + r1) + 2 <= pe e2 n + 2 := by
          refine Nat.add_le_add_right ?_ 2
          show pe eA (Nl kI n + r1) <= pe eP n + pe (comp eA NlB) n
          rw [pe_comp]
          exact Nat.le_trans (pe_mono _ _ (Nat.le_trans (Nat.le_of_lt hmax)
            (Nl_bound kI (fun m => Nat.le_refl m) n)) eA) (Nat.le_add_left _ _)
        have hs1 : forall s1, InL s1 (allBits r1) ->
            sumL (fun s => sumL (fun x => bv (invOut (Fvar f) (x ++ (s ++ s1))
                (M.run A (pe eA (Nl kI n + r1)) (encA adv (Fvar f (x ++ (s ++ s1))))))) (allBits n))
                (allBits ((n + 1) * n)) * (pe eA (Nl kI n + r1) + 2) <= pow2 n * pow2 ((n + 1) * n) := by
          intro s1 hm
          have hl1 := allBits_len r1 s1 hm
          refine Nat.le_trans (Nat.mul_le_mul ?_ hE) (hn0 n hge (encRn kI n s1 adv))
          refine sumL_mono _ _ _ (fun s hsm => ?_)
          refine sumL_mono _ _ _ (fun x hxm => ?_)
          have hx := allBits_len n x hxm
          have hs := allBits_len ((n + 1) * n) s hsm
          have hzl : (s ++ (f x ++ hV f n x s)).length <= pe cR n := by
            rw [len_app, len_app, hs, hlf n x hx, len_hV f n x s hx (Nat.le_of_eq hs.symm)]
            exact hz n
          have hz := hA' e2 hmono n s1 adv (s ++ (f x ++ hV f n x s)) hzl
            (by rw [hl1]; exact Nat.le_trans hr1le (hr n)) (hk n)
          rw [tk_app' _ s _ hs, dp_app' _ s _ hs, hl1] at hz
          rw [← Fvar_eq f n r1 x s s1 hx hs hl1 hn] at hz
          rw [hz]
          exact pt_boundV f Lf hlf n r1 x s s1 hx hs hl1 hn _
        show count (fun w => invOut (Fvar f) w (M.run A (pe eA (Nl kI n + r1)) (encA adv (Fvar f w))))
            (allBits (n + (n + 1) * n + r1)) * (pe eA (Nl kI n + r1) + 2) <= pow2 (n + (n + 1) * n + r1)
        rw [Found.Owf60.split3 _ n ((n + 1) * n) r1, ← sumL_mulR]
        refine Nat.le_trans (sumL_mono _ (fun _ => pow2 n * pow2 ((n + 1) * n)) _ hs1) (Nat.le_of_eq ?_)
        rw [Found.Owf20.sumL_const_eq, Found.Owf6.count_const]
        show 1 * pow2 r1 * (pow2 n * pow2 ((n + 1) * n)) = pow2 (n + (n + 1) * n + r1)
        rw [Nat.one_mul]
        rw [Found.Owf5.pow2_add, Found.Owf5.pow2_add]
        exact Nat.mul_comm _ _

end Found.Owf201

#print axioms Found.Owf201.var_strongPU
#print axioms Found.Owf201.var_strong_allU
