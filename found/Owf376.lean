/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 376. found/Owf376 -- the guessed-length block is strongly one-way on the whole
  admissible part of a layer (T332, Liu--Pass forward for general one-way functions, C2e (c) 4).

  Owf370 fixed one guess function mf.  The proof bounds the inverter separately for every
  remainder s1, and s1 fixes the guess; so the same proof works for the part
      sgB f jf dP N w = [tk n w lies on the layer jf n] && [2^(guess of w) <= dP(n) 2^(jf n)],
  the union over all admissible guesses, with one n0.  The next-bit hybrids use a number of
  guesses that grows with n, all inside this part, so they need this union form:
    * sgB; fg_strongB: StrongOn M (FG (kfG lgC) f) (sgB f jf dP);
    * strong_mono: StrongOn for a part gives StrongOn for every smaller part.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf370

namespace Found.Owf376

open Found.Pnp3 (OM PE pe comp pe_comp pe_mono)
open Found.Pnp8 (allBits InL allBits_len)
open Found.Pnp9 (pow2)
open Found.Owf1 (count beqL invOut)
open Found.Owf2 (bv)
open Found.Owf8 (sumL)
open Found.Owf9 (sumL_mono sumL_mulR)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf14 (sumL_swap)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf20 (rT)
open Found.Owf27 (StrongOWa)
open Found.Owf37 (tk dp len_app)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf48 (nOf nOf_le nOf_max nOf_ge)
open Found.Owf55 (sumL_filt)
open Found.Owf58 (ones ones_cancel Nl)
open Found.Owf59 (NlB Nl_bound Nl_ge)
open Found.Owf81 (padTo len_padTo kI)
open Found.Owf87 (StrongOn)
open Found.Owf91 (hG FG FG_dec)
open Found.Owf99 (cl valB cl_le)
open Found.Owf110 (kfG)
open Found.Owf123 (lgC)
open Found.Owf156 (InvLawU)
open Found.Owf160 (RegLawU encRn)
open Found.Owf364 (ql)
open Found.Owf365 (okY)
open Found.Owf367 (Sl lenS)
open Found.Owf370 (sum0 kfG_at FG_at pt_FG sq_fin rT_split)

def sgB (f : List Bool -> List Bool) (jf : Nat -> Nat) (dP : PE) (N : Nat) (w : List Bool) : Bool :=
  ql f (nOf (Nl kI) N) (jf (nOf (Nl kI) N)) (f (tk (nOf (Nl kI) N) w)) &&
    Nat.ble (pow2 (kfG lgC (nOf (Nl kI) N) (dp (nOf (Nl kI) N) w))) (pe dP (nOf (Nl kI) N) * pow2 (jf (nOf (Nl kI) N)))

theorem count_and_mono (p q r : List Bool -> Bool) (h : forall w, p w = true -> q w = true) :
    forall A : List (List Bool), count (fun w => p w && r w) A <= count (fun w => q w && r w) A
  | [] => Nat.le_refl 0
  | w :: A => by
    have ih := count_and_mono p q r h A
    show count (fun w => p w && r w) A + (match p w && r w with | true => 1 | false => 0) <=
      count (fun w => q w && r w) A + (match q w && r w with | true => 1 | false => 0)
    cases hp : p w with
    | false =>
      show count (fun w => p w && r w) A + 0 <= _
      exact Nat.le_trans ih (Nat.le_add_right _ _)
    | true =>
      rw [h w hp]
      cases r w with
      | false => exact ih
      | true => exact Nat.succ_le_succ ih

theorem strong_mono (M : OM) (encA : List Bool -> List Bool -> List Bool) (F : List Bool -> List Bool)
    (sg sg' : Nat -> List Bool -> Bool) (h : forall N w, sg N w = true -> sg' N w = true)
    (hs : StrongOn M encA F sg') : StrongOn M encA F sg := by
  intro A eA
  cases hs A eA with
  | intro n0 hn0 =>
    refine Exists.intro n0 (fun n hn adv => Nat.le_trans (Nat.mul_le_mul_right _ ?_) (hn0 n hn adv))
    exact count_and_mono (sg n) (sg' n) _ (h n) (allBits n)

theorem fg_strongB (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSVn : Nat -> List Bool -> List Bool -> List Bool -> List Bool)
    (encRn : (Nat -> Nat) -> Nat -> List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (c cR : PE) (hLc : forall n, Lf n <= pe c n)
    (hz : forall n, (n + 1) * n + (Lf n + (n + 1)) <= pe cR n) (hr : forall n, n + n + 2 <= pe cR n)
    (hk : forall n, n <= pe cR n)
    (hw : StrongOWa M encA f) (hil : InvLawU M encA encSVn c) (hrl : RegLawU M encA encRn kI cR)
    (jf : Nat -> Nat) (dP : PE) :
    StrongOn M encA (FG (kfG lgC) f) (sgB f jf dP) := by
  intro A eA
  cases hrl A eA with
  | intro A' h =>
    cases h with
    | intro eP hA' =>
      let X : PE := comp eA NlB
      let e2 : PE := .add eP X
      let Q : PE := .mul (.mul (.c 2) (.add dP (.c 2))) (.mul (.add X (.c 2)) (.add X (.c 2)))
      have hmono : forall n, pe eP n <= pe e2 n := fun n => Nat.le_add_right _ _
      cases Found.Owf369.lay_strongG M encA encSVn f Lf hlf c hLc hw hil A' e2 Q with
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
            rw [<- e1, <- Nat.add_assoc]
            exact hmax
          exact Nat.le_of_succ_le_succ (Found.Owf3.add_cancel_le _ _ _ h2)
        have hEX : pe eA (Nl kI n + r1) <= pe X n := by
          show pe eA (Nl kI n + r1) <= pe (comp eA NlB) n
          rw [pe_comp]
          exact pe_mono _ _ (Nat.le_trans (Nat.le_of_lt hmax) (Nl_bound kI (fun m => Nat.le_refl m) n)) eA
        let E := pe eA (Nl kI n + r1) + 2
        let Dn := pe dP n
        have hQ : 2 * (Dn + 2) * E * E <= pe Q n + 2 := by
          show 2 * (Dn + 2) * E * E <= 2 * (Dn + 2) * ((pe X n + 2) * (pe X n + 2)) + 2
          refine Nat.le_trans (Nat.le_of_eq (Found.Owf10.mul_assoc' _ _ _)) (Nat.le_trans ?_ (Nat.le_add_right _ _))
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.add_le_add_right hEX 2) (Nat.add_le_add_right hEX 2))
        have hs1 : forall s1, InL s1 (allBits r1) ->
            sumL (fun s => sumL (fun x => bv (sgB f jf dP (Nl kI n + r1) (x ++ (s ++ s1)) &&
                invOut (FG (kfG lgC) f) (x ++ (s ++ s1))
                  (M.run A (pe eA (Nl kI n + r1)) (encA adv (FG (kfG lgC) f (x ++ (s ++ s1))))))) (allBits n))
                (allBits ((n + 1) * n)) * E <= pow2 n * pow2 ((n + 1) * n) := by
          intro s1 hm
          have hl1 := allBits_len r1 s1 hm
          have hsg : forall x s, x.length = n -> s.length = (n + 1) * n ->
              sgB f jf dP (Nl kI n + r1) (x ++ (s ++ s1)) =
                (ql f n (jf n) (f x) && Nat.ble (pow2 (cl (valB (tk (lgC n) s1)) (n + 1))) (pe dP n * pow2 (jf n))) := by
            intro x s hx hs
            unfold sgB
            rw [hn, tk_app' n x _ hx, dp_app' n x _ hx, kfG_at n s s1 hs]
          cases hb : Nat.ble (pow2 (cl (valB (tk (lgC n) s1)) (n + 1))) (pe dP n * pow2 (jf n)) with
          | false =>
            have z : sumL (fun s => sumL (fun x => bv (sgB f jf dP (Nl kI n + r1) (x ++ (s ++ s1)) &&
                invOut (FG (kfG lgC) f) (x ++ (s ++ s1))
                  (M.run A (pe eA (Nl kI n + r1)) (encA adv (FG (kfG lgC) f (x ++ (s ++ s1))))))) (allBits n))
                (allBits ((n + 1) * n)) = 0 := by
              refine (sumL_congr_mem _ (fun _ => 0) _ (fun s hsm => ?_)).trans (sum0 _)
              refine (sumL_congr_mem _ (fun _ => 0) _ (fun x hxm => ?_)).trans (sum0 _)
              rw [hsg x s (allBits_len n x hxm) (allBits_len _ s hsm), hb]
              cases ql f n (jf n) (f x) <;> rfl
            rw [z, Nat.zero_mul]
            exact Nat.zero_le _
          | true =>
            have hmn : ((cl (valB (tk (lgC n) s1)) (n + 1))) * n <= (n + 1) * n := by
              exact Nat.mul_le_mul_right n (cl_le _ _)
            have ⟨e, he⟩ := Found.Owf10.exists_add _ _ hmn
            let adv' := encRn kI n s1 adv
            let ok : List Bool -> List Bool -> Bool := fun s x =>
              okY f (f x) (M.run A' (pe e2 n) (encA adv' (s ++ (f x ++ padTo (n + 1) (rT ((cl (valB (tk (lgC n) s1)) (n + 1))) x s)))))
            have hpt : forall s x, InL s (allBits ((n + 1) * n)) -> InL x (allBits n) ->
                bv (sgB f jf dP (Nl kI n + r1) (x ++ (s ++ s1)) &&
                  invOut (FG (kfG lgC) f) (x ++ (s ++ s1))
                    (M.run A (pe eA (Nl kI n + r1)) (encA adv (FG (kfG lgC) f (x ++ (s ++ s1)))))) <=
                  bv (ql f n (jf n) (f x)) * bv (ok s x) := by
              intro s x hsm hxm
              have hx := allBits_len n x hxm
              have hs := allBits_len _ s hsm
              rw [hsg x s hx hs, hb]
              have hzl : (s ++ (f x ++ padTo (n + 1) (rT ((cl (valB (tk (lgC n) s1)) (n + 1))) x s))).length <= pe cR n := by
                rw [len_app, len_app, hs, hlf n x hx, len_padTo (n + 1) _
                  (Nat.le_trans (Nat.le_of_eq (Found.Owf58.len_rT_ge ((cl (valB (tk (lgC n) s1)) (n + 1))) x s (by rw [hx, hs]; exact hmn)))
                    (cl_le _ _))]
                exact hz n
              have hreg := hA' e2 hmono n s1 adv (s ++ (f x ++ padTo (n + 1) (rT ((cl (valB (tk (lgC n) s1)) (n + 1))) x s))) hzl
                (by rw [hl1]; exact Nat.le_trans hr1le (hr n)) (hk n)
              rw [tk_app' _ s _ hs, dp_app' _ s _ hs, hl1] at hreg
              have hFG := FG_at f n r1 x s s1 hx hs hl1 hn
              rw [<- hFG] at hreg
              cases ql f n (jf n) (f x) with
              | false => exact Nat.zero_le _
              | true =>
                show bv (invOut (FG (kfG lgC) f) (x ++ (s ++ s1)) _) <= 1 * bv (ok s x)
                rw [Nat.one_mul]
                show _ <= bv (okY f (f x) (M.run A' (pe e2 n) (encA adv' (s ++ (f x ++ padTo (n + 1) (rT ((cl (valB (tk (lgC n) s1)) (n + 1))) x s))))))
                rw [hreg]
                exact pt_FG f Lf hlf n r1 x s s1 hx hs hl1 hn _
            have hR : forall sb, InL sb (allBits e) ->
                sumL (fun sa => sumL (fun x => bv (ok (sa ++ sb) x)) (Sl f n (jf n))) (allBits (((cl (valB (tk (lgC n) s1)) (n + 1))) * n)) * E <=
                  pow2 (((cl (valB (tk (lgC n) s1)) (n + 1))) * n) * pow2 n := by
              intro sb _
              have hsq := hn0 n hge ((cl (valB (tk (lgC n) s1)) (n + 1))) (jf n) Dn (Found.Owf48.ble_t _ _ hb) (fun s => s ++ sb) (padTo (n + 1)) adv'
              have e3 : sumL (fun sa => sumL (fun x => bv (ok (sa ++ sb) x)) (Sl f n (jf n))) (allBits (((cl (valB (tk (lgC n) s1)) (n + 1))) * n)) =
                  sumL (fun sa => sumL (fun x => bv (okY f (f x) (M.run A' (pe e2 n)
                    (encA adv' ((sa ++ sb) ++ (f x ++ padTo (n + 1) (rT ((cl (valB (tk (lgC n) s1)) (n + 1))) x sa))))))) (Sl f n (jf n))) (allBits (((cl (valB (tk (lgC n) s1)) (n + 1))) * n)) := by
                refine sumL_congr_mem _ _ _ (fun sa hsa => sumL_congr_mem _ _ _ (fun x hx => ?_))
                show bv (okY f (f x) (M.run A' (pe e2 n) (encA adv' ((sa ++ sb) ++ (f x ++ padTo (n + 1) (rT ((cl (valB (tk (lgC n) s1)) (n + 1))) x (sa ++ sb))))))) = _
                rw [Found.Owf58.rT_app ((cl (valB (tk (lgC n) s1)) (n + 1))) x sa sb (by rw [allBits_len _ sa hsa, lenS f n (jf n) x hx])]
              rw [e3]
              have hK1 : 1 <= 2 * (Dn + 2) :=
                Nat.le_trans (Nat.le_add_left 1 (Dn + 1)) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (Nat.two_mul _).symm))
              exact sq_fin _ _ _ _ _ hK1 hsq hQ
            have hsplit : sumL (fun s => sumL (fun x => bv (ql f n (jf n) (f x)) * bv (ok s x)) (allBits n))
                (allBits ((n + 1) * n)) =
                sumL (fun sb => sumL (fun sa => sumL (fun x => bv (ok (sa ++ sb) x)) (Sl f n (jf n))) (allBits (((cl (valB (tk (lgC n) s1)) (n + 1))) * n)))
                  (allBits e) := by
              rw [<- he, rT_split ((cl (valB (tk (lgC n) s1)) (n + 1))) n e (fun s => sumL (fun x => bv (ql f n (jf n) (f x)) * bv (ok s x)) (allBits n))]
              refine sumL_congr _ _ (fun sb => sumL_congr _ _ (fun sa => ?_) _) _
              unfold Sl
              rw [sumL_filt]
            refine Nat.le_trans (Nat.mul_le_mul_right _ (sumL_mono _ _ _ (fun s hsm =>
              sumL_mono _ _ _ (fun x hxm => hpt s x hsm hxm)))) ?_
            rw [hsplit, <- sumL_mulR]
            refine Nat.le_trans (sumL_mono _ (fun _ => pow2 (((cl (valB (tk (lgC n) s1)) (n + 1))) * n) * pow2 n) _ hR) (Nat.le_of_eq ?_)
            rw [Found.Owf20.sumL_const_eq, Found.Owf6.count_const]
            show 1 * pow2 e * (pow2 (((cl (valB (tk (lgC n) s1)) (n + 1))) * n) * pow2 n) = pow2 n * pow2 ((n + 1) * n)
            rw [Nat.one_mul, <- he, Found.Owf5.pow2_add]
            generalize pow2 e = PE'
            generalize pow2 (((cl (valB (tk (lgC n) s1)) (n + 1))) * n) = PM
            generalize pow2 n = PN
            lib_nat
        show count (fun w => sgB f jf dP (Nl kI n + r1) w &&
            invOut (FG (kfG lgC) f) w (M.run A (pe eA (Nl kI n + r1)) (encA adv (FG (kfG lgC) f w))))
            (allBits (n + (n + 1) * n + r1)) * (pe eA (Nl kI n + r1) + 2) <= pow2 (n + (n + 1) * n + r1)
        rw [Found.Owf60.split3 _ n ((n + 1) * n) r1, <- sumL_mulR]
        refine Nat.le_trans (sumL_mono _ (fun _ => pow2 n * pow2 ((n + 1) * n)) _ hs1) (Nat.le_of_eq ?_)
        rw [Found.Owf20.sumL_const_eq, Found.Owf6.count_const]
        show 1 * pow2 r1 * (pow2 n * pow2 ((n + 1) * n)) = pow2 (n + (n + 1) * n + r1)
        rw [Nat.one_mul]
        rw [Found.Owf5.pow2_add, Found.Owf5.pow2_add]
        exact Nat.mul_comm _ _

end Found.Owf376

#print axioms Found.Owf376.count_and_mono
#print axioms Found.Owf376.strong_mono
#print axioms Found.Owf376.fg_strongB
