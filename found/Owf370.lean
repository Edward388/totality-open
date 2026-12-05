/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 370. found/Owf370 -- the guessed-length block is strongly one-way on a layer
  (T332, Liu--Pass forward for general one-way functions, C2e (c) 2).

  For FG (kfG lgC) f (Owf91; the hash length is the guess read from the seed) and the part
      sgL jf mf N w = [tk n w lies on the layer jf n] && [guess of w = mf n],  n = nOf N,
  with 2^(mf n) <= dP(n) 2^(jf n), every inverter succeeds on at most a 1/(e_A(N) + 2) share of all
  N-bit inputs, for large N.  The regular law (Owf160.RegLawU) turns an inverter of FG into an
  inverter of s ++ f x ++ padTo (n+1) (h_s x); the seed s of (n+1) n bits splits into the
  m n bits the hash reads and the rest (a seed map for Owf369.lay_strongG), and the budget
  polynomial Q = 2 (dP + 2) (X + 2)^2 turns the square bound into the StrongOn bound.
    * sgL, sum0, kfG_at, FG_at, pt_FG, sq_fin, rT_split;
    * fg_strong.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf369
import found.Owf160
import found.Owf123

namespace Found.Owf370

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

def sgL (f : List Bool -> List Bool) (jf mf : Nat -> Nat) (N : Nat) (w : List Bool) : Bool :=
  ql f (nOf (Nl kI) N) (jf (nOf (Nl kI) N)) (f (tk (nOf (Nl kI) N) w)) &&
    Nat.beq (kfG lgC (nOf (Nl kI) N) (dp (nOf (Nl kI) N) w)) (mf (nOf (Nl kI) N))

theorem sum0 : forall A : List (List Bool), sumL (fun _ => 0) A = 0
  | [] => rfl
  | _ :: A => (Nat.add_zero _).trans (sum0 A)

theorem kfG_at (n : Nat) (s s1 : List Bool) (hs : s.length = (n + 1) * n) :
    kfG lgC n (s ++ s1) = cl (valB (tk (lgC n) s1)) (n + 1) := by
  unfold kfG
  rw [dp_app' _ s s1 hs]

theorem FG_at (f : List Bool -> List Bool) (n r1 : Nat) (x s s1 : List Bool)
    (hx : x.length = n) (hs : s.length = (n + 1) * n) (hs1 : s1.length = r1)
    (hn : nOf (Nl kI) (Nl kI n + r1) = n) :
    FG (kfG lgC) f (x ++ (s ++ s1)) =
      ones n ++ false :: ((s ++ s1) ++ (f x ++ padTo (n + 1) (rT (cl (valB (tk (lgC n) s1)) (n + 1)) x s))) := by
  have hnw : nOf (Nl kI) (x ++ (s ++ s1)).length = n := by
    rw [len_app, len_app, hx, hs, hs1]
    show nOf (Nl kI) (n + ((n + 1) * n + r1)) = n
    rw [<- Nat.add_assoc]
    exact hn
  unfold FG
  rw [hnw, tk_app' n x _ hx, dp_app' n x _ hx]
  show ones n ++ false :: ((s ++ s1) ++ (f x ++ padTo (n + 1) (rT (kfG lgC n (s ++ s1)) x (s ++ s1)))) = _
  rw [kfG_at n s s1 hs]
  rw [Found.Owf81.rT_app_le _ x s s1 (by
    rw [hx, hs]
    exact Nat.mul_le_mul_right n (cl_le _ _))]

theorem pt_FG (f : List Bool -> List Bool) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (n r1 : Nat) (x s0 s1 : List Bool) (hx : x.length = n) (hs0 : s0.length = (n + 1) * n)
    (hs1 : s1.length = r1) (hn : nOf (Nl kI) (Nl kI n + r1) = n) (o : Option (List Bool)) :
    bv (invOut (FG (kfG lgC) f) (x ++ (s0 ++ s1)) o) <= bv (okY f (f x) (Option.map (tk n) o)) := by
  cases o with
  | none => exact Nat.le_refl 0
  | some w' =>
    show bv (beqL (FG (kfG lgC) f w') (FG (kfG lgC) f (x ++ (s0 ++ s1)))) <= bv (beqL (f (tk n w')) (f x))
    cases e : beqL (FG (kfG lgC) f w') (FG (kfG lgC) f (x ++ (s0 ++ s1))) with
    | false => exact Nat.zero_le _
    | true =>
      have he := Found.Owf2.beqL_eq _ _ e
      have hw : (x ++ (s0 ++ s1)).length = n + ((n + 1) * n + r1) := by
        rw [len_app, len_app, hx, hs0, hs1]
      have hNw : (x ++ (s0 ++ s1)).length = Nl kI n + r1 := by
        rw [hw]
        show n + ((n + 1) * n + r1) = n + (n + 1) * n + r1
        exact (Nat.add_assoc _ _ _).symm
      have hnw : nOf (Nl kI) (x ++ (s0 ++ s1)).length = n := by rw [hNw]; exact hn
      have hnw' : nOf (Nl kI) w'.length = n := by
        have he2 := he
        unfold FG at he2
        rw [hnw] at he2
        exact (ones_cancel _ _ _ _ he2).1
      have hle := nOf_le (Nl kI) w'.length (Nat.zero_le _)
      rw [hnw'] at hle
      have ⟨r', hr'⟩ := Found.Owf10.exists_add _ _ hle
      have hw' : w'.length = n + ((n + 1) * n + r') := by
        rw [<- hr']
        exact Nat.add_assoc _ _ _
      have ⟨_, ef, _⟩ := FG_dec f Lf hlf (kfG lgC) (fun n s => Found.Owf110.kfG_le lgC n s)
        (x ++ (s0 ++ s1)) w' n _ _ hw hw' hnw hnw' (Nat.le_add_right _ _) (Nat.le_add_right _ _) he
      rw [tk_app' n x _ hx] at ef
      rw [ef, Found.Owf2.beqL_refl]
      exact Nat.le_refl _

theorem sq_fin (R P K T E : Nat) (hK : 1 <= K) (h1 : R * R * P <= K * T * T) (h2 : K * E * E <= P) :
    R * E <= T := by
  apply Found.Owf57.sq_le
  have t : K * ((R * E) * (R * E)) <= K * (T * T) := by
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (Nat.mul_le_mul_left (R * R) h2)
      (Nat.le_trans h1 (Nat.le_of_eq ?_)))
    · lib_nat
    · lib_nat
  exact Nat.le_of_mul_le_mul_left t hK

theorem rT_split (m n e : Nat) (G : List Bool -> Nat) :
    sumL G (allBits (m * n + e)) = sumL (fun sb => sumL (fun sa => G (sa ++ sb)) (allBits (m * n))) (allBits e) := by
  rw [Found.Owf21.sumL_split e (m * n)]
  exact sumL_swap (fun sa sb => G (sa ++ sb)) (allBits e) (allBits (m * n))

theorem fg_strong (M : OM) (encA : List Bool -> List Bool -> List Bool)
    (encSVn : Nat -> List Bool -> List Bool -> List Bool -> List Bool)
    (encRn : (Nat -> Nat) -> Nat -> List Bool -> List Bool -> List Bool)
    (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (c cR : PE) (hLc : forall n, Lf n <= pe c n)
    (hz : forall n, (n + 1) * n + (Lf n + (n + 1)) <= pe cR n) (hr : forall n, n + n + 2 <= pe cR n)
    (hk : forall n, n <= pe cR n)
    (hw : StrongOWa M encA f) (hil : InvLawU M encA encSVn c) (hrl : RegLawU M encA encRn kI cR)
    (jf mf : Nat -> Nat) (dP : PE) (hD : forall n, pow2 (mf n) <= pe dP n * pow2 (jf n)) :
    StrongOn M encA (FG (kfG lgC) f) (sgL f jf mf) := by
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
            sumL (fun s => sumL (fun x => bv (sgL f jf mf (Nl kI n + r1) (x ++ (s ++ s1)) &&
                invOut (FG (kfG lgC) f) (x ++ (s ++ s1))
                  (M.run A (pe eA (Nl kI n + r1)) (encA adv (FG (kfG lgC) f (x ++ (s ++ s1))))))) (allBits n))
                (allBits ((n + 1) * n)) * E <= pow2 n * pow2 ((n + 1) * n) := by
          intro s1 hm
          have hl1 := allBits_len r1 s1 hm
          have hsg : forall x s, x.length = n -> s.length = (n + 1) * n ->
              sgL f jf mf (Nl kI n + r1) (x ++ (s ++ s1)) =
                (ql f n (jf n) (f x) && Nat.beq (cl (valB (tk (lgC n) s1)) (n + 1)) (mf n)) := by
            intro x s hx hs
            unfold sgL
            rw [hn, tk_app' n x _ hx, dp_app' n x _ hx, kfG_at n s s1 hs]
          cases hb : Nat.beq (cl (valB (tk (lgC n) s1)) (n + 1)) (mf n) with
          | false =>
            have z : sumL (fun s => sumL (fun x => bv (sgL f jf mf (Nl kI n + r1) (x ++ (s ++ s1)) &&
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
            have hmf : cl (valB (tk (lgC n) s1)) (n + 1) = mf n := Found.Owf71.beq_true _ _ hb
            have hmn : (mf n) * n <= (n + 1) * n := by
              rw [<- hmf]
              exact Nat.mul_le_mul_right n (cl_le _ _)
            have ⟨e, he⟩ := Found.Owf10.exists_add _ _ hmn
            let adv' := encRn kI n s1 adv
            let ok : List Bool -> List Bool -> Bool := fun s x =>
              okY f (f x) (M.run A' (pe e2 n) (encA adv' (s ++ (f x ++ padTo (n + 1) (rT (mf n) x s)))))
            have hpt : forall s x, InL s (allBits ((n + 1) * n)) -> InL x (allBits n) ->
                bv (sgL f jf mf (Nl kI n + r1) (x ++ (s ++ s1)) &&
                  invOut (FG (kfG lgC) f) (x ++ (s ++ s1))
                    (M.run A (pe eA (Nl kI n + r1)) (encA adv (FG (kfG lgC) f (x ++ (s ++ s1)))))) <=
                  bv (ql f n (jf n) (f x)) * bv (ok s x) := by
              intro s x hsm hxm
              have hx := allBits_len n x hxm
              have hs := allBits_len _ s hsm
              rw [hsg x s hx hs, hb]
              have hzl : (s ++ (f x ++ padTo (n + 1) (rT (mf n) x s))).length <= pe cR n := by
                rw [len_app, len_app, hs, hlf n x hx, len_padTo (n + 1) _
                  (Nat.le_trans (Nat.le_of_eq (Found.Owf58.len_rT_ge (mf n) x s (by rw [hx, hs]; exact hmn)))
                    (Nat.le_trans (Nat.le_of_eq hmf.symm) (cl_le _ _)))]
                exact hz n
              have hreg := hA' e2 hmono n s1 adv (s ++ (f x ++ padTo (n + 1) (rT (mf n) x s))) hzl
                (by rw [hl1]; exact Nat.le_trans hr1le (hr n)) (hk n)
              rw [tk_app' _ s _ hs, dp_app' _ s _ hs, hl1] at hreg
              have hFG := FG_at f n r1 x s s1 hx hs hl1 hn
              rw [hmf] at hFG
              rw [<- hFG] at hreg
              cases ql f n (jf n) (f x) with
              | false => exact Nat.zero_le _
              | true =>
                show bv (invOut (FG (kfG lgC) f) (x ++ (s ++ s1)) _) <= 1 * bv (ok s x)
                rw [Nat.one_mul]
                show _ <= bv (okY f (f x) (M.run A' (pe e2 n) (encA adv' (s ++ (f x ++ padTo (n + 1) (rT (mf n) x s))))))
                rw [hreg]
                exact pt_FG f Lf hlf n r1 x s s1 hx hs hl1 hn _
            have hR : forall sb, InL sb (allBits e) ->
                sumL (fun sa => sumL (fun x => bv (ok (sa ++ sb) x)) (Sl f n (jf n))) (allBits ((mf n) * n)) * E <=
                  pow2 ((mf n) * n) * pow2 n := by
              intro sb _
              have hsq := hn0 n hge (mf n) (jf n) Dn (hD n) (fun s => s ++ sb) (padTo (n + 1)) adv'
              have e3 : sumL (fun sa => sumL (fun x => bv (ok (sa ++ sb) x)) (Sl f n (jf n))) (allBits ((mf n) * n)) =
                  sumL (fun sa => sumL (fun x => bv (okY f (f x) (M.run A' (pe e2 n)
                    (encA adv' ((sa ++ sb) ++ (f x ++ padTo (n + 1) (rT (mf n) x sa))))))) (Sl f n (jf n))) (allBits ((mf n) * n)) := by
                refine sumL_congr_mem _ _ _ (fun sa hsa => sumL_congr_mem _ _ _ (fun x hx => ?_))
                show bv (okY f (f x) (M.run A' (pe e2 n) (encA adv' ((sa ++ sb) ++ (f x ++ padTo (n + 1) (rT (mf n) x (sa ++ sb))))))) = _
                rw [Found.Owf58.rT_app (mf n) x sa sb (by rw [allBits_len _ sa hsa, lenS f n (jf n) x hx])]
              rw [e3]
              have hK1 : 1 <= 2 * (Dn + 2) :=
                Nat.le_trans (Nat.le_add_left 1 (Dn + 1)) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (Nat.two_mul _).symm))
              exact sq_fin _ _ _ _ _ hK1 hsq hQ
            have hsplit : sumL (fun s => sumL (fun x => bv (ql f n (jf n) (f x)) * bv (ok s x)) (allBits n))
                (allBits ((n + 1) * n)) =
                sumL (fun sb => sumL (fun sa => sumL (fun x => bv (ok (sa ++ sb) x)) (Sl f n (jf n))) (allBits ((mf n) * n)))
                  (allBits e) := by
              rw [<- he, rT_split (mf n) n e (fun s => sumL (fun x => bv (ql f n (jf n) (f x)) * bv (ok s x)) (allBits n))]
              refine sumL_congr _ _ (fun sb => sumL_congr _ _ (fun sa => ?_) _) _
              unfold Sl
              rw [sumL_filt]
            refine Nat.le_trans (Nat.mul_le_mul_right _ (sumL_mono _ _ _ (fun s hsm =>
              sumL_mono _ _ _ (fun x hxm => hpt s x hsm hxm)))) ?_
            rw [hsplit, <- sumL_mulR]
            refine Nat.le_trans (sumL_mono _ (fun _ => pow2 ((mf n) * n) * pow2 n) _ hR) (Nat.le_of_eq ?_)
            rw [Found.Owf20.sumL_const_eq, Found.Owf6.count_const]
            show 1 * pow2 e * (pow2 ((mf n) * n) * pow2 n) = pow2 n * pow2 ((n + 1) * n)
            rw [Nat.one_mul, <- he, Found.Owf5.pow2_add]
            generalize pow2 e = PE'
            generalize pow2 ((mf n) * n) = PM
            generalize pow2 n = PN
            lib_nat
        show count (fun w => sgL f jf mf (Nl kI n + r1) w &&
            invOut (FG (kfG lgC) f) w (M.run A (pe eA (Nl kI n + r1)) (encA adv (FG (kfG lgC) f w))))
            (allBits (n + (n + 1) * n + r1)) * (pe eA (Nl kI n + r1) + 2) <= pow2 (n + (n + 1) * n + r1)
        rw [Found.Owf60.split3 _ n ((n + 1) * n) r1, <- sumL_mulR]
        refine Nat.le_trans (sumL_mono _ (fun _ => pow2 n * pow2 ((n + 1) * n)) _ hs1) (Nat.le_of_eq ?_)
        rw [Found.Owf20.sumL_const_eq, Found.Owf6.count_const]
        show 1 * pow2 r1 * (pow2 n * pow2 ((n + 1) * n)) = pow2 (n + (n + 1) * n + r1)
        rw [Nat.one_mul]
        rw [Found.Owf5.pow2_add, Found.Owf5.pow2_add]
        exact Nat.mul_comm _ _

end Found.Owf370

#print axioms Found.Owf370.sum0
#print axioms Found.Owf370.kfG_at
#print axioms Found.Owf370.FG_at
#print axioms Found.Owf370.pt_FG
#print axioms Found.Owf370.sq_fin
#print axioms Found.Owf370.rT_split
#print axioms Found.Owf370.fg_strong
