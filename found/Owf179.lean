/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 179. found/Owf179 -- the decoder's query and test inputs, and the candidate it
  returns (T332L, the Goldreich--Levin law, 12).

  With the stored string S = Sof a n = dbl (1 1 a) ++ 1 1 1^n, the machine predictor bit pbM on a
  query w reads the input enc (enc (fx ++ w) a) (1^n), and the machine test okM on a candidate z
  reads enc (enc z a) (1^n) and compares with fx. On a stream of candidate blocks where some
  candidate passes, the interpreter returns a passing candidate itself.
    * Sof, qin_eq, zin_eq: the two input shapes;
    * pbM_eq, okM_eq: pbM and okM on these inputs;
    * first_eq: the result of interp on allD is one of the candidates and passes ok.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf178

namespace Found.Owf179

open Found.Pnp20 (Ins revApp)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc dbl)
open Found.Owf1 (beqL)
open Found.Owf4 (resRM)
open Found.Owf125 (rev_rev)
open Found.Owf140 (dbl_app app_assoc')
open Found.Owf168 (Tok interp blocks_run allD candD)
open Found.Owf170 (optL)
open Found.Owf172 (revQ revQ_eq)
open Found.Owf177 (pbM okM)
open Found.Owf25 (mk)

def Sof (a : List Bool) (n : Nat) : List Bool := dbl (true :: true :: a) ++ (true :: true :: tr n)

theorem qin_eq (fx w a : List Bool) (n : Nat) :
    revQ (revApp fx []) (revQ (revApp w []) (revApp (revApp (Sof a n) []) [])) = enc (enc (fx ++ w) a) (tr n) := by
  rw [rev_rev, revQ_eq, revQ_eq]
  show dbl (dbl fx) ++ (dbl (dbl w) ++ (dbl (true :: true :: a) ++ (true :: true :: tr n))) =
    dbl (dbl (fx ++ w) ++ true :: true :: a) ++ true :: true :: tr n
  rw [dbl_app (dbl (fx ++ w)), dbl_app fx w, dbl_app (dbl fx) (dbl w), app_assoc', app_assoc']

theorem zin_eq (z a : List Bool) (n : Nat) :
    revQ (revApp z []) (revApp (revApp (Sof a n) []) []) = enc (enc z a) (tr n) := by
  rw [rev_rev, revQ_eq]
  show dbl (dbl z) ++ (dbl (true :: true :: a) ++ (true :: true :: tr n)) =
    dbl (dbl z ++ true :: true :: a) ++ true :: true :: tr n
  rw [dbl_app (dbl z), app_assoc']

theorem pbM_eq (IP : List Ins) (m n : Nat) (a fx w : List Bool) :
    pbM IP m (revApp (Sof a n) []) (revApp fx []) w = Found.Owf27.predBit (resRM IP m (enc (enc (fx ++ w) a) (tr n))) := by
  show Found.Owf27.predBit (resRM IP m (revQ (revApp fx []) (revQ (revApp w []) (revApp (revApp (Sof a n) []) [])))) = _
  rw [qin_eq]

theorem okM_eq (IF : List Ins) (m n : Nat) (a fx z : List Bool) :
    okM IF m (revApp (Sof a n) []) (revApp fx []) z = beqL (optL (resRM IF m (enc (enc z a) (tr n)))) fx := by
  show beqL (optL (resRM IF m (revQ (revApp z []) (revApp (revApp (Sof a n) []) [])))) (revApp (revApp fx []) []) = _
  rw [zin_eq, rev_rev]

theorem first_eq {α : Type} (pb ok : List Bool -> Bool) (G : α -> Nat -> List Tok -> List Tok) (n : Nat)
    (Z : α -> List Bool)
    (hG : forall a, Exists fun B : Nat -> Bool => mk B n = Z a /\
      forall i r k cb, Exists fun k' => interp pb ok (G a i r) k cb = interp pb ok r k' (B i :: cb)) :
    forall (as : List α) (k : List Bool), (Exists fun a => a ∈ as /\ ok (Z a) = true) ->
      Exists fun a => a ∈ as /\ interp pb ok (allD G n as) k [] = Z a /\ ok (Z a) = true
  | [], _, h => by
    cases h with
    | intro a ha => exact absurd ha.1 List.not_mem_nil
  | a :: as, k, h => by
    cases hG a with
    | intro B hB =>
      cases blocks_run pb ok (Tok.ec :: allD G n as) n (G a) B hB.2 k [] with
      | intro k' hk =>
        have e0 : interp pb ok (allD G n (a :: as)) k [] =
            cond (ok (Z a)) (Z a) (interp pb ok (allD G n as) k' []) := by
          show interp pb ok (Found.Owf168.blocksD (G a) n (Tok.ec :: allD G n as)) k [] = _
          rw [hk]
          show cond (ok (revApp (revApp (mk B n) []) [])) (revApp (revApp (mk B n) []) [])
            (interp pb ok (allD G n as) k' []) = _
          rw [rev_rev, hB.1]
        rw [e0]
        cases e : ok (Z a) with
        | true => exact Exists.intro a (And.intro (List.Mem.head _) (And.intro rfl e))
        | false =>
          cases h with
          | intro a' ha' =>
            cases ha' with
            | intro hm hz =>
              cases hm with
              | head => rw [e] at hz; exact absurd hz (fun e' => Bool.noConfusion e')
              | tail _ hm =>
                cases first_eq pb ok G n Z hG as k' (Exists.intro a' (And.intro hm hz)) with
                | intro b hb => exact Exists.intro b (And.intro (List.Mem.tail _ hb.1) hb.2)

end Found.Owf179

#print axioms Found.Owf179.qin_eq
#print axioms Found.Owf179.zin_eq
#print axioms Found.Owf179.pbM_eq
#print axioms Found.Owf179.okM_eq
#print axioms Found.Owf179.first_eq
