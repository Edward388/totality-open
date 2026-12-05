/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 321. found/Owf321 -- the Liu--Pass candidate has polynomially bounded output length
  (T332L, weak to strong, 4).

  The clocked decoder prints at most pe Q m bits (Owf124.res_len), so its marked answer true :: x
  has length at most pe Q m; the candidate fAll writes 1^m, the B-bit index (B <= m) and that
  answer, so |fAll w| <= 4 |w| + 4 + pe Q |w|.
    * rdec_len: Rdec I Q m d = some x -> |x| + 1 <= pe Q m;
    * inner_len: the marked answer has length at most K when every answer has length < K;
    * fall_len: |fAll (Rdec I Q) BF NF w| <= pe (cLP Q) |w|;
    * weak_pad_lp: KtAvgHard I Q q -> padF (cLP Q) fAll is weakly one-way with bound q and has
      output length 2 pe (cLP Q) n + 2 on inputs of length n (Owf317, Owf320, Owf318).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf320

namespace Found.Owf321

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf4 (resRM)
open Found.Owf18 (WeakOWa)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf170 (optL)
open Found.Owf212 (encN)
open Found.Owf292 (ltB)
open Found.Owf295 (val)
open Found.Owf296 (inner fLP)
open Found.Owf298 (fAll)
open Found.Owf300 (spl spl_inv)
open Found.Owf301 (Rdec)
open Found.Owf318 (padF)

theorem rdec_len (I : List Ins) (Q : PE) (m : Nat) (d x : List Bool) (h : Rdec I Q m d = some x) :
    x.length + 1 <= pe Q m := by
  unfold Rdec at h
  generalize hr : resRM I (pe Q m) (enc d (tr m)) = o at h
  cases o with
  | none => cases h
  | some y =>
    have hy := Found.Owf124.res_len I (pe Q m) _ y hr
    cases y with
    | nil => cases h
    | cons b y' =>
      cases b with
      | false => cases h
      | true =>
        cases h
        exact hy

theorem inner_len (R : List Bool -> Option (List Bool)) (K : Nat)
    (hR : forall d x, R d = some x -> x.length + 1 <= K) (N : Nat) (q P : List Bool) :
    (inner R N q P).length <= K := by
  cases hc : (ltB (val q) (N + 1) && Nat.beq (tk (val q) P).length (val q)) with
  | false =>
    have e : inner R N q P = [] := by
      show (match ltB (val q) (N + 1) && Nat.beq (tk (val q) P).length (val q) with
        | false => []
        | true =>
          match R (tk (val q) P) with
          | none => []
          | some x => true :: x) = []
      rw [hc]
    rw [e]
    exact Nat.zero_le K
  | true =>
    cases hr : R (tk (val q) P) with
    | none =>
      have e : inner R N q P = [] := by
        show (match ltB (val q) (N + 1) && Nat.beq (tk (val q) P).length (val q) with
          | false => []
          | true =>
            match R (tk (val q) P) with
            | none => []
            | some x => true :: x) = []
        rw [hc, hr]
      rw [e]
      exact Nat.zero_le K
    | some x =>
      have e : inner R N q P = true :: x := by
        show (match ltB (val q) (N + 1) && Nat.beq (tk (val q) P).length (val q) with
          | false => []
          | true =>
            match R (tk (val q) P) with
            | none => []
            | some x => true :: x) = _
        rw [hc, hr]
      rw [e]
      exact hR _ x hr

def cLP (Q : PE) : PE := .add (.add (.mul (.c 4) .x) (.c 4)) Q

theorem fall_len (I : List Ins) (Q : PE) (BF NF : Nat -> Nat) (w : List Bool) :
    (fAll (Rdec I Q) BF NF w).length <= pe (cLP Q) w.length := by
  show (enc (tr w.length) (enc (tk (BF w.length) w)
    (inner (Rdec I Q w.length) (NF w.length) (tk (BF w.length) w) (dp (BF w.length) w)))).length <= _
  rw [enc_len, enc_len, tr_len]
  have h1 : (tk (BF w.length) w).length <= w.length := Found.Owf192.len_tk_le _ _
  have h2 := inner_len (Rdec I Q w.length) (pe Q w.length) (fun d x h => rdec_len I Q w.length d x h)
    (NF w.length) (tk (BF w.length) w) (dp (BF w.length) w)
  generalize (tk (BF w.length) w).length = T at h1
  generalize (inner (Rdec I Q w.length) (NF w.length) (tk (BF w.length) w) (dp (BF w.length) w)).length = J at h2
  show _ <= 4 * w.length + 4 + pe Q w.length
  generalize pe Q w.length = P at h2
  generalize w.length = L at h1
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h1 h1) 2) h2) _)
    (Nat.le_of_eq ?_)
  lib_nat

theorem weak_pad_lp (I : List Ins) (Q q : PE) (hK : Found.Owf317.KtAvgHard I Q q) :
    WeakOWa RMN encN (padF (cLP Q) (fAll (Rdec I Q) (fun m => (spl m).1) (fun m => (spl m).2))) q :=
  Found.Owf320.weak_padF (cLP Q) _
    (fall_len I Q _ _)
    q (Found.Owf317.lp_backward I Q q hK)

end Found.Owf321

#print axioms Found.Owf321.rdec_len
#print axioms Found.Owf321.inner_len
#print axioms Found.Owf321.fall_len
#print axioms Found.Owf321.weak_pad_lp
