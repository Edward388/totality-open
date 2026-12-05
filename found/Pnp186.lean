/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 186. found/Pnp186 -- the general (dag) Ben-Sasson--Wigderson size-width relation.

    * base: with no wide clause the canonical normalisation (Pnp184.normal_ref) has width d;
    * arithA: the counting step of the branch that kills the chosen literal;
    * main: induction on b, inside it on the literal sum of the wide-clause list: pick a
      literal in a (d+1)/(n+n) share of the wide clauses (Pnp185.avg_lit), set it true (fewer
      wide clauses, b - 1) and false (one variable gone, the sum drops), and combine
      (Pnp180.combine);
    * bsw_general: a refutation of F over n variables with S distinct clauses and
      S * e^b < (n+n)^b, where d + e = n + n and w(F) <= d, gives a refutation of width at
      most d + b;
    * size_lower: with a k-consistent family (Pnp182) and d + b < k, every refutation has
      (n+n)^b <= S * e^b.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp185

namespace Found.Pnp186

open Found.RootComp (Lit Clause CNF)
open Found.Pnp62 (beqLit memL memC beqCl RProof or_l or_r)
open Found.Pnp65 (bv)
open Found.Pnp97 (lsum lcnt)
open Found.Pnp98 (filt consIf lsum_filt_ge mul_add' add_mul' mul_le_r)
open Found.Pnp99 (add_cancel_r' mul_assoc' mul_le_l')
open Found.Pnp100 (dd dd_mem dd_len)
open Found.Pnp93 (nodes memC_head memC_cons_r)
open Found.Pnp177 (wd wF mx mx_le le_mx_l wF_rest restCNF)
open Found.Pnp178 (nil_of_empty)
open Found.Pnp180 (combine nn)
open Found.Pnp182 (Family width_lower)
open Found.Pnp183 (litOf code_litOf cntL)
open Found.Pnp184 (VarsB code_lt normal_ref restrictE)
open Found.Pnp185 (fatB Cov wsR len_wsR sum_wsR fat_wsR cover_wsR avg_lit vars_rest lt_of_blt blt_of_lt)

theorem base (n d b : Nat) (F : CNF) (hF : VarsB n F) (hw : wF F <= d) (p : RProof F [])
    (hC : Cov n d (nodes p) []) : Exists fun q : RProof F [] => wd q <= d + b := by
  cases normal_ref n F hF d p (fun D hD => by
      cases Nat.lt_or_ge d (cntL n D) with
      | inl t => exact Bool.noConfusion (hC D hD t)
      | inr t => exact t) with
  | intro q hq => exact Exists.intro q (Nat.le_trans hq (Nat.le_trans (mx_le _ _ _ (Nat.le_refl d) hw) (Nat.le_add_right d b)))

theorem arithA (A c W d e N E P : Nat) (h1 : A + c <= W) (h2 : (d + 1) * W <= N * c) (h3 : d + e = N)
    (h4 : W * (E * e) < P * N) : A * E < P := by
  have s1 : (A + c) * N <= W * N := mul_le_r h1 N
  rw [add_mul'] at s1
  have s2 : W * N = W * d + W * e := by rw [← h3, mul_add']
  have s3 : W * d <= N * c := by
    have t : W * d <= (d + 1) * W := by
      rw [Nat.mul_comm]
      exact mul_le_r (Nat.le_succ d) W
    exact Nat.le_trans t h2
  have s4 : A * N + N * c <= W * e + N * c := by
    rw [Nat.mul_comm c N, s2] at s1
    rw [Nat.add_comm (W * e)]
    exact Nat.le_trans s1 (Nat.add_le_add_right s3 _)
  have s5 : A * N <= W * e := add_cancel_r' (N * c) s4
  have s6 : (A * E) * N <= W * (E * e) := by
    have t1 : (A * E) * N = (A * N) * E := by
      rw [mul_assoc', mul_assoc', Nat.mul_comm E N]
    have t2 : W * (E * e) = (W * e) * E := by
      rw [mul_assoc', Nat.mul_comm e E]
    rw [t1, t2]
    exact mul_le_r s5 E
  cases Nat.lt_or_ge (A * E) P with
  | inl t => exact t
  | inr t =>
    have u : P * N <= (A * E) * N := mul_le_r t N
    exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans u s6) h4) (Nat.lt_irrefl _)

theorem len_pos (C : Clause) (L : List Clause) : 1 <= (C :: L).length := Nat.succ_le_succ (Nat.zero_le _)

theorem main (n d e : Nat) (hde : d + e = n + n) : forall (b s : Nat) (F : CNF) (p : RProof F []) (Ws : List Clause),
    VarsB n F -> wF F <= d -> Cov n d (nodes p) Ws -> (d + 1) * Ws.length <= lsum (cntL n) Ws ->
    lsum (cntL n) Ws <= s -> Ws.length * e ^ b < (n + n) ^ b ->
    Exists fun q : RProof F [] => wd q <= d + b := by
  intro b
  induction b with
  | zero =>
    intro s F p Ws hF hw hC _ _ hsz
    cases Ws with
    | nil => exact base n d 0 F hF hw p hC
    | cons C L =>
      have t : (C :: L).length * 1 < 1 := hsz
      rw [Nat.mul_one] at t
      exact absurd (Nat.le_of_lt_succ t) (Nat.not_succ_le_zero _)
  | succ b ihb =>
    intro s
    induction s with
    | zero =>
      intro F p Ws hF hw hC hfat hs _
      cases Ws with
      | nil => exact base n d (b + 1) F hF hw p hC
      | cons C L =>
        have t := Nat.le_trans hfat hs
        have u : 1 <= (d + 1) * (C :: L).length :=
          Nat.le_trans (len_pos C L) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
            (mul_le_r (Nat.succ_le_succ (Nat.zero_le d)) _))
        exact absurd (Nat.le_trans u t) (Nat.not_succ_le_zero 0)
    | succ s ihs =>
      intro F p Ws hF hw hC hfat hs hsz
      cases Ws with
      | nil => exact base n d (b + 1) F hF hw p hC
      | cons C0 L0 =>
        cases avg_lit n d (C0 :: L0) (len_pos C0 L0) hfat with
        | intro i hi =>
          have hv : (litOf i).2 < n := code_lt n (litOf i) (by rw [code_litOf]; exact hi.1)
          have hc : 1 <= lcnt (memL (litOf i)) (C0 :: L0) := by
            cases e0 : lcnt (memL (litOf i)) (C0 :: L0) with
            | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
            | zero =>
              have t := hi.2
              rw [e0, Nat.mul_zero] at t
              have u : 1 <= (d + 1) * (C0 :: L0).length :=
                Nat.le_trans (len_pos C0 L0) (Nat.le_trans (Nat.le_of_eq (Nat.one_mul _).symm)
                  (mul_le_r (Nat.succ_le_succ (Nat.zero_le d)) _))
              exact absurd (Nat.le_trans u t) (Nat.not_succ_le_zero 0)
          -- branch A: the literal true
          have brA : Exists fun q : RProof (restCNF (litOf i).2 (litOf i).1 F) [] => wd q <= d + b := by
            cases restrictE F (litOf i).2 (litOf i).1 [] p with
            | inl t => exact Bool.noConfusion t
            | inr r =>
              cases r with
              | intro C' r =>
                cases r with
                | intro q hq =>
                  have e : C' = [] := nil_of_empty C' (fun l hl => Bool.noConfusion (hq.2 l hl).1)
                  cases e
                  refine ihb (lsum (cntL n) (wsR n d (litOf i).1 (litOf i).2 (C0 :: L0))) _ q _
                    (vars_rest n F hF _ _) (Nat.le_trans (wF_rest _ _ F) hw)
                    (cover_wsR n d F _ _ hw _ _ _ hq.1 hC) (fat_wsR n d _ _ _) (Nat.le_refl _) ?_
                  exact arithA _ _ _ d e (n + n) (e ^ b) ((n + n) ^ b)
                    (len_wsR n d (litOf i).1 (litOf i).2 (C0 :: L0)) hi.2 hde hsz
          -- branch B: the literal false
          have brB : Exists fun q : RProof (restCNF (litOf i).2 (!(litOf i).1) F) [] => wd q <= d + (b + 1) := by
            cases restrictE F (litOf i).2 (!(litOf i).1) [] p with
            | inl t => exact Bool.noConfusion t
            | inr r =>
              cases r with
              | intro C' r =>
                cases r with
                | intro q hq =>
                  have e : C' = [] := nil_of_empty C' (fun l hl => Bool.noConfusion (hq.2 l hl).1)
                  cases e
                  have hsum := sum_wsR n d (!(litOf i).1) (litOf i).2 hv (C0 :: L0)
                  rw [nn] at hsum
                  have hs' : lsum (cntL n) (wsR n d (!(litOf i).1) (litOf i).2 (C0 :: L0)) <= s := by
                    have t : lsum (cntL n) (wsR n d (!(litOf i).1) (litOf i).2 (C0 :: L0)) + 1 <= s + 1 :=
                      Nat.le_trans (Nat.add_le_add_left hc _) (Nat.le_trans hsum hs)
                    exact Nat.le_of_succ_le_succ t
                  have hlen : (wsR n d (!(litOf i).1) (litOf i).2 (C0 :: L0)).length <= (C0 :: L0).length :=
                    Nat.le_trans (Nat.le_add_right _ _) (len_wsR n d _ _ (C0 :: L0))
                  exact ihs _ q _ (vars_rest n F hF _ _) (Nat.le_trans (wF_rest _ _ F) hw)
                    (cover_wsR n d F _ _ hw _ _ _ hq.1 hC) (fat_wsR n d _ _ _) hs'
                    (Nat.lt_of_le_of_lt (mul_le_r hlen _) hsz)
          cases brA with
          | intro qA hA =>
            cases brB with
            | intro qB hB =>
              exact combine F (litOf i).2 (litOf i).1 (d + (b + 1)) qA (Nat.succ_le_succ hA) qB hB
                (Nat.le_trans hw (Nat.le_add_right d _))

theorem len_filt (q : Clause -> Bool) : forall L : List Clause, (filt q L).length = lcnt q L
  | [] => rfl
  | D :: L => by
    show (consIf (q D) D (filt q L)).length = bv (q D) + lcnt q L
    cases q D with
    | true =>
      show (filt q L).length + 1 = 1 + lcnt q L
      rw [len_filt q L, Nat.add_comm]
    | false =>
      show (filt q L).length = 0 + lcnt q L
      rw [len_filt q L, Nat.zero_add]

theorem memC_filt (q : Clause -> Bool) (D : Clause) (hq : q D = true) : forall L : List Clause,
    memC D L = true -> memC D (filt q L) = true
  | [], h => h
  | C :: L, h => by
    have h' : (beqCl C D || memC D L) = true := h
    show memC D (consIf (q C) C (filt q L)) = true
    cases ec : beqCl C D with
    | true =>
      have ce : C = D := Found.Pnp62.beqCl_eq C D ec
      rw [ce, hq]
      exact memC_head D _
    | false =>
      rw [ec] at h'
      have r := memC_filt q D hq L h'
      cases q C with
      | true => exact memC_cons_r D C _ r
      | false => exact r

theorem filt_len_le (q : Clause -> Bool) (L : List Clause) : (filt q L).length <= L.length := by
  rw [len_filt]
  exact Found.Pnp99.lcnt_len q L

/-- The general Ben-Sasson--Wigderson relation. -/
theorem bsw_general (n d e b : Nat) (hde : d + e = n + n) (F : CNF) (hF : VarsB n F) (hw : wF F <= d)
    (p : RProof F []) (hs : (dd (nodes p)).length * e ^ b < (n + n) ^ b) :
    Exists fun q : RProof F [] => wd q <= d + b := by
  have hC : Cov n d (nodes p) (filt (fatB n d) (dd (nodes p))) :=
    fun D hD hf => memC_filt _ D (blt_of_lt _ _ hf) _ (dd_mem D _ hD)
  have hfat : (d + 1) * (filt (fatB n d) (dd (nodes p))).length <= lsum (cntL n) (filt (fatB n d) (dd (nodes p))) := by
    rw [len_filt]
    exact lsum_filt_ge (fatB n d) (cntL n) (d + 1) (fun D hD => lt_of_blt _ _ hD) _
  exact main n d e hde b _ F p _ hF hw hC hfat (Nat.le_refl _)
    (Nat.lt_of_le_of_lt (mul_le_r (filt_len_le _ _) _) hs)

/-- Size from a consistent family: (n+n)^b <= S * e^b when d + b < k. -/
theorem size_lower (n d e b k : Nat) (hde : d + e = n + n) (F : CNF) (hF : VarsB n F) (hw : wF F <= d)
    (H : Clause -> Prop) (fam : Family F k H) (hk : d + b + 1 <= k) (p : RProof F []) :
    (n + n) ^ b <= (dd (nodes p)).length * e ^ b := by
  cases Nat.lt_or_ge ((dd (nodes p)).length * e ^ b) ((n + n) ^ b) with
  | inr t => exact t
  | inl t =>
    cases bsw_general n d e b hde F hF hw p t with
    | intro q hq =>
      have u := width_lower F k H fam q
      exact absurd (Nat.le_trans hk (Nat.le_trans u hq)) (Nat.not_succ_le_self _)

end Found.Pnp186

#print axioms Found.Pnp186.base
#print axioms Found.Pnp186.arithA
#print axioms Found.Pnp186.len_pos
#print axioms Found.Pnp186.main
#print axioms Found.Pnp186.len_filt
#print axioms Found.Pnp186.memC_filt
#print axioms Found.Pnp186.filt_len_le
#print axioms Found.Pnp186.bsw_general
#print axioms Found.Pnp186.size_lower
