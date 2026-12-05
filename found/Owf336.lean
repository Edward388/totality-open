/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 336. found/Owf336 -- the block count nOf (Ld q) N is computed (T332L, weak to
  strong, 19).

  nOf L N = go L N N (Owf48) with go L N (k+1) = k+1 if L (k+1) <= N, else go L N k.  The loop
  state ns N k b = <1^N, 1^k, 1^b> steps to <1^N, 1^(k+1), 1^(k+1) or 1^b>, the choice made
  without branching by Owf283.selS; from <1^N, 1^0, 1^0> it reaches b = go L N k after k steps.
  With L = Ld q a polynomial (LdP), the loop is computed on unary inputs (Owf229.cf_iterG).
    * LdP, ldP_val, ns, IsNs, nstep, nstep_val, ns_iter, go_le_j;
    * cf_nOfU: CompF IsU (fun z => tr (nOf (Ld q) z.length)).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf335

namespace Found.Owf336

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf48 (nOf go)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf220 (IsU cf_poly)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2 cf_one)
open Found.Owf276 (tup_enc)
open Found.Owf283 (selS_val cf_selS)
open Found.Owf325 (pk0 pkS)
open Found.Owf330 (Ld)

def LdP (q : PE) : PE := .mul .x (.mul (.add q (.c 1)) .x)

theorem ldP_val (q : PE) (k : Nat) : pe (LdP q) k = Ld q k := rfl

def ns (N k b : Nat) : List Bool := enc (tr N) (enc (tr k) (enc (tr b) []))

def IsNs (z : List Bool) : Prop := Exists fun N => Exists fun k => Exists fun b => z = ns N k b

theorem n0 (N k b : Nat) : pk 0 (ns N k b) = tr N := pk0 _ _
theorem n1 (N k b : Nat) : pk 1 (ns N k b) = tr k := by
  unfold ns
  rw [pkS, pk0]
theorem n2 (N k b : Nat) : pk 2 (ns N k b) = tr b := by
  unfold ns
  rw [pkS, pkS, pk0]

theorem cf_pkN (k d : Nat) (hkd : (k + 1) + d = 3) : CompF IsNs (pk k) :=
  cf_mono (IsTupF (k + 1)) IsNs (pk k) (cf_proj k) (fun z h => by
    have ⟨N, k', b, hz⟩ := h
    have h3 : IsTupF 3 (ns N k' b) := tup_enc 2 _ _ (tup_enc 1 _ _ (tup_enc 0 _ _ True.intro))
    rw [<- hz, <- hkd] at h3
    exact Found.Owf227.tup_down d (k + 1) z h3)

/-- The candidate count k+1, its block length Ld (k+1), the bound N. -/
def kS (z : List Bool) : List Bool := true :: pk 1 z

def nstep (q : PE) (z : List Bool) : List Bool :=
  enc (pk 0 z) (enc (kS z) (enc
    (tk ((kS z).length * (tk 1 (dp (pe (LdP q) (kS z).length) (true :: tr (pk 0 z).length))).length) (kS z) ++
      tk ((pk 2 z).length * (tk 1 (dp (pk 0 z).length (tr (pe (LdP q) (kS z).length)))).length) (pk 2 z)) []))

theorem nstep_val (q : PE) (N k : Nat) (b : Nat) :
    nstep q (ns N k b) = ns N (k + 1) (match Nat.ble (Ld q (k + 1)) N with | true => k + 1 | false => b) := by
  unfold nstep kS
  have hk : (true :: tr k) = tr (k + 1) := rfl
  rw [n0, n1, n2, hk, tr_len N, selS_val (pe (LdP q) (tr (k + 1)).length) N (tr (k + 1)) (tr b), tr_len (k + 1)]
  show enc (tr N) (enc (tr (k + 1)) (enc (match Nat.ble (Ld q (k + 1)) N with | true => tr (k + 1) | false => tr b) [])) =
    enc (tr N) (enc (tr (k + 1)) (enc (tr (match Nat.ble (Ld q (k + 1)) N with | true => k + 1 | false => b)) []))
  cases Nat.ble (Ld q (k + 1)) N <;> rfl

theorem ns_iter (q : PE) (N : Nat) : forall (j k : Nat),
    iterL (nstep q) j (ns N k (go (Ld q) N k)) = ns N (k + j) (go (Ld q) N (k + j))
  | 0, k => rfl
  | j + 1, k => by
    show iterL (nstep q) j (nstep q (ns N k (go (Ld q) N k))) = _
    rw [nstep_val]
    show iterL (nstep q) j (ns N (k + 1) (go (Ld q) N (k + 1))) = _
    rw [ns_iter q N j (k + 1), Nat.add_right_comm k 1 j]
    rfl

theorem go_le_j (L : Nat -> Nat) (N : Nat) : forall j, go L N j <= j
  | 0 => Nat.le_refl 0
  | j + 1 => by
    show (match Nat.ble (L (j + 1)) N with | true => j + 1 | false => go L N j) <= j + 1
    cases Nat.ble (L (j + 1)) N with
    | true => exact Nat.le_refl _
    | false => exact Nat.le_succ_of_le (go_le_j L N j)

theorem ns_len (N k b : Nat) : (ns N k b).length = (N + N + 2) + ((k + k + 2) + ((b + b + 2) + 0)) := by
  unfold ns
  rw [enc_len, enc_len, enc_len, tr_len, tr_len, tr_len]
  try rfl

def NB : PE := .add (.mul (.c 6) .x) (.c 6)

theorem nb_atom (N k b : Nat) (hk : k <= N) (hb : b <= N) :
    (N + N + 2) + ((k + k + 2) + ((b + b + 2) + 0)) <= 6 * N + 6 := by
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hk hk) 2)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hb hb) 2) 0)) _) (Nat.le_of_eq ?_)
  lib_nat

theorem cf_nstep (q : PE) : CompF IsNs (nstep q) := by
  have c0 := cf_pkN 0 2 rfl
  have c1 := cf_pkN 1 1 rfl
  have c2 := cf_pkN 2 0 rfl
  have cK : CompF IsNs kS := cf_ext IsNs _ _ (cf_app2 IsNs _ _ (cf_one IsNs) c1) (fun _ _ => rfl)
  have uK : forall z, IsNs z -> IsU (kS z) := fun z h => by
    have ⟨N, k, b, hz⟩ := h
    rw [hz]
    unfold kS
    rw [n1]
    exact Exists.intro (k + 1) rfl
  have cX : CompF IsNs (fun z => tr (pe (LdP q) (kS z).length)) :=
    cf_comp IsNs IsU kS (fun y => tr (pe (LdP q) y.length)) cK (cf_poly (LdP q)) uK
  have cN : CompF IsNs (fun z => tr (pk 0 z).length) :=
    cf_ext IsNs _ _ c0 (fun z h => by
      have ⟨N, k, b, hz⟩ := h
      rw [hz, n0, tr_len])
  have cS := cf_selS IsNs kS (pk 2) (fun z => pe (LdP q) (kS z).length) (fun z => (pk 0 z).length) cK c2 cX cN
  exact cf_cons2 IsNs _ _ c0 (cf_cons2 IsNs _ _ cK (cf_cons2 IsNs _ _ cS (Found.Owf222.cf_nil IsNs)))

theorem cf_nOfU (q : PE) : CompF IsU (fun z => tr (nOf (Ld q) z.length)) := by
  let x0 : List Bool -> List Bool := fun z => enc z (enc [] (enc [] []))
  have cx0 : CompF IsU x0 :=
    cf_cons2 IsU _ _ (Found.Owf219.cf_id IsU) (cf_cons2 IsU _ _ (Found.Owf222.cf_nil IsU)
      (cf_cons2 IsU _ _ (Found.Owf222.cf_nil IsU) (Found.Owf222.cf_nil IsU)))
  have hx0 : forall N, x0 (tr N) = ns N 0 (go (Ld q) N 0) := fun _ => rfl
  have cL := Found.Owf229.cf_iterG IsU IsNs (nstep q) x0 (fun z => z) (fun z => z.length)
    (cf_nstep q) cx0 (Found.Owf219.cf_id IsU)
    (fun z h => by
      have ⟨N, hz⟩ := h
      rw [hz, tr_len])
    NB
    (fun z h i hi => by
      have ⟨N, hz⟩ := h
      rw [hz, tr_len] at hi
      rw [hz, hx0, ns_iter, Nat.zero_add]
      refine And.intro (Exists.intro N (Exists.intro i (Exists.intro _ rfl))) ?_
      rw [ns_len, tr_len]
      exact nb_atom N i _ (Nat.le_of_lt hi) (Nat.le_trans (go_le_j _ N i) (Nat.le_of_lt hi)))
  have cP := cf_comp IsU IsNs (fun z => iterL (nstep q) z.length (x0 z)) (pk 2) cL (cf_pkN 2 0 rfl)
    (fun z h => by
      have ⟨N, hz⟩ := h
      rw [hz, hx0, ns_iter, Nat.zero_add, tr_len]
      exact Exists.intro N (Exists.intro N (Exists.intro _ rfl)))
  exact cf_ext IsU _ _ cP (fun z h => by
    have ⟨N, hz⟩ := h
    rw [hz]
    show tr (nOf (Ld q) (tr N).length) = pk 2 (iterL (nstep q) (tr N).length (x0 (tr N)))
    rw [hx0, tr_len, ns_iter, Nat.zero_add, n2]
    try rfl)

end Found.Owf336

#print axioms Found.Owf336.ldP_val
#print axioms Found.Owf336.n0
#print axioms Found.Owf336.n1
#print axioms Found.Owf336.n2
#print axioms Found.Owf336.cf_pkN
#print axioms Found.Owf336.nstep_val
#print axioms Found.Owf336.ns_iter
#print axioms Found.Owf336.go_le_j
#print axioms Found.Owf336.ns_len
#print axioms Found.Owf336.nb_atom
#print axioms Found.Owf336.cf_nstep
#print axioms Found.Owf336.cf_nOfU
