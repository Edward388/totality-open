/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 313. found/Owf313 -- the decider's test, computed (T332L, Liu--Pass backward, 22).

  The decider reads z0 = enc x (enc (1^m) adv) (x the string, m the candidate's input length,
  adv the inverter's advice).  At the loop state lst z0 (binB B i) a c i the test asks the
  inverter A (staged, at fuel pe eA |z0|) on the candidate's output enc (1^m) (enc q (1 :: x)),
  q = binB B i, cuts d = tk i (dp B w') from its answer w' and checks |d| = i and that the
  clocked decoder prints x from d.  This is succI for the inverter invP (always an answer;
  a timeout is read as the empty output).
    * zIn, IsLS, invP; bitv_and, hit_dec;
    * the pieces as maps of the state and cf_tst: the test is computed;
    * tst_val: tst (lst z0 (binB B i) a c i) = 1^[succI (Rdec I Q m) invP i x].
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf312

namespace Found.Owf313

open Found.Pnp3 (PE pe)
open Found.Pnp9 (pow2)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf1 (beqL)
open Found.Owf37 (tk dp)
open Found.Owf125 (frun)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf170 (optL)
open Found.Owf195 (tr_app)
open Found.Owf219 (fE sE fE_enc sE_enc CompF IsE IsE2 cf_fst cf_drop cf_comp cf_ext cf_mono)
open Found.Owf221 (cf_snd)
open Found.Owf222 (cf_len)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2 cf_one cf_mul2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf292 (ltB hit succI)
open Found.Owf300 (spl spl_inv)
open Found.Owf301 (Rdec)
open Found.Owf302 (sst IsS p0_s)
open Found.Owf305 (bitv)
open Found.Owf306 (IsM decOut cf_decOut dec_some)
open Found.Owf307 (ind_eq beq_tk)
open Found.Owf308 (binB binB_len)
open Found.Owf310 (cf_eq2)
open Found.Owf311 (cf_runS)
open Found.Owf312 (lst p0_l p1_l p4_l cf_pkL)

def zIn (x : List Bool) (m : Nat) (adv : List Bool) : List Bool := enc x (enc (tr m) adv)

def IsLS (st : List Bool) : Prop :=
  Exists fun x => Exists fun m => Exists fun adv => Exists fun a => Exists fun c => Exists fun i =>
    st = lst (zIn x m adv) (binB (spl m).1 i) a c i

def invP (As : List (List Ins)) (eA : PE) (B n' m : Nat) (adv : List Bool) (l : Nat) (x : List Bool) :
    Option (List Bool) :=
  some (tk l (dp B (optL (frun As (pe eA n') (enc (enc (tr m) (enc (binB B l) (true :: x))) adv)))))

theorem bitv_and (a b : Bool) : bitv (a && b) = bitv b * bitv a := by
  cases a <;> cases b <;> rfl

theorem hit_dec (I : List Ins) (Q : PE) (m : Nat) (x d : List Bool) :
    hit (Rdec I Q m) x d = beqL (decOut I Q (enc (tr m) d)) (true :: x) := by
  rw [<- dec_some I Q m d]
  unfold hit
  cases Rdec I Q m d with
  | none => rfl
  | some y => rfl

/-! ## The pieces -/

section
variable (As : List (List Ins)) (eA : PE) (I : List Ins) (Q : PE)

def Zs (st : List Bool) : List Bool := pk 0 st
def Xs (st : List Bool) : List Bool := fE (Zs st)
def Ms (st : List Bool) : List Bool := fE (sE (Zs st))
def Avs (st : List Bool) : List Bool := sE (sE (Zs st))
def Bs (st : List Bool) : List Bool := pk 0 (sst (spl (Ms st).length).1 (spl (Ms st).length).2 (pow2 (spl (Ms st).length).1))
def Us (st : List Bool) : List Bool := enc (enc (Ms st) (enc (pk 1 st) (tr 1 ++ Xs st))) (Avs st)
def Ws (st : List Bool) : List Bool := optL (frun As (pe eA (Zs st).length) (Us st))
def Ps (st : List Bool) : List Bool := dp (Bs st).length (Ws As eA st)
def ds (st : List Bool) : List Bool := tk (pk 4 st).length (Ps As eA st)
def e1s (st : List Bool) : List Bool := tk 1 (dp (pk 4 st).length (tr (Ps As eA st).length ++ tr 1))
def e2s (st : List Bool) : List Bool :=
  tr (bitv (beqL (decOut I Q (enc (Ms st) (ds As eA st))) (tr 1 ++ Xs st)))
def tst (st : List Bool) : List Bool := tr ((e2s As eA I Q st).length * (e1s As eA st).length)

theorem st_val (x : List Bool) (m : Nat) (adv : List Bool) (a c i : Nat) :
    Zs (lst (zIn x m adv) (binB (spl m).1 i) a c i) = zIn x m adv /\
    Xs (lst (zIn x m adv) (binB (spl m).1 i) a c i) = x /\
    Ms (lst (zIn x m adv) (binB (spl m).1 i) a c i) = tr m /\
    Avs (lst (zIn x m adv) (binB (spl m).1 i) a c i) = adv /\
    Bs (lst (zIn x m adv) (binB (spl m).1 i) a c i) = tr (spl m).1 := by
  have h0 : Zs (lst (zIn x m adv) (binB (spl m).1 i) a c i) = zIn x m adv := p0_l _ _ _ _ _
  refine And.intro h0 (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
  · unfold Xs
    rw [h0]
    unfold zIn
    rw [fE_enc]
  · unfold Ms
    rw [h0]
    unfold zIn
    rw [sE_enc, fE_enc]
  · unfold Avs
    rw [h0]
    unfold zIn
    rw [sE_enc, sE_enc]
  · unfold Bs Ms
    rw [h0]
    unfold zIn
    rw [sE_enc, fE_enc, tr_len, p0_s]

theorem m_le (x : List Bool) (m : Nat) (adv : List Bool) : m <= (zIn x m adv).length := by
  unfold zIn
  rw [enc_len, enc_len, tr_len]
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right m m) (Nat.le_add_right _ 2))
    (Nat.le_trans (Nat.le_add_right _ adv.length) (Nat.le_add_left _ _))

set_option maxHeartbeats 0 in
theorem cf_tst : CompF IsLS (tst As eA I Q) := by
  have hL : forall st, IsLS st -> Found.Owf312.IsL st := fun st h => by
    have ⟨x, m, adv, a, c, i, e⟩ := h
    exact Exists.intro _ (Exists.intro _ (Exists.intro a (Exists.intro c (Exists.intro i e))))
  have cpk : forall k d, (k + 1) + d = 5 -> CompF IsLS (pk k) := fun k d hkd =>
    cf_mono _ IsLS _ (cf_pkL k d hkd) hL
  have cZ : CompF IsLS Zs := cpk 0 4 rfl
  have hZ : forall st, IsLS st -> Exists fun x => Exists fun m => Exists fun adv => Exists fun a => Exists fun c =>
      Exists fun i => st = lst (zIn x m adv) (binB (spl m).1 i) a c i := fun st h => h
  have cX : CompF IsLS Xs := cf_comp IsLS IsE Zs fE cZ cf_fst (fun st h => by
    have ⟨x, m, adv, a, c, i, e⟩ := h
    rw [e, (st_val x m adv a c i).1]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cM : CompF IsLS Ms := cf_comp IsLS IsE2 Zs (fun z => fE (sE z)) cZ cf_snd (fun st h => by
    have ⟨x, m, adv, a, c, i, e⟩ := h
    rw [e, (st_val x m adv a c i).1]
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
  have cS1 : CompF IsLS (fun st => sE (Zs st)) := cf_comp IsLS IsE Zs sE cZ cf_drop (fun st h => by
    have ⟨x, m, adv, a, c, i, e⟩ := h
    rw [e, (st_val x m adv a c i).1]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cA : CompF IsLS Avs := cf_comp IsLS IsE _ sE cS1 cf_drop (fun st h => by
    have ⟨x, m, adv, a, c, i, e⟩ := h
    show IsE (sE (Zs st))
    rw [e, (st_val x m adv a c i).1]
    unfold zIn
    rw [sE_enc]
    exact Exists.intro _ (Exists.intro _ rfl))
  have cB : CompF IsLS Bs := cf_comp IsLS IsS _ (pk 0)
    (cf_comp IsLS (fun _ => True) Ms _ cM Found.Owf303.cf_spl (fun _ _ => True.intro))
    (Found.Owf302.cf_pkS 0 2 rfl) (fun _ _ => Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
  have hB : forall st, IsLS st -> Bs st = tr (Bs st).length := fun st _ => by
    unfold Bs
    rw [p0_s, tr_len]
  have cU : CompF IsLS Us := cf_cons2 IsLS _ _ (cf_cons2 IsLS _ _ cM (cf_cons2 IsLS _ _ (cpk 1 3 rfl)
    (cf_app2 IsLS _ _ (cf_one IsLS) cX))) cA
  have cnZ : CompF IsLS (fun st => tr (Zs st).length) :=
    cf_comp IsLS (fun _ => True) Zs _ cZ (cf_len _) (fun _ _ => True.intro)
  have cW : CompF IsLS (Ws As eA) := cf_runS As eA (.add (.mul (.c 4) .x) (.c 12)) IsLS
    (fun st => tr (Zs st).length) Us cnZ cU (fun st => (Zs st).length) (fun _ _ => rfl)
    (fun st h => by
      have ⟨x, m, adv, a, c, i, e⟩ := h
      have v := st_val x m adv a c i
      rw [e]
      show (enc (enc (Ms _) (enc (pk 1 _) (tr 1 ++ Xs _))) (Avs _)).length <= 4 * (Zs _).length + 12
      rw [v.2.2.1, v.2.1, v.2.2.2.1, v.1, p1_l]
      have hq : (binB (spl m).1 i).length <= m :=
        Nat.le_trans (Nat.le_of_eq (binB_len _ i)) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq (spl_inv m).1))
      unfold zIn
      rw [enc_len, enc_len, enc_len, enc_len, enc_len, tr_len]
      have a1 : (tr 1 ++ x).length = x.length + 1 := by
        rw [Found.Owf37.len_app, tr_len, Nat.add_comm]
      rw [a1]
      generalize (binB (spl m).1 i).length = Lq at hq
      generalize x.length = X
      generalize adv.length = V
      have b1 : m + m + 2 + (Lq + Lq + 2 + (X + 1)) <= m + m + 2 + (m + m + 2 + (X + 1)) :=
        Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hq hq) 2) _) _
      refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add b1 b1) 2) V) ?_
      refine Nat.le.intro (k := 6 * X + 3 * V + 16) ?_
      lib_nat)
  have cP : CompF IsLS (Ps As eA) := cf_dp2 IsLS _ _ cB cW _ hB
  have h4 : forall st, IsLS st -> pk 4 st = tr (pk 4 st).length := fun st h => by
    have ⟨x, m, adv, a, c, i, e⟩ := h
    rw [e, Found.Owf312.p4_l, tr_len]
  have cd : CompF IsLS (ds As eA) := cf_tk2 IsLS _ _ (cpk 4 0 rfl) cP _ h4
  have cPl : CompF IsLS (fun st => tr (Ps As eA st).length) :=
    cf_comp IsLS (fun _ => True) _ _ cP (cf_len _) (fun _ _ => True.intro)
  have ce1 : CompF IsLS (e1s As eA) := cf_tk2 IsLS _ _ (cf_one IsLS)
    (cf_dp2 IsLS _ _ (cpk 4 0 rfl) (cf_app2 IsLS _ _ cPl (cf_one IsLS)) _ h4) (fun _ => 1) (fun _ _ => rfl)
  have cDe : CompF IsLS (fun st => decOut I Q (enc (Ms st) (ds As eA st))) :=
    cf_comp IsLS IsM _ _ (cf_cons2 IsLS _ _ cM cd) (cf_decOut I Q) (fun st h => by
      have ⟨x, m, adv, a, c, i, e⟩ := h
      rw [e, (st_val x m adv a c i).2.2.1]
      exact Exists.intro _ (Exists.intro _ rfl))
  have ce2 : CompF IsLS (e2s As eA I Q) := cf_eq2 IsLS _ _ cDe (cf_app2 IsLS _ _ (cf_one IsLS) cX)
  have he1 : forall st, IsLS st -> e1s As eA st = tr (e1s As eA st).length := fun st _ => by
    unfold e1s
    rw [tr_app, ind_eq, tr_len]
  have he2 : forall st, IsLS st -> e2s As eA I Q st = tr (e2s As eA I Q st).length := fun st _ => by
    unfold e2s
    rw [tr_len]
  exact cf_mul2 IsLS _ _ ce1 ce2 _ _ he1 he2

theorem tst_val (x : List Bool) (m : Nat) (adv : List Bool) (a c i : Nat) :
    tst As eA I Q (lst (zIn x m adv) (binB (spl m).1 i) a c i) =
      tr (bitv (succI (Rdec I Q m) (invP As eA (spl m).1 (zIn x m adv).length m adv) i x)) := by
  have v := st_val x m adv a c i
  show tr ((e2s As eA I Q _).length * (e1s As eA _).length) = _
  have hP : Ps As eA (lst (zIn x m adv) (binB (spl m).1 i) a c i) =
      dp (spl m).1 (optL (frun As (pe eA (zIn x m adv).length)
        (enc (enc (tr m) (enc (binB (spl m).1 i) (true :: x))) adv))) := by
    unfold Ps Ws Us
    rw [v.2.2.2.2, tr_len, v.1, v.2.2.1, v.2.1, v.2.2.2.1, p1_l]
    try rfl
  have hi : (pk 4 (lst (zIn x m adv) (binB (spl m).1 i) a c i)).length = i := by
    rw [Found.Owf312.p4_l, tr_len]
  have h1 : (e1s As eA (lst (zIn x m adv) (binB (spl m).1 i) a c i)).length =
      bitv (Nat.beq (tk i (Ps As eA (lst (zIn x m adv) (binB (spl m).1 i) a c i))).length i) := by
    unfold e1s
    rw [hi, tr_app, ind_eq, tr_len, beq_tk]
  have h2 : (e2s As eA I Q (lst (zIn x m adv) (binB (spl m).1 i) a c i)).length =
      bitv (hit (Rdec I Q m) x (tk i (Ps As eA (lst (zIn x m adv) (binB (spl m).1 i) a c i)))) := by
    unfold e2s ds
    rw [tr_len, hi, v.2.2.1, v.2.1, hit_dec]
    try rfl
  rw [h1, h2, hP, <- bitv_and]
  try rfl

end

end Found.Owf313

#print axioms Found.Owf313.bitv_and
#print axioms Found.Owf313.hit_dec
#print axioms Found.Owf313.st_val
#print axioms Found.Owf313.m_le
#print axioms Found.Owf313.cf_tst
#print axioms Found.Owf313.tst_val
