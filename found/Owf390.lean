/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 390. found/Owf390 -- the hybrid seed JA is a computed map
  (T332, Liu--Pass forward for general one-way functions, C2e (b4) 2).

  JA m i x a R (Owf374) applies i jn steps, the k-th with chunk size m + k and the next |x| bits
  of R.  By counts, JAT m i n a R; the loop state is jIn m n a R = <1^m, 1^n, a, R> of Owf389 and
  one step goes to <1^(m+1), 1^n, jnT m n a (take n R), drop n R>:
    * JAT, JA_eq: JA m i x a R = JAT m i |x| a R when |R| = i |x|;
    * len_td, len_jnT: |jnT m n a r| <= |a| + |r|; tr_succ;
    * jaStep, jaStep_val, cf_jaStep, ja_iter, ja_traj;
    * aIn, IsAIn, cf_JAT: <1^m, 1^n, a, R, 1^i> |-> JAT m i n a R is computed.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf389

namespace Found.Owf390

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len lenB_app)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2 cf_one)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf276 (tup_enc)
open Found.Owf324 (take_tk drop_dp)
open Found.Owf325 (pk0 pkS)
open Found.Owf374 (JA)
open Found.Owf389 (jnT jn_eq jIn IsJIn i0 i1 i2 i3 cf_pkI4 cf_jnT jIn_len le4)

def JAT (m : Nat) : Nat -> Nat -> List Bool -> List Bool -> List Bool
  | 0, _, a, _ => a
  | i + 1, n, a, R => JAT (m + 1) i n (jnT m n a (List.take n R)) (List.drop n R)

theorem len_td : forall (k : Nat) (l : List Bool), (List.take k l).length + (List.drop k l).length = l.length
  | 0, l => Nat.zero_add _
  | _ + 1, [] => rfl
  | k + 1, _ :: l => by
    show (List.take k l).length + 1 + (List.drop k l).length = l.length + 1
    rw [Nat.add_right_comm, len_td k l]

theorem len_jnT (m : Nat) : forall (n : Nat) (a r : List Bool), (jnT m n a r).length <= a.length + r.length
  | 0, _, _ => Nat.zero_le _
  | n + 1, a, r => by
    show (List.take m a ++ (List.take 1 r ++ jnT m n (List.drop m a) (List.drop 1 r))).length <= _
    rw [lenB_app, lenB_app]
    have ih := len_jnT m n (List.drop m a) (List.drop 1 r)
    rw [<- len_td m a, <- len_td 1 r]
    generalize (List.take m a).length = A1 at ih
    generalize (List.drop m a).length = A2 at ih
    generalize (List.take 1 r).length = B1 at ih
    generalize (List.drop 1 r).length = B2 at ih
    generalize (jnT m n (List.drop m a) (List.drop 1 r)).length = J at ih
    show A1 + (B1 + J) <= A1 + A2 + (B1 + B2)
    have e : A1 + A2 + (B1 + B2) = A1 + (B1 + (A2 + B2)) := by lib_nat
    rw [e]
    exact Nat.add_le_add_left (Nat.add_le_add_left ih _) _

theorem JA_eq (m : Nat) : forall (i : Nat) (x a R : List Bool), R.length = i * x.length ->
    JA m i x a R = JAT m i x.length a R
  | 0, _, _, _, _ => rfl
  | i + 1, x, a, R, h => by
    show JA (m + 1) i x (Found.Owf373.jn m x a (List.take x.length R)) (List.drop x.length R) =
      JAT (m + 1) i x.length (jnT m x.length a (List.take x.length R)) (List.drop x.length R)
    rw [jn_eq m x a _ (Found.Owf374.len_tk R x.length i h), JA_eq (m + 1) i x _ _ (Found.Owf374.len_dk R x.length i h)]

theorem tr_succ : forall m : Nat, tr m ++ tr 1 = tr (m + 1)
  | 0 => rfl
  | m + 1 => congrArg (true :: ·) (tr_succ m)

def q4 (A B C D : List Bool) : List Bool := enc A (enc B (enc C (enc D [])))

theorem q0 (A B C D : List Bool) : pk 0 (q4 A B C D) = A := pk0 _ _
theorem q1 (A B C D : List Bool) : pk 1 (q4 A B C D) = B := by
  unfold q4; rw [pkS, pk0]
theorem q2 (A B C D : List Bool) : pk 2 (q4 A B C D) = C := by
  unfold q4; rw [pkS, pkS, pk0]
theorem q3 (A B C D : List Bool) : pk 3 (q4 A B C D) = D := by
  unfold q4; rw [pkS, pkS, pkS, pk0]

def jaStep (z : List Bool) : List Bool :=
  enc (pk 0 z ++ tr 1) (enc (pk 1 z)
    (enc (jnT (pk 0 z).length (pk 1 z).length (pk 2 z) (tk (pk 1 z).length (pk 3 z)))
      (enc (dp (pk 1 z).length (pk 3 z)) [])))

theorem jaStep_val (m n : Nat) (a R : List Bool) :
    jaStep (jIn m n a R) = jIn (m + 1) n (jnT m n a (List.take n R)) (List.drop n R) := by
  unfold jaStep
  rw [i0, i1, i2, i3, tr_len, tr_len, tr_succ, take_tk, drop_dp]
  try rfl

theorem cf_jaStep : CompF IsJIn jaStep := by
  have c0 := cf_pkI4 0 3 rfl
  have c1 := cf_pkI4 1 2 rfl
  have c2 := cf_pkI4 2 1 rfl
  have c3 := cf_pkI4 3 0 rfl
  have h1 : forall z, IsJIn z -> pk 1 z = tr (pk 1 z).length := fun z h => by
    have ⟨m, n, a, r, hz⟩ := h
    rw [hz, i1, tr_len]
  have cT := cf_tk2 IsJIn (pk 1) (pk 3) c1 c3 (fun z => (pk 1 z).length) h1
  have cD := cf_dp2 IsJIn (pk 1) (pk 3) c1 c3 (fun z => (pk 1 z).length) h1
  have cIn : CompF IsJIn (fun z => q4 (pk 0 z) (pk 1 z) (pk 2 z) (tk (pk 1 z).length (pk 3 z))) :=
    cf_cons2 IsJIn _ _ c0 (cf_cons2 IsJIn _ _ c1 (cf_cons2 IsJIn _ _ c2 (cf_cons2 IsJIn _ _ cT
      (Found.Owf222.cf_nil IsJIn))))
  have cJ := cf_comp IsJIn IsJIn _ _ cIn cf_jnT (fun z h => by
    have ⟨m, n, a, r, hz⟩ := h
    rw [hz, i0, i1, i2, i3]
    exact Exists.intro m (Exists.intro n (Exists.intro a (Exists.intro _ rfl))))
  have cJ' : CompF IsJIn (fun z => jnT (pk 0 z).length (pk 1 z).length (pk 2 z) (tk (pk 1 z).length (pk 3 z))) :=
    cf_ext IsJIn _ _ cJ (fun z _ => by rw [q0, q1, q2, q3])
  exact cf_cons2 IsJIn _ _ (cf_app2 IsJIn _ _ c0 (cf_one IsJIn)) (cf_cons2 IsJIn _ _ c1 (cf_cons2 IsJIn _ _ cJ'
    (cf_cons2 IsJIn _ _ cD (Found.Owf222.cf_nil IsJIn))))

theorem ja_iter : forall (i m n : Nat) (a R : List Bool), pk 2 (iterL jaStep i (jIn m n a R)) = JAT m i n a R
  | 0, m, n, a, R => i2 m n a R
  | i + 1, m, n, a, R => by
    show pk 2 (iterL jaStep i (jaStep (jIn m n a R))) = JAT (m + 1) i n (jnT m n a (List.take n R)) (List.drop n R)
    rw [jaStep_val, ja_iter i (m + 1)]

theorem ja_traj : forall (i m n : Nat) (a R : List Bool), Exists fun a' => Exists fun R' =>
    iterL jaStep i (jIn m n a R) = jIn (m + i) n a' R' /\ a'.length + R'.length <= a.length + R.length /\
      R'.length <= R.length
  | 0, m, n, a, R => Exists.intro a (Exists.intro R (And.intro rfl (And.intro (Nat.le_refl _) (Nat.le_refl _))))
  | i + 1, m, n, a, R => by
    show Exists fun a' => Exists fun R' => iterL jaStep i (jaStep (jIn m n a R)) = jIn (m + (i + 1)) n a' R' /\ _
    rw [jaStep_val]
    have ⟨a', R', e, hs, hR⟩ := ja_traj i (m + 1) n (jnT m n a (List.take n R)) (List.drop n R)
    refine Exists.intro a' (Exists.intro R' (And.intro ?_ (And.intro ?_ ?_)))
    · rw [e]
      exact congrArg (fun q => jIn q n a' R') (Found.Owf374.add_sh m i).symm
    · refine Nat.le_trans hs ?_
      have h1 := len_jnT m n a (List.take n R)
      have h2 := len_td n R
      generalize (List.take n R).length = T1 at h1 h2
      generalize (List.drop n R).length = T2 at h2
      generalize (jnT m n a (List.take n R)).length = J at h1
      rw [<- h2, <- Nat.add_assoc]
      exact Nat.add_le_add_right h1 _
    · refine Nat.le_trans hR ?_
      have h2 := len_td n R
      rw [<- h2]
      exact Nat.le_add_left _ _

def aIn (m n : Nat) (a R : List Bool) (i : Nat) : List Bool := enc (tr m) (enc (tr n) (enc a (enc R (enc (tr i) []))))

def IsAIn (z : List Bool) : Prop :=
  Exists fun m => Exists fun n => Exists fun a => Exists fun R => Exists fun i => z = aIn m n a R i

theorem a0 (m n : Nat) (a R : List Bool) (i : Nat) : pk 0 (aIn m n a R i) = tr m := pk0 _ _
theorem a1 (m n : Nat) (a R : List Bool) (i : Nat) : pk 1 (aIn m n a R i) = tr n := by
  unfold aIn; rw [pkS, pk0]
theorem a2 (m n : Nat) (a R : List Bool) (i : Nat) : pk 2 (aIn m n a R i) = a := by
  unfold aIn; rw [pkS, pkS, pk0]
theorem a3 (m n : Nat) (a R : List Bool) (i : Nat) : pk 3 (aIn m n a R i) = R := by
  unfold aIn; rw [pkS, pkS, pkS, pk0]
theorem a4 (m n : Nat) (a R : List Bool) (i : Nat) : pk 4 (aIn m n a R i) = tr i := by
  unfold aIn; rw [pkS, pkS, pkS, pkS, pk0]

theorem cf_pkA (k d : Nat) (hkd : (k + 1) + d = 5) : CompF IsAIn (pk k) :=
  cf_mono (IsTupF (k + 1)) IsAIn (pk k) (cf_proj k) (fun z h => by
    have ⟨m, n, a, R, i, hz⟩ := h
    have h5 : IsTupF 5 (aIn m n a R i) :=
      tup_enc 4 _ _ (tup_enc 3 _ _ (tup_enc 2 _ _ (tup_enc 1 _ _ (tup_enc 0 _ _ True.intro))))
    rw [<- hz, <- hkd] at h5
    exact Found.Owf227.tup_down d (k + 1) z h5)

def ax0 (z : List Bool) : List Bool := enc (pk 0 z) (enc (pk 1 z) (enc (pk 2 z) (enc (pk 3 z) [])))

theorem ax0_val (m n : Nat) (a R : List Bool) (i : Nat) : ax0 (aIn m n a R i) = jIn m n a R := by
  unfold ax0
  rw [a0, a1, a2, a3]
  rfl

theorem aIn_len (m n : Nat) (a R : List Bool) (i : Nat) :
    (aIn m n a R i).length = (m + m + 2) + ((n + n + 2) + ((a.length + a.length + 2) + ((R.length + R.length + 2) +
      ((i + i + 2) + 0)))) := by
  unfold aIn
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, tr_len, tr_len, tr_len]
  try rfl

def AB : PE := .mul (.c 8) (.add .x (.c 1))

theorem ab_atom (m n A R Z : Nat) (hm : m <= Z) (hn : n <= Z) (hAR : A + R <= Z) :
    (m + m + 2) + ((n + n + 2) + ((A + A + 2) + ((R + R + 2) + 0))) <= 8 * (Z + 1) := by
  have hA : A <= Z := Nat.le_trans (Nat.le_add_right A R) hAR
  have hR : R <= Z := Nat.le_trans (Nat.le_add_left R A) hAR
  have e : 8 * (Z + 1) = (Z + Z + 2) + ((Z + Z + 2) + ((Z + Z + 2) + ((Z + Z + 2) + 0))) := by lib_nat
  rw [e]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hm hm) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hn hn) 2)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hA hA) 2)
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hR hR) 2) 0)))

set_option maxHeartbeats 1000000 in
theorem cf_JAT : CompF IsAIn (fun z => JAT (pk 0 z).length (pk 4 z).length (pk 1 z).length (pk 2 z) (pk 3 z)) := by
  have c0 := cf_pkA 0 4 rfl
  have c1 := cf_pkA 1 3 rfl
  have c2 := cf_pkA 2 2 rfl
  have c3 := cf_pkA 3 1 rfl
  have c4 := cf_pkA 4 0 rfl
  have cx0 : CompF IsAIn ax0 :=
    cf_cons2 IsAIn _ _ c0 (cf_cons2 IsAIn _ _ c1 (cf_cons2 IsAIn _ _ c2 (cf_cons2 IsAIn _ _ c3
      (Found.Owf222.cf_nil IsAIn))))
  have cL := Found.Owf229.cf_iterG IsAIn IsJIn jaStep ax0 (pk 4) (fun z => (pk 4 z).length)
    cf_jaStep cx0 c4
    (fun z h => by
      have ⟨m, n, a, R, i, hz⟩ := h
      rw [hz, a4, tr_len])
    AB
    (fun z h j hj => by
      have ⟨m, n, a, R, i, hz⟩ := h
      rw [hz, a4, tr_len] at hj
      rw [hz, ax0_val]
      have ⟨a', R', e, hs, _⟩ := ja_traj j m n a R
      rw [e]
      refine And.intro (Exists.intro _ (Exists.intro n (Exists.intro a' (Exists.intro R' rfl)))) ?_
      rw [jIn_len]
      show _ <= 8 * ((aIn m n a R i).length + 1)
      rw [aIn_len]
      refine ab_atom (m + j) n a'.length R'.length _ ?_ ?_ ?_
      · have : m + j <= m + i := Nat.add_le_add_left (Nat.le_of_lt hj) m
        refine Nat.le_trans this ?_
        generalize (a.length + a.length + 2) = q1
        generalize (R.length + R.length + 2) = q2
        have e1 : (m + m + 2) + ((n + n + 2) + (q1 + (q2 + ((i + i + 2) + 0)))) =
            m + (i + ((m + 2) + ((n + n + 2) + (q1 + (q2 + (i + 2)))))) := by lib_nat
        rw [e1]
        exact Nat.add_le_add_left (Nat.le_add_right _ _) _
      · have e1 : (m + m + 2) + ((n + n + 2) + ((a.length + a.length + 2) + ((R.length + R.length + 2) + ((i + i + 2) + 0)))) =
            n + ((m + m + 2) + ((n + 2) + ((a.length + a.length + 2) + ((R.length + R.length + 2) + ((i + i + 2) + 0))))) := by
          lib_nat
        rw [e1]
        exact Nat.le_add_right _ _
      · refine Nat.le_trans hs ?_
        have e1 : (m + m + 2) + ((n + n + 2) + ((a.length + a.length + 2) + ((R.length + R.length + 2) + ((i + i + 2) + 0)))) =
            (a.length + R.length) + ((m + m + 2) + ((n + n + 2) + ((a.length + 2) + ((R.length + 2) + ((i + i + 2) + 0))))) := by
          lib_nat
        rw [e1]
        exact Nat.le_add_right _ _)
  have cP := cf_comp IsAIn IsJIn (fun z => iterL jaStep (pk 4 z).length (ax0 z)) (pk 2) cL (cf_pkI4 2 1 rfl)
    (fun z h => by
      have ⟨m, n, a, R, i, hz⟩ := h
      rw [hz, ax0_val]
      have ⟨a', R', e, _⟩ := ja_traj (pk 4 (aIn m n a R i)).length m n a R
      rw [e]
      exact Exists.intro _ (Exists.intro n (Exists.intro a' (Exists.intro R' rfl))))
  exact cf_ext IsAIn _ _ cP (fun z h => by
    have ⟨m, n, a, R, i, hz⟩ := h
    rw [hz]
    show JAT (pk 0 (aIn m n a R i)).length (pk 4 (aIn m n a R i)).length (pk 1 (aIn m n a R i)).length
        (pk 2 (aIn m n a R i)) (pk 3 (aIn m n a R i)) =
      pk 2 (iterL jaStep (pk 4 (aIn m n a R i)).length (ax0 (aIn m n a R i)))
    rw [ax0_val, ja_iter, a0, a1, a2, a3, tr_len, tr_len])

end Found.Owf390

#print axioms Found.Owf390.len_td
#print axioms Found.Owf390.len_jnT
#print axioms Found.Owf390.JA_eq
#print axioms Found.Owf390.tr_succ
#print axioms Found.Owf390.jaStep_val
#print axioms Found.Owf390.cf_jaStep
#print axioms Found.Owf390.ja_iter
#print axioms Found.Owf390.ja_traj
#print axioms Found.Owf390.cf_JAT
