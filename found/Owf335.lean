/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 335. found/Owf335 -- the direct product is a computed map (T332L, weak to strong, 18).

  Fimg n f j s (Owf13) applies f to j consecutive blocks of length n.  The loop state
  fs n acc rest = <1^n, acc, rest> moves one block from rest to acc ++ f block (fstep); j steps
  from <1^n, [], s> leave acc = Fimg n f j s (fs_iter).  On the inputs <1^n, 1^j, s> the loop is
  computed (Owf229.cf_iterG) when f is computed with |f w| <= pe cl |w|.
    * fs, IsFs, fstep, cf_fstep, fstep_val, fs_iter;
    * fIn, IsFIn, cf_Fimg: z |-> Fimg n f j s on IsFIn.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf334

namespace Found.Owf335

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf13 (Fimg app_assoc')
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len lenB_app)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf226 (IsTupF cf_proj)
open Found.Owf272 (pk)
open Found.Owf274 (cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf276 (tup_enc)
open Found.Owf324 (take_tk drop_dp)
open Found.Owf325 (pk0 pkS)
open Found.Owf326 (tk_le_n)

def fs (n : Nat) (acc rest : List Bool) : List Bool := enc (tr n) (enc acc (enc rest []))

def IsFs (z : List Bool) : Prop := Exists fun n => Exists fun acc => Exists fun rest => z = fs n acc rest

theorem f0 (n : Nat) (acc rest : List Bool) : pk 0 (fs n acc rest) = tr n := pk0 _ _
theorem f1 (n : Nat) (acc rest : List Bool) : pk 1 (fs n acc rest) = acc := by
  unfold fs
  rw [pkS, pk0]
theorem f2 (n : Nat) (acc rest : List Bool) : pk 2 (fs n acc rest) = rest := by
  unfold fs
  rw [pkS, pkS, pk0]

theorem tup_fs (n : Nat) (acc rest : List Bool) : IsTupF 3 (fs n acc rest) :=
  tup_enc 2 _ _ (tup_enc 1 _ _ (tup_enc 0 _ _ True.intro))

theorem cf_pkF (k d : Nat) (hkd : (k + 1) + d = 3) : CompF IsFs (pk k) :=
  cf_mono (IsTupF (k + 1)) IsFs (pk k) (cf_proj k) (fun z h => by
    have ⟨n, acc, rest, hz⟩ := h
    have h3 := tup_fs n acc rest
    rw [<- hz, <- hkd] at h3
    exact Found.Owf227.tup_down d (k + 1) z h3)

def fstep (f : List Bool -> List Bool) (z : List Bool) : List Bool :=
  enc (pk 0 z) (enc (pk 1 z ++ f (tk (pk 0 z).length (pk 2 z))) (enc (dp (pk 0 z).length (pk 2 z)) []))

theorem fstep_val (f : List Bool -> List Bool) (n : Nat) (acc rest : List Bool) :
    fstep f (fs n acc rest) = fs n (acc ++ f (List.take n rest)) (List.drop n rest) := by
  unfold fstep
  rw [f0, f1, f2, tr_len, take_tk, drop_dp]
  try rfl

theorem cf_fstep (f : List Bool -> List Bool) (hf : Comp f) : CompF IsFs (fstep f) := by
  have c0 := cf_pkF 0 2 rfl
  have c1 := cf_pkF 1 1 rfl
  have c2 := cf_pkF 2 0 rfl
  have h0 : forall z, IsFs z -> pk 0 z = tr (pk 0 z).length := fun z h => by
    have ⟨n, acc, rest, hz⟩ := h
    rw [hz, f0, tr_len]
  have cT := cf_tk2 IsFs (pk 0) (pk 2) c0 c2 (fun z => (pk 0 z).length) h0
  have cD := cf_dp2 IsFs (pk 0) (pk 2) c0 c2 (fun z => (pk 0 z).length) h0
  have cF := cf_comp IsFs (fun _ => True) _ f cT (Found.Owf225.comp_cf _ f hf) (fun _ _ => True.intro)
  have cA := cf_app2 IsFs _ _ c1 cF
  exact cf_cons2 IsFs _ _ c0 (cf_cons2 IsFs _ _ cA (cf_cons2 IsFs _ _ cD (Found.Owf222.cf_nil IsFs)))

theorem fs_iter (f : List Bool -> List Bool) (n : Nat) : forall (j : Nat) (acc s : List Bool),
    pk 1 (iterL (fstep f) j (fs n acc s)) = acc ++ Fimg n f j s
  | 0, acc, s => by
    show pk 1 (fs n acc s) = acc ++ []
    rw [f1]
    exact (Found.Owf318.app_nil' acc).symm
  | j + 1, acc, s => by
    show pk 1 (iterL (fstep f) j (fstep f (fs n acc s))) = acc ++ (f (List.take n s) ++ Fimg n f j (List.drop n s))
    rw [fstep_val, fs_iter f n j, app_assoc']

/-- The states on the way: acc grows by at most K per step, rest does not grow. -/
theorem fs_traj (f : List Bool -> List Bool) (n K : Nat) (hK : forall w, w.length <= n -> (f w).length <= K) :
    forall (j : Nat) (acc s : List Bool), Exists fun acc' => Exists fun s' =>
      iterL (fstep f) j (fs n acc s) = fs n acc' s' /\ acc'.length <= acc.length + j * K /\ s'.length <= s.length
  | 0, acc, s => Exists.intro acc (Exists.intro s (And.intro rfl (And.intro (Nat.le_add_right _ _) (Nat.le_refl _))))
  | j + 1, acc, s => by
    show Exists fun acc' => Exists fun s' => iterL (fstep f) j (fstep f (fs n acc s)) = fs n acc' s' /\ _ /\ _
    rw [fstep_val]
    have ⟨a', s', e, ha, hs⟩ := fs_traj f n K hK j (acc ++ f (List.take n s)) (List.drop n s)
    refine Exists.intro a' (Exists.intro s' (And.intro e (And.intro ?_ ?_)))
    · rw [lenB_app] at ha
      have hb : (f (List.take n s)).length <= K := hK _ (by rw [take_tk]; exact tk_le_n n s)
      refine Nat.le_trans ha (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hb _) _) (Nat.le_of_eq ?_))
      rw [Found.Owf327.succ_mul']
      lib_nat
    · refine Nat.le_trans hs ?_
      rw [drop_dp]
      exact Found.Owf192.len_dp_le n s

def fIn (n j : Nat) (s : List Bool) : List Bool := enc (tr n) (enc (tr j) (enc s []))

def IsFIn (z : List Bool) : Prop := Exists fun n => Exists fun j => Exists fun s => z = fIn n j s

theorem g0 (n j : Nat) (s : List Bool) : pk 0 (fIn n j s) = tr n := pk0 _ _
theorem g1 (n j : Nat) (s : List Bool) : pk 1 (fIn n j s) = tr j := by
  unfold fIn
  rw [pkS, pk0]
theorem g2 (n j : Nat) (s : List Bool) : pk 2 (fIn n j s) = s := by
  unfold fIn
  rw [pkS, pkS, pk0]

theorem cf_pkG (k d : Nat) (hkd : (k + 1) + d = 3) : CompF IsFIn (pk k) :=
  cf_mono (IsTupF (k + 1)) IsFIn (pk k) (cf_proj k) (fun z h => by
    have ⟨n, j, s, hz⟩ := h
    have h3 : IsTupF 3 (fIn n j s) := tup_enc 2 _ _ (tup_enc 1 _ _ (tup_enc 0 _ _ True.intro))
    rw [<- hz, <- hkd] at h3
    exact Found.Owf227.tup_down d (k + 1) z h3)

def fx0 (z : List Bool) : List Bool := enc (pk 0 z) (enc [] (enc (pk 2 z) []))

def FB (cl : PE) : PE :=
  .add (.add (.mul (.c 2) .x) (.c 2)) (.add (.add (.mul (.c 2) (.mul .x cl)) (.c 2)) (.add (.mul (.c 2) .x) (.c 2)))

theorem fb_atom (n i R A Z K : Nat) (hn : n <= Z) (hi : i <= Z) (hA : A <= 0 + i * K) (hR : R <= Z) :
    (n + n + 2) + ((A + A + 2) + ((R + R + 2) + 0)) <= (2 * Z + 2) + ((2 * (Z * K) + 2) + (2 * Z + 2)) := by
  have e1 : forall a : Nat, a + a = 2 * a := fun a => (Nat.two_mul a).symm
  rw [e1 n, e1 A, e1 R, Nat.add_zero]
  rw [Nat.zero_add] at hA
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hn) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.le_trans hA (Nat.mul_le_mul_right K hi))) 2)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hR) 2))

theorem parts (n j S : Nat) :
    n <= (n + n + 2) + ((j + j + 2) + ((S + S + 2) + 0)) /\ j <= (n + n + 2) + ((j + j + 2) + ((S + S + 2) + 0)) /\
    S <= (n + n + 2) + ((j + j + 2) + ((S + S + 2) + 0)) := by
  have a : forall x : Nat, x <= x + x + 2 := fun x =>
    Nat.le_trans (Nat.le_add_right x x) (Nat.le_add_right _ 2)
  refine And.intro (Nat.le_trans (a n) (Nat.le_add_right _ _)) (And.intro ?_ ?_)
  · exact Nat.le_trans (Nat.le_trans (a j) (Nat.le_add_right _ _)) (Nat.le_add_left _ _)
  · refine Nat.le_trans (Nat.le_trans (a S) (Nat.le_add_right _ 0)) ?_
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_left _ _)

theorem fIn_len (n j : Nat) (s : List Bool) :
    (fIn n j s).length = (n + n + 2) + ((j + j + 2) + ((s.length + s.length + 2) + 0)) := by
  unfold fIn
  rw [enc_len, enc_len, enc_len, tr_len, tr_len]
  try rfl

theorem fs_len (n : Nat) (a s : List Bool) :
    (fs n a s).length = (n + n + 2) + ((a.length + a.length + 2) + ((s.length + s.length + 2) + 0)) := by
  unfold fs
  rw [enc_len, enc_len, enc_len, tr_len]
  try rfl

set_option maxHeartbeats 1000000 in
theorem cf_Fimg (f : List Bool -> List Bool) (hf : Comp f) (cl : PE) (hl : forall w, (f w).length <= pe cl w.length) :
    CompF IsFIn (fun z => Fimg (pk 0 z).length f (pk 1 z).length (pk 2 z)) := by
  have c0 := cf_pkG 0 2 rfl
  have c1 := cf_pkG 1 1 rfl
  have c2 := cf_pkG 2 0 rfl
  have cx0 : CompF IsFIn fx0 :=
    cf_cons2 IsFIn _ _ c0 (cf_cons2 IsFIn _ _ (Found.Owf222.cf_nil IsFIn) (cf_cons2 IsFIn _ _ c2
      (Found.Owf222.cf_nil IsFIn)))
  have hx0 : forall n j s, fx0 (fIn n j s) = fs n [] s := fun n j s => by
    unfold fx0
    rw [g0, g2]
    try rfl
  have traj : forall n j s i, Exists fun a' => Exists fun s' =>
      iterL (fstep f) i (fs n [] s) = fs n a' s' /\ a'.length <= 0 + i * pe cl (fIn n j s).length /\
      s'.length <= s.length := fun n j s i =>
    fs_traj f n (pe cl (fIn n j s).length) (fun w hw => Nat.le_trans (hl w) (pe_mono _ _
      (Nat.le_trans hw (by rw [fIn_len]; exact (parts n j s.length).1)) cl)) i [] s
  have cL := Found.Owf229.cf_iterG IsFIn IsFs (fstep f) fx0 (pk 1) (fun z => (pk 1 z).length)
    (cf_fstep f hf) cx0 c1
    (fun z h => by
      have ⟨n, j, s, hz⟩ := h
      rw [hz, g1, tr_len])
    (FB cl)
    (fun z h i hi => by
      have ⟨n, j, s, hz⟩ := h
      rw [hz, g1, tr_len] at hi
      rw [hz, hx0]
      have ⟨a', s', e, ha, hs⟩ := traj n j s i
      rw [e]
      refine And.intro (Exists.intro n (Exists.intro a' (Exists.intro s' rfl))) ?_
      have ⟨pn, pj, pS⟩ := parts n j s.length
      rw [<- fIn_len n j s] at pn pj pS
      rw [fs_len]
      exact fb_atom n i s'.length a'.length (fIn n j s).length (pe cl (fIn n j s).length) pn
        (Nat.le_trans (Nat.le_of_lt hi) pj) ha (Nat.le_trans hs pS))
  have cP := cf_comp IsFIn IsFs (fun z => iterL (fstep f) (pk 1 z).length (fx0 z)) (pk 1) cL (cf_pkF 1 1 rfl)
    (fun z h => by
      have ⟨n, j, s, hz⟩ := h
      rw [hz, hx0]
      have ⟨a', s', e, _⟩ := traj n j s (pk 1 (fIn n j s)).length
      rw [e]
      exact Exists.intro n (Exists.intro a' (Exists.intro s' rfl)))
  exact cf_ext IsFIn _ _ cP (fun z h => by
    have ⟨n, j, s, hz⟩ := h
    rw [hz]
    show Fimg (pk 0 (fIn n j s)).length f (pk 1 (fIn n j s)).length (pk 2 (fIn n j s)) =
      pk 1 (iterL (fstep f) (pk 1 (fIn n j s)).length (fx0 (fIn n j s)))
    rw [hx0, fs_iter, g0, g2, tr_len]
    try rfl)

end Found.Owf335

#print axioms Found.Owf335.f0
#print axioms Found.Owf335.f1
#print axioms Found.Owf335.f2
#print axioms Found.Owf335.tup_fs
#print axioms Found.Owf335.cf_pkF
#print axioms Found.Owf335.fstep_val
#print axioms Found.Owf335.cf_fstep
#print axioms Found.Owf335.fs_iter
#print axioms Found.Owf335.fs_traj
#print axioms Found.Owf335.g0
#print axioms Found.Owf335.g1
#print axioms Found.Owf335.g2
#print axioms Found.Owf335.cf_pkG
#print axioms Found.Owf335.fb_atom
#print axioms Found.Owf335.parts
#print axioms Found.Owf335.fIn_len
#print axioms Found.Owf335.fs_len
#print axioms Found.Owf335.cf_Fimg
