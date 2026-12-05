/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 216. found/Owf216 -- the iteration stage computes the iterate of any computable
  map that keeps an invariant and a length bound (T332L, the general generator, P5b 2).

  With I = CompN Fs cf and Q = QOf Fs cf (Owf188), where Fs computes g on the states with an
  invariant P, one clocked run of I on enc x (1^n) is g x as soon as P x and |x| <= n
  (step_eq); if the iterates keep P and n, the loop of IterO (Owf215) computes iterL g j x
  (iter_eq).  The cost itT is bounded by one polynomial cIt in the
  input length, so the relation IterR g P (input enc (1^n) (enc (1^j) x), output iterL g j x,
  when the first j iterates have P and length at most n) is computed by a stage list as soon as
  g is computed on the states with P (iter_comp).
    * callB_m, itB_m, itT_m: monotonicity of the costs;
    * pitB, pitT, cIt and pe_cIt: the cost as a polynomial;
    * step_eq, iter_eq, IterR, iter_comp.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf215

namespace Found.Owf216

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf125 (frun)
open Found.Owf127 (maxR)
open Found.Owf132 (CompN compN_eq)
open Found.Owf139 (frun_le bnd_ok)
open Found.Owf147 (tr_len)
open Found.Owf170 (callB)
open Found.Owf187 (CompR compR_stage)
open Found.Owf188 (QOf enc_le_l enc_le_r)
open Found.Owf215 (iterL stepI IterO itB itT it_res)

theorem callB_m (Y Y' m m' K : Nat) (hY : Y <= Y') (hm : m <= m') : callB Y m K <= callB Y' m' K := by
  have hmm : m + m + 2 <= m' + m' + 2 := Nat.add_le_add_right (Nat.add_le_add hm hm) 2
  have h3 : 3 * m + 1 <= 3 * m' + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hm) 1
  exact Nat.add_le_add (Nat.add_le_add hmm (Nat.add_le_add h3 h3))
    (Nat.mul_le_mul_right (K + 1) (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hY hm) hmm) 1))

theorem itB_m (n n' m m' W K : Nat) (hn : n <= n') (hm : m <= m') : itB n m W K <= itB n' m' W K := by
  have h4n : n * (2 + 2) + 1 <= n' * (2 + 2) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1
  have h3n : 3 * n + 1 <= 3 * n' + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hn) 1
  have h4m : m * (2 + 2) + 1 <= m' * (2 + 2) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hm) 1
  have h3m : 3 * m + 1 <= 3 * m' + 1 := Nat.add_le_add_right (Nat.mul_le_mul_left 3 hm) 1
  have hc := callB_m (W + W + 2 + n) (W + W + 2 + n') m m' K (Nat.add_le_add_left hn _) hm
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl 1) h4n) h3n) (Nat.le_refl 2)) (Nat.le_refl _))
    h4m) h3m) hc) h3m) (Nat.le_refl 1)

theorem itT_m (n n' j j' X X' W E E' B B' : Nat) (hn : n <= n') (hj : j <= j') (hX : X <= X') (hE : E <= E')
    (hB : B <= B') : itT n j X W E B <= itT n' j' X' W E' B' :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hn) 2) (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hj) 2))
    (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hX) 1)) hE) (Nat.mul_le_mul hj hB)) 1) (Nat.le_refl _)

def pcall (Y m : PE) (K : Nat) : PE :=
  .add (.add (.add (.add m m) (.c 2)) (.add (.add (.mul (.c 3) m) (.c 1)) (.add (.mul (.c 3) m) (.c 1))))
    (.mul (.add (.add (.add Y m) (.add (.add m m) (.c 2))) (.c 1)) (.c (K + 1)))

def pitB (n m W : PE) (K : Nat) : PE :=
  .add (.add (.add (.add (.add (.add (.add (.add (.add (.c 1) (.add (.mul n (.c (2 + 2))) (.c 1)))
    (.add (.mul (.c 3) n) (.c 1))) (.c 2)) (.add (.mul W (.c (2 + 2))) (.c 1))) (.add (.mul m (.c (2 + 2))) (.c 1)))
    (.add (.mul (.c 3) m) (.c 1))) (pcall (.add (.add (.add W W) (.c 2)) n) m K)) (.add (.mul (.c 3) m) (.c 1))) (.c 1)

def pitT (n j X W E B : PE) : PE :=
  .add (.add (.add (.add (.add (.add (.add (.mul (.c 4) n) (.c 2)) (.add (.mul (.c 4) j) (.c 2)))
    (.add (.mul (.c 3) X) (.c 1))) E) (.mul j B)) (.c 1)) (.add (.mul (.c 3) W) (.c 1))

def cIt (Q : PE) (K : Nat) : PE :=
  pitT .x .x .x (.add Q .x) (Found.Pnp42.ecP Q) (pitB .x Q (.add Q .x) K)

theorem pe_cIt (Q : PE) (K L : Nat) :
    pe (cIt Q K) L = itT L L L (pe Q L + L) (pe (Found.Pnp42.ecP Q) L) (itB L (pe Q L) (pe Q L + L) K) := rfl

theorem step_eq (g : List Bool -> List Bool) (P : List Bool -> Prop) (Fs : List (List Ins)) (cf : PE)
    (hF : forall z y, (P z /\ y = g z) -> frun Fs (pe cf z.length) z = some y) (n : Nat) (x : List Bool)
    (hP : P x) (hx : x.length <= n) :
    stepI (QOf Fs cf) (CompN Fs cf) n x = g x := by
  show Found.Owf170.optL (Found.Owf4.resRM (CompN Fs cf) (pe (QOf Fs cf) n) (enc x (tr n))) = g x
  rw [compN_eq Fs cf n x (pe (QOf Fs cf) n) (bnd_ok Fs.length cf .x n x.length hx),
    frun_le Fs _ _ x (g x) (hF x (g x) (And.intro hP rfl)) (pe_mono _ _ hx cf)]
  rfl

theorem iter_eq (g : List Bool -> List Bool) (P : List Bool -> Prop) (Fs : List (List Ins)) (cf : PE)
    (hF : forall z y, (P z /\ y = g z) -> frun Fs (pe cf z.length) z = some y) (n : Nat) :
    forall (j : Nat) (x : List Bool), (forall i, i < j -> P (iterL g i x) /\ (iterL g i x).length <= n) ->
      iterL (stepI (QOf Fs cf) (CompN Fs cf) n) j x = iterL g j x
  | 0, _, _ => rfl
  | j + 1, x, H => by
    show iterL _ j (stepI (QOf Fs cf) (CompN Fs cf) n x) = iterL g j (g x)
    rw [step_eq g P Fs cf hF n x (H 0 (Nat.zero_lt_succ j)).1 (H 0 (Nat.zero_lt_succ j)).2]
    exact iter_eq g P Fs cf hF n j (g x) (fun i hi => H (i + 1) (Nat.succ_lt_succ hi))

/-- The iteration relation: the first j iterates have the invariant P and length at most n. -/
def IterR (g : List Bool -> List Bool) (P : List Bool -> Prop) (z y : List Bool) : Prop :=
  Exists fun n => Exists fun j => Exists fun x =>
    (forall i, i < j -> P (iterL g i x) /\ (iterL g i x).length <= n) /\
    z = enc (tr n) (enc (tr j) x) /\ y = iterL g j x

theorem iter_comp (g : List Bool -> List Bool) (P : List Bool -> Prop) (hg : CompR (fun z y => P z /\ y = g z)) :
    CompR (IterR g P) := by
  have ⟨Fs, cf, hF⟩ := hg
  let Q := QOf Fs cf
  let I := CompN Fs cf
  let K := maxR I + 17
  refine compR_stage (IterO Q I) (cIt Q K) (IterR g P) ?_
  intro z y hzy t ht
  have ⟨n, j, x, H, hz, hy⟩ := hzy
  let L := z.length
  have hn : n <= L := by
    have a := enc_le_l (tr n) (enc (tr j) x)
    rw [tr_len, <- hz] at a
    exact a
  have hj : j <= L := by
    have a := Nat.le_trans (enc_le_l (tr j) x) (enc_le_r (tr n) (enc (tr j) x))
    rw [tr_len, <- hz] at a
    exact a
  have hX : x.length <= L := by
    have a := Nat.le_trans (enc_le_r (tr j) x) (enc_le_r (tr n) (enc (tr j) x))
    rw [<- hz] at a
    exact a
  let W := pe Q L + L
  have hxW : x.length <= W := Nat.le_trans hX (Nat.le_add_left _ _)
  have hmW : pe Q n <= W := Nat.le_trans (pe_mono _ _ hn Q) (Nat.le_add_right _ _)
  have hE : Found.Pnp36.ecost Q n <= pe (Found.Pnp42.ecP Q) L := by
    rw [<- Found.Pnp42.ecP_pe]
    exact pe_mono _ _ hn _
  have hB : itB n (pe Q n) W K <= itB L (pe Q L) W K := itB_m n L _ _ W K hn (pe_mono _ _ hn Q)
  have hT : itT n j x.length W (Found.Pnp36.ecost Q n) (itB n (pe Q n) W K) <= t :=
    Nat.le_trans (itT_m n L j L x.length L W _ _ _ _ hn hj hX hE hB) (Nat.le_trans (Nat.le_of_eq (pe_cIt Q K L).symm) ht)
  rw [hz, it_res Q I n j W x hxW hmW t hT, iter_eq g P Fs cf hF n j x H, hy]

end Found.Owf216

#print axioms Found.Owf216.callB_m
#print axioms Found.Owf216.itB_m
#print axioms Found.Owf216.itT_m
#print axioms Found.Owf216.pe_cIt
#print axioms Found.Owf216.step_eq
#print axioms Found.Owf216.iter_eq
#print axioms Found.Owf216.iter_comp
