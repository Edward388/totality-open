/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 281. found/Owf281 -- the total seed length S as a computed map (T332L, P5e
  computability, C4).

  On unary inputs 1^N (t = tOf N, C = Cc f N t, K = (t+1)(N+N)) the candidate loop run with
  l = 0 on the dummy seed 1^M, M = (K+2)((K+1)C + (K + (K+1)K)) >= S (Owf259.S_le), leaves the
  rest 1^(M - S); dropping that many bits of 1^M gives 1^S with S = sumN (lsAll f N t), the seed
  length of the combined generator (cf_SU).
    * dp_tr, len_dpS, lsAll_eq, M_eq, cf_KU, cf_MU, fgB, cf_SU.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf280

namespace Found.Owf281

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf20 (zs)
open Found.Owf37 (dp)
open Found.Owf91 (FG)
open Found.Owf110 (kfG)
open Found.Owf123 (lgC)
open Found.Owf147 (tr_len)
open Found.Owf185 (Comp)
open Found.Owf195 (tr_app)
open Found.Owf211 (pG pL)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Owf220 (IsU)
open Found.Owf222 (cf_len)
open Found.Owf252 (sumN)
open Found.Owf255 (lsFrom)
open Found.Owf256 (K0 Cc lsAll bl_mul)
open Found.Owf262 (tOf tOf_eq)
open Found.Owf271 (dpS)
open Found.Owf272 (pk gX it_gX p8_xst)
open Found.Owf274 (cf_cons2 cf_app2 cf_mul2)
open Found.Owf275 (cf_dp2)
open Found.Owf276 (IsXst cf_pkX)
open Found.Owf278 (inp IsIn jl x0 jl_val x0_val cf_loopS isX_loop)

theorem dp_tr : forall (a b : Nat), dp a (tr (b + a)) = tr b
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | a + 1, b => dp_tr a b

theorem len_dpS : forall (ls : List Nat) (w : List Bool) (r : Nat), w.length = sumN ls + r -> (dpS ls w).length = r
  | [], _, r, h => h.trans (Nat.zero_add r)
  | n :: ls, w, r, h => len_dpS ls (dp n w) r
      (Found.Owf37.len_dp n (sumN ls + r) w (h.trans (Nat.add_assoc n (sumN ls) r)))

theorem lsAll_eq (f : List Bool -> List Bool) (N t : Nat) :
    lsAll f N t = lsFrom (Cc f N t) ((t + 1) * (N + N)) ((t + 1) * (N + N)) 0 ((t + 1) * (N + N) + 2) := by
  unfold lsAll K0
  rw [bl_mul]

/-- The dummy seed length. -/
def Mv (C K : Nat) : Nat := (K + 2) * ((K + 1) * C + (K + (K + 1) * K))

theorem S_leM (f : List Bool -> List Bool) (N : Nat) :
    sumN (lsAll f N (tOf N)) <= Mv (Cc f N (tOf N)) (pL N * pG N * (N + N)) := by
  have e := Found.Owf259.S_le f N (tOf N)
  unfold K0 at e
  rw [bl_mul, tOf_eq] at e
  exact e

def kU (z : List Bool) : List Bool := tr (pL z.length * pG z.length * (z.length + z.length))

set_option maxHeartbeats 0 in
theorem cf_KU : CompF IsU kU :=
  cf_mul2 IsU (fun z => z ++ z) _ (cf_app2 IsU _ _ (Found.Owf219.cf_id IsU) (Found.Owf219.cf_id IsU))
    Found.Owf280.cf_t1U (fun z => z.length + z.length) (fun z => pL z.length * pG z.length)
    (fun z h => by
      have ⟨n, hn⟩ := h
      show z ++ z = tr (z.length + z.length)
      rw [hn, tr_len, tr_app])
    (fun _ _ => rfl)

def mU (f : List Bool -> List Bool) (z : List Bool) : List Bool :=
  tr (Mv (Cc f z.length (tOf z.length)) (pL z.length * pG z.length * (z.length + z.length)))

set_option maxHeartbeats 0 in
theorem cf_MU (f : List Bool -> List Bool) (hf : Comp f) : CompF IsU (mU f) := by
  have cK := cf_KU
  have cC := Found.Owf280.cf_CcU f hf
  have cK1 : CompF IsU (fun z => true :: kU z) :=
    cf_ext IsU _ _ (cf_app2 IsU _ _ (Found.Owf274.cf_one IsU) cK) (fun _ _ => rfl)
  have cK2 : CompF IsU (fun z => true :: true :: kU z) :=
    cf_ext IsU _ _ (cf_app2 IsU _ _ (Found.Owf274.cf_one IsU) cK1) (fun _ _ => rfl)
  have cP1 := cf_mul2 IsU _ _ cC cK1 (fun z => Cc f z.length (tOf z.length))
    (fun z => pL z.length * pG z.length * (z.length + z.length) + 1) (fun _ _ => rfl) (fun _ _ => rfl)
  have cP2 := cf_mul2 IsU _ _ cK cK1 (fun z => pL z.length * pG z.length * (z.length + z.length))
    (fun z => pL z.length * pG z.length * (z.length + z.length) + 1) (fun _ _ => rfl) (fun _ _ => rfl)
  have cIn := cf_app2 IsU _ _ cP1 (cf_app2 IsU _ _ cK cP2)
  have cM := cf_mul2 IsU _ _ cIn cK2
    (fun z => (pL z.length * pG z.length * (z.length + z.length) + 1) * Cc f z.length (tOf z.length) +
      (pL z.length * pG z.length * (z.length + z.length) +
        (pL z.length * pG z.length * (z.length + z.length) + 1) * (pL z.length * pG z.length * (z.length + z.length))))
    (fun z => pL z.length * pG z.length * (z.length + z.length) + 2)
    (fun z _ => by
      show tr _ ++ (tr _ ++ tr _) = _
      rw [tr_app, tr_app])
    (fun _ _ => rfl)
  exact cf_ext IsU _ _ cM (fun _ _ => rfl)

theorem fgB (f : List Bool -> List Bool) (Lf : Nat -> Nat) (hlf : forall n x, x.length = n -> (f x).length = Lf n)
    (cf : PE) (hLf : forall n, Lf n <= pe cf n) (x : List Bool) :
    (FG (kfG lgC) f x).length <= pe (Found.Owf152.cFG cf) x.length :=
  Nat.le_trans (Nat.le_add_right _ _)
    (Found.Owf152.FG_bound f Lf hlf cf hLf (kfG lgC) (Found.Owf110.kfG_le lgC) x)

/-- The loop input for the dummy run. -/
def iU (f : List Bool -> List Bool) (z : List Bool) : List Bool :=
  enc z (enc (tr (tOf z.length)) (enc (tr (Cc f z.length (tOf z.length))) (enc [] (enc (mU f z) []))))

theorem iU_val (f : List Bool -> List Bool) (z : List Bool) (h : IsU z) :
    iU f z = inp z.length (tOf z.length) (Cc f z.length (tOf z.length)) 0
      (tr (Mv (Cc f z.length (tOf z.length)) (pL z.length * pG z.length * (z.length + z.length)))) := by
  have ⟨n, hn⟩ := h
  have hz : z = tr z.length := by rw [hn, tr_len]
  show enc z _ = enc (tr z.length) _
  rw [<- hz]
  rfl

set_option maxHeartbeats 0 in
theorem cf_SU (f : List Bool -> List Bool) (hf : Comp f) (Lf : Nat -> Nat)
    (hlf : forall n x, x.length = n -> (f x).length = Lf n) (cf : PE) (hLf : forall n, Lf n <= pe cf n) :
    CompF IsU (fun z => tr (sumN (lsAll f z.length (tOf z.length)))) := by
  have cI : CompF IsU (iU f) :=
    cf_cons2 IsU _ _ (Found.Owf219.cf_id IsU) (cf_cons2 IsU _ _ Found.Owf280.cf_tU (cf_cons2 IsU _ _
      (Found.Owf280.cf_CcU f hf) (cf_cons2 IsU _ _ (Found.Owf222.cf_nil IsU) (cf_cons2 IsU _ _ (cf_MU f hf)
      (Found.Owf222.cf_nil IsU)))))
  have hIn : forall z, IsU z -> IsIn (iU f z) := fun z h => by
    rw [iU_val f z h]
    exact Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl))))
  have cL := cf_comp IsU IsIn (iU f) _ cI
    (cf_loopS (FG (kfG lgC) f) (Found.Owf200.comp_FG f hf) (Found.Owf152.cFG cf) (fgB f Lf hlf cf hLf)) hIn
  have cR := cf_comp IsU IsXst _ (pk 8) cL (cf_pkX 8 0 rfl) (fun z h => isX_loop _ _ (hIn z h))
  have cD := cf_dp2 IsU _ (mU f) (cf_comp IsU (fun _ => True) _ _ cR (cf_len _) (fun _ _ => True.intro))
    (cf_MU f hf) _ (fun _ _ => rfl)
  refine cf_ext IsU _ _ cD (fun z h => ?_)
  show tr (sumN (lsAll f z.length (tOf z.length))) =
    dp (pk 8 (iterL (gX (FG (kfG lgC) f)) (jl (iU f z)) (x0 (iU f z)))).length (mU f z)
  have hS := S_leM f z.length
  rw [iU_val f z h, jl_val, x0_val, it_gX, p8_xst]
  unfold mU
  rw [lsAll_eq] at hS ⊢
  rw [tOf_eq] at hS ⊢
  have ⟨r, hr⟩ := Found.Owf10.exists_add _ _ hS
  rw [len_dpS _ _ r (by rw [tr_len, hr]), <- hr]
  exact (dp_tr r _).symm

end Found.Owf281

#print axioms Found.Owf281.dp_tr
#print axioms Found.Owf281.len_dpS
#print axioms Found.Owf281.lsAll_eq
#print axioms Found.Owf281.S_leM
#print axioms Found.Owf281.cf_KU
#print axioms Found.Owf281.cf_MU
#print axioms Found.Owf281.fgB
#print axioms Found.Owf281.iU_val
#print axioms Found.Owf281.cf_SU
