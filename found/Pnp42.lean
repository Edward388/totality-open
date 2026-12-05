/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 42. found/Pnp42 -- the reduction program runs in polynomial time (CL3b, 23).

  Every step bound of Pnp35-Pnp41 is written again as a polynomial expression (Pnp3.PE)
  in the input length, with the machine and the layout as constants: ecP e for the
  evaluator cost, KKp, BBp, RBp, Bbp, Bcp, Bpp, WBp, and redPE for the whole program.
  Proved: pe (ecP e) n = ecost e n, pe (redPE ...) n = redB ... n, so the register program
  RED computes x -> enc (red M W T p0 q0 (inpOf s x)) (Pnp18) in at most pe redPE |x| steps:
  CL3b, polynomial time on the register machine, for W = p0 + 1 + R(|x|) + 1 and
  T = T(|x|) with R, T polynomials.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp37

namespace Found.Pnp42

open Found.Pnp3 (PE pe)
open Found.Pnp12 (TM rule)
open Found.Pnp19 (encCNF)
open Found.Pnp20
open Found.Pnp21
open Found.Pnp32 (inpOf)
open Found.Pnp36 (ecost)
open Found.Pnp37 (eW redB redP redP_tm)

def a (p q : PE) : PE := .add p q
def mu (p q : PE) : PE := .mul p q
def k_ (c : Nat) : PE := .c c

/-! ## The evaluator cost -/

def ecP : PE -> PE
  | .x => a (a (mu (k_ 4) .x) (k_ 1)) (a (mu (k_ 3) .x) (k_ 1))
  | .c c => .c c
  | .add p q => a (ecP p) (ecP q)
  | .mul p q => a (ecP p) (a (mu p (a (ecP q) (k_ 2))) (k_ 1))

theorem ecP_pe (n : Nat) : forall e : PE, pe (ecP e) n = ecost e n := by
  intro e
  induction e with
  | x => rfl
  | c c => rfl
  | add p q ihp ihq =>
    show pe (ecP p) n + pe (ecP q) n = ecost p n + ecost q n
    rw [ihp, ihq]
  | mul p q ihp ihq =>
    show pe (ecP p) n + (pe p n * (pe (ecP q) n + 2) + 1) = ecost p n + (pe p n * (ecost q n + 2) + 1)
    rw [ihp, ihq]

/-! ## The bounds as polynomials -/

def KKp (M : PE) : PE := a (a (a (mu (k_ 4) M) (k_ 1)) (k_ 1)) (a (mu (k_ 3) M) (k_ 1))

def BBp (k : Nat) (delta : List Bool -> Nat -> Bool) (M : PE) : PE :=
  a (a (k_ (Found.Pnp38.esum (Found.Pnp26.ops k delta))) (mu (k_ (Found.Pnp26.ops k delta).length) (KKp M))) (k_ 3)

def RBp (k : Nat) (delta : List Bool -> Nat -> Bool) (W' T' C0 : PE) : PE :=
  a (a (a (a (a (a (a (a (a (a (mu (k_ 2) C0) (k_ 1)) (a (mu (k_ 2) C0) (k_ 1))) (a (mu (k_ 2) C0) (k_ 1)))
    (a (a (mu (k_ 4) (a W' (k_ 1))) (k_ 1)) (a (mu (k_ 3) (a W' (k_ 1))) (k_ 1)))) (k_ 1))
    (BBp k delta (a (a W' (k_ 2)) T'))) (a (mu (k_ 2) (a W' (k_ 2))) (k_ 1)))
    (a (a (mu (k_ 4) W') (k_ 1)) (a (mu (k_ 3) W') (k_ 1))))
    (a (mu W' (a (BBp k delta (a (a W' (k_ 2)) T')) (k_ 2))) (k_ 1))) (k_ 2)

def Bbp (k : Nat) (W T : PE) : PE :=
  a (a (k_ (Found.Pnp38.esum (Found.Pnp31.bdOps 3 9 k))) (mu (k_ (Found.Pnp31.bdOps 3 9 k).length) (KKp (a W T)))) (k_ 1)

def Bcp (m : Nat) (A R : PE) : PE :=
  a (a (k_ (Found.Pnp38.esum (Found.Pnp33.fcOps m))) (mu (k_ (Found.Pnp33.fcOps m).length) (KKp (a A R)))) (k_ 1)

def Bpp (S L : PE) : PE := a (a (k_ 6) (mu (k_ 3) (KKp (a S L)))) (k_ 1)

def WBp (k : Nat) (delta : List Bool -> Nat -> Bool) (m pos0 : Nat) (q0 : List Bool) (s : Nat) (r T L : PE) : PE :=
  a (a (mu T (a (RBp k delta (a (k_ pos0) r) T (a (a (k_ pos0) r) (k_ 2))) (k_ 2))) (k_ 1))
  (a (a (a (mu (k_ 4) T) (k_ 1)) (a (mu (k_ 3) T) (k_ 1)))
  (a (a (a (mu (k_ 4) (a T (k_ 1))) (k_ 1)) (a (mu (k_ 3) (a T (k_ 1))) (k_ 1)))
  (a (a (mu (k_ 2) T) (k_ 1))
  (a (a (mu (a T (k_ 1)) (a (Bbp k (a (a (k_ pos0) r) (k_ 1)) T) (k_ 2))) (k_ 1))
  (a (a (k_ (Found.Pnp38.esum (Found.Pnp33.accOps 15))) (mu (k_ (Found.Pnp33.accOps 15).length) (KKp T)))
  (a (a (k_ (Found.Pnp35.hw m pos0 q0).length) (k_ 0))
  (a (a (k_ pos0) (k_ 1))
  (a (a (a (mu (k_ 4) (a (k_ pos0) r)) (k_ 1)) (a (mu (k_ 3) (a (k_ pos0) r)) (k_ 1)))
  (a (k_ pos0)
  (a (a (mu r (a (Bcp m (a (k_ pos0) (k_ 1)) r) (k_ 2))) (k_ 1))
  (a (a (mu (k_ 2) (a (a (k_ pos0) (k_ 1)) r)) (k_ 1))
  (a (k_ s)
  (a (a (mu L (a (Bpp (k_ s) L) (k_ 2))) (k_ 1)) (k_ 1))))))))))))))

theorem WBp_pe (k : Nat) (delta : List Bool -> Nat -> Bool) (m pos0 : Nat) (q0 : List Bool) (s : Nat) (r T L : PE) (n : Nat) :
    pe (WBp k delta m pos0 q0 s r T L) n = Found.Pnp35.WB k delta m pos0 q0 s (pe r n) (pe T n) (pe L n) := rfl

/-- The step bound of RED as a polynomial of the input length. -/
def redPE (k : Nat) (delta : List Bool -> Nat -> Bool) (m pos0 : Nat) (q0 : List Bool) (s : Nat) (eR eT : PE) : PE :=
  a (a (mu (k_ 4) .x) (k_ 1)) (a (a (mu (k_ 3) .x) (k_ 1)) (a (ecP (eW pos0 eR))
  (a (a (a (mu (k_ 4) (a (a (k_ pos0) eR) (k_ 1))) (k_ 1)) (a (mu (k_ 3) (a (a (k_ pos0) eR) (k_ 1))) (k_ 1)))
  (a (k_ 1) (a (ecP eT) (a (k_ 1) (a (WBp k delta m pos0 q0 s eR eT .x)
  (a (mu (k_ 3) (WBp k delta m pos0 q0 s eR eT .x)) (k_ 1)))))))))

theorem redPE_pe (k : Nat) (delta : List Bool -> Nat -> Bool) (m pos0 : Nat) (q0 : List Bool) (s : Nat) (eR eT : PE) (n : Nat) :
    pe (redPE k delta m pos0 q0 s eR eT) n = redB k delta m pos0 q0 s eR eT n := by
  show (4 * n + 1) + ((3 * n + 1) + (pe (ecP (eW pos0 eR)) n + ((4 * (pos0 + pe eR n + 1) + 1 + (3 * (pos0 + pe eR n + 1) + 1)) +
    (1 + (pe (ecP eT) n + (1 + (Found.Pnp35.WB k delta m pos0 q0 s (pe eR n) (pe eT n) n +
    (3 * Found.Pnp35.WB k delta m pos0 q0 s (pe eR n) (pe eT n) n + 1)))))))) = _
  rw [ecP_pe, ecP_pe]
  rfl

/-- CL3b: the reduction map is computed by one register program in polynomially many steps. -/
theorem cl3b (prog : List Ins) (o : Nat) (M : TM) (p0 : Nat) (q0 : List Bool) (s : Nat) (eR eT : PE)
    (hf : Frag prog o (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT)) (l : List Bool) (x : Nat -> List Bool)
    (h13 : x 13 = l) (hx : forall i, Nat.beq i 13 = false -> x i = []) :
    Exists fun N => Exists fun y => Runs prog N o x (o + (redP (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT).length) y /\
      y 16 = encCNF (Found.Pnp18.red M (p0 + 1 + pe eR l.length + 1) (pe eT l.length) p0 q0 (inpOf s l)) /\
      N <= pe (redPE (M.m + 2) (rule M) M.m (p0 + 1) q0 s eR eT) l.length := by
  have h := redP_tm prog o M p0 q0 s eR eT hf l x h13 hx
  rw [redPE_pe]
  exact h

end Found.Pnp42

#print axioms Found.Pnp42.ecP_pe
#print axioms Found.Pnp42.WBp_pe
#print axioms Found.Pnp42.redPE_pe
#print axioms Found.Pnp42.cl3b
