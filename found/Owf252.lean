/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 252. found/Owf252 -- the XOR of all candidate outputs, split around one candidate
  (T332L, P5d).

  For seed lengths ls and generators Gi (indexed by position), outs i ls w cuts w into blocks of
  the lengths ls and applies Gi to each block.  For ls = ls1 ++ n1 :: ls2 and w = p ++ (s ++ q)
  with |p| = sum ls1, |s| = n1, the outputs are those of p, then Gi |ls1| s, then those of q
  (outs_app); so the XOR of all outputs is the XOR of the others with Gi |ls1| (sMid w), and the
  others depend only on sOut w (xor_mid).
    * sumN, outs, outs_app, outs_cons, xor_mid.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf251

namespace Found.Owf252

open Found.Owf13 (len_app')
open Found.Owf19 (xorL)
open Found.Owf37 (tk dp tk_dp len_tk len_dp)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf240 (xorAll)
open Found.Owf241 (sMid sOut)

def sumN : List Nat -> Nat
  | [] => 0
  | n :: ns => n + sumN ns

def outs (Gi : Nat -> List Bool -> List Bool) : Nat -> List Nat -> List Bool -> List (List Bool)
  | _, [], _ => []
  | i, n :: ns, w => Gi i (tk n w) :: outs Gi (i + 1) ns (dp n w)

theorem app_assoc' : forall (x y z : List Bool), (x ++ y) ++ z = x ++ (y ++ z)
  | [], _, _ => rfl
  | a :: x, y, z => congrArg (List.cons a) (app_assoc' x y z)

theorem lapp_assoc : forall (x y z : List (List Bool)), (x ++ y) ++ z = x ++ (y ++ z)
  | [], _, _ => rfl
  | a :: x, y, z => congrArg (List.cons a) (lapp_assoc x y z)

theorem succ_add' (i k : Nat) : i + 1 + k = i + (k + 1) := by
  lib_nat

theorem outs_app (Gi : Nat -> List Bool -> List Bool) (ms : List Nat) :
    forall (ls : List Nat) (i : Nat) (p r : List Bool), p.length = sumN ls ->
      outs Gi i (ls ++ ms) (p ++ r) = outs Gi i ls p ++ outs Gi (i + ls.length) ms r
  | [], i, [], r, _ => rfl
  | [], _, _ :: _, _, h => Nat.noConfusion h
  | n :: ls, i, p, r, h => by
    have h1 : (tk n p).length = n := len_tk n (sumN ls) p h
    have h2 : (dp n p).length = sumN ls := len_dp n (sumN ls) p h
    have e : p ++ r = tk n p ++ (dp n p ++ r) := by
      rw [<- app_assoc', tk_dp]
    show Gi i (tk n (p ++ r)) :: outs Gi (i + 1) (ls ++ ms) (dp n (p ++ r)) =
      Gi i (tk n p) :: (outs Gi (i + 1) ls (dp n p) ++ outs Gi (i + (ls.length + 1)) ms r)
    rw [e, tk_app' n _ _ h1, dp_app' n _ _ h1, outs_app Gi ms ls (i + 1) (dp n p) r h2, succ_add']

theorem outs_cons (Gi : Nat -> List Bool -> List Bool) (i n1 : Nat) (ls2 : List Nat) (s q : List Bool)
    (hs : s.length = n1) : outs Gi i (n1 :: ls2) (s ++ q) = Gi i s :: outs Gi (i + 1) ls2 q := by
  show Gi i (tk n1 (s ++ q)) :: outs Gi (i + 1) ls2 (dp n1 (s ++ q)) = _
  rw [tk_app' n1 _ _ hs, dp_app' n1 _ _ hs]

/-- The XOR of all outputs is the XOR of the other outputs (a function of sOut w) with the
    output of the middle candidate on sMid w. -/
theorem xor_mid (Gi : Nat -> List Bool -> List Bool) (L : Nat) (ls1 ls2 : List Nat) (n1 : Nat)
    (w : List Bool) (hw : w.length = sumN ls1 + (n1 + sumN ls2)) :
    xorAll L (outs Gi 0 (ls1 ++ n1 :: ls2) w) =
      xorL (xorAll L (outs Gi 0 ls1 (tk (sumN ls1) (sOut (sumN ls1) n1 w)) ++
          outs Gi (ls1.length + 1) ls2 (dp (sumN ls1) (sOut (sumN ls1) n1 w))))
        (Gi ls1.length (sMid (sumN ls1) n1 w)) := by
  have hp : (tk (sumN ls1) w).length = sumN ls1 := len_tk _ _ w hw
  have hr : (dp (sumN ls1) w).length = n1 + sumN ls2 := len_dp _ _ w hw
  have hs : (tk n1 (dp (sumN ls1) w)).length = n1 := len_tk _ _ _ hr
  have ew : w = tk (sumN ls1) w ++ (tk n1 (dp (sumN ls1) w) ++ dp n1 (dp (sumN ls1) w)) := by
    rw [tk_dp, tk_dp]
  have o1 : tk (sumN ls1) (sOut (sumN ls1) n1 w) = tk (sumN ls1) w := tk_app' _ _ _ hp
  have o2 : dp (sumN ls1) (sOut (sumN ls1) n1 w) = dp n1 (dp (sumN ls1) w) := dp_app' _ _ _ hp
  have m1 : sMid (sumN ls1) n1 w = tk n1 (dp (sumN ls1) w) := rfl
  rw [o1, o2, m1]
  have e1 : outs Gi 0 (ls1 ++ n1 :: ls2) w =
      outs Gi 0 ls1 (tk (sumN ls1) w) ++
        (Gi ls1.length (tk n1 (dp (sumN ls1) w)) :: outs Gi (ls1.length + 1) ls2 (dp n1 (dp (sumN ls1) w))) := by
    have e := outs_app Gi (n1 :: ls2) ls1 0 (tk (sumN ls1) w)
      (tk n1 (dp (sumN ls1) w) ++ dp n1 (dp (sumN ls1) w)) hp
    rw [<- ew] at e
    rw [e, outs_cons Gi (0 + ls1.length) n1 ls2 _ _ hs, Nat.zero_add]
  rw [e1]
  exact Found.Owf240.xorAll_pull L _ _ _

end Found.Owf252

#print axioms Found.Owf252.app_assoc'
#print axioms Found.Owf252.lapp_assoc
#print axioms Found.Owf252.succ_add'
#print axioms Found.Owf252.outs_app
#print axioms Found.Owf252.outs_cons
#print axioms Found.Owf252.xor_mid
