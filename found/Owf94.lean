/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 94. found/Owf94 -- the preimage count of t independent blocks is the product of the
  block counts: for G with outputs of one length L on K-bit inputs and Gt the concatenation of G
  on the t blocks of w,
      #{w' : Gt w' = Gt w} = prod_i #{u : G u = G w_i}.

    * Gt: the t-fold map; len_Gt: its output length;
    * pcB: the preimage count of one block;
    * prod_pc: the product formula.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf93

namespace Found.Owf94

open Found.Pnp8 (allBits InL allBits_len)
open Found.Owf1 (count beqL)
open Found.Owf2 (bv)
open Found.Owf8 (sumL count_split)
open Found.Owf10 (sumL_bv sumL_congr)
open Found.Owf18 (sumL_congr_mem)
open Found.Owf9 (sumL_mulR)
open Found.Owf33 (bv_mul sumL_mulL)
open Found.Owf37 (tk dp len_tk len_dp)
open Found.Owf41 (beqL_app)
open Found.Owf44 (tk_app' dp_app')
open Found.Owf83 (bl bprod)

def Gt (G : List Bool -> List Bool) (K : Nat) : Nat -> List Bool -> List Bool
  | 0, _ => []
  | t + 1, w => G (tk K w) ++ Gt G K t (dp K w)

def pcB (G : List Bool -> List Bool) (K : Nat) (u : List Bool) : Nat := count (fun u' => beqL (G u') (G u)) (allBits K)

theorem len_Gt (G : List Bool -> List Bool) (K L : Nat) (hG : forall u, u.length = K -> (G u).length = L) :
    forall t (w : List Bool), w.length = bl K t -> (Gt G K t w).length = t * L
  | 0, _, _ => (Nat.zero_mul L).symm
  | t + 1, w, hw => by
    show (G (tk K w) ++ Gt G K t (dp K w)).length = (t + 1) * L
    rw [Found.Owf37.len_app, hG _ (len_tk K (bl K t) w hw), len_Gt G K L hG t (dp K w) (len_dp K (bl K t) w hw),
      Found.Owf3.add_mul', Nat.one_mul, Nat.add_comm]

/-- The product formula. -/
theorem prod_pc (G : List Bool -> List Bool) (K L : Nat) (hG : forall u, u.length = K -> (G u).length = L) :
    forall t (w : List Bool), w.length = bl K t ->
      count (fun w' => beqL (Gt G K t w') (Gt G K t w)) (allBits (bl K t)) = bprod K (pcB G K) t w
  | 0, w, _ => rfl
  | t + 1, w, hw => by
    show count (fun w' => beqL (G (tk K w') ++ Gt G K t (dp K w')) (G (tk K w) ++ Gt G K t (dp K w)))
        (allBits (K + bl K t)) = pcB G K (tk K w) * bprod K (pcB G K) t (dp K w)
    have hx := len_tk K (bl K t) w hw
    have hd := len_dp K (bl K t) w hw
    rw [count_split (bl K t) K]
    have e : forall r, InL r (allBits K) ->
        count (fun s => beqL (G (tk K (r ++ s)) ++ Gt G K t (dp K (r ++ s))) (G (tk K w) ++ Gt G K t (dp K w)))
          (allBits (bl K t)) = bv (beqL (G r) (G (tk K w))) * bprod K (pcB G K) t (dp K w) := by
      intro r hr
      have hrl := allBits_len K r hr
      rw [← prod_pc G K L hG t (dp K w) hd, ← sumL_bv, ← sumL_bv, ← sumL_mulL]
      refine sumL_congr_mem _ _ _ (fun s _ => ?_)
      rw [tk_app' K r s hrl, dp_app' K r s hrl, bv_mul]
      rw [beqL_app _ _ _ _ (by rw [hG r hrl, hG _ hx])]
    rw [sumL_congr_mem _ _ _ e, sumL_mulR, sumL_bv]
    rfl

end Found.Owf94

#print axioms Found.Owf94.len_Gt
#print axioms Found.Owf94.prod_pc
