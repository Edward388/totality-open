/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T330 piece 220. found/Pnp220 -- the block count for averaged restrictions (O1 route,
  towards Andreev's bound).

    * ff m s: the falling factorial m (m-1) ... (m-s+1); ff_lt, ff_succ_k, ff_k, pascal;
    * first_step: the level t+1 below e is the union of the levels t below the children of e;
    * cnt_lvl: a node with m free variables has 2^u ff m u nodes u levels below;
    * memB, cntB, dead: the free variables of a node inside a block B, and whether none is left;
    * sum_del: removing a variable from a list of free variables;
    * combine, dead_bound: the nodes u levels below e in which every variable of B is fixed
      number at most cnt * ff u r / ff m r (r = free variables of B, m = all free variables):
        dead_u(e) * ff m r <= cnt_u(e) * ff u r.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp219

namespace Found.Pnp220

open Found.Owf2 (bv)
open Found.Owf10 (mul_cancel_le exists_add)
open Found.Owf3 (add_mul')
open Found.Pnp211 (one_mul1)
open Found.Pnp212 (G lv rst)
open Found.Pnp213 (beq_self)
open Found.Pnp215 (sumV cntL sumV_add sumV_const add_cancel_r)
open Found.Pnp216 (del cntL_del_le len_del cnt_of_mem beq_symm)
open Found.Pnp218 (Nd cln expand lvl sG sG_bind sG_pair sG_app)

/-! ## Falling factorials -/

def ff : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, s + 1 => (m + 1) * ff m s

theorem ff_zero : forall m, ff m 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem ff_lt : forall u s, u < s -> ff u s = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | u + 1, s + 1, h => (congrArg (HMul.hMul (u + 1)) (ff_lt u s (Nat.lt_of_succ_lt_succ h))).trans (Nat.mul_zero _)

theorem ff_succ_k : forall s k, ff (s + k) (s + 1) = ff (s + k) s * k
  | 0, 0 => rfl
  | 0, k + 1 => by
    rw [Nat.zero_add]
    show (k + 1) * ff k 0 = ff (k + 1) 0 * (k + 1)
    rw [ff_zero, ff_zero]
    lib_nat
  | s + 1, k => by
    rw [Nat.add_right_comm s 1 k]
    show (s + k + 1) * ff (s + k) (s + 1) = (s + k + 1) * ff (s + k) s * k
    rw [ff_succ_k s k]
    lib_nat

theorem ff_k : forall r k, ff (r + k + 1) r * (k + 1) = (r + k + 1) * ff (r + k) r
  | 0, k => by
    rw [Nat.zero_add, ff_zero, ff_zero]
    lib_nat
  | s + 1, k => by
    rw [Nat.add_right_comm s 1 k]
    show (s + k + 1 + 1) * ff (s + k + 1) s * (k + 1) = (s + k + 1 + 1) * ((s + k + 1) * ff (s + k) s)
    have e : (s + k + 1 + 1) * ff (s + k + 1) s * (k + 1) = (s + k + 1 + 1) * (ff (s + k + 1) s * (k + 1)) := by lib_nat
    rw [e, ff_k s k]

theorem pascal (u s : Nat) : ff (u + 1) (s + 1) = ff u (s + 1) + (s + 1) * ff u s := by
  cases Nat.lt_or_ge u s with
  | inl h =>
    show (u + 1) * ff u s = ff u (s + 1) + (s + 1) * ff u s
    rw [ff_lt u s h, ff_lt u (s + 1) (Nat.lt_succ_of_lt h)]
    lib_nat
  | inr h =>
    cases exists_add s u h with
    | intro d hd =>
      rw [← hd]
      show (s + d + 1) * ff (s + d) s = ff (s + d) (s + 1) + (s + 1) * ff (s + d) s
      rw [ff_succ_k s d]
      lib_nat

/-! ## Levels from the first step -/

theorem sG_congr {α : Type} (f g : α -> Nat) : forall l : List α, (forall a, f a = g a) -> sG f l = sG g l
  | [], _ => rfl
  | a :: l, h => by
    show f a + sG f l = g a + sG g l
    rw [h a, sG_congr f g l h]

theorem sG_single (w : Nd -> Nat) : forall l : List Nd, sG (fun c => sG w [c]) l = sG w l
  | [] => rfl
  | a :: l => by
    show w a + 0 + sG (fun c => sG w [c]) l = w a + sG w l
    rw [sG_single w l]
    rfl

theorem first_step (w : Nd -> Nat) : forall (t : Nat) (e : Nd), sG w (lvl e (t + 1)) = sG (fun c => sG w (lvl c t)) (expand e)
  | 0, e => by
    show sG w (expand e ++ []) = sG (fun c => sG w [c]) (expand e)
    rw [sG_app, sG_single]
    rfl
  | t + 1, e => by
    show sG w (Found.Pnp218.bindL expand (lvl e (t + 1))) = sG (fun c => sG w (Found.Pnp218.bindL expand (lvl c t))) (expand e)
    rw [sG_bind, first_step (fun x => sG w (expand x)) t e]
    exact sG_congr _ _ (expand e) (fun c => (sG_bind w expand (lvl c t)).symm)

/-! ## Sums over lists of variables -/

theorem sumV_congr_mem (f g : Nat -> Nat) : forall V : List Nat, (forall i, i ∈ V -> f i = g i) -> sumV f V = sumV g V
  | [], _ => rfl
  | i :: V, h => by
    show f i + sumV f V = g i + sumV g V
    rw [h i (List.Mem.head V), sumV_congr_mem f g V (fun j hj => h j (List.Mem.tail i hj))]

theorem sumV_le_mem (f g : Nat -> Nat) : forall V : List Nat, (forall i, i ∈ V -> f i <= g i) -> sumV f V <= sumV g V
  | [], _ => Nat.le_refl 0
  | i :: V, h => Nat.add_le_add (h i (List.Mem.head V)) (sumV_le_mem f g V (fun j hj => h j (List.Mem.tail i hj)))

theorem sumV_mulR (f : Nat -> Nat) (c : Nat) : forall V : List Nat, sumV (fun i => f i * c) V = sumV f V * c
  | [] => (Nat.zero_mul c).symm
  | i :: V => by
    show f i * c + sumV (fun i => f i * c) V = (f i + sumV f V) * c
    rw [sumV_mulR f c V, add_mul']

theorem sumV_zero_mem (f : Nat -> Nat) : forall V : List Nat, sumV f V = 0 -> forall i, i ∈ V -> f i = 0
  | [], _, _, h => by cases h
  | j :: V, h, i, hi => by
    have z := Found.Pnp217.add_eq_zero _ _ h
    cases hi with
    | head => exact z.1
    | tail _ h2 => exact sumV_zero_mem f V z.2 i h2

theorem sumV_zero' (f : Nat -> Nat) : forall V : List Nat, (forall i, i ∈ V -> f i = 0) -> sumV f V = 0
  | [], _ => rfl
  | i :: V, h => by
    show f i + sumV f V = 0
    rw [h i (List.Mem.head V), sumV_zero' f V (fun j hj => h j (List.Mem.tail i hj))]

def memB (i : Nat) : List Nat -> Bool
  | [] => false
  | x :: B => Nat.beq i x || memB i B

def cntB (B V : List Nat) : Nat := sumV (fun i => bv (memB i B)) V

def dead (B : List Nat) (x : Nd) : Nat := bv (Nat.beq (cntB B x.2) 0)

theorem bv_split (x : Bool) (y : Nat) : y = bv x * y + bv (!x) * y := by
  cases x with
  | true => show y = 1 * y + 0 * y; lib_nat
  | false => show y = 0 * y + 1 * y; lib_nat

theorem sumV_split (x : Nat -> Bool) (g : Nat -> Nat) (V : List Nat) :
    sumV g V = sumV (fun i => bv (x i) * g i) V + sumV (fun i => bv (!(x i)) * g i) V := by
  rw [← sumV_add]
  exact sumV_congr_mem _ _ V (fun i _ => bv_split (x i) (g i))

theorem sum_del (f : Nat -> Nat) (i : Nat) : forall V : List Nat, sumV f (del i V) + cntL i V * f i = sumV f V
  | [] => by
    show 0 + 0 * f i = 0
    lib_nat
  | x :: V => by
    have ih := sum_del f i V
    show sumV f (cond (Nat.beq x i) (del i V) (x :: del i V)) + (bv (Nat.beq i x) + cntL i V) * f i = f x + sumV f V
    rw [beq_symm i x]
    cases e : Nat.beq x i with
    | true =>
      have xi : x = i := Found.Pnp2.beq_eq x i e
      show sumV f (del i V) + (1 + cntL i V) * f i = f x + sumV f V
      rw [xi, ← ih]
      lib_nat
    | false =>
      show f x + sumV f (del i V) + (0 + cntL i V) * f i = f x + sumV f V
      rw [← ih]
      lib_nat

theorem cntB_del (B V : List Nat) (i : Nat) (h : cntL i V = 1) : cntB B (del i V) + bv (memB i B) = cntB B V := by
  have t := sum_del (fun i => bv (memB i B)) i V
  rw [h, one_mul1] at t
  exact t

/-! ## Node counts -/

theorem cnt_lvl : forall (u : Nat) (e : Nd), (forall j, cntL j e.2 <= 1) ->
    sG (fun _ => 1) (lvl e u) = 2 ^ u * ff e.2.length u
  | 0, e, _ => by
    show 1 + 0 = 2 ^ 0 * ff e.2.length 0
    rw [ff_zero]
  | u + 1, e, hn => by
    rw [first_step]
    show sG (fun c => sG (fun _ => 1) (lvl c u))
      (Found.Pnp218.bindL (fun i => [(cln (rst i false e.1), del i e.2), (cln (rst i true e.1), del i e.2)]) e.2) = _
    rw [sG_pair]
    cases e with
    | mk F V =>
      show sumV (fun i => sG (fun _ => 1) (lvl (cln (rst i false F), del i V) u) +
        sG (fun _ => 1) (lvl (cln (rst i true F), del i V) u)) V = 2 ^ (u + 1) * ff V.length (u + 1)
      have hn' : forall j, cntL j V <= 1 := hn
      cases V with
      | nil => rfl
      | cons v W =>
        have hc : forall i, i ∈ v :: W -> sG (fun _ => 1) (lvl (cln (rst i false F), del i (v :: W)) u) +
            sG (fun _ => 1) (lvl (cln (rst i true F), del i (v :: W)) u) = 2 ^ u * ff W.length u + 2 ^ u * ff W.length u := by
          intro i hi
          have hiV : cntL i (v :: W) = 1 := Nat.le_antisymm (hn' i) (cnt_of_mem i _ hi)
          have hl : (del i (v :: W)).length = W.length := by
            have t := len_del i (v :: W)
            rw [hiV] at t
            exact Nat.succ.inj t
          have hd : forall j, cntL j (del i (v :: W)) <= 1 := fun j => Nat.le_trans (cntL_del_le i j _) (hn' j)
          rw [cnt_lvl u (cln (rst i false F), del i (v :: W)) hd, cnt_lvl u (cln (rst i true F), del i (v :: W)) hd]
          show 2 ^ u * ff (del i (v :: W)).length u + 2 ^ u * ff (del i (v :: W)).length u = _
          rw [hl]
        rw [sumV_congr_mem _ _ _ hc, sumV_const]
        show (W.length + 1) * (2 ^ u * ff W.length u + 2 ^ u * ff W.length u) = 2 ^ u * 2 * ((W.length + 1) * ff W.length u)
        lib_nat

/-! ## The dead-block bound -/

theorem bv_not_mul (x : Bool) (y : Nat) (h : x = true) : bv (!x) * y = 0 := by
  rw [h]; exact Nat.zero_mul y

theorem bv_mul_false (x : Bool) (y : Nat) (h : x = false) : bv x * y = 0 := by
  rw [h]; exact Nat.zero_mul y

theorem combine (B V : List Nat) (p : Nat) (hlen : V.length = p + 1) (a : Nat -> Nat) (K2 u : Nat)
    (hr : forall i, i ∈ V -> forall ri, ri + bv (memB i B) = cntB B V -> a i * ff p ri <= K2 * ff u ri) :
    sumV a V * ff (p + 1) (cntB B V) <= (p + 1) * K2 * ff (u + 1) (cntB B V) := by
  have hsplit := sumV_split (fun i => memB i B) a V
  have hrk : cntB B V + sumV (fun i => bv (!(memB i B))) V = p + 1 := by
    show sumV (fun i => bv (memB i B)) V + sumV (fun i => bv (!(memB i B))) V = p + 1
    rw [← sumV_add, sumV_congr_mem _ (fun _ => 1) V (fun i _ => by cases memB i B <;> rfl), sumV_const, hlen]
    lib_nat
  generalize hk : sumV (fun i => bv (!(memB i B))) V = k at hrk
  generalize hS : sumV (fun i => bv (memB i B) * a i) V = SB at hsplit
  generalize hN : sumV (fun i => bv (!(memB i B)) * a i) V = SN at hsplit
  rw [hsplit]
  -- the part outside B
  have hNb : forall r, r = cntB B V -> SN * ff p r <= k * (K2 * ff u r) := fun r hr0 => by
    rw [← hN, ← sumV_mulR, ← hk, ← sumV_mulR]
    refine sumV_le_mem _ _ V (fun i hi => ?_)
    cases e : memB i B with
    | true => exact Nat.le_trans (Nat.le_of_eq (by show 0 * a i * ff p r = 0; lib_nat)) (Nat.zero_le _)
    | false =>
      have t := hr i hi r (by rw [e, hr0]; rfl)
      show 1 * a i * ff p r <= 1 * (K2 * ff u r)
      rw [one_mul1, one_mul1]
      exact t
  have hNk : k = 0 -> SN = 0 := fun k0 => by
    rw [← hN]
    refine sumV_zero' _ V (fun i hi => ?_)
    have z := sumV_zero_mem _ V (hk.trans k0) i hi
    cases e : memB i B with
    | true => exact Nat.zero_mul _
    | false =>
      rw [e] at z
      have z' : (1 : Nat) = 0 := z
      cases z'
  -- the part in B
  have hBz : cntB B V = 0 -> SB = 0 := fun r0 => by
    rw [← hS]
    refine sumV_zero' _ V (fun i hi => ?_)
    have z := sumV_zero_mem (fun i => bv (memB i B)) V r0 i hi
    cases e : memB i B with
    | false => exact Nat.zero_mul _
    | true =>
      rw [e] at z
      have z' : (1 : Nat) = 0 := z
      cases z'
  -- the part outside B, multiplied out
  have hNm : SN * ff (p + 1) (cntB B V) <= (p + 1) * K2 * ff u (cntB B V) := by
    cases k with
    | zero => rw [hNk rfl]; exact Nat.le_trans (Nat.le_of_eq (Nat.zero_mul _)) (Nat.zero_le _)
    | succ k' =>
      have hp : p = cntB B V + k' := by
        have t : cntB B V + k' + 1 = p + 1 := hrk
        exact (Nat.succ.inj t).symm
      have fk : ff (p + 1) (cntB B V) * (k' + 1) = (p + 1) * ff p (cntB B V) := by
        rw [hp]; exact ff_k (cntB B V) k'
      have t1 := Nat.mul_le_mul_left (p + 1) (hNb (cntB B V) rfl)
      have e1 : (k' + 1) * (SN * ff (p + 1) (cntB B V)) = SN * (ff (p + 1) (cntB B V) * (k' + 1)) := by lib_nat
      have e2 : (p + 1) * ((k' + 1) * (K2 * ff u (cntB B V))) = (k' + 1) * ((p + 1) * K2 * ff u (cntB B V)) := by lib_nat
      have e3 : (p + 1) * (SN * ff p (cntB B V)) = SN * ((p + 1) * ff p (cntB B V)) := by lib_nat
      rw [e3, ← fk, ← e1, e2] at t1
      exact mul_cancel_le (k' + 1) _ _ (Nat.succ_le_succ (Nat.zero_le k')) t1
  generalize hrr : cntB B V = r at hNm hBz hrk
  cases r with
  | zero =>
    rw [hBz rfl, ff_zero, ff_zero]
    rw [ff_zero, ff_zero] at hNm
    have e0 : (0 + SN) * 1 = SN * 1 := by lib_nat
    rw [e0]
    exact hNm
  | succ s =>
    have hBb : SB * ff (p + 1) (s + 1) <= (s + 1) * ((p + 1) * K2 * ff u s) := by
      have hs1 : sumV (fun i => bv (memB i B)) V = s + 1 := hrr
      have hL : sumV (fun i => bv (memB i B) * a i * ff (p + 1) (s + 1)) V = SB * ff (p + 1) (s + 1) := by
        rw [sumV_mulR (fun i => bv (memB i B) * a i) (ff (p + 1) (s + 1)) V, hS]
      have hR : sumV (fun i => bv (memB i B) * ((p + 1) * K2 * ff u s)) V = (s + 1) * ((p + 1) * K2 * ff u s) := by
        rw [sumV_mulR (fun i => bv (memB i B)) ((p + 1) * K2 * ff u s) V, hs1]
      rw [← hL, ← hR]
      refine sumV_le_mem _ _ V (fun i hi => ?_)
      cases e : memB i B with
      | false =>
        have e0 : 0 * a i * ff (p + 1) (s + 1) = 0 * ((p + 1) * K2 * ff u s) := by lib_nat
        exact Nat.le_of_eq e0
      | true =>
        have t := hr i hi s (by rw [e, hrr]; rfl)
        show 1 * a i * ((p + 1) * ff p s) <= 1 * ((p + 1) * K2 * ff u s)
        have e4 : 1 * a i * ((p + 1) * ff p s) = (p + 1) * (a i * ff p s) := by lib_nat
        have e5 : 1 * ((p + 1) * K2 * ff u s) = (p + 1) * (K2 * ff u s) := by lib_nat
        rw [e4, e5]
        exact Nat.mul_le_mul_left _ t
    rw [pascal u s]
    have e6 : (SB + SN) * ff (p + 1) (s + 1) = SB * ff (p + 1) (s + 1) + SN * ff (p + 1) (s + 1) := by lib_nat
    have e7 : (s + 1) * ((p + 1) * K2 * ff u s) + (p + 1) * K2 * ff u (s + 1) =
        (p + 1) * K2 * (ff u (s + 1) + (s + 1) * ff u s) := by lib_nat
    rw [e6, ← e7]
    exact Nat.add_le_add hBb hNm

/-- Nodes u levels below e in which the block B is entirely fixed. -/
theorem dead_bound (B : List Nat) : forall (u : Nat) (e : Nd), (forall j, cntL j e.2 <= 1) ->
    sG (dead B) (lvl e u) * ff e.2.length (cntB B e.2) <= sG (fun _ => 1) (lvl e u) * ff u (cntB B e.2)
  | 0, e, _ => by
    show (bv (Nat.beq (cntB B e.2) 0) + 0) * ff e.2.length (cntB B e.2) <= (1 + 0) * ff 0 (cntB B e.2)
    generalize cntB B e.2 = r
    cases r with
    | zero =>
      rw [ff_zero, ff_zero]
      exact Nat.le_refl _
    | succ s => exact Nat.le_trans (Nat.le_of_eq (Nat.zero_mul _)) (Nat.zero_le _)
  | u + 1, e, hn => by
    rw [cnt_lvl (u + 1) e hn, first_step]
    show sG (fun c => sG (dead B) (lvl c u))
      (Found.Pnp218.bindL (fun i => [(cln (rst i false e.1), del i e.2), (cln (rst i true e.1), del i e.2)]) e.2) * _ <= _
    rw [sG_pair]
    cases e with
    | mk F V =>
      have hn' : forall j, cntL j V <= 1 := hn
      show sumV (fun i => sG (dead B) (lvl (cln (rst i false F), del i V) u) +
        sG (dead B) (lvl (cln (rst i true F), del i V) u)) V * ff V.length (cntB B V) <=
        2 ^ (u + 1) * ff V.length (u + 1) * ff (u + 1) (cntB B V)
      cases V with
      | nil =>
        show 0 * _ <= _
        exact Nat.le_trans (Nat.le_of_eq (Nat.zero_mul _)) (Nat.zero_le _)
      | cons v W =>
        have hrhs : 2 ^ (u + 1) * ff (v :: W).length (u + 1) * ff (u + 1) (cntB B (v :: W)) =
            (W.length + 1) * (2 ^ u * ff W.length u + 2 ^ u * ff W.length u) * ff (u + 1) (cntB B (v :: W)) := by
          show 2 ^ u * 2 * ((W.length + 1) * ff W.length u) * _ = _
          lib_nat
        rw [hrhs]
        refine combine B (v :: W) W.length rfl _ _ u (fun i hi ri hri => ?_)
        have hiV : cntL i (v :: W) = 1 := Nat.le_antisymm (hn' i) (cnt_of_mem i _ hi)
        have hl : (del i (v :: W)).length = W.length := by
          have t := len_del i (v :: W)
          rw [hiV] at t
          exact Nat.succ.inj t
        have hd : forall j, cntL j (del i (v :: W)) <= 1 := fun j => Nat.le_trans (cntL_del_le i j _) (hn' j)
        have hcr : cntB B (del i (v :: W)) = ri := by
          have t := cntB_del B (v :: W) i hiV
          rw [← hri] at t
          exact Nat.le_antisymm (add_cancel_r _ _ _ (Nat.le_of_eq t)) (add_cancel_r _ _ _ (Nat.le_of_eq t.symm))
        have i0 := dead_bound B u (cln (rst i false F), del i (v :: W)) hd
        have i1 := dead_bound B u (cln (rst i true F), del i (v :: W)) hd
        have c0 := cnt_lvl u (cln (rst i false F), del i (v :: W)) hd
        have c1 := cnt_lvl u (cln (rst i true F), del i (v :: W)) hd
        have i0' : sG (dead B) (lvl (cln (rst i false F), del i (v :: W)) u) * ff W.length ri <=
            2 ^ u * ff W.length u * ff u ri := by
          have t := i0
          rw [c0] at t
          have t' : sG (dead B) (lvl (cln (rst i false F), del i (v :: W)) u) * ff (del i (v :: W)).length (cntB B (del i (v :: W))) <=
              2 ^ u * ff (del i (v :: W)).length u * ff u (cntB B (del i (v :: W))) := t
          rw [hl, hcr] at t'
          exact t'
        have i1' : sG (dead B) (lvl (cln (rst i true F), del i (v :: W)) u) * ff W.length ri <=
            2 ^ u * ff W.length u * ff u ri := by
          have t := i1
          rw [c1] at t
          have t' : sG (dead B) (lvl (cln (rst i true F), del i (v :: W)) u) * ff (del i (v :: W)).length (cntB B (del i (v :: W))) <=
              2 ^ u * ff (del i (v :: W)).length u * ff u (cntB B (del i (v :: W))) := t
          rw [hl, hcr] at t'
          exact t'
        have e8 : (sG (dead B) (lvl (cln (rst i false F), del i (v :: W)) u) +
            sG (dead B) (lvl (cln (rst i true F), del i (v :: W)) u)) * ff W.length ri =
            sG (dead B) (lvl (cln (rst i false F), del i (v :: W)) u) * ff W.length ri +
            sG (dead B) (lvl (cln (rst i true F), del i (v :: W)) u) * ff W.length ri := by lib_nat
        have e9 : (2 ^ u * ff W.length u + 2 ^ u * ff W.length u) * ff u ri =
            2 ^ u * ff W.length u * ff u ri + 2 ^ u * ff W.length u * ff u ri := by lib_nat
        rw [e8, e9]
        exact Nat.add_le_add i0' i1'

end Found.Pnp220

#print axioms Found.Pnp220.ff_k
#print axioms Found.Pnp220.pascal
#print axioms Found.Pnp220.first_step
#print axioms Found.Pnp220.cnt_lvl
#print axioms Found.Pnp220.sum_del
#print axioms Found.Pnp220.combine
#print axioms Found.Pnp220.dead_bound
