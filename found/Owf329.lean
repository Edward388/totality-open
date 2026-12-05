/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 329. found/Owf329 -- Yao's search law holds in RMN (T332L, weak to strong, 12;
  YaoLawB in RMN, Y6).

  For a computed f with |f w| <= pe cl |w|: given the direct-product inverter B and its budget
  e, the search program is the computed loop of Owf326 turned into an RMN program
  (Owf310.comp_runP).  Its advice for n, advB and a shaped list tl is
  <1^n, aB, 1^J, codeT (cands f n T tl)> with aB = advB cut to pe e n + 1 bits and J the number
  of triples, so on f x it reads yIn n (f x) aB (cands ...).  For x of length n every triple
  passes OkL with the bound c below, the input has length at most pe cz n, and the budget
  pe (comp b cz) n covers the program's budget (fuel_mono).  The loop's answer inverts f x
  whenever Hit holds (Owf324.hit_loop, Owf326.yloop_val).
    * okA, wA, zA: the length bounds as atom inequalities;
    * mem_map_fst, tk141_le;
    * yao_law_rmn: YaoLawN RMN encN f q (Owf328).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf328

namespace Found.Owf329

open Found.Pnp3 (PE pe comp pe_comp pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Owf1 (invOut)
open Found.Owf14 (splits)
open Found.Owf18 (mlen yT Hit)
open Found.Owf140 (enc_len lenB_app)
open Found.Owf147 (tr_len)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf212 (encN)
open Found.Owf324 (yRun cands pre0 suf0 hit_loop)
open Found.Owf326 (codeT OkL yIn IsYIn yOut yloop_val cf_yloop tk_le_n yIn_len)
open Found.Owf327 (wT codeT_le mem_cands_inv len_cands tl_len trip_len)
open Found.Owf328 (YaoLawN)

theorem okA (P Y S A m K E : Nat) (hP : P <= m * K) (hY : Y <= K) (hS : S <= m * K) (hA : A <= E + 1) :
    (P + (Y + S)) + (P + (Y + S)) + 2 + A <= 2 * ((m * K + K) + m * K) + E + 3 := by
  have h1 : P + (Y + S) <= m * K + (K + m * K) := Nat.add_le_add hP (Nat.add_le_add hY hS)
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h1 h1) 2) hA) (Nat.le_of_eq ?_)
  generalize m * K = X
  lib_nat

theorem wA (N1 P S n m K : Nat) (hN : N1 <= n * m) (hP : P <= m * K) (hS : S <= m * K) :
    (N1 + N1 + 2) + ((P + P + 2) + (S + S + 2)) <= 2 * (n * m) + 4 * (m * K) + 6 := by
  refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hN hN) 2)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hP hP) 2)
      (Nat.add_le_add_right (Nat.add_le_add hS hS) 2))) (Nat.le_of_eq ?_)
  generalize n * m = X
  generalize m * K = Z
  lib_nat

theorem zA (Y K n A E J C W : Nat) (hY : Y <= K) (hA : A <= E + 1) (hC : C <= J * W) :
    (Y + Y + 2) + ((n + n + 2) + ((A + A + 2) + ((J + J + 2) + (C + C + 2 + 0)))) <=
      (2 * K + 2) + ((2 * n + 2) + ((2 * (E + 1) + 2) + ((2 * J + 2) + (2 * (J * W) + 2)))) := by
  have e1 : forall a : Nat, a + a = 2 * a := fun a => (Nat.two_mul a).symm
  rw [e1 Y, e1 n, e1 A, e1 J, e1 C, Nat.add_zero]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hY) 2)
    (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hA) 2)
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hC) 2) _)) _)

theorem mem_map_fst {a b : Type} : forall (l : List (a × b)) (p : a) (v : b), (p, v) ∈ l -> p ∈ l.map Prod.fst
  | [], _, _, h => by cases h
  | _ :: l, p, v, h => by
    cases h with
    | head => exact List.Mem.head _
    | tail _ h' => exact List.Mem.tail _ (mem_map_fst l p v h')

theorem tk141_le (K : Nat) (w : List Bool) : (Found.Owf141.tk K w).length <= K := by
  rw [Found.Owf158.tk_eq]
  exact tk_le_n K w

/-- The polynomials. -/
def mP (q : PE) : PE := .mul (.add q (.c 1)) .x
def yTP (q e : PE) : PE := .mul (.add (.mul (mP q) (.add (.add e (.c 2)) (.add e (.c 2)))) (.c 1)) (.add .x (.c 1))
def JP (q e : PE) : PE := .mul (mP q) (yTP q e)
def WP (q cl : PE) : PE := .add (.add (.mul (.c 2) (.mul .x (mP q))) (.mul (.c 4) (.mul (mP q) cl))) (.c 6)
def cP (q cl e : PE) : PE :=
  .add (.add (.mul (.c 2) (.add (.add (.mul (mP q) cl) cl) (.mul (mP q) cl))) e) (.c 3)
def czP (q cl e : PE) : PE :=
  .add (.add (.mul (.c 2) cl) (.c 2)) (.add (.add (.mul (.c 2) .x) (.c 2))
    (.add (.add (.mul (.c 2) (.add e (.c 1))) (.c 2)) (.add (.add (.mul (.c 2) (JP q e)) (.c 2))
      (.add (.mul (.c 2) (.mul (JP q e) (WP q cl))) (.c 2)))))

set_option maxHeartbeats 1000000 in
theorem yao_law_rmn (f : List Bool -> List Bool) (hf : Comp f) (cl : PE)
    (hl : forall w, (f w).length <= pe cl w.length) (q : PE) : YaoLawN RMN encN f q := by
  intro B e
  have ⟨D, b, hD⟩ := Found.Owf310.comp_runP (IsYIn (cP q cl e)) (yOut f B e) (cf_yloop f hf B e (cP q cl e))
  refine Exists.intro D (Exists.intro (comp b (czP q cl e)) ?_)
  intro n advB tl htl
  have hK : forall w : List Bool, w.length <= n -> (f w).length <= pe cl n :=
    fun w hw => Nat.le_trans (hl w) (pe_mono _ _ hw cl)
  let m := mlen q n
  let T := yT q e n
  let aB := Found.Owf141.tk (pe e n + 1) advB
  let Lc := cands f n T tl
  have hA : aB.length <= pe e n + 1 := tk141_le _ _
  have hJ : Lc.length = pe (JP q e) n := by
    show (cands f n T tl).length = m * T
    rw [len_cands, tl_len m tl htl.1]
  -- every triple: unary first part, bounds
  have htr : forall t, t ∈ Lc -> Exists fun p => Exists fun adv => Exists fun k =>
      p ∈ splits m /\ t = (tr (n * p.1), pre0 f n p adv k, suf0 f n p adv k) := fun t ht => by
    have ⟨p, adv, k, hm, _, et⟩ := mem_cands_inv f n T tl t ht
    have hp : p ∈ splits m := by
      rw [<- htl.1]
      exact mem_map_fst tl p adv hm
    exact Exists.intro p (Exists.intro adv (Exists.intro k (And.intro hp et)))
  have hW : forall t, t ∈ Lc -> wT t <= pe (WP q cl) n := fun t ht => by
    have ⟨p, adv, k, hp, et⟩ := htr t ht
    have ⟨h1, h2, h3⟩ := trip_len f n m (pe cl n) hK p hp adv k
    rw [et]
    show ((tr (n * p.1)).length + (tr (n * p.1)).length + 2) + (((pre0 f n p adv k).length +
      (pre0 f n p adv k).length + 2) + ((suf0 f n p adv k).length + (suf0 f n p adv k).length + 2)) <=
      2 * (n * m) + 4 * (m * pe cl n) + 6
    rw [tr_len]
    exact wA _ _ _ n m (pe cl n) h1 h2 h3
  have hC : (codeT Lc).length <= pe (JP q e) n * pe (WP q cl) n := by
    rw [<- hJ]
    exact codeT_le _ Lc hW
  have hok : forall x : List Bool, x.length = n -> OkL (cP q cl e) n (f x) aB Lc := fun x hx t ht => by
    have ⟨p, adv, k, hp, et⟩ := htr t ht
    have ⟨_, h2, h3⟩ := trip_len f n m (pe cl n) hK p hp adv k
    rw [et]
    refine Exists.intro (n * p.1) (And.intro rfl ?_)
    show (enc (pre0 f n p adv k ++ (f x ++ suf0 f n p adv k)) aB).length <=
      2 * ((m * pe cl n + pe cl n) + m * pe cl n) + pe e n + 3
    rw [enc_len, lenB_app, lenB_app]
    exact okA _ _ _ _ m (pe cl n) (pe e n) h2 (hK x (Nat.le_of_eq hx)) h3 hA
  refine Exists.intro (enc (tr n) (enc aB (enc (tr Lc.length) (enc (codeT Lc) [])))) (fun x hx h => ?_)
  have ez : encN (enc (tr n) (enc aB (enc (tr Lc.length) (enc (codeT Lc) [])))) (f x) = yIn n (f x) aB Lc := rfl
  have hz : IsYIn (cP q cl e) (yIn n (f x) aB Lc) :=
    Exists.intro n (Exists.intro (f x) (Exists.intro aB (Exists.intro Lc (And.intro rfl (hok x hx)))))
  have hlen : (yIn n (f x) aB Lc).length <= pe (czP q cl e) n := by
    rw [yIn_len, hJ]
    exact zA (f x).length (pe cl n) n aB.length (pe e n) (pe (JP q e) n) (codeT Lc).length (pe (WP q cl) n)
      (hK x (Nat.le_of_eq hx)) hA hC
  have hfuel : pe b (yIn n (f x) aB Lc).length <= pe (comp b (czP q cl e)) n := by
    rw [pe_comp]
    exact pe_mono _ _ hlen b
  have hrun := RMN.fuel_mono D _ _ _ _ (hD _ hz) hfuel
  rw [ez, hrun, yloop_val f B e n (f x) aB Lc (fun t ht => by
    have ⟨k, hk, _⟩ := hok x hx t ht
    exact Exists.intro k hk)]
  exact hit_loop f B e n m T advB tl x [] h

end Found.Owf329

#print axioms Found.Owf329.okA
#print axioms Found.Owf329.wA
#print axioms Found.Owf329.zA
#print axioms Found.Owf329.mem_map_fst
#print axioms Found.Owf329.tk141_le
#print axioms Found.Owf329.yao_law_rmn
