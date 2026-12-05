/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 301. found/Owf301 -- a clocked decoder for the Liu--Pass candidate, as a staged
  computation (T332L, Liu--Pass backward, 10).

  The decoder of an instruction list I with clock polynomial Q at length parameter m runs I on
  enc d (1^m) for pe Q m steps; its output counts when it starts with true:
      Rdec I Q m d = some x  when the output is true :: x,  none otherwise.
    * Rdec, mark: the decoder and the marked output (true :: x, or []);
    * mark_opt: mark (optL r) is true :: x exactly for r = some (true :: x);
    * R3, evo_RI: EvalO Q I (Owf186) is a staged computation enc (1^n) (enc u (enc u' p)) |->
      enc (1^n) (enc u' (enc (optL (resRM I (pe Q n) (enc u (1^n)))) p)), for any I and Q
      (Owf188.evo_R with a general block and clock).
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf300

namespace Found.Owf301

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp20 (Ins)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf4 (resRM)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf170 (optL)
open Found.Owf186 (EvalO evo_res evOB)
open Found.Owf187 (CompR compR_stage)
open Found.Owf188 (enc_le_l enc_le_r evOB_eq)

def Rdec (I : List Ins) (Q : PE) (m : Nat) (d : List Bool) : Option (List Bool) :=
  match optL (resRM I (pe Q m) (enc d (tr m))) with
  | [] => none
  | false :: _ => none
  | true :: x => some x

/-- The marked output the candidate records: true :: x for a decoded x, [] otherwise. -/
def mark : List Bool -> List Bool
  | [] => []
  | false :: _ => []
  | true :: x => true :: x

def R3 (I : List Ins) (Q : PE) (z y : List Bool) : Prop :=
  Exists fun n => Exists fun u => Exists fun u' => Exists fun p =>
    z = enc (tr n) (enc u (enc u' p)) /\ y = enc (tr n) (enc u' (enc (optL (resRM I (pe Q n) (enc u (tr n)))) p))

def cEI (Q : PE) : PE := .add (.add (.mul (.c 34) .x) (.mul (.c 9) Q)) (.add (Found.Pnp42.ecP Q) (.c 26))

theorem evo_RI (I : List Ins) (Q : PE) : CompR (R3 I Q) := by
  refine compR_stage (EvalO Q I) (cEI Q) (R3 I Q) ?_
  intro z y hzy t ht
  have ⟨n, u, u', p, hz, hy⟩ := hzy
  rw [hz] at ht
  rw [hz, hy]
  let L := (enc (tr n) (enc u (enc u' p))).length
  have hn : n <= L := by
    have a := enc_le_l (tr n) (enc u (enc u' p))
    rw [tr_len] at a
    exact a
  have hU : u.length <= L := Nat.le_trans (enc_le_l u (enc u' p)) (enc_le_r _ _)
  have hU' : u'.length <= L :=
    Nat.le_trans (enc_le_l u' p) (Nat.le_trans (enc_le_r u _) (enc_le_r _ _))
  have hP : p.length <= L :=
    Nat.le_trans (enc_le_r u' p) (Nat.le_trans (enc_le_r u _) (enc_le_r _ _))
  have hb : evOB n u.length u'.length p.length (pe Q n) (Found.Pnp36.ecost Q n) <= t := by
    refine Nat.le_trans ?_ ht
    rw [evOB_eq, <- Found.Pnp42.ecP_pe]
    show _ <= 34 * L + 9 * pe Q L + (pe (Found.Pnp42.ecP Q) L + 26)
    have a1 : 12 * n + 8 * u.length + 8 * u'.length + 6 * p.length <= 34 * L := by
      refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 12 hn)
        (Nat.mul_le_mul_left 8 hU)) (Nat.mul_le_mul_left 8 hU')) (Nat.mul_le_mul_left 6 hP)) (Nat.le_of_eq ?_)
      lib_nat
    have a2 : 9 * pe Q n <= 9 * pe Q L := Nat.mul_le_mul_left 9 (pe_mono _ _ hn _)
    have a3 : pe (Found.Pnp42.ecP Q) n <= pe (Found.Pnp42.ecP Q) L := pe_mono _ _ hn _
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add a1 a2) a3) 26) (Nat.le_of_eq ?_)
    generalize 34 * L = A
    generalize 9 * pe Q L = B
    generalize pe (Found.Pnp42.ecP Q) L = C
    lib_nat
  rw [evo_res Q I n u u' p t hb]

theorem mark_opt (I : List Ins) (Q : PE) (m : Nat) (d x : List Bool) :
    Rdec I Q m d = some x <-> mark (optL (resRM I (pe Q m) (enc d (tr m)))) = true :: x := by
  unfold Rdec
  cases optL (resRM I (pe Q m) (enc d (tr m))) with
  | nil => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | cons b x' =>
    cases b with
    | false => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
    | true =>
      refine Iff.intro (fun h => ?_) (fun h => ?_)
      · have e := Option.some.inj h
        show true :: x' = true :: x
        rw [e]
      · have e := (List.cons.inj h).2
        show some x' = some x
        rw [e]

end Found.Owf301

#print axioms Found.Owf301.Rdec
#print axioms Found.Owf301.mark
#print axioms Found.Owf301.evo_RI
#print axioms Found.Owf301.mark_opt
