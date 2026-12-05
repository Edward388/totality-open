/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 310. found/Owf310 -- equality as a computed unary bit, and computed maps as RMN
  programs (T332L, Liu--Pass backward, 19).

    * cf_eqS: the stage EqS (Owf137) computes enc a b |-> [beqL a b] on every pair;
    * cf_eq2: for computed h1, h2 the map z |-> 1^[h1 z = h2 z] is computed;
    * comp_runP, comp_run: a map computed on the inputs of P (on every string) is the output of an RMN program with a
      polynomial clock in the input length.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf309

namespace Found.Owf310

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf1 (beqL)
open Found.Owf4 (resRM)
open Found.Owf140 (enc_len)
open Found.Owf155 (RMN)
open Found.Owf185 (Comp)
open Found.Owf219 (fE sE fE_enc sE_enc CompF IsE cf_comp cf_ext)
open Found.Owf274 (cf_cons2)
open Found.Owf304 (popc cf_popc)
open Found.Owf305 (bitv)

theorem cf_eqS : CompF IsE (fun z => [beqL (fE z) (sE z)]) := by
  refine Found.Owf188.compR_mono _ _ (Found.Owf187.compR_stage Found.Owf137.EqS (.add (.mul (.c 9) .x) (.c 9))
    (fun z y => IsE z /\ y = [beqL (fE z) (sE z)]) ?_) (fun z y h => h)
  intro z y hzy t ht
  have ⟨⟨a, b, hz⟩, hy⟩ := hzy
  rw [hy, hz, fE_enc, sE_enc]
  refine Found.Owf137.eqs_res a b t (Nat.le_trans ?_ ht)
  rw [hz]
  show _ <= 9 * (enc a b).length + 9
  rw [enc_len]
  show 4 * a.length + 2 + (3 * b.length + 1) + (3 * a.length + 1) + (3 * b.length + 1) + (a.length + a.length + 4) <= _
  generalize a.length = A
  generalize b.length = B
  refine Nat.le.intro (k := 9 * A + 3 * B + 18) ?_
  lib_nat

theorem bit_popc (b : Bool) : popc [b] = bitv b := by
  cases b <;> rfl

theorem cf_eq2 (P : List Bool -> Prop) (h1 h2 : List Bool -> List Bool) (c1 : CompF P h1) (c2 : CompF P h2) :
    CompF P (fun z => tr (bitv (beqL (h1 z) (h2 z)))) := by
  have cE := cf_comp P IsE _ _ (cf_cons2 P h1 h2 c1 c2) cf_eqS (fun z _ => Exists.intro _ (Exists.intro _ rfl))
  have cB := cf_comp P (fun _ => True) _ (fun y => tr (popc y)) cE (cf_popc _) (fun _ _ => True.intro)
  refine cf_ext P _ _ cB (fun z _ => ?_)
  show tr (bitv (beqL (h1 z) (h2 z))) = tr (popc [beqL (fE (enc (h1 z) (h2 z))) (sE (enc (h1 z) (h2 z)))])
  rw [fE_enc, sE_enc, bit_popc]

theorem comp_runP (P : List Bool -> Prop) (g : List Bool -> List Bool) (hg : CompF P g) :
    Exists fun D : RMN.Prog => Exists fun b : PE => forall z, P z -> RMN.run D (pe b z.length) z = some (g z) := by
  have ⟨Fs, cf, hF⟩ := hg
  refine Exists.intro (Found.Owf228.IdS, Fs) (Exists.intro (.add (.add (.mul (.c 6) .x) (.c 2)) cf) ?_)
  intro z hz
  show Found.Owf124.pick (resRM Found.Owf228.IdS (pe (.add (.add (.mul (.c 6) .x) (.c 2)) cf) z.length) z)
    (Found.Owf125.frun Fs (pe (.add (.add (.mul (.c 6) .x) (.c 2)) cf) z.length)) none = _
  have ht : (3 * z.length + 1) + (3 * z.length + 1) <= pe (.add (.add (.mul (.c 6) .x) (.c 2)) cf) z.length := by
    show _ <= 6 * z.length + 2 + pe cf z.length
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_add_right _ _)
    generalize z.length = L
    lib_nat
  rw [Found.Owf228.id_res z _ ht]
  show Found.Owf125.frun Fs _ z = _
  exact Found.Owf139.frun_le Fs _ _ z (g z) (hF z (g z) (And.intro hz rfl)) (Nat.le_add_left _ _)

theorem comp_run (g : List Bool -> List Bool) (hg : Comp g) :
    Exists fun D : RMN.Prog => Exists fun b : PE => forall z, RMN.run D (pe b z.length) z = some (g z) := by
  have ⟨Fs, cf, hF⟩ := hg
  have c : CompF (fun _ => True) g := Exists.intro Fs (Exists.intro cf (fun z y h => by rw [h.2]; exact hF z))
  have ⟨D, b, h⟩ := comp_runP (fun _ => True) g c
  exact Exists.intro D (Exists.intro b (fun z => h z True.intro))

end Found.Owf310

#print axioms Found.Owf310.cf_eqS
#print axioms Found.Owf310.bit_popc
#print axioms Found.Owf310.cf_eq2
#print axioms Found.Owf310.comp_runP
#print axioms Found.Owf310.comp_run
