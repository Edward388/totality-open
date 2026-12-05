/-
Copyright (c) 2026 Yoonsu Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonsu Lee
-/
/-
  T332 piece 226. found/Owf226 -- projections of tuples (T332L, the general generator, P5b 12).

  A tuple <a0, a1, ..., a(k-1), rest> is enc a0 (enc a1 (... rest)).  IsTupF k z says that z has
  at least k components; sEk k drops k of them.  Dropping and projecting are computed on such
  inputs (cf_sEk, cf_proj), with the values sEk_enc / proj_enc.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Owf225

namespace Found.Owf226

open Found.Pnp4 (enc)
open Found.Owf219 (fE sE fE_enc sE_enc CompF cf_comp cf_mono cf_id IsE cf_fst cf_drop)

def IsTupF : Nat -> List Bool -> Prop
  | 0, _ => True
  | k + 1, z => Exists fun a => Exists fun r => z = enc a r /\ IsTupF k r

def sEk : Nat -> List Bool -> List Bool
  | 0, z => z
  | k + 1, z => sEk k (sE z)

theorem tup_mono : forall (k : Nat) (z : List Bool), IsTupF (k + 1) z -> IsTupF k z
  | 0, _, _ => True.intro
  | k + 1, z, h => by
    have ⟨a, r, hz, hr⟩ := h
    exact Exists.intro a (Exists.intro r (And.intro hz (tup_mono k r hr)))

theorem tup_sEk : forall (k : Nat) (z : List Bool), IsTupF (k + 1) z -> IsE (sEk k z)
  | 0, z, h => by
    have ⟨a, r, hz, _⟩ := h
    exact Exists.intro a (Exists.intro r hz)
  | k + 1, z, h => by
    have ⟨a, r, hz, hr⟩ := h
    show IsE (sEk k (sE z))
    rw [hz, sE_enc]
    exact tup_sEk k r hr

theorem cf_sEk : forall k : Nat, CompF (IsTupF k) (sEk k)
  | 0 => cf_id _
  | k + 1 => cf_comp (IsTupF (k + 1)) (IsTupF k) sE (sEk k)
      (cf_mono IsE (IsTupF (k + 1)) sE cf_drop (fun z h => by
        have ⟨a, r, hz, _⟩ := h
        exact Exists.intro a (Exists.intro r hz)))
      (cf_sEk k) (fun z h => by
        have ⟨a, r, hz, hr⟩ := h
        rw [hz, sE_enc]
        exact hr)

theorem cf_proj (k : Nat) : CompF (IsTupF (k + 1)) (fun z => fE (sEk k z)) :=
  cf_comp (IsTupF (k + 1)) IsE (sEk k) fE (cf_mono (IsTupF k) (IsTupF (k + 1)) _ (cf_sEk k) (tup_mono k))
    cf_fst (tup_sEk k)

theorem sEk_enc (k : Nat) (a r : List Bool) : sEk (k + 1) (enc a r) = sEk k r := by
  show sEk k (sE (enc a r)) = sEk k r
  rw [sE_enc]

end Found.Owf226

#print axioms Found.Owf226.tup_mono
#print axioms Found.Owf226.tup_sEk
#print axioms Found.Owf226.cf_sEk
#print axioms Found.Owf226.cf_proj
#print axioms Found.Owf226.sEk_enc
