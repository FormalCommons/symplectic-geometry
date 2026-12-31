/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Cover
import SymplecticGeometry.Data.Set.CovBy
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Counting covers in a boolean upper interval

`OrderIso.natCard_covBy_add_ncard`: when an order isomorphism `φ` identifies `Ici x` with the
powerset of a finite type `T`, an element `s ≥ x` has `Nat.card T - (φ s).ncard` covers. The count
comes from that of the covers of a set, `Set.natCard_covBy`.
-/

public section

open Set

/-- **Counting covers in a boolean interval.** Let `φ` be an order isomorphism from the interval
`Ici x` of a preorder onto the powerset of a finite type `T`. Then for `s ≥ x`, the number of covers
of `s` plus the number of elements of `φ s` is the number of elements of `T`: the covers of `s`
correspond under `φ` to those of `φ s`, which add one element of `T` not in `φ s`. -/
theorem OrderIso.natCard_covBy_add_ncard {S T : Type*} [Preorder S] [Finite T] {x s : S}
    (hxs : x ≤ s) (φ : Ici x ≃o Set T) :
    Nat.card {u : S // s ⋖ u} + (φ ⟨s, hxs⟩).ncard = Nat.card T := by
  -- The covers of `s` are those of `φ s` under `φ`.
  have e : {u : S // s ⋖ u} ≃ {B : Set T // φ ⟨s, hxs⟩ ⋖ B} :=
    { toFun := fun u ↦ ⟨φ ⟨u, hxs.trans u.property.le⟩, by
        rw [apply_covBy_apply_iff φ, ← Set.OrdConnected.coe_covBy_coe]; exact u.property⟩
      invFun := fun B ↦ ⟨φ.symm B, by
        have hB : φ ⟨s, hxs⟩ ⋖ φ (φ.symm B) := by rw [φ.apply_symm_apply]; exact B.property
        rwa [apply_covBy_apply_iff φ, ← Set.OrdConnected.coe_covBy_coe] at hB⟩
      left_inv := fun u ↦ by simp
      right_inv := fun B ↦ by simp }
  rw [Nat.card_congr e, Set.natCard_covBy, add_comm, ncard_add_ncard_compl]

end
