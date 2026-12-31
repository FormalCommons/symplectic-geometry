/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Cover
import SymplecticGeometry.Data.Set.CovBy
import SymplecticGeometry.Order.Interval.Set.CovBy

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
  -- The covers of `s` lie in `Ici x` and are its covers there, and `φ` sends those to the covers
  -- of `φ s`.
  have e : {u : S // s ⋖ u} ≃ {B : Set T // φ ⟨s, hxs⟩ ⋖ B} :=
    (Equiv.subtypeEquivRight fun _ ↦ ⟨fun h ↦ ⟨h, hxs.trans h.le⟩, And.left⟩).trans <|
      (OrdConnected.covByEquiv ⟨s, hxs⟩).symm.trans <|
        φ.toEquiv.subtypeEquiv fun _ ↦ (apply_covBy_apply_iff φ).symm
  rw [Nat.card_congr e, Set.natCard_covBy, add_comm, ncard_add_ncard_compl]

end
