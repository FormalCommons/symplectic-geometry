/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Cover
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Counting covers in a boolean upper interval

* `Set.natCard_covBy`: in the powerset of a finite type, a set `A` has as many covers as its
  complement has elements, the covers being the sets `insert a A` with `a ∉ A`.
* `OrderIso.natCard_covBy_add_ncard`: when an order isomorphism `φ` identifies `Ici x` with the
  powerset of a finite type `T`, an element `s ≥ x` has `Nat.card T - (φ s).ncard` covers.
-/

public section

open Set

/-- In the powerset of a finite type, a set `A` has as many covers as its complement has elements:
the covers of `A` are the sets `insert a A` with `a ∉ A`. -/
theorem Set.natCard_covBy {T : Type*} [Finite T] (A : Set T) :
    Nat.card {B : Set T // A ⋖ B} = Aᶜ.ncard := by
  have e : (Aᶜ : Set T) ≃ {B : Set T // A ⋖ B} :=
    Equiv.ofBijective (fun a ↦ ⟨insert a.val A, covBy_insert a.property⟩) ⟨fun a b hab ↦ by
        have hab' : insert a.val A = insert b.val A := congrArg Subtype.val hab
        have : a.val ∈ insert b.val A := hab' ▸ mem_insert _ _
        exact Subtype.ext ((mem_insert_iff.1 this).resolve_right a.property),
      fun B ↦ by
        obtain ⟨a, ha, hB⟩ := covBy_iff_exists_insert.1 B.property
        exact ⟨⟨a, ha⟩, Subtype.ext hB⟩⟩
  rw [← Nat.card_congr e, Nat.card_coe_set_eq]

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
