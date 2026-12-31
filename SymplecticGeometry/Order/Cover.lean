/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Cover
import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Covers in an upper interval

* `Set.Ici.coe_covBy_coe`: in the interval `Ici a` of a preorder, one element covers another
  exactly when it does in the preorder.
* `OrderIso.natCard_covBy_add_ncard`: when an order isomorphism identifies `Ici x` with the
  powerset of the finite set of covers of `x`, by sending an element to the covers below it, an
  element `s ≥ x` has as many covers as there are covers of `x` not below `s`.
-/

public section

open Set

/-- In the interval `Ici a` of a preorder, one element covers another exactly when it does in the
whole preorder, since `Ici a` is order-connected. -/
theorem Set.Ici.coe_covBy_coe {S : Type*} [Preorder S] {a : S} {b c : Ici a} :
    (b : S) ⋖ c ↔ b ⋖ c :=
  Set.OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ Ici a))
    (by rw [OrderEmbedding.coe_subtype, Subtype.range_coe]; exact ordConnected_Ici)

/-- **Counting covers in a boolean interval.** Let `φ` identify the interval `Ici x` of a preorder
with the sets of covers of `x`, by sending `u` to the covers below `u`, and let there be finitely
many covers of `x`. Then an element `s ≥ x` has as many covers as there are covers of `x` that are
not below `s`: the covers of `s` correspond to those of `φ s`, which add one cover of `x`. -/
theorem OrderIso.natCard_covBy_add_ncard {S : Type*} [Preorder S] {x s : S} (hxs : x ≤ s)
    [Finite {u // x ⋖ u}] (φ : Ici x ≃o Set {u : S // x ⋖ u})
    (hφ : ∀ u g, g ∈ φ u ↔ g.val ≤ u.val) :
    Nat.card {u : S // s ⋖ u} + {g : {u // x ⋖ u} | g.val ≤ s}.ncard =
      Nat.card {u // x ⋖ u} := by
  set A : Set {u : S // x ⋖ u} := {g | g.val ≤ s}
  have hA : φ ⟨s, hxs⟩ = A := by ext g; simp [hφ, A]
  -- The covers of `s` are those of `A` under `φ`.
  have e₁ : {u : S // s ⋖ u} ≃ {B : Set {u : S // x ⋖ u} // A ⋖ B} :=
    { toFun := fun u ↦ ⟨φ ⟨u, hxs.trans u.property.le⟩, by
        rw [← hA, apply_covBy_apply_iff φ, ← Set.Ici.coe_covBy_coe]; exact u.property⟩
      invFun := fun B ↦ ⟨φ.symm B, by
        have hB : φ ⟨s, hxs⟩ ⋖ φ (φ.symm B) := by rw [hA, φ.apply_symm_apply]; exact B.property
        rwa [apply_covBy_apply_iff φ, ← Set.Ici.coe_covBy_coe] at hB⟩
      left_inv := fun u ↦ by simp
      right_inv := fun B ↦ by simp }
  -- The covers of `A` are the sets `insert a A` for `a ∉ A`.
  have e₂ : (Aᶜ : Set {u : S // x ⋖ u}) ≃ {B : Set {u : S // x ⋖ u} // A ⋖ B} :=
    Equiv.ofBijective (fun a ↦ ⟨insert a.val A, covBy_insert a.property⟩) ⟨fun a b hab ↦ by
        have hab' : insert a.val A = insert b.val A := congrArg Subtype.val hab
        have : a.val ∈ insert b.val A := hab' ▸ mem_insert _ _
        exact Subtype.ext ((mem_insert_iff.1 this).resolve_right a.property),
      fun B ↦ by
        obtain ⟨a, ha, hB⟩ := covBy_iff_exists_insert.1 B.property
        exact ⟨⟨a, ha⟩, Subtype.ext hB⟩⟩
  rw [Nat.card_congr (e₁.trans e₂.symm), Nat.card_coe_set_eq, add_comm, ncard_add_ncard_compl]

end
