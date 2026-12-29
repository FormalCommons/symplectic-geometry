/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Restricting a homeomorphism of subsets to smaller subsets

Let `B' ⊆ Y'` be subsets of a space `X'` and `B ⊆ Y` subsets of a space `X`. A homeomorphism
`φ : Y' ≃ₜ Y` that sends the points of `B'`, and only those, into `B` restricts to a
homeomorphism `Homeomorph.restrictSubsets φ hB' hB hφ : B' ≃ₜ B`, with the same values as `φ`
read in `X` (`Homeomorph.coe_restrictSubsets_apply`,
`Homeomorph.coe_restrictSubsets_symm_apply`).

A typical case is a homeomorphism of manifolds with boundary inside two ambient spaces that
preserves the boundaries.
-/

public section

open Set

namespace Homeomorph

variable {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X'] {Y B : Set X} {Y' B' : Set X'}

/-- A homeomorphism `φ : Y' ≃ₜ Y` between subsets of `X'` and `X` such that `φ y ∈ B` exactly when
`y ∈ B'`, for subsets `B' ⊆ Y'` and `B ⊆ Y`, restricts to a homeomorphism `B' ≃ₜ B`. -/
def restrictSubsets (φ : Y' ≃ₜ Y) (hB' : B' ⊆ Y') (hB : B ⊆ Y)
    (hφ : ∀ y, (φ y : X) ∈ B ↔ (y : X') ∈ B') : B' ≃ₜ B where
  toFun z := ⟨φ (inclusion hB' z), (hφ _).2 z.property⟩
  invFun z := ⟨φ.symm (inclusion hB z), (hφ _).1 (by simp)⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  continuous_toFun := (continuous_subtypeVal.comp (φ.continuous.comp
    (continuous_inclusion hB'))).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.comp (φ.symm.continuous.comp
    (continuous_inclusion hB))).subtype_mk _

/-- The restriction `restrictSubsets` of `φ` has the values of `φ`. -/
@[simp]
theorem coe_restrictSubsets_apply (φ : Y' ≃ₜ Y) (hB' : B' ⊆ Y') (hB : B ⊆ Y)
    (hφ : ∀ y, (φ y : X) ∈ B ↔ (y : X') ∈ B') (z : B') :
    (φ.restrictSubsets hB' hB hφ z : X) = φ (inclusion hB' z) :=
  (rfl)

/-- The inverse of the restriction `restrictSubsets` of `φ` has the values of `φ.symm`. -/
@[simp]
theorem coe_restrictSubsets_symm_apply (φ : Y' ≃ₜ Y) (hB' : B' ⊆ Y') (hB : B ⊆ Y)
    (hφ : ∀ y, (φ y : X) ∈ B ↔ (y : X') ∈ B') (z : B) :
    ((φ.restrictSubsets hB' hB hφ).symm z : X') = φ.symm (inclusion hB z) :=
  (rfl)

/-- The restriction `restrictSubsets` of `φ`, followed by the inclusion `B → Y`, is the inclusion
`B' → Y'` followed by `φ`. -/
theorem inclusion_restrictSubsets_apply (φ : Y' ≃ₜ Y) (hB' : B' ⊆ Y') (hB : B ⊆ Y)
    (hφ : ∀ y, (φ y : X) ∈ B ↔ (y : X') ∈ B') (z : B') :
    inclusion hB (φ.restrictSubsets hB' hB hφ z) = φ (inclusion hB' z) :=
  (rfl)

end Homeomorph

end
