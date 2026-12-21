/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
import SymplecticGeometry.Analysis.Calculus.TangentCone.Coordinate

/-!
# The local models of the divisors of Floer thickening data

A thickening datum of a Floer trajectory carries a divisor `D` of codimension two in
`M × S¹ × Δⁿ`, which near each of its points looks, in suitable coordinates on an open subset of
`ℝ^N`, like one of two models: `[0, ∞)^a × ℝ^(b + 2)` with the divisor `[0, ∞)^a × ℝ^b`, or
`[0, ∞)^a × ℝ^(b + 3)` with the divisor `[0, ∞)^(a + 1) × ℝ^b`. This file sets up these models;
they are pure analysis on `Fin N → ℝ`.

A model `SymplecticGeometry.Floer.DivisorModel N` picks a finset `corners` of coordinates that are
nonnegative on the ambient model, two coordinates `normal₁ ≠ normal₂` that vanish on the divisor,
and possibly a further coordinate `extra` that is nonnegative on the divisor; the three kinds are
pairwise disjoint. With `extra = none` it is the first model with `a = #corners`, and with
`extra = some c` the second. The coordinates form a finset rather than the first `a`, so that the
model of a chart moved to a nearby point needs no permutation.

The number of corner coordinates, and whether `extra` is present, can be read off from the sets:
the largest linear subspace in the positive tangent cone at `0` of the ambient set has dimension
`N - #corners`, and that of the divisor set has dimension `N - (#corners + 2 + #extra)`. A local
diffeomorphism between two charts carries these cones into each other by its derivative at `0`,
so these numbers do not depend on the chart. The bounds are those of
`SymplecticGeometry/Analysis/Calculus/TangentCone/Coordinate.lean`, which follow Tau Ceti's
`ModelWithCorners.depthAt_eq_natCard_of_range_eq`.

## Main definitions

* `SymplecticGeometry.Floer.DivisorModel`: the data of a local model.
* `SymplecticGeometry.Floer.DivisorModel.ambientSet`: the points whose `corners` coordinates are
  nonnegative.
* `SymplecticGeometry.Floer.DivisorModel.divisorSet`: the points of the ambient set whose
  `normal₁` and `normal₂` coordinates vanish and whose `extra` coordinate is nonnegative.
* `SymplecticGeometry.Floer.DivisorModel.divisorCoords`: the coordinates that are constrained on
  the divisor set, `corners`, `normal₁`, `normal₂` and `extra`.

## Main results

* `SymplecticGeometry.Floer.DivisorModel.finrank_le_of_subset_posTangentConeAt_ambientSet` and
  `SymplecticGeometry.Floer.DivisorModel.exists_subset_posTangentConeAt_ambientSet`: the largest
  linear subspace in the positive tangent cone at `0` of the ambient set has dimension
  `N - #corners`.
* `SymplecticGeometry.Floer.DivisorModel.finrank_le_of_subset_posTangentConeAt_divisorSet` and
  `SymplecticGeometry.Floer.DivisorModel.exists_subset_posTangentConeAt_divisorSet`: that of the
  divisor set has dimension `N - #divisorCoords`, where
  `#divisorCoords = #corners + 2 + #extra.toFinset` (`card_divisorCoords`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the divisors of the thickening data of Floer
  trajectories and their two local models.
-/

public section

open Set Module

namespace SymplecticGeometry.Floer

/-- A local model of a divisor of a Floer thickening datum in `Fin N → ℝ`: a finset `corners` of
coordinates that are nonnegative on the ambient model, two distinct coordinates `normal₁` and
`normal₂` that vanish on the divisor, and possibly a coordinate `extra` that is nonnegative on the
divisor, the three kinds pairwise disjoint. -/
@[ext]
structure DivisorModel (N : ℕ) where
  /-- The coordinates that are nonnegative on the ambient model. -/
  corners : Finset (Fin N)
  /-- The coordinate, if any, that is nonnegative on the divisor but not on the ambient model. -/
  extra : Option (Fin N)
  /-- The first coordinate that vanishes on the divisor. -/
  normal₁ : Fin N
  /-- The second coordinate that vanishes on the divisor. -/
  normal₂ : Fin N
  normal₁_ne_normal₂ : normal₁ ≠ normal₂
  normal₁_notMem_corners : normal₁ ∉ corners
  normal₂_notMem_corners : normal₂ ∉ corners
  extra_notMem_corners : ∀ c ∈ extra, c ∉ corners
  extra_ne_normal₁ : ∀ c ∈ extra, c ≠ normal₁
  extra_ne_normal₂ : ∀ c ∈ extra, c ≠ normal₂

namespace DivisorModel

variable {N : ℕ} (m : DivisorModel N)

/-- The ambient model: the points whose `corners` coordinates are nonnegative. -/
def ambientSet : Set (Fin N → ℝ) :=
  {z | ∀ i ∈ m.corners, 0 ≤ z i}

/-- The divisor model: the points of the ambient model whose `normal₁` and `normal₂` coordinates
vanish and whose `extra` coordinate, if any, is nonnegative. -/
def divisorSet : Set (Fin N → ℝ) :=
  {z | z ∈ m.ambientSet ∧ z m.normal₁ = 0 ∧ z m.normal₂ = 0 ∧ ∀ c ∈ m.extra, 0 ≤ z c}

variable {m}

@[simp]
theorem mem_ambientSet_iff {z : Fin N → ℝ} : z ∈ m.ambientSet ↔ ∀ i ∈ m.corners, 0 ≤ z i :=
  Iff.rfl

@[simp]
theorem mem_divisorSet_iff {z : Fin N → ℝ} :
    z ∈ m.divisorSet ↔
      z ∈ m.ambientSet ∧ z m.normal₁ = 0 ∧ z m.normal₂ = 0 ∧ ∀ c ∈ m.extra, 0 ≤ z c :=
  Iff.rfl

variable (m)

theorem divisorSet_subset_ambientSet : m.divisorSet ⊆ m.ambientSet :=
  fun _ hz ↦ (mem_divisorSet_iff.1 hz).1

theorem zero_mem_ambientSet : (0 : Fin N → ℝ) ∈ m.ambientSet := by
  simp

theorem zero_mem_divisorSet : (0 : Fin N → ℝ) ∈ m.divisorSet := by
  simp

theorem isClosed_ambientSet : IsClosed m.ambientSet := by
  simp only [ambientSet, ofPred_forall]
  exact isClosed_biInter fun i _ ↦ isClosed_le continuous_const (continuous_apply i)

theorem isClosed_divisorSet : IsClosed m.divisorSet := by
  simp only [divisorSet, ofPred_and, ofPred_forall, ofPred_mem_eq]
  exact m.isClosed_ambientSet.inter <| (isClosed_eq (continuous_apply _) continuous_const).inter <|
    (isClosed_eq (continuous_apply _) continuous_const).inter <|
      isClosed_iInter fun c ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (continuous_apply c)

theorem convex_ambientSet : Convex ℝ m.ambientSet := by
  intro x hx y hy a b ha hb _ i hi
  simpa using add_nonneg (mul_nonneg ha (hx i hi)) (mul_nonneg hb (hy i hi))

theorem convex_divisorSet : Convex ℝ m.divisorSet := by
  rintro x ⟨hx, hx₁, hx₂, hxc⟩ y ⟨hy, hy₁, hy₂, hyc⟩ a b ha hb hab
  refine ⟨m.convex_ambientSet hx hy ha hb hab, by simp [hx₁, hy₁], by simp [hx₂, hy₂],
    fun c hc ↦ ?_⟩
  simpa using add_nonneg (mul_nonneg ha (hxc c hc)) (mul_nonneg hb (hyc c hc))

variable {m}

theorem smul_mem_ambientSet {t : ℝ} (ht : 0 ≤ t) {z : Fin N → ℝ} (hz : z ∈ m.ambientSet) :
    t • z ∈ m.ambientSet :=
  fun i hi ↦ by simpa using mul_nonneg ht (hz i hi)

theorem smul_mem_divisorSet {t : ℝ} (ht : 0 ≤ t) {z : Fin N → ℝ} (hz : z ∈ m.divisorSet) :
    t • z ∈ m.divisorSet := by
  obtain ⟨hz, h₁, h₂, hc⟩ := hz
  exact ⟨smul_mem_ambientSet ht hz, by simp [h₁], by simp [h₂],
    fun c hc' ↦ by simpa using mul_nonneg ht (hc c hc')⟩

variable (m)

/-- The coordinates that are constrained on the divisor model: `corners`, `normal₁`, `normal₂` and
`extra`. -/
def divisorCoords : Finset (Fin N) :=
  m.corners ∪ {m.normal₁, m.normal₂} ∪ m.extra.toFinset

variable {m}

@[simp]
theorem mem_divisorCoords_iff {i : Fin N} :
    i ∈ m.divisorCoords ↔ i ∈ m.corners ∨ i = m.normal₁ ∨ i = m.normal₂ ∨ i ∈ m.extra := by
  simp only [divisorCoords, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
    Option.mem_toFinset]
  tauto

variable (m)

/-- The divisor model constrains `#corners + 2` coordinates, one more when `extra` is present. -/
theorem card_divisorCoords :
    m.divisorCoords.card = m.corners.card + 2 + m.extra.toFinset.card := by
  rw [divisorCoords, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_pair m.normal₁_ne_normal₂]
  · simp [m.normal₁_notMem_corners, m.normal₂_notMem_corners]
  · rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hc
    simp only [Option.mem_toFinset] at hc'
    rcases hc with hc | hc | hc
    · exact m.extra_notMem_corners c hc' hc
    · exact m.extra_ne_normal₁ c hc' hc
    · exact m.extra_ne_normal₂ c hc' hc

theorem card_divisorCoords_le : m.corners.card + 2 + m.extra.toFinset.card ≤ N := by
  simpa [card_divisorCoords] using m.divisorCoords.card_le_univ

/-! ### The linear subspaces in the positive tangent cones at `0` -/

/-- A linear subspace in the positive tangent cone at `0` of the ambient model has dimension at
most `N - #corners`. -/
theorem finrank_le_of_subset_posTangentConeAt_ambientSet {V : Submodule ℝ (Fin N → ℝ)}
    (hV : (V : Set (Fin N → ℝ)) ⊆ posTangentConeAt m.ambientSet 0) :
    finrank ℝ V ≤ N - m.corners.card := by
  simpa using finrank_le_of_subset_posTangentConeAt (T := m.corners) (fun _ hz ↦ hz) hV

/-- The positive tangent cone at `0` of the ambient model contains a linear subspace of dimension
`N - #corners`, that of the vectors whose `corners` coordinates vanish. -/
theorem exists_subset_posTangentConeAt_ambientSet :
    ∃ V : Submodule ℝ (Fin N → ℝ), (V : Set (Fin N → ℝ)) ⊆ posTangentConeAt m.ambientSet 0 ∧
      finrank ℝ V = N - m.corners.card := by
  simpa using exists_subset_posTangentConeAt_finrank_eq (s := m.ambientSet) (T := m.corners)
    fun _ hz i hi ↦ (hz i hi).ge

/-- A linear subspace in the positive tangent cone at `0` of the divisor model has dimension at
most `N - #divisorCoords`, which is `N - (#corners + 2)` without `extra` and
`N - (#corners + 3)` with it. -/
theorem finrank_le_of_subset_posTangentConeAt_divisorSet {V : Submodule ℝ (Fin N → ℝ)}
    (hV : (V : Set (Fin N → ℝ)) ⊆ posTangentConeAt m.divisorSet 0) :
    finrank ℝ V ≤ N - m.divisorCoords.card := by
  refine (finrank_le_of_subset_posTangentConeAt (T := m.divisorCoords) ?_ hV).trans_eq (by simp)
  rintro z ⟨hz, h₁, h₂, hc⟩ i hi
  rcases mem_divisorCoords_iff.1 hi with hi | rfl | rfl | hi
  exacts [hz i hi, h₁.ge, h₂.ge, hc i hi]

/-- The positive tangent cone at `0` of the divisor model contains a linear subspace of dimension
`N - #divisorCoords`, that of the vectors whose `divisorCoords` coordinates vanish. -/
theorem exists_subset_posTangentConeAt_divisorSet :
    ∃ V : Submodule ℝ (Fin N → ℝ), (V : Set (Fin N → ℝ)) ⊆ posTangentConeAt m.divisorSet 0 ∧
      finrank ℝ V = N - m.divisorCoords.card := by
  suffices h : ∀ z : Fin N → ℝ, (∀ i ∈ m.divisorCoords, z i = 0) → z ∈ m.divisorSet by
    simpa using exists_subset_posTangentConeAt_finrank_eq h
  intro z hz
  simp only [mem_divisorCoords_iff] at hz
  exact ⟨fun i hi ↦ (hz i (.inl hi)).ge, hz _ (.inr (.inl rfl)), hz _ (.inr (.inr (.inl rfl))),
    fun c hc ↦ (hz c (.inr (.inr (.inr hc)))).ge⟩

end DivisorModel

end SymplecticGeometry.Floer

end
