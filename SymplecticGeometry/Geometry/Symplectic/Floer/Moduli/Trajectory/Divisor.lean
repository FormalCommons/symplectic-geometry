/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Combinatorics.PosetPolytope.Basic
public import TauCeti.Geometry.Manifold.Instances.AddCircle
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import SymplecticGeometry.Analysis.Calculus.TangentCone.Coordinate
import SymplecticGeometry.Analysis.Convex.OrderPolytope.Basic
import SymplecticGeometry.Data.Set.Image
import SymplecticGeometry.Topology.OpenPartialHomeomorph.Constructions
import TauCeti.Analysis.Calculus.TangentCone.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The local models of the divisors of Floer thickening data

A thickening datum of a Floer trajectory carries a divisor `D` of codimension two in
`M × S¹ × Δⁿ`, which near each of its points looks, in suitable coordinates on an open subset of
`ℝ^N`, like one of two models: `[0, ∞)^a × ℝ^(b + 2)` with the divisor `[0, ∞)^a × ℝ^b`, or
`[0, ∞)^a × ℝ^(b + 3)` with the divisor `[0, ∞)^(a + 1) × ℝ^b`. This file sets up these models;
they are pure analysis on `Fin N → ℝ`. It then defines the charts of `D` that are modelled on
them, the predicate that `D` has such a chart at each of its points, and the two boundaries of
`D` that the charts single out. A chart at `p` also gives a chart at each point of `D` in its
source, by translating it and keeping only the constraints of its model that are active there.

The charts live on `X = M × S¹ × ℝⁿ`, which contains `M × S¹ × Δⁿ` and has no boundary when
`I` has none, where `Δⁿ` is Tau Ceti's `orderPolytope (Fin n)`, which has no structure of a
manifold with corners in Mathlib or Tau Ceti. So the corners of `M × S¹ × Δⁿ` are seen only
through the models: a chart carries `M × S¹ × Δⁿ` onto the ambient set of its model.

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
so these numbers do not depend on the chart. The bounds, and the comparison
`card_le_of_mapsTo_posTangentConeAt` of two such sets, are those of
`SymplecticGeometry/Analysis/Calculus/TangentCone/Coordinate.lean`, which follow Tau Ceti's
`ModelWithCorners.depthAt_eq_natCard_of_range_eq` and
`ModelWithCorners.finrank_sub_depthAt_le_of_mapsTo`. The proofs of `card_corners_eq` and
`isSome_extra_eq` adapt Tau Ceti's `ModelWithCorners.depthAt_extend_eq_depth`, and its step
`ModelWithCorners.finrank_sub_depthAt_le_of_hasFDerivWithinAt`, from the range of a model with
corners to the model sets: they compare two charts through the transitions in both directions.
The transition between two charts at a point is an open partial homeomorphism that is
differentiable both ways, so its derivative at `0` is injective
(`OpenPartialHomeomorph.MDifferentiable.mfderiv_injective`), and by Tau Ceti's
`HasFDerivWithinAt.mapsTo_posTangentConeAt` it carries the cones of the sets of one model into
those of the other.

## Main definitions

* `SymplecticGeometry.Floer.DivisorModel`: the data of a local model.
* `SymplecticGeometry.Floer.DivisorModel.ambientSet`: the points whose `corners` coordinates are
  nonnegative.
* `SymplecticGeometry.Floer.DivisorModel.divisorSet`: the points of the ambient set whose
  `normal₁` and `normal₂` coordinates vanish and whose `extra` coordinate is nonnegative.
* `SymplecticGeometry.Floer.DivisorModel.divisorCoords`: the coordinates that are constrained on
  the divisor set, `corners`, `normal₁`, `normal₂` and `extra`.
* `SymplecticGeometry.Floer.simplexIncl`: the inclusion of `M × S¹ × Δⁿ` in `X`.
* `SymplecticGeometry.Floer.DivisorChart I D p`: a chart of `D` at `p`, that is a model together
  with a smooth diffeomorphism from an open subset of `X` onto an open subset of `ℝ^N`,
  `N = dim M + 1 + n`, sending `p` to `0`, `M × S¹ × Δⁿ` onto the ambient set and `D` onto the
  divisor set.
* `SymplecticGeometry.Floer.IsDivisorModel I D`: `D` has a chart at each of its points.
* `SymplecticGeometry.Floer.essBoundary I D`: the points of `D` with a chart whose model has an
  `extra` coordinate.
* `SymplecticGeometry.Floer.divisorBoundary I D`: the points of `D` with a chart whose model has
  an `extra` coordinate or a corner coordinate, the boundary of `D` as a manifold with corners.
* `SymplecticGeometry.Floer.DivisorModel.recenter` and
  `SymplecticGeometry.Floer.DivisorModel.recenterSet`: the model moved to a point `z`, which keeps
  the `corners` and `extra` coordinates that vanish at `z`, and the open set near `z` on which the
  coordinates of `corners` and `extra` that are positive at `z` stay positive.
* `SymplecticGeometry.Floer.DivisorChart.recenter`: the chart at `p'` obtained from a chart at `p`
  whose source contains `p' ∈ D`: with `z = c.chart (simplexIncl M n p')`, it restricts `c.chart`
  to the preimage of `c.model.recenterSet z`, translates it by `-z` and recentres the model at `z`.

## Main results

* `SymplecticGeometry.Floer.DivisorModel.finrank_le_of_subset_posTangentConeAt_ambientSet` and
  `SymplecticGeometry.Floer.DivisorModel.exists_subset_posTangentConeAt_ambientSet`: the largest
  linear subspace in the positive tangent cone at `0` of the ambient set has dimension
  `N - #corners`.
* `SymplecticGeometry.Floer.DivisorModel.finrank_le_of_subset_posTangentConeAt_divisorSet` and
  `SymplecticGeometry.Floer.DivisorModel.exists_subset_posTangentConeAt_divisorSet`: that of the
  divisor set has dimension `N - #divisorCoords`, where
  `#divisorCoords = #corners + 2 + #extra.toFinset` (`card_divisorCoords`).
* `SymplecticGeometry.Floer.DivisorModel.card_corners_le_of_mapsTo` and
  `SymplecticGeometry.Floer.DivisorModel.card_divisorCoords_le_of_mapsTo`: an injective linear
  map carrying the cone at `0` of a set of one model into that of the other compares their
  numbers of constrained coordinates. They rest on `nonneg_of_mem_divisorSet` and
  `mem_divisorSet_of_forall_eq_zero`, which place the divisor set between the subspace where the
  `divisorCoords` coordinates vanish and the quadrant where they are nonnegative.
* `SymplecticGeometry.Floer.DivisorChart.mdifferentiable`: a chart is differentiable both ways.
* `SymplecticGeometry.Floer.DivisorChart.mem`: a point at which `D` has a chart lies in `D`.
* `SymplecticGeometry.Floer.DivisorChart.card_corners_eq` and
  `SymplecticGeometry.Floer.DivisorChart.isSome_extra_eq`: two charts at one point have models
  with as many corner coordinates, and of the same kind.
* `SymplecticGeometry.Floer.DivisorModel.sub_mem_ambientSet_recenter_iff` and
  `SymplecticGeometry.Floer.DivisorModel.sub_mem_divisorSet_recenter_iff`: on `recenterSet z`, the
  sets of the model are the translates by `z` of those of the model recentred at `z`.
* `SymplecticGeometry.Floer.DivisorChart.recenter_model` and
  `SymplecticGeometry.Floer.DivisorChart.recenter_chart_apply`: the model and the map of a
  recentred chart.
* `SymplecticGeometry.Floer.essBoundary_subset_divisorBoundary` and
  `SymplecticGeometry.Floer.divisorBoundary_subset`.
* `SymplecticGeometry.Floer.isDivisorModel_halfLine` and
  `SymplecticGeometry.Floer.essBoundary_halfLine`: an example with charts of both kinds, the
  ray `[0, ∞) × {0}` of `ℝ³` times `S¹ × Δ⁰` (`SymplecticGeometry.Floer.halfLine`), whose
  essential boundary is the set of its points over `0` (`mem_essBoundary_halfLine` gives one
  inclusion; by `mem_essBoundary_halfLine_iff`, a point of the ray is in it exactly when
  its first coordinate is `0`). Its charts pair affine coordinates on `ℝ³` with the charts of
  Tau Ceti's atlas of `AddCircle (1 : ℝ)`; `halfLineDivisorChart` is the chart at a point, whose
  normal coordinates are `y₂` and `y₃`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for the divisors of the thickening data of Floer
  trajectories and their two local models.
-/

public section

open Set Module
open scoped Manifold ContDiff Topology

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
  (Iff.rfl)

/-- The ambient set is a neighbourhood of `0` if and only if the model has no corner
coordinates. -/
theorem ambientSet_mem_nhds_zero_iff : m.ambientSet ∈ 𝓝 0 ↔ m.corners = ∅ := by
  have he : m.ambientSet = (m.corners : Set (Fin N)).pi fun _ ↦ Ici 0 := by
    ext; simp [mem_ambientSet_iff]
  constructor
  · intro h
    rw [← mem_interior_iff_mem_nhds, he, interior_pi_set m.corners.finite_toSet] at h
    exact Finset.eq_empty_of_forall_notMem fun i hi ↦ by simpa using h i hi
  · intro h
    rw [he, h]
    simp

@[simp]
theorem mem_divisorSet_iff {z : Fin N → ℝ} :
    z ∈ m.divisorSet ↔
      z ∈ m.ambientSet ∧ z m.normal₁ = 0 ∧ z m.normal₂ = 0 ∧ ∀ c ∈ m.extra, 0 ≤ z c :=
  (Iff.rfl)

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

/-- The `divisorCoords` coordinates are nonnegative on the divisor set. -/
theorem nonneg_of_mem_divisorSet {z : Fin N → ℝ} (hz : z ∈ m.divisorSet) {i : Fin N}
    (hi : i ∈ m.divisorCoords) : 0 ≤ z i := by
  obtain ⟨hz, h₁, h₂, hc⟩ := mem_divisorSet_iff.1 hz
  rcases mem_divisorCoords_iff.1 hi with hi | rfl | rfl | hi
  exacts [mem_ambientSet_iff.1 hz i hi, h₁.ge, h₂.ge, hc i hi]

/-- A vector whose `divisorCoords` coordinates vanish lies in the divisor set. -/
theorem mem_divisorSet_of_forall_eq_zero {z : Fin N → ℝ} (hz : ∀ i ∈ m.divisorCoords, z i = 0) :
    z ∈ m.divisorSet := by
  simp only [mem_divisorCoords_iff] at hz
  exact mem_divisorSet_iff.2 ⟨mem_ambientSet_iff.2 fun i hi ↦ (hz i (.inl hi)).ge,
    hz _ (.inr (.inl rfl)), hz _ (.inr (.inr (.inl rfl))),
    fun c hc ↦ (hz c (.inr (.inr (.inr hc)))).ge⟩

/-- A linear subspace in the positive tangent cone at `0` of the divisor model has dimension at
most `N - #divisorCoords`, which is `N - (#corners + 2)` without `extra` and
`N - (#corners + 3)` with it. -/
theorem finrank_le_of_subset_posTangentConeAt_divisorSet {V : Submodule ℝ (Fin N → ℝ)}
    (hV : (V : Set (Fin N → ℝ)) ⊆ posTangentConeAt m.divisorSet 0) :
    finrank ℝ V ≤ N - m.divisorCoords.card := by
  simpa using finrank_le_of_subset_posTangentConeAt (T := m.divisorCoords)
    (fun _ hz _ hi ↦ m.nonneg_of_mem_divisorSet hz hi) hV

/-- The positive tangent cone at `0` of the divisor model contains a linear subspace of dimension
`N - #divisorCoords`, that of the vectors whose `divisorCoords` coordinates vanish. -/
theorem exists_subset_posTangentConeAt_divisorSet :
    ∃ V : Submodule ℝ (Fin N → ℝ), (V : Set (Fin N → ℝ)) ⊆ posTangentConeAt m.divisorSet 0 ∧
      finrank ℝ V = N - m.divisorCoords.card := by
  simpa using exists_subset_posTangentConeAt_finrank_eq fun _ ↦ m.mem_divisorSet_of_forall_eq_zero

variable {m}

/-- An injective linear map that carries the positive tangent cone at `0` of the ambient set of
`m` into that of `m'` shows that `m'` has at most as many corner coordinates as `m`. -/
theorem card_corners_le_of_mapsTo {m' : DivisorModel N} {L : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)}
    (hL : Function.Injective L)
    (h : MapsTo L (posTangentConeAt m.ambientSet 0) (posTangentConeAt m'.ambientSet 0)) :
    m'.corners.card ≤ m.corners.card :=
  card_le_of_mapsTo_posTangentConeAt (fun _ hz ↦ mem_ambientSet_iff.2 fun i hi ↦ (hz i hi).ge)
    (fun _ hz ↦ mem_ambientSet_iff.1 hz) hL h

/-- An injective linear map that carries the positive tangent cone at `0` of the divisor set of
`m` into that of `m'` shows that `m'` constrains at most as many coordinates on its divisor set as
`m`. -/
theorem card_divisorCoords_le_of_mapsTo {m' : DivisorModel N}
    {L : (Fin N → ℝ) →ₗ[ℝ] (Fin N → ℝ)} (hL : Function.Injective L)
    (h : MapsTo L (posTangentConeAt m.divisorSet 0) (posTangentConeAt m'.divisorSet 0)) :
    m'.divisorCoords.card ≤ m.divisorCoords.card :=
  card_le_of_mapsTo_posTangentConeAt (fun _ ↦ m.mem_divisorSet_of_forall_eq_zero)
    (fun _ hz _ hi ↦ m'.nonneg_of_mem_divisorSet hz hi) hL h

variable (m)

/-! ### Recentring a model at a point -/

/-- The model of a chart recentred at a point `z`: the `corners` coordinates
and the `extra` coordinate that vanish at `z`, with the same normal coordinates. -/
noncomputable def recenter (z : Fin N → ℝ) : DivisorModel N where
  corners := m.corners.filter (z · = 0)
  extra := m.extra.filter (z · = 0)
  normal₁ := m.normal₁
  normal₂ := m.normal₂
  normal₁_ne_normal₂ := m.normal₁_ne_normal₂
  normal₁_notMem_corners h := m.normal₁_notMem_corners (Finset.mem_filter.1 h).1
  normal₂_notMem_corners h := m.normal₂_notMem_corners (Finset.mem_filter.1 h).1
  extra_notMem_corners c hc h :=
    m.extra_notMem_corners c (Option.mem_filter_iff.1 hc).1 (Finset.mem_filter.1 h).1
  extra_ne_normal₁ c hc := m.extra_ne_normal₁ c (Option.mem_filter_iff.1 hc).1
  extra_ne_normal₂ c hc := m.extra_ne_normal₂ c (Option.mem_filter_iff.1 hc).1

@[simp]
theorem recenter_corners (z : Fin N → ℝ) :
    (m.recenter z).corners = m.corners.filter (z · = 0) :=
  (rfl)


@[simp]
theorem recenter_extra (z : Fin N → ℝ) : (m.recenter z).extra = m.extra.filter (z · = 0) :=
  (rfl)


@[simp]
theorem recenter_normal₁ (z : Fin N → ℝ) : (m.recenter z).normal₁ = m.normal₁ :=
  (rfl)


@[simp]
theorem recenter_normal₂ (z : Fin N → ℝ) : (m.recenter z).normal₂ = m.normal₂ :=
  (rfl)


/-- Recentring at `0` changes nothing: every coordinate vanishes there. -/
@[simp]
theorem recenter_zero : m.recenter 0 = m := by
  ext <;> simp

/-- The points at which the `corners` and `extra` coordinates that are positive at `z` are
positive. It is an open neighbourhood of `z`. On it, for `z` in the ambient model, the ambient
set of the model recentred at `z`, translated by `z`, is the ambient set of the model; for `z` in
the divisor model, the same holds of the divisor sets. -/
def recenterSet (z : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {y | ∀ i ∈ (m.corners ∪ m.extra.toFinset).filter (0 < z ·), 0 < y i}

variable {m}

@[simp]
theorem mem_recenterSet_iff {z y : Fin N → ℝ} :
    y ∈ m.recenterSet z ↔ ∀ i, i ∈ m.corners ∨ i ∈ m.extra → 0 < z i → 0 < y i := by
  simp [recenterSet]

variable (m)

theorem isOpen_recenterSet (z : Fin N → ℝ) : IsOpen (m.recenterSet z) := by
  simp only [recenterSet, ofPred_forall]
  exact isOpen_biInter_finset fun i _ ↦ isOpen_lt continuous_const (continuous_apply i)

theorem self_mem_recenterSet (z : Fin N → ℝ) : z ∈ m.recenterSet z :=
  mem_recenterSet_iff.2 fun _ _ h ↦ h

variable {m}

/-- Near a point `z` of the ambient model, the ambient model is the translate by `z` of the
ambient model recentred at `z`. -/
theorem sub_mem_ambientSet_recenter_iff {z y : Fin N → ℝ} (hz : z ∈ m.ambientSet)
    (hy : y ∈ m.recenterSet z) : y - z ∈ (m.recenter z).ambientSet ↔ y ∈ m.ambientSet := by
  simp only [mem_ambientSet_iff, recenter_corners, Finset.mem_filter, and_imp, Pi.sub_apply]
  refine ⟨fun h i hi ↦ ?_, fun h i hi hzi ↦ by simpa [hzi] using h i hi⟩
  rcases (hz i hi).eq_or_lt with hzi | hzi
  · simpa [← hzi] using h i hi hzi.symm
  · exact (mem_recenterSet_iff.1 hy i (.inl hi) hzi).le

/-- Near a point `z` of the divisor model, the divisor model is the translate by `z` of the
divisor model recentred at `z`. -/
theorem sub_mem_divisorSet_recenter_iff {z y : Fin N → ℝ} (hz : z ∈ m.divisorSet)
    (hy : y ∈ m.recenterSet z) : y - z ∈ (m.recenter z).divisorSet ↔ y ∈ m.divisorSet := by
  obtain ⟨hz, hz₁, hz₂, hzc⟩ := hz
  simp only [mem_divisorSet_iff (m := m.recenter z), sub_mem_ambientSet_recenter_iff hz hy,
    recenter_normal₁, recenter_normal₂, recenter_extra, Option.mem_filter_iff, decide_eq_true_eq,
    and_imp, Pi.sub_apply, hz₁, hz₂, sub_zero, mem_divisorSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h c hc ↦ ?_, fun h c hc hzc ↦ by simpa [hzc] using h c hc⟩
  rcases (hzc c hc).eq_or_lt with hzc' | hzc'
  · simpa [← hzc'] using h c hc hzc'.symm
  · exact (mem_recenterSet_iff.1 hy c (.inr hc) hzc').le

end DivisorModel

/-! ### Charts of a divisor -/

section Charts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (I : ModelWithCorners ℝ E E)
  {M : Type*} {n : ℕ}

variable (M n) in
/-- The inclusion of `M × S¹ × Δⁿ` in `M × S¹ × ℝⁿ`, where the simplex `Δⁿ` is the order
polytope of `Fin n`, the points `0 ≤ x₁ ≤ ⋯ ≤ xₙ ≤ 1` of `ℝⁿ`. -/
def simplexIncl :
    M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n) → M × AddCircle (1 : ℝ) × (Fin n → ℝ) :=
  Prod.map id (Prod.map id Subtype.val)

@[simp]
theorem simplexIncl_apply (p : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n)) :
    simplexIncl M n p = (p.1, p.2.1, (p.2.2 : Fin n → ℝ)) :=
  (rfl)

variable (M n) in
theorem simplexIncl_injective : Function.Injective (simplexIncl M n) :=
  Function.injective_id.prodMap (Function.injective_id.prodMap Subtype.val_injective)

variable (M n) in
theorem range_simplexIncl :
    range (simplexIncl M n) = univ ×ˢ univ ×ˢ TauCeti.orderPolytope (Fin n) := by
  rw [simplexIncl, range_prodMap, range_prodMap, range_id, range_id, Subtype.range_coe]

variable (M) in
/-- For `n = 0`, `Δ⁰` is all of `ℝ⁰`, so the inclusion of `M × S¹ × Δ⁰` in `X` is onto. -/
theorem range_simplexIncl_zero : range (simplexIncl M 0) = univ := by
  rw [range_simplexIncl, TauCeti.orderPolytope_eq_univ, univ_prod_univ, univ_prod_univ]

variable [TopologicalSpace M]

variable (M n) in
/-- `M × S¹ × Δⁿ` carries the topology induced from `M × S¹ × ℝⁿ`. -/
theorem isEmbedding_simplexIncl : Topology.IsEmbedding (simplexIncl M n) :=
  Topology.IsEmbedding.id.prodMap (Topology.IsEmbedding.id.prodMap .subtypeVal)

variable [ChartedSpace E M]

/-- A chart of a divisor `D ⊆ M × S¹ × Δⁿ` at a point `p`, where `M` is modelled on `E` through
`I`: a model `model` in `ℝ^N`, `N = dim E + 1 + n`, and a homeomorphism `chart` from an open
subset of `X = M × S¹ × ℝⁿ` onto an open subset of `ℝ^N` that is smooth in both directions,
sends `p` to `0`, and carries the points of `M × S¹ × Δⁿ` in its source onto those of the
ambient set of `model` in its target, and those of `D` onto those of the divisor set. -/
@[ext]
structure DivisorChart (D : Set (M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n)))
    (p : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n)) where
  /-- The local model of the chart. -/
  model : DivisorModel (finrank ℝ E + 1 + n)
  /-- The chart, from an open subset of `M × S¹ × ℝⁿ` to an open subset of `ℝ^N`. -/
  chart : OpenPartialHomeomorph (M × AddCircle (1 : ℝ) × (Fin n → ℝ))
    (Fin (finrank ℝ E + 1 + n) → ℝ)
  contMDiffOn_chart :
    ContMDiffOn (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) 𝓘(ℝ, Fin (finrank ℝ E + 1 + n) → ℝ) ∞
      chart chart.source
  contMDiffOn_chart_symm :
    ContMDiffOn 𝓘(ℝ, Fin (finrank ℝ E + 1 + n) → ℝ) (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ))) ∞
      chart.symm chart.target
  mem_source : simplexIncl M n p ∈ chart.source
  chart_apply : chart (simplexIncl M n p) = 0
  image_source_inter_range :
    chart '' (chart.source ∩ range (simplexIncl M n)) = chart.target ∩ model.ambientSet
  image_source_inter_image :
    chart '' (chart.source ∩ simplexIncl M n '' D) = chart.target ∩ model.divisorSet

variable {I}

/-- A point at which `D` has a chart lies in `D`: the chart sends it to `0`, which lies in the
divisor set. -/
theorem DivisorChart.mem {D : Set (M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n))}
    {p : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n)} (c : DivisorChart I D p) :
    p ∈ D := by
  have h0 : (0 : Fin (finrank ℝ E + 1 + n) → ℝ) ∈ c.chart.target ∩ c.model.divisorSet :=
    ⟨c.chart_apply ▸ c.chart.map_source c.mem_source, c.model.zero_mem_divisorSet⟩
  rw [← c.image_source_inter_image] at h0
  obtain ⟨_, ⟨hq, q, hqD, rfl⟩, hq0⟩ := h0
  rw [← c.chart_apply] at hq0
  rwa [← simplexIncl_injective M n (c.chart.injOn hq c.mem_source hq0)]

namespace DivisorChart

variable {D : Set (M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n))}
  {p p' : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n)}

theorem chart_apply_mem_ambientSet (c : DivisorChart I D p) {q}
    (hq : simplexIncl M n q ∈ c.chart.source) : c.chart (simplexIncl M n q) ∈ c.model.ambientSet :=
  (c.image_source_inter_range.le (mem_image_of_mem _ ⟨hq, mem_range_self q⟩)).2

theorem chart_apply_mem_divisorSet (c : DivisorChart I D p) {q} (hqD : q ∈ D)
    (hq : simplexIncl M n q ∈ c.chart.source) : c.chart (simplexIncl M n q) ∈ c.model.divisorSet :=
  (c.image_source_inter_image.le (mem_image_of_mem _ ⟨hq, mem_image_of_mem _ hqD⟩)).2

/-- A chart `c` of `D` at `p` gives a chart of `D` at each point `p'` of `D` in its source. With
`z = c.chart (simplexIncl M n p')`, its map is `c.chart` restricted to the points at which the
`corners` and `extra` coordinates that are positive at `z` stay positive, then translated by
`-z`; its model is `c.model` recentred at `z`, which keeps the `corners` coordinates that vanish
at `z`, and the `extra` coordinate if it vanishes there. -/
noncomputable def recenter (c : DivisorChart I D p) (hp' : p' ∈ D)
    (h : simplexIncl M n p' ∈ c.chart.source) : DivisorChart I D p' where
  model := c.model.recenter (c.chart (simplexIncl M n p'))
  chart := (c.chart.symm.restrOpen _ (c.model.isOpen_recenterSet
    (c.chart (simplexIncl M n p')))).symm.transHomeomorph
      (Homeomorph.subRight (c.chart (simplexIncl M n p')))
  contMDiffOn_chart := by
    rw [OpenPartialHomeomorph.symm_restrOpen_symm_transHomeomorph_source,
      OpenPartialHomeomorph.transHomeomorph_apply,
      OpenPartialHomeomorph.coe_restrOpen_symm, OpenPartialHomeomorph.symm_symm,
      Homeomorph.coe_subRight]
    exact (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn
      (c.contMDiffOn_chart.mono inter_subset_left)
  contMDiffOn_chart_symm := by
    rw [OpenPartialHomeomorph.symm_restrOpen_symm_transHomeomorph_target,
      OpenPartialHomeomorph.transHomeomorph_symm_apply,
      OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.coe_restrOpen]
    refine c.contMDiffOn_chart_symm.comp
      (contDiff_id.add contDiff_const).contMDiff.contMDiffOn ?_
    rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
    simpa using hy
  mem_source := ⟨h, c.model.self_mem_recenterSet _⟩
  chart_apply := sub_self _
  image_source_inter_range := by
    rw [OpenPartialHomeomorph.image_symm_restrOpen_symm_transHomeomorph_source_inter,
      OpenPartialHomeomorph.symm_restrOpen_symm_transHomeomorph_target,
      Homeomorph.coe_subRight, c.image_source_inter_range]
    exact image_inter_inter_eq_image_inter_inter fun _ hy ↦
      DivisorModel.sub_mem_ambientSet_recenter_iff (c.chart_apply_mem_ambientSet h) hy
  image_source_inter_image := by
    rw [OpenPartialHomeomorph.image_symm_restrOpen_symm_transHomeomorph_source_inter,
      OpenPartialHomeomorph.symm_restrOpen_symm_transHomeomorph_target,
      Homeomorph.coe_subRight, c.image_source_inter_image]
    exact image_inter_inter_eq_image_inter_inter fun _ hy ↦
      DivisorModel.sub_mem_divisorSet_recenter_iff (c.chart_apply_mem_divisorSet hp' h) hy

variable (c : DivisorChart I D p) (hp' : p' ∈ D) (h : simplexIncl M n p' ∈ c.chart.source)

/-- The model of the recentred chart is the model recentred at `c.chart (simplexIncl M n p')`. -/
@[simp]
theorem recenter_model :
    (c.recenter hp' h).model = c.model.recenter (c.chart (simplexIncl M n p')) :=
  (rfl)

/-- The recentred chart is the chart translated by `-c.chart (simplexIncl M n p')`. -/
@[simp]
theorem recenter_chart_apply (x : M × AddCircle (1 : ℝ) × (Fin n → ℝ)) :
    (c.recenter hp' h).chart x = c.chart x - c.chart (simplexIncl M n p') :=
  (rfl)

@[simp]
theorem recenter_chart_symm_apply (y : Fin (finrank ℝ E + 1 + n) → ℝ) :
    (c.recenter hp' h).chart.symm y = c.chart.symm (y + c.chart (simplexIncl M n p')) :=
  (rfl)

theorem recenter_chart_source :
    (c.recenter hp' h).chart.source =
      c.chart.source ∩ c.chart ⁻¹' c.model.recenterSet (c.chart (simplexIncl M n p')) :=
  OpenPartialHomeomorph.symm_restrOpen_symm_transHomeomorph_source ..

theorem recenter_chart_target :
    (c.recenter hp' h).chart.target =
      (· - c.chart (simplexIncl M n p')) ''
        (c.chart.target ∩ c.model.recenterSet (c.chart (simplexIncl M n p'))) :=
  OpenPartialHomeomorph.symm_restrOpen_symm_transHomeomorph_target ..

/-! ### Two charts at one point have models of the same kind -/

/-- A chart at `p` sends `0` back to `p`. -/
theorem chart_symm_zero (c : DivisorChart I D p) : c.chart.symm 0 = simplexIncl M n p := by
  rw [← c.chart_apply, c.chart.left_inv c.mem_source]

/-- A chart is differentiable in both directions on its source and target. -/
theorem mdifferentiable (c : DivisorChart I D p) :
    c.chart.MDifferentiable (I.prod (𝓘(ℝ).prod 𝓘(ℝ, Fin n → ℝ)))
      𝓘(ℝ, Fin (finrank ℝ E + 1 + n) → ℝ) :=
  ⟨c.contMDiffOn_chart.mdifferentiableOn (by simp),
    c.contMDiffOn_chart_symm.mdifferentiableOn (by simp)⟩

/-- The transition `c.chart.symm ≫ₕ c'.chart` between two charts at `p` is defined at `0`. -/
private theorem zero_mem_transition_source (c c' : DivisorChart I D p) :
    0 ∈ (c.chart.symm ≫ₕ c'.chart).source := by
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
    mem_preimage, chart_symm_zero]
  exact ⟨c.chart_apply ▸ c.chart.map_source c.mem_source, c'.mem_source⟩

private theorem transition_zero (c c' : DivisorChart I D p) :
    (c.chart.symm ≫ₕ c'.chart) 0 = 0 := by
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, chart_symm_zero,
    c'.chart_apply]

/-- The transition between two charts at `p` has a derivative at `0`. -/
theorem hasFDerivAt_transition (c c' : DivisorChart I D p) :
    HasFDerivAt (c.chart.symm ≫ₕ c'.chart) (fderiv ℝ (c.chart.symm ≫ₕ c'.chart) 0) 0 :=
  (mdifferentiableAt_iff_differentiableAt.1
    ((c.mdifferentiable.symm.trans c'.mdifferentiable).mdifferentiableAt
      (zero_mem_transition_source c c'))).hasFDerivAt

/-- The derivative at `0` of the transition between two charts at `p` is injective. -/
private theorem injective_fderiv_transition (c c' : DivisorChart I D p) :
    Function.Injective (fderiv ℝ (c.chart.symm ≫ₕ c'.chart) 0) := by
  have h := (c.mdifferentiable.symm.trans c'.mdifferentiable).mfderiv_injective
    (zero_mem_transition_source c c')
  rwa [mfderiv_eq_fderiv'] at h

/-- The derivative at `0` of the transition between two charts at `p` carries the positive
tangent cone at `0` of a model set of the first chart into that of the corresponding set of the
second, where the two model sets are the images of the same set `A`. -/
theorem mapsTo_fderiv_transition (c c' : DivisorChart I D p)
    {A : Set (M × AddCircle (1 : ℝ) × (Fin n → ℝ))} {S S' : Set (Fin (finrank ℝ E + 1 + n) → ℝ)}
    (hS : c.chart '' (c.chart.source ∩ A) = c.chart.target ∩ S)
    (hS' : c'.chart '' (c'.chart.source ∩ A) = c'.chart.target ∩ S') :
    MapsTo (fderiv ℝ (c.chart.symm ≫ₕ c'.chart) 0) (posTangentConeAt S 0)
      (posTangentConeAt S' 0) := by
  intro v hv
  rw [posTangentConeAt, ← tangentConeAt_inter_nhds
    ((c.chart.symm ≫ₕ c'.chart).open_source.mem_nhds (zero_mem_transition_source c c'))] at hv
  have h := (hasFDerivAt_transition c c').hasFDerivWithinAt.mapsTo_posTangentConeAt hv
  rw [transition_zero] at h
  refine posTangentConeAt_mono (image_subset_iff.2 ?_) h
  rintro y ⟨hyS, hy⟩
  rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source, mem_inter_iff,
    mem_preimage] at hy
  obtain ⟨hy, hy'⟩ := hy
  obtain ⟨x, ⟨hx, hxA⟩, rfl⟩ := hS.ge ⟨hy, hyS⟩
  rw [c.chart.left_inv hx] at hy'
  rw [mem_preimage, OpenPartialHomeomorph.coe_trans, Function.comp_apply, c.chart.left_inv hx]
  exact (hS'.le (mem_image_of_mem _ ⟨hy', hxA⟩)).2

/-- Two charts at the same point have models with the same number of corner coordinates. -/
theorem card_corners_eq (c c' : DivisorChart I D p) :
    c.model.corners.card = c'.model.corners.card :=
  le_antisymm
    (DivisorModel.card_corners_le_of_mapsTo (L := fderiv ℝ (c'.chart.symm ≫ₕ c.chart) 0)
      (injective_fderiv_transition c' c)
      (mapsTo_fderiv_transition c' c c'.image_source_inter_range c.image_source_inter_range))
    (DivisorModel.card_corners_le_of_mapsTo (L := fderiv ℝ (c.chart.symm ≫ₕ c'.chart) 0)
      (injective_fderiv_transition c c')
      (mapsTo_fderiv_transition c c' c.image_source_inter_range c'.image_source_inter_range))

/-- Two charts at the same point have models of the same kind: both have an `extra` coordinate,
or neither has. -/
theorem isSome_extra_eq (c c' : DivisorChart I D p) :
    c.model.extra.isSome = c'.model.extra.isSome := by
  have h : c.model.divisorCoords.card = c'.model.divisorCoords.card :=
    le_antisymm
      (DivisorModel.card_divisorCoords_le_of_mapsTo (L := fderiv ℝ (c'.chart.symm ≫ₕ c.chart) 0)
        (injective_fderiv_transition c' c)
        (mapsTo_fderiv_transition c' c c'.image_source_inter_image c.image_source_inter_image))
      (DivisorModel.card_divisorCoords_le_of_mapsTo (L := fderiv ℝ (c.chart.symm ≫ₕ c'.chart) 0)
        (injective_fderiv_transition c c')
        (mapsTo_fderiv_transition c c' c.image_source_inter_image c'.image_source_inter_image))
  rw [DivisorModel.card_divisorCoords, DivisorModel.card_divisorCoords, card_corners_eq c c',
    Nat.add_left_cancel_iff] at h
  cases hc : c.model.extra <;> cases hc' : c'.model.extra <;> simp_all

end DivisorChart

variable (I)

/-- A divisor `D ⊆ M × S¹ × Δⁿ` is locally modelled on the two divisor models if it has a chart
at each of its points. -/
def IsDivisorModel (D : Set (M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n))) : Prop :=
  ∀ p ∈ D, Nonempty (DivisorChart I D p)

/-- The essential boundary of a divisor `D ⊆ M × S¹ × Δⁿ`: the points of `D` with a chart whose
model has an `extra` coordinate, that is a chart of the second kind. -/
def essBoundary (D : Set (M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n))) :
    Set (M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n)) :=
  {p | ∃ c : DivisorChart I D p, c.model.extra.isSome}

/-- The boundary of a divisor `D ⊆ M × S¹ × Δⁿ` as a manifold with corners: the points of `D` with
a chart whose model has an `extra` coordinate or a corner coordinate. -/
def divisorBoundary (D : Set (M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n))) :
    Set (M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n)) :=
  {p | ∃ c : DivisorChart I D p, c.model.extra.isSome ∨ c.model.corners.Nonempty}

variable {I} {D : Set (M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n))}
  {p : M × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin n)}

theorem isDivisorModel_iff : IsDivisorModel I D ↔ ∀ p ∈ D, Nonempty (DivisorChart I D p) :=
  (Iff.rfl)

theorem mem_essBoundary_iff :
    p ∈ essBoundary I D ↔ ∃ c : DivisorChart I D p, c.model.extra.isSome :=
  (Iff.rfl)

theorem mem_divisorBoundary_iff :
    p ∈ divisorBoundary I D ↔
      ∃ c : DivisorChart I D p, c.model.extra.isSome ∨ c.model.corners.Nonempty :=
  (Iff.rfl)

variable (I D)

theorem divisorBoundary_subset : divisorBoundary I D ⊆ D :=
  fun _ ⟨c, _⟩ ↦ c.mem

theorem essBoundary_subset_divisorBoundary : essBoundary I D ⊆ divisorBoundary I D :=
  fun _ ⟨c, hc⟩ ↦ ⟨c, .inl hc⟩

theorem essBoundary_subset : essBoundary I D ⊆ D :=
  (essBoundary_subset_divisorBoundary I D).trans (divisorBoundary_subset I D)

/-- The empty divisor is locally modelled on the divisor models, vacuously. -/
theorem isDivisorModel_empty : IsDivisorModel I (∅ : Set (M × AddCircle (1 : ℝ) ×
    TauCeti.orderPolytope (Fin n))) :=
  fun _ h ↦ h.elim

@[simp]
theorem essBoundary_empty : essBoundary I (∅ : Set (M × AddCircle (1 : ℝ) ×
    TauCeti.orderPolytope (Fin n))) = ∅ :=
  subset_empty_iff.1 (essBoundary_subset I ∅)

@[simp]
theorem divisorBoundary_empty : divisorBoundary I (∅ : Set (M × AddCircle (1 : ℝ) ×
    TauCeti.orderPolytope (Fin n))) = ∅ :=
  subset_empty_iff.1 (divisorBoundary_subset I ∅)

end Charts

/-! ### Example: a ray times the circle in `ℝ³ × S¹`

For `M = ℝ³` and `n = 0`, the divisor `[0, ∞) × {0} × S¹` is locally modelled on the divisor
models. At a point with positive first coordinate its chart is of the first kind; at a point with
first coordinate `0` it is of the second kind, with the first coordinate as `extra`. The charts are
`(y, φ) ↦ (y - x, c (φ) - c (θ))` at `(x, θ)`, for the chart `c` of the circle at `θ`, restricted
to `y₁ > 0` when `x₁ > 0`. -/

section HalfLine

private theorem finrank_halfLine : finrank ℝ (ℝ × ℝ × ℝ) + 1 + 0 = 4 := by
  simp

/-- The `i`-th coordinate of `ℝ^N`, `N = dim ℝ³ + 1 + 0 = 4`. -/
private noncomputable def halfLineIdx (i : Fin 4) : Fin (finrank ℝ (ℝ × ℝ × ℝ) + 1 + 0) :=
  Fin.cast finrank_halfLine.symm i

private theorem halfLineIdx_ne {i j : Fin 4} (h : i ≠ j) : halfLineIdx i ≠ halfLineIdx j := by
  simpa [halfLineIdx, Fin.ext_iff] using h

/-- The linear coordinates `(y₁, y₂, y₃, t)` of `ℝ³ × ℝ × ℝ⁰` as a point of `ℝ^N`. -/
private noncomputable def halfLineCoords :
    ((ℝ × ℝ × ℝ) × ℝ × (Fin 0 → ℝ)) ≃L[ℝ] (Fin (finrank ℝ (ℝ × ℝ × ℝ) + 1 + 0) → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v i ↦ ![v.1.1, v.1.2.1, v.1.2.2, v.2.1] (Fin.cast finrank_halfLine i)
      invFun := fun z ↦
        ((z (halfLineIdx 0), z (halfLineIdx 1), z (halfLineIdx 2)), z (halfLineIdx 3), 0)
      map_add' := fun v w ↦ by
        ext i; obtain ⟨j, rfl⟩ := (finCongr finrank_halfLine.symm).surjective i
        fin_cases j <;> rfl
      map_smul' := fun c v ↦ by
        ext i; obtain ⟨j, rfl⟩ := (finCongr finrank_halfLine.symm).surjective i
        fin_cases j <;> rfl
      left_inv := fun v ↦ by
        ext <;> try rfl
        exact Fin.elim0 ‹_›
      right_inv := fun z ↦ by
        ext i; obtain ⟨j, rfl⟩ := (finCongr finrank_halfLine.symm).surjective i
        fin_cases j <;> rfl }

/-- The points of `ℝ³` with positive first coordinate if `x` has one, and all of `ℝ³` if not. -/
private def halfLineSrc (x : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) :=
  {y | 0 < x.1 → 0 < y.1}

private theorem isOpen_halfLineSrc (x : ℝ × ℝ × ℝ) : IsOpen (halfLineSrc x) := by
  by_cases hx : 0 < x.1
  · simpa [halfLineSrc, hx] using isOpen_lt continuous_const continuous_fst
  · simp [halfLineSrc, hx]

/-- The product of the identity of `halfLineSrc x`, the chart of the circle at `θ` and the
identity of `ℝ⁰`. -/
private noncomputable def halfLineProdChart (x : ℝ × ℝ × ℝ) (θ : AddCircle (1 : ℝ)) :
    OpenPartialHomeomorph ((ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × (Fin 0 → ℝ))
      ((ℝ × ℝ × ℝ) × ℝ × (Fin 0 → ℝ)) :=
  (OpenPartialHomeomorph.ofSet (halfLineSrc x) (isOpen_halfLineSrc x)).prod
    ((chartAt ℝ θ).prod (OpenPartialHomeomorph.refl _))

/-- The chart of the example at `(x, θ)`: `halfLineProdChart x θ` followed by `halfLineCoords`,
translated so that `(x, θ)` goes to `0`. -/
private noncomputable def halfLineChart (x : ℝ × ℝ × ℝ) (θ : AddCircle (1 : ℝ)) :
    OpenPartialHomeomorph ((ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × (Fin 0 → ℝ))
      (Fin (finrank ℝ (ℝ × ℝ × ℝ) + 1 + 0) → ℝ) :=
  (halfLineProdChart x θ).transHomeomorph
    (halfLineCoords.toHomeomorph.trans (Homeomorph.subRight (halfLineCoords (x, chartAt ℝ θ θ, 0))))

private theorem halfLineChart_source (x : ℝ × ℝ × ℝ) (θ : AddCircle (1 : ℝ)) :
    (halfLineChart x θ).source = halfLineSrc x ×ˢ (chartAt ℝ θ).source ×ˢ univ :=
  (rfl)

private theorem halfLineChart_apply (x : ℝ × ℝ × ℝ) (θ : AddCircle (1 : ℝ))
    (q : (ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × (Fin 0 → ℝ)) (i : Fin 4) :
    halfLineChart x θ q (halfLineIdx i) =
      ![q.1.1, q.1.2.1, q.1.2.2, chartAt ℝ θ q.2.1] i - ![x.1, x.2.1, x.2.2, chartAt ℝ θ θ] i :=
  (rfl)

private theorem contMDiffOn_halfLineProdChart (x : ℝ × ℝ × ℝ) (θ : AddCircle (1 : ℝ)) :
    ContMDiffOn (𝓘(ℝ, ℝ × ℝ × ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ, Fin 0 → ℝ)))
      𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ × (Fin 0 → ℝ)) ∞ (halfLineProdChart x θ)
      (halfLineProdChart x θ).source := by
  rw [modelWithCornersSelf_prod (E := ℝ × ℝ × ℝ) (F := ℝ × (Fin 0 → ℝ)),
    ← chartedSpaceSelf_prod (H := ℝ × ℝ × ℝ) (H' := ℝ × (Fin 0 → ℝ))]
  have h : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, Fin 0 → ℝ)) 𝓘(ℝ, ℝ × (Fin 0 → ℝ)) ∞
      ((chartAt ℝ θ).prod (OpenPartialHomeomorph.refl (Fin 0 → ℝ)))
      ((chartAt ℝ θ).prod (OpenPartialHomeomorph.refl (Fin 0 → ℝ))).source := by
    rw [modelWithCornersSelf_prod (E := ℝ) (F := Fin 0 → ℝ),
      ← chartedSpaceSelf_prod (H := ℝ) (H' := Fin 0 → ℝ)]
    exact contMDiffOn_chart.prodMap contMDiffOn_id
  exact contMDiffOn_id.prodMap h

private theorem contMDiffOn_halfLineProdChart_symm (x : ℝ × ℝ × ℝ) (θ : AddCircle (1 : ℝ)) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ × ℝ) × ℝ × (Fin 0 → ℝ))
      (𝓘(ℝ, ℝ × ℝ × ℝ).prod (𝓘(ℝ).prod 𝓘(ℝ, Fin 0 → ℝ))) ∞ (halfLineProdChart x θ).symm
      (halfLineProdChart x θ).target := by
  rw [modelWithCornersSelf_prod (E := ℝ × ℝ × ℝ) (F := ℝ × (Fin 0 → ℝ)),
    ← chartedSpaceSelf_prod (H := ℝ × ℝ × ℝ) (H' := ℝ × (Fin 0 → ℝ))]
  have h : ContMDiffOn 𝓘(ℝ, ℝ × (Fin 0 → ℝ)) (𝓘(ℝ).prod 𝓘(ℝ, Fin 0 → ℝ)) ∞
      ((chartAt ℝ θ).prod (OpenPartialHomeomorph.refl (Fin 0 → ℝ))).symm
      ((chartAt ℝ θ).prod (OpenPartialHomeomorph.refl (Fin 0 → ℝ))).target := by
    rw [modelWithCornersSelf_prod (E := ℝ) (F := Fin 0 → ℝ),
      ← chartedSpaceSelf_prod (H := ℝ) (H' := Fin 0 → ℝ)]
    exact contMDiffOn_chart_symm.prodMap contMDiffOn_id
  exact contMDiffOn_id.prodMap h

/-- The model of the chart at a point with first coordinate `x₁`: no corners, the normal
coordinates `y₂` and `y₃`, and `y₁` as `extra` if `x₁ ≤ 0`. -/
private noncomputable def halfLineModel (x : ℝ × ℝ × ℝ) :
    DivisorModel (finrank ℝ (ℝ × ℝ × ℝ) + 1 + 0) where
  corners := ∅
  extra := if 0 < x.1 then none else some (halfLineIdx 0)
  normal₁ := halfLineIdx 1
  normal₂ := halfLineIdx 2
  normal₁_ne_normal₂ := halfLineIdx_ne (by decide)
  normal₁_notMem_corners := Finset.notMem_empty _
  normal₂_notMem_corners := Finset.notMem_empty _
  extra_notMem_corners _ _ := Finset.notMem_empty _
  extra_ne_normal₁ c hc := by
    split_ifs at hc
    · simp at hc
    · cases hc; exact halfLineIdx_ne (by decide)
  extra_ne_normal₂ c hc := by
    split_ifs at hc
    · simp at hc
    · cases hc; exact halfLineIdx_ne (by decide)

/-- The divisor of the example: the ray `[0, ∞) × {0}` of `ℝ³`, times the circle and the
simplex `Δ⁰`. -/
def halfLine : Set ((ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin 0)) :=
  {p | p.1.2 = 0 ∧ 0 ≤ p.1.1}

@[simp]
theorem mem_halfLine_iff {p : (ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin 0)} :
    p ∈ halfLine ↔ p.1.2 = 0 ∧ 0 ≤ p.1.1 :=
  Iff.rfl

/-- Seen in `ℝ³ × S¹ × ℝ⁰`, the divisor `halfLine` is the set of points `((y₁, y₂, y₃), φ, v)`
with `y₂ = y₃ = 0` and `y₁ ≥ 0`. -/
theorem image_simplexIncl_halfLine :
    simplexIncl (ℝ × ℝ × ℝ) 0 '' halfLine = {q | q.1.2 = 0 ∧ 0 ≤ q.1.1} := by
  ext ⟨y, φ, v⟩
  constructor
  · rintro ⟨p, hp, h⟩
    rw [← h]
    exact mem_halfLine_iff.1 hp
  · intro hq
    exact ⟨(y, φ, ⟨v, (TauCeti.orderPolytope_eq_univ (P := Fin 0)) ▸ mem_univ v⟩),
      mem_halfLine_iff.2 hq, rfl⟩

/-- The chart of the example at a point `p = (x, θ)` of the ray `[0, ∞) × {0}` of `ℝ³` times
`S¹ × Δ⁰`: `(y, φ) ↦ (y - x, c (φ) - c (θ))` in the coordinates `(y₁, y₂, y₃, t)`, for the chart
`c` of the circle at `θ`, on the points `(y, φ)` with `φ` in the source of `c` and, if `x₁ > 0`,
with `y₁ > 0`. -/
noncomputable def halfLineDivisorChart
    (p : (ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin 0))
    (hp : p ∈ halfLine) :
    DivisorChart 𝓘(ℝ, ℝ × ℝ × ℝ) halfLine p where
  model := halfLineModel p.1
  chart := halfLineChart p.1 p.2.1
  contMDiffOn_chart :=
    ((halfLineCoords.contDiff.sub contDiff_const).contMDiff (n := ∞)).comp_contMDiffOn
      (contMDiffOn_halfLineProdChart p.1 p.2.1)
  contMDiffOn_chart_symm :=
    (contMDiffOn_halfLineProdChart_symm p.1 p.2.1).comp
      ((halfLineCoords.symm.contDiff.comp (contDiff_id.add contDiff_const)).contMDiff
        (n := ∞)).contMDiffOn
      fun _ h ↦ h
  mem_source := by simp [halfLineChart_source, halfLineSrc]
  chart_apply := by
    ext i
    obtain ⟨j, rfl⟩ := (finCongr finrank_halfLine.symm).surjective i
    exact (halfLineChart_apply _ _ _ j).trans (sub_self _)
  image_source_inter_range := by
    rw [range_simplexIncl_zero, inter_univ,
      (halfLineChart _ _).image_source_eq_target]
    simp [halfLineModel, DivisorModel.ambientSet]
  image_source_inter_image := by
    rw [image_simplexIncl_halfLine]
    refine OpenPartialHomeomorph.IsImage.image_eq fun q hq ↦ ?_
    obtain ⟨hp₂, hp₁⟩ := mem_halfLine_iff.1 hp
    rw [halfLineChart_source] at hq
    have hq₁ : 0 < p.1.1 → 0 < q.1.1 := hq.1
    have h₁ := halfLineChart_apply p.1 p.2.1 q 0
    have h₂ := halfLineChart_apply p.1 p.2.1 q 1
    have h₃ := halfLineChart_apply p.1 p.2.1 q 2
    simp only [hp₂, Prod.fst_zero, Prod.snd_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_zero] at h₁ h₂ h₃
    simp only [DivisorModel.mem_divisorSet_iff, DivisorModel.mem_ambientSet_iff, halfLineModel,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and, mem_ofPred_eq,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, h₂, h₃]
    split_ifs with hx
    · simp [(hq₁ hx).le]
    · simp [h₁, le_antisymm (not_lt.1 hx) hp₁, and_assoc]

private theorem halfLineDivisorChart_chart
    (p : (ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin 0))
    (hp : p ∈ halfLine) : (halfLineDivisorChart p hp).chart = halfLineChart p.1 p.2.1 :=
  (rfl)

private theorem halfLineDivisorChart_model
    (p : (ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin 0))
    (hp : p ∈ halfLine) : (halfLineDivisorChart p hp).model = halfLineModel p.1 :=
  (rfl)

/-- The source of `halfLineDivisorChart p`. -/
theorem halfLineDivisorChart_chart_source
    (p : (ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin 0))
    (hp : p ∈ halfLine) :
    (halfLineDivisorChart p hp).chart.source =
      {y : ℝ × ℝ × ℝ | 0 < p.1.1 → 0 < y.1} ×ˢ (chartAt ℝ p.2.1).source ×ˢ univ :=
  (rfl)

/-- The first normal coordinate of `halfLineDivisorChart p` is `y₂`. -/
theorem halfLineDivisorChart_chart_apply_normal₁
    (p : (ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin 0))
    (hp : p ∈ halfLine) (q : (ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × (Fin 0 → ℝ)) :
    (halfLineDivisorChart p hp).chart q (halfLineDivisorChart p hp).model.normal₁ = q.1.2.1 := by
  have h : (halfLineModel p.1).normal₁ = halfLineIdx 1 := rfl
  rw [halfLineDivisorChart_chart, halfLineDivisorChart_model, h]
  simpa [(mem_halfLine_iff.1 hp).1] using halfLineChart_apply p.1 p.2.1 q 1

/-- The second normal coordinate of `halfLineDivisorChart p` is `y₃`. -/
theorem halfLineDivisorChart_chart_apply_normal₂
    (p : (ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin 0))
    (hp : p ∈ halfLine) (q : (ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × (Fin 0 → ℝ)) :
    (halfLineDivisorChart p hp).chart q (halfLineDivisorChart p hp).model.normal₂ = q.1.2.2 := by
  have h : (halfLineModel p.1).normal₂ = halfLineIdx 2 := rfl
  rw [halfLineDivisorChart_chart, halfLineDivisorChart_model, h]
  simpa [(mem_halfLine_iff.1 hp).1] using halfLineChart_apply p.1 p.2.1 q 2

/-- The ray `[0, ∞) × {0}` of `ℝ³`, times the circle and the simplex `Δ⁰`, is locally modelled on
the divisor models. -/
theorem isDivisorModel_halfLine : IsDivisorModel 𝓘(ℝ, ℝ × ℝ × ℝ) halfLine :=
  fun p hp ↦ ⟨halfLineDivisorChart p hp⟩

/-- The points of `{0} × S¹ × Δ⁰` lie in the essential boundary of the ray `[0, ∞) × {0}` of `ℝ³`
times `S¹ × Δ⁰`. -/
theorem mem_essBoundary_halfLine
    {p : (ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin 0)} (hp : p.1 = 0) :
    p ∈ essBoundary 𝓘(ℝ, ℝ × ℝ × ℝ) halfLine :=
  ⟨halfLineDivisorChart p (by simp [hp]), by simp [halfLineDivisorChart, halfLineModel, hp]⟩

/-- The essential boundary of the ray `[0, ∞) × {0}` of `ℝ³` times `S¹ × Δ⁰` is `{0} × S¹ × Δ⁰`.
So the ray has points of both kinds: at a point with positive first coordinate, every chart is of
the first kind, as the chart of the example there is. -/
theorem essBoundary_halfLine :
    essBoundary 𝓘(ℝ, ℝ × ℝ × ℝ) halfLine = {p | p.1 = 0} := by
  refine Subset.antisymm (fun p ⟨c, hc⟩ ↦ ?_) fun p hp ↦ mem_essBoundary_halfLine hp
  obtain ⟨hp₂, hp₁⟩ := mem_halfLine_iff.1 c.mem
  rcases hp₁.eq_or_lt with h | h
  · exact Prod.ext h.symm hp₂
  · have := c.isSome_extra_eq (halfLineDivisorChart p c.mem)
    simp [halfLineDivisorChart, halfLineModel, h, hc] at this

/-- A point of the ray `[0, ∞) × {0}` of `ℝ³` times `S¹ × Δ⁰` lies in its essential boundary
exactly when its first coordinate is `0`. -/
theorem mem_essBoundary_halfLine_iff
    {q : (ℝ × ℝ × ℝ) × AddCircle (1 : ℝ) × TauCeti.orderPolytope (Fin 0)} (hq : q ∈ halfLine) :
    q ∈ essBoundary 𝓘(ℝ, ℝ × ℝ × ℝ) halfLine ↔ q.1.1 = 0 := by
  obtain ⟨h2, -⟩ := mem_halfLine_iff.1 hq
  rw [essBoundary_halfLine, mem_ofPred_eq, Prod.ext_iff]
  simp [h2]

end HalfLine

end SymplecticGeometry.Floer

end
