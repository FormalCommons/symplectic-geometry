/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Interior.Connected
public import TauCeti.Geometry.Manifold.Boundary.Interior
import SymplecticGeometry.Topology.Homeomorph.SubtypeUniv
import TauCeti.Geometry.Manifold.Boundary.Basic

/-!
# The interior of a manifold with boundary

For a `C¹` manifold `M` with boundary or corners, modelled by `I`, Mathlib shows that the
interior `I.interior M` is open, and Tau Ceti that it is dense (`ModelWithCorners.dense_interior`)
and preconnected when `M` is (`ModelWithCorners.isPreconnected_interior`). This file makes it an
open submanifold `I.interiorOpens M` without boundary, and shows that it is connected when `M` is.

It also extends Tau Ceti's `OpenPartialHomeomorph.isOpen_extend_target_of_mem_atlas` from the
atlas to the maximal atlas, following its proof, with Tau Ceti's
`TauCeti.ModelWithCorners.isInteriorPoint_iff_mem_interior_range` to read interior points in a
chart of the maximal atlas.

## Main definitions and results

* `OpenPartialHomeomorph.isOpen_extend_target_of_mem_maximalAtlas`: in a manifold without
  boundary, every chart of the maximal atlas has an open extended target.
* `ModelWithCorners.isHomeomorph_subtypeVal_interior`: in a manifold without boundary, the
  inclusion of the interior is a homeomorphism.
* `ModelWithCorners.interiorOpens`: the interior of `M` as an open subset.
* `ModelWithCorners.interiorOpensOfFiniteDimensional`: the interior of `M` as an open subset, for
  a finite-dimensional model, with no smoothness. It is locally compact, and it is
  `ModelWithCorners.interiorOpens` when both are defined.
* `ModelWithCorners.BoundarylessManifold.interior`: the interior of `M` is a manifold without
  boundary.
* `ModelWithCorners.exists_isOpen_isPreconnected_inter_interior_of_chart`: a point whose extended
  chart detects interior points has arbitrarily small open neighbourhoods whose interior points
  form a preconnected set. This follows a private step of the proof of Tau Ceti's
  `ModelWithCorners.isPreconnected_interior_of_chart`, inside a prescribed neighbourhood.
  `ModelWithCorners.exists_isOpen_isPreconnected_inter_interior` is its form for a `C^n`
  manifold with `n ≠ 0`.
* `ModelWithCorners.isConnected_interior`: the interior of a connected manifold is connected;
  `ModelWithCorners.connectedSpace_interior_of_isManifold` and
  `ModelWithCorners.connectedSpace_interiorOpens` are the corresponding instances, for the interior
  as a subtype and as an open subset. Tau Ceti's instance `ModelWithCorners.connectedSpace_interior`
  gives the first for a finite-dimensional model, with no smoothness.

## References

These facts are standard. The library uses them to reduce questions about bundles over a
surface with boundary, as in §2.6 of the reference below, to its interior.

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
-/

public section

open Set Topology TopologicalSpace Filter

namespace ModelWithCorners

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M]
  [ChartedSpace H M] {n : WithTop ℕ∞}

/-- In a boundaryless manifold, every chart of the maximal atlas of nonzero regularity has an open
extended target. This is Tau Ceti's `OpenPartialHomeomorph.isOpen_extend_target_of_mem_atlas` for
the maximal atlas. -/
theorem _root_.OpenPartialHomeomorph.isOpen_extend_target_of_mem_maximalAtlas
    [BoundarylessManifold I M] (hn : n ≠ 0) {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I n M) : IsOpen (e.extend I).target := by
  refine isOpen_iff_mem_nhds.2 fun y hy ↦ ?_
  have hx : (e.extend I).symm y ∈ e.source := by
    simpa only [OpenPartialHomeomorph.extend_source] using (e.extend I).map_target hy
  have h := e.mem_interior_extend_target (e.map_source hx)
    ((TauCeti.ModelWithCorners.isInteriorPoint_iff_mem_interior_range hn he hx).1
      BoundarylessManifold.isInteriorPoint)
  rw [← Function.comp_apply (f := I) (g := e), ← e.extend_coe, (e.extend I).right_inv hy] at h
  exact mem_interior_iff_mem_nhds.1 h

/-- In a manifold `M` without boundary, the interior of `M` is all of `M`, so its inclusion into
`M` is a homeomorphism. -/
theorem isHomeomorph_subtypeVal_interior [BoundarylessManifold I M] :
    IsHomeomorph (ContinuousMap.subtypeVal (I.interior M)) :=
  (Homeomorph.subtypeUnivEquiv
    (Set.eq_univ_iff_forall.1 (I.interior_eq_univ (M := M)))).isHomeomorph

/-- The interior of a connected `C¹` manifold is connected. -/
theorem isConnected_interior [IsManifold I n M] [ConnectedSpace M]
    (hn : n ≠ 0) : IsConnected (I.interior M) :=
  ⟨(I.dense_interior hn).nonempty, I.isPreconnected_interior hn⟩

variable (I M) in
/-- The interior of a `C¹` manifold, as an open subset. As an open subset of `M`, it is a manifold
without boundary (`ModelWithCorners.BoundarylessManifold.interior`). -/
def interiorOpens [IsManifold I 1 M] : Opens M :=
  ⟨I.interior M, I.isOpen_interior one_ne_zero⟩

@[simp]
theorem coe_interiorOpens [IsManifold I 1 M] : (I.interiorOpens M : Set M) = I.interior M :=
  (rfl)

@[simp]
theorem mem_interiorOpens [IsManifold I 1 M] {x : M} :
    x ∈ I.interiorOpens M ↔ I.IsInteriorPoint x :=
  (Iff.rfl)

/-- A point lies in the interior of `M`, as an open subset, if and only if it lies in the interior
of `M`, as a set. -/
theorem mem_interiorOpens_iff_mem_interior [IsManifold I 1 M] {x : M} :
    x ∈ I.interiorOpens M ↔ x ∈ I.interior M :=
  (Iff.rfl)

section FiniteDimensional

variable [FiniteDimensional 𝕜 E]

variable (I M) in
/-- The interior of `M`, as an open subset, for a model on a finite-dimensional space. No
smoothness is needed: Tau Ceti shows that the interior is open
(`ModelWithCorners.isOpen_interior_of_finiteDimensional`). Its body is exposed so that, as a type,
it is `I.interior M`. -/
@[expose] def interiorOpensOfFiniteDimensional : Opens M :=
  ⟨I.interior M, I.isOpen_interior_of_finiteDimensional M⟩

@[simp]
theorem coe_interiorOpensOfFiniteDimensional :
    (I.interiorOpensOfFiniteDimensional M : Set M) = I.interior M :=
  (rfl)

@[simp]
theorem mem_interiorOpensOfFiniteDimensional {x : M} :
    x ∈ I.interiorOpensOfFiniteDimensional M ↔ I.IsInteriorPoint x :=
  (Iff.rfl)

/-- A point lies in the interior of `M`, as an open subset, if and only if it lies in the interior
of `M`, as a set. -/
theorem mem_interiorOpensOfFiniteDimensional_iff_mem_interior {x : M} :
    x ∈ I.interiorOpensOfFiniteDimensional M ↔ x ∈ I.interior M :=
  (Iff.rfl)

/-- For a `C¹` manifold, `ModelWithCorners.interiorOpensOfFiniteDimensional` is
`ModelWithCorners.interiorOpens`. -/
theorem interiorOpensOfFiniteDimensional_eq_interiorOpens [IsManifold I 1 M] :
    I.interiorOpensOfFiniteDimensional M = I.interiorOpens M :=
  (rfl)

/-- The interior of `M`, as an open subset, is locally compact over a proper field such as `ℝ`:
it is charted on the finite-dimensional space `E` (`ModelWithCorners.instChartedSpaceInterior`). -/
instance locallyCompactSpace_interiorOpensOfFiniteDimensional [ProperSpace 𝕜] :
    LocallyCompactSpace (I.interiorOpensOfFiniteDimensional M) :=
  haveI := FiniteDimensional.proper 𝕜 E
  ChartedSpace.locallyCompactSpace E (I.interior M)

end FiniteDimensional

/-- The interior of a `C¹` manifold, as an open submanifold, has no boundary. -/
instance BoundarylessManifold.interior [IsManifold I 1 M] :
    BoundarylessManifold I (I.interiorOpens M) :=
  ⟨fun x ↦ I.isInteriorPoint_iff_isInteriorPoint_val.2 x.property⟩

/-- The interior of a connected `C¹` manifold is connected. Tau Ceti's instance
`ModelWithCorners.connectedSpace_interior` gives this for a finite-dimensional model, with no
smoothness. -/
instance connectedSpace_interior_of_isManifold [IsManifold I 1 M] [ConnectedSpace M] :
    ConnectedSpace (I.interior M) :=
  isConnected_iff_connectedSpace.1 (I.isConnected_interior one_ne_zero)

/-- The interior of a connected `C¹` manifold, as an open submanifold, is connected. -/
instance connectedSpace_interiorOpens [IsManifold I 1 M] [ConnectedSpace M] :
    ConnectedSpace (I.interiorOpens M) :=
  isConnected_iff_connectedSpace.1 (I.isConnected_interior one_ne_zero)

/-- Let `x` be a point of `M` whose extended chart detects interior points: it sends a point of
its source into the interior of the range of `I` exactly when that point is an interior point.
Then `x` has arbitrarily small open neighbourhoods `V` whose interior points form a preconnected
set: in the extended chart at `x`, take the points that a small ball around the image of `x`
contains. This follows the private step `exists_nhds_isPreconnected_inter_interior_of_chart` of
Tau Ceti's `ModelWithCorners.isPreconnected_interior_of_chart`, inside a prescribed neighbourhood
`N`. -/
theorem exists_isOpen_isPreconnected_inter_interior_of_chart [NormedSpace ℝ E] (x : M)
    (hInterior : ∀ y ∈ (extChartAt I x).source,
      y ∈ I.interior M ↔ extChartAt I x y ∈ interior (range I))
    {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ I.interior M) := by
  let e := extChartAt I x
  obtain ⟨r₁, hr₁, hr₁t⟩ :=
    Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin (I := I) x)
  obtain ⟨r₂, hr₂, hr₂N⟩ := Metric.mem_nhds_iff.mp (extChartAt_preimage_mem_nhds (I := I) hN)
  let B := Metric.ball (e x) (min r₁ r₂)
  have hB₁ : B ⊆ Metric.ball (e x) r₁ := Metric.ball_subset_ball (min_le_left _ _)
  have hB₂ : B ⊆ Metric.ball (e x) r₂ := Metric.ball_subset_ball (min_le_right _ _)
  let T := B ∩ interior (range I)
  have hT : T ⊆ e.target := fun z hz ↦ hr₁t ⟨hB₁ hz.1, interior_subset hz.2⟩
  have hImage : e.symm '' T = (e.source ∩ e ⁻¹' B) ∩ I.interior M := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hs := e.map_target (hT hz)
      have he := e.right_inv (hT hz)
      exact ⟨⟨hs, by simpa only [mem_preimage, he] using hz.1⟩,
        (hInterior _ hs).2 (by simpa only [e, he] using hz.2)⟩
    · rintro ⟨⟨hy, hyB⟩, hyI⟩
      exact ⟨e y, ⟨hyB, (hInterior y hy).1 hyI⟩, e.left_inv hy⟩
  refine ⟨e.source ∩ e ⁻¹' B, fun y hy ↦ ?_, isOpen_extChartAt_preimage' x Metric.isOpen_ball,
    ⟨mem_extChartAt_source x, Metric.mem_ball_self (lt_min hr₁ hr₂)⟩, ?_⟩
  · have h := hr₂N (hB₂ hy.2)
    rwa [mem_preimage, e.left_inv hy.1] at h
  · rw [← hImage]
    exact ((convex_ball (e x) _).inter I.convex_range.interior).isPreconnected.image _
      ((continuousOn_extChartAt_symm x).mono hT)

/-- In a `C^n` manifold `M` with `n ≠ 0`, possibly with boundary or corners, every point `x` has
arbitrarily small open neighbourhoods `V` whose interior points form a preconnected set. -/
theorem exists_isOpen_isPreconnected_inter_interior [NormedSpace ℝ E] [IsManifold I n M]
    (hn : n ≠ 0) (x : M) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ V ⊆ N, IsOpen V ∧ x ∈ V ∧ IsPreconnected (V ∩ I.interior M) :=
  I.exists_isOpen_isPreconnected_inter_interior_of_chart x
    (fun _ hy ↦ I.mem_interior_iff_extChartAt_mem_interior_range hn hy) hN

end ModelWithCorners

end
