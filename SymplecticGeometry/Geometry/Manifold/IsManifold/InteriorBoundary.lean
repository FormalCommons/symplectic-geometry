/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Interior.Connected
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
* `ModelWithCorners.interiorOpens`: the interior of `M` as an open subset.
* `ModelWithCorners.compl_range_subtypeVal_interior`: the complement of the range of the
  inclusion `I.interior M → M` is the boundary.
* `ModelWithCorners.BoundarylessManifold.interior`: the interior of `M` is a manifold without
  boundary.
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

/-- The complement in `M` of the range of the inclusion of the interior of `M` is the
boundary. -/
theorem compl_range_subtypeVal_interior :
    (range (Subtype.val : I.interior M → M))ᶜ = I.boundary M := by
  rw [Subtype.range_coe, compl_interior]

@[simp]
theorem mem_interiorOpens [IsManifold I 1 M] {x : M} :
    x ∈ I.interiorOpens M ↔ I.IsInteriorPoint x :=
  (Iff.rfl)

/-- A point lies in the interior of `M`, as an open subset, if and only if it lies in the interior
of `M`, as a set. -/
theorem mem_interiorOpens_iff_mem_interior [IsManifold I 1 M] {x : M} :
    x ∈ I.interiorOpens M ↔ x ∈ I.interior M :=
  (Iff.rfl)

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

end ModelWithCorners

end
