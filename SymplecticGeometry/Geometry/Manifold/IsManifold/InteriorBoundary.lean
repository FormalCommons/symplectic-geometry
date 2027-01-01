/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.IsManifold.Interior.Connected
public import TauCeti.Geometry.Manifold.Boundary.Interior
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import SymplecticGeometry.Topology.ContinuousMap.Basic
import SymplecticGeometry.Data.Set.Function
import SymplecticGeometry.Geometry.Manifold.IsManifold.ChartBall
import SymplecticGeometry.Topology.Category.TopCat.RestrictMapsTo
import SymplecticGeometry.Topology.Homeomorph.Subtype.MapsToRestrict
import SymplecticGeometry.Topology.Homeomorph.Subtype.Univ
import SymplecticGeometry.Topology.IsLocalHomeomorph
import TauCeti.Geometry.Manifold.Boundary.Basic
import TauCeti.Geometry.Manifold.Boundary.Invariance

/-!
# The interior of a manifold with boundary

For a `C¹` manifold `M` with boundary or corners, modelled by `I`, Mathlib shows that the
interior `I.interior M` is open, and Tau Ceti that it is dense (`ModelWithCorners.dense_interior`)
and preconnected when `M` is (`ModelWithCorners.isPreconnected_interior`). For a model on a
finite-dimensional space, Tau Ceti shows that it is open with no smoothness
(`ModelWithCorners.isOpen_interior_of_finiteDimensional`). This file makes it an open subset
`I.interiorOpens M`, which has no boundary, and shows that the interior is connected when `M`
is.

It also extends Tau Ceti's `OpenPartialHomeomorph.isOpen_extend_target_of_mem_atlas` from the
atlas to the maximal atlas, following its proof, with Tau Ceti's
`TauCeti.ModelWithCorners.isInteriorPoint_iff_mem_interior_range` to read interior points in a
chart of the maximal atlas.

## Main definitions and results

* `OpenPartialHomeomorph.isOpen_extend_target_of_mem_maximalAtlas`: in a manifold without
  boundary, every chart of the maximal atlas has an open extended target.
* `ModelWithCorners.isHomeomorph_subtypeVal_interior`: in a manifold without boundary, the
  inclusion of the interior is a homeomorphism.
* `ModelWithCorners.interior_eq_interior_of_boundaryless`: two models for which `M` has no
  boundary give it the same interior.
* `ModelWithCorners.notMem_of_mem_interior_of_subset_boundary`: a point of the interior of `M`
  does not lie in a subset of the boundary.
* `ModelWithCorners.notMem_compl_union_boundary_of_mem_interior`: a point of `K` in the interior
  of `M` does not lie in `Kᶜ ∪ ∂M`.
* `ModelWithCorners.interiorOpens`: the interior of `M` as an open subset, for a
  finite-dimensional model, with no smoothness. It is locally compact.
* `ModelWithCorners.interiorUnionInteriorOpens`: for a finite-dimensional model and a set
  `N ⊆ M`, the union of the interior of `M` and of the interior of `N ∩ ∂M` in `∂M`, as an open
  subset of `M`.
* `ModelWithCorners.interiorUnionInteriorOpens_inter_boundary_subset`: the open set
  `I.interiorUnionInteriorOpens M N` meets the boundary of `M` inside `N`.
* `ModelWithCorners.interiorUnionInteriorOpens_empty`: for `N = ∅` that open set is the interior
  of `M`.
* `ModelWithCorners.interiorUnionInteriorOpens_boundary`: for `N = ∂M` that open set is all of
  `M`.
* `ModelWithCorners.isOpenEmbedding_subtypeVal_interior`: for a finite-dimensional model, the
  inclusion of the interior is an open embedding.
* `ModelWithCorners.BoundarylessManifold.interior`: the interior of `M`, as an open subset, has no
  boundary.
* `ModelWithCorners.exists_isOpen_isPreconnected_inter_interior_of_chart`: a point whose extended
  chart detects interior points has arbitrarily small open neighbourhoods whose interior points
  form a preconnected set. This follows a private step of the proof of Tau Ceti's
  `ModelWithCorners.isPreconnected_interior_of_chart`, inside a prescribed neighbourhood.
  `ModelWithCorners.exists_isOpen_isPreconnected_inter_interior` is its form for a `C^n`
  manifold with `n ≠ 0`.
* `ModelWithCorners.isConnected_interior`: the interior of a connected `C¹` manifold is connected;
  `ModelWithCorners.connectedSpace_interior_of_isManifold` is the corresponding instance. Tau
  Ceti's instance `ModelWithCorners.connectedSpace_interior` gives it for a finite-dimensional
  model, with no smoothness, and `ModelWithCorners.connectedSpace_interiorOpens` is that instance
  for the interior as an open subset.
* `IsLocalHomeomorph.mem_modelWithCorners_interior_iff`: a local homeomorphism between spaces
  charted with corners on finite-dimensional spaces of the same dimension, with any two models,
  sends exactly the interior points to interior points. It follows from Tau Ceti's
  `OpenPartialHomeomorph.isInteriorPoint_iff` applied at each point to an open partial
  homeomorphism that is `f` near it. `IsLocalHomeomorph.preimage_modelWithCorners_interior` is
  its form as an equality of sets; `IsLocalHomeomorph.mem_modelWithCorners_boundary_iff`, from
  Tau Ceti's `OpenPartialHomeomorph.isBoundaryPoint_iff` in the same way, and
  `IsLocalHomeomorph.preimage_modelWithCorners_boundary` are the same two statements for the
  boundary. By `IsLocalHomeomorph.mapsTo_modelWithCorners_interior` and
  `IsLocalHomeomorph.mapsTo_modelWithCorners_boundary`, `f` maps the interior (boundary) of `M`
  into that of `N`. A homeomorphism is a local homeomorphism (`Homeomorph.isLocalHomeomorph`).
* `IsLocalHomeomorph.restrictModelWithCornersInterior`: such a local homeomorphism restricts to
  a continuous map of the interiors, the restriction `ContinuousMap.restrictMapsTo` of `f`
  (`IsLocalHomeomorph.restrictModelWithCornersInterior_def`). Since the interior of `M` is the
  whole preimage of that of `N`, it is a local homeomorphism
  (`IsLocalHomeomorph.isLocalHomeomorph_restrictModelWithCornersInterior`, from
  `IsLocalHomeomorph.mapsToRestrict`).
  `IsLocalHomeomorph.ofHom_restrictModelWithCornersInterior_comp_subtypeVal` says that this
  restriction commutes with the inclusions of the interiors, as morphisms of `TopCat`.
* `IsLocalHomeomorph.restrictModelWithCornersBoundary`: in the same way, such a local
  homeomorphism restricts to a continuous map of the boundaries, which is a local homeomorphism
  (`IsLocalHomeomorph.isLocalHomeomorph_restrictModelWithCornersBoundary`), with the square
  `IsLocalHomeomorph.ofHom_restrictModelWithCornersBoundary_comp_subtypeVal`.
* `Homeomorph.restrictModelWithCornersInterior`: such a homeomorphism restricts to a homeomorphism
  of the interiors, its `Homeomorph.subtype` (`Homeomorph.restrictModelWithCornersInterior_def`).
  This adapts Tau Ceti's `Homeomorph.restrictInterior`, for a single model, to two models; the
  proofs of its lemmas follow those of `Homeomorph.restrictInterior_refl`,
  `Homeomorph.restrictInterior_symm` and `Homeomorph.restrictInterior_trans`.
* `Homeomorph.restrictModelWithCornersBoundary`: such a homeomorphism restricts to a homeomorphism
  of the boundaries, with the same lemmas, proved in the same way
  (`Homeomorph.restrictModelWithCornersBoundary_def`).
* `Homeomorph.mapsTo_boundary`, `Homeomorph.mapsTo_interiorOpens`: for a single model, a
  homeomorphism of `M` to itself maps the boundary, and the interior as an open subset, into
  itself.
* `IsHomeomorph.restrictModelWithCornersInterior_isLocalHomeomorph`: for a continuous map that is
  a homeomorphism, the two restrictions to the interiors agree, so the first is a homeomorphism
  (`IsHomeomorph.isHomeomorph_restrictModelWithCornersInterior`).
  `IsHomeomorph.restrictModelWithCornersBoundary_isLocalHomeomorph` and
  `IsHomeomorph.isHomeomorph_restrictModelWithCornersBoundary` are the same for the boundaries.
  The two comparisons hold by definition, as in
  `IsHomeomorph.restrictMapsTo_eq_toContinuousMap_subtype`, and are proved by `rfl`, so that
  proofs about stalk maps along these restrictions may rely on it; the two homeomorphism
  statements are cases of `IsHomeomorph.mapsToRestrict`, since each of the two sets is the whole
  preimage of its counterpart.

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

/-- Two models for which `M` has no boundary give it the same interior, all of `M`. -/
theorem interior_eq_interior_of_boundaryless {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'} [ChartedSpace H' M]
    [BoundarylessManifold I M] [BoundarylessManifold J M] : I.interior M = J.interior M :=
  interior_eq_univ.trans interior_eq_univ.symm

/-- A point of the interior of `M` does not lie in a subset `N` of the boundary of `M`. -/
theorem notMem_of_mem_interior_of_subset_boundary {N : Set M} {x : M} (hx : x ∈ I.interior M)
    (hN : N ⊆ I.boundary M) : x ∉ N :=
  fun h ↦ Set.disjoint_left.1 I.disjoint_interior_boundary hx (hN h)

/-- A point of `K` in the interior of `M` does not lie in `Kᶜ ∪ ∂M`. -/
theorem notMem_compl_union_boundary_of_mem_interior {K : Set M} {x : M} (hxK : x ∈ K)
    (hx : x ∈ I.interior M) : x ∉ Kᶜ ∪ I.boundary M :=
  Set.notMem_compl_union hxK (Set.disjoint_left.1 I.disjoint_interior_boundary hx)

/-- The interior of a connected `C¹` manifold is connected. -/
theorem isConnected_interior [IsManifold I n M] [ConnectedSpace M]
    (hn : n ≠ 0) : IsConnected (I.interior M) :=
  ⟨(I.dense_interior hn).nonempty, I.isPreconnected_interior hn⟩

/-- The interior of a connected `C¹` manifold is connected. Tau Ceti's instance
`ModelWithCorners.connectedSpace_interior` gives this for a finite-dimensional model, with no
smoothness. -/
instance connectedSpace_interior_of_isManifold [IsManifold I 1 M] [ConnectedSpace M] :
    ConnectedSpace (I.interior M) :=
  isConnected_iff_connectedSpace.1 (I.isConnected_interior one_ne_zero)

section FiniteDimensional

variable [FiniteDimensional 𝕜 E]

variable (I M) in
/-- The interior of `M`, as an open subset, for a model on a finite-dimensional space. No
smoothness is needed: Tau Ceti shows that the interior is open
(`ModelWithCorners.isOpen_interior_of_finiteDimensional`). As an open subset of `M`, it has no
boundary (`ModelWithCorners.BoundarylessManifold.interior`). It is reducible, so that instance
search, `rw` and `simp` see it as the open with carrier `I.interior M`, and as a type it is
`I.interior M`: it is the open that the restriction lemmas for an open given as a set, such as
`IsOpen.sheafRestrictPushforwardIso` for `I.isOpen_interior_of_finiteDimensional M`, restrict
to. -/
abbrev interiorOpens : Opens M :=
  ⟨I.interior M, I.isOpen_interior_of_finiteDimensional M⟩

@[simp]
theorem coe_interiorOpens : (I.interiorOpens M : Set M) = I.interior M :=
  (rfl)

theorem mem_interiorOpens {x : M} : x ∈ I.interiorOpens M ↔ I.IsInteriorPoint x :=
  (Iff.rfl)

/-- A point lies in the interior of `M`, as an open subset, if and only if it lies in the interior
of `M`, as a set. -/
theorem mem_interiorOpens_iff_mem_interior {x : M} : x ∈ I.interiorOpens M ↔ x ∈ I.interior M :=
  (Iff.rfl)

variable (I M) in
/-- For a model on a finite-dimensional space, the inclusion of the interior of `M` into `M` is an
open embedding. No smoothness is needed. -/
theorem isOpenEmbedding_subtypeVal_interior :
    IsOpenEmbedding (Subtype.val : I.interior M → M) :=
  (I.isOpen_interior_of_finiteDimensional M).isOpenEmbedding_subtypeVal

/-- The interior of `M`, as an open subset, is locally compact over a proper field such as `ℝ`:
it is charted on the finite-dimensional space `E` (`ModelWithCorners.instChartedSpaceInterior`). -/
instance locallyCompactSpace_interiorOpens [ProperSpace 𝕜] :
    LocallyCompactSpace (I.interiorOpens M) :=
  haveI := FiniteDimensional.proper 𝕜 E
  ChartedSpace.locallyCompactSpace E (I.interior M)

/-- The interior of `M`, as an open subset, has no boundary. -/
instance BoundarylessManifold.interior :
    BoundarylessManifold I (I.interiorOpens M) :=
  ⟨fun x ↦ I.isInteriorPoint_iff_isInteriorPoint_val.2 x.property⟩

/-- The interior of a connected manifold, as an open subset, is connected. This is Tau Ceti's
instance `ModelWithCorners.connectedSpace_interior`, which needs a finite-dimensional model and no
smoothness. -/
instance connectedSpace_interiorOpens [ConnectedSpace M] :
    ConnectedSpace (I.interiorOpens M) :=
  inferInstanceAs (ConnectedSpace (I.interior M))

variable (I M) in
/-- For a model on a finite-dimensional space and a set `N ⊆ M`, the union of the interior of `M`
and of the image in `M` of the interior of `N ∩ ∂M` in the boundary `∂M`, as an open subset of
`M`: its complement is the image of a closed subset of `∂M`, which is closed in `M`. -/
def interiorUnionInteriorOpens (N : Set M) : Opens M where
  carrier := I.interior M ∪ (↑) '' interior (((↑) : I.boundary M → M) ⁻¹' N)
  is_open' := by
    rw [← isClosed_compl_iff]
    suffices h : (I.interior M ∪ (↑) '' interior (((↑) : I.boundary M → M) ⁻¹' N))ᶜ =
        (↑) '' (interior (((↑) : I.boundary M → M) ⁻¹' N))ᶜ by
      rw [h]
      exact (I.isClosed_boundary_of_finiteDimensional M).isClosedEmbedding_subtypeVal
        |>.isClosedMap _ isOpen_interior.isClosed_compl
    ext x
    simp only [mem_compl_iff, mem_union, mem_image, not_or, not_exists, not_and]
    constructor
    · rintro ⟨hx, h⟩
      have hb : x ∈ I.boundary M := by
        rw [← ModelWithCorners.compl_interior]
        exact hx
      exact ⟨⟨x, hb⟩, fun hm ↦ h _ hm rfl, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨fun hi ↦ (ModelWithCorners.disjoint_interior_boundary (I := I)).le_bot
        ⟨hi, b.property⟩, fun c hc hcb ↦ hb (Subtype.ext hcb ▸ hc)⟩

@[simp]
theorem coe_interiorUnionInteriorOpens (N : Set M) :
    (I.interiorUnionInteriorOpens M N : Set M) =
      I.interior M ∪ (↑) '' interior (((↑) : I.boundary M → M) ⁻¹' N) :=
  (rfl)

/-- A point lies in `I.interiorUnionInteriorOpens M N` if and only if it lies in the interior of
`M`, or is the image of a point of the interior of `N ∩ ∂M` in `∂M`. -/
theorem mem_interiorUnionInteriorOpens_iff {N : Set M} {x : M} :
    x ∈ I.interiorUnionInteriorOpens M N ↔
      x ∈ I.interior M ∨ x ∈ (↑) '' interior (((↑) : I.boundary M → M) ⁻¹' N) :=
  (Iff.rfl)

/-- The open set `I.interiorUnionInteriorOpens M N` meets the boundary of `M` inside `N`: its
points on the boundary come from the interior of `N ∩ ∂M` in `∂M`. -/
theorem interiorUnionInteriorOpens_inter_boundary_subset (N : Set M) :
    (I.interiorUnionInteriorOpens M N : Set M) ∩ I.boundary M ⊆ N := by
  rintro x ⟨hx, hb⟩
  rcases (mem_interiorUnionInteriorOpens_iff.1 hx) with hx | ⟨y, hy, rfl⟩
  · exact (disjoint_left.1 disjoint_interior_boundary hx hb).elim
  · exact interior_subset (s := ((↑) : I.boundary M → M) ⁻¹' N) hy

variable (I M) in
/-- The interior of `M` lies in `I.interiorUnionInteriorOpens M N`. -/
theorem interiorOpens_le_interiorUnionInteriorOpens (N : Set M) :
    I.interiorOpens M ≤ I.interiorUnionInteriorOpens M N :=
  fun _ ↦ Or.inl

variable (I M) in
/-- For `N = ∂M`, the open set `I.interiorUnionInteriorOpens M N` is all of `M`: every point is
an interior point or a boundary point. -/
@[simp]
theorem interiorUnionInteriorOpens_boundary : I.interiorUnionInteriorOpens M (I.boundary M) = ⊤ :=
  top_unique fun x _ ↦ by
    rcases (I.interior_union_boundary_eq_univ (M := M)).symm ▸ mem_univ x with h | h
    · exact Or.inl h
    · exact Or.inr ⟨⟨x, h⟩, by simp, rfl⟩

variable (I M) in
/-- For `N = ∅`, the open set `I.interiorUnionInteriorOpens M N` is the interior of `M`. -/
@[simp]
theorem interiorUnionInteriorOpens_empty : I.interiorUnionInteriorOpens M ∅ = I.interiorOpens M :=
  SetLike.coe_injective (by simp)

/-- Two models on finite-dimensional spaces that give `M` the same interior give it the same
boundary, its complement. -/
theorem boundary_eq_of_interiorOpens_eq {E' H' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E'] [TopologicalSpace H']
    {J : ModelWithCorners 𝕜 E' H'} [ChartedSpace H' M]
    (h : I.interiorOpens M = J.interiorOpens M) : I.boundary M = J.boundary M := by
  rw [← I.compl_interior, ← J.compl_interior, ← coe_interiorOpens, h, coe_interiorOpens]

/-- If a model `J` gives `M` the same interior as `I`, then the interior of `M` for `J` lies in
`I.interiorUnionInteriorOpens M N`. -/
theorem interiorOpens_le_interiorUnionInteriorOpens_of_interiorOpens_eq {E' H' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E'] [TopologicalSpace H']
    {J : ModelWithCorners 𝕜 E' H'} [ChartedSpace H' M]
    (h : J.interiorOpens M = I.interiorOpens M) (N : Set M) :
    J.interiorOpens M ≤ I.interiorUnionInteriorOpens M N :=
  h.le.trans (I.interiorOpens_le_interiorUnionInteriorOpens M N)

end FiniteDimensional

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
  obtain ⟨r, hr, hrt, hrN⟩ := SymplecticGeometry.exists_chartBall_subset (I := I) hN
  let B := Metric.ball (e x) r
  let T := B ∩ interior (range I)
  have hT : T ⊆ e.target := fun z hz ↦ hrt ⟨hz.1, interior_subset hz.2⟩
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
  refine ⟨SymplecticGeometry.chartBall I x r, hrN, (SymplecticGeometry.chartBall I x r).isOpen,
    SymplecticGeometry.mem_chartBall_self I x hr, ?_⟩
  rw [SymplecticGeometry.coe_chartBall, ← hImage]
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

universe u

namespace IsLocalHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' H H' : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E]
  [FiniteDimensional 𝕜 E'] [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H')

section

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M]
  [ChartedSpace H' N]

/-- **Topological invariance of the interior** for a local homeomorphism. A local homeomorphism
`f : M → N` between spaces charted with corners on finite-dimensional spaces of the same
dimension, with models `I` and `I'`, sends a point to the interior of `N` exactly when the point
is in the interior of `M`. -/
theorem mem_modelWithCorners_interior_iff {f : M → N} (hf : IsLocalHomeomorph f)
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') (x : M) :
    f x ∈ I'.interior N ↔ x ∈ I.interior M := by
  obtain ⟨e, hx, rfl⟩ := hf x
  exact (e.isInteriorPoint_iff I I' hEE' hx).symm

/-- A local homeomorphism `f : M → N` between spaces charted with corners on finite-dimensional
spaces of the same dimension pulls the interior of `N` back to the interior of `M`. -/
theorem preimage_modelWithCorners_interior {f : M → N} (hf : IsLocalHomeomorph f)
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    f ⁻¹' I'.interior N = I.interior M :=
  Set.ext (hf.mem_modelWithCorners_interior_iff I I' hEE')

/-- A local homeomorphism `f : M → N` between spaces charted with corners on finite-dimensional
spaces of the same dimension maps the interior of `M` into the interior of `N`. -/
theorem mapsTo_modelWithCorners_interior {f : M → N} (hf : IsLocalHomeomorph f)
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    Set.MapsTo f (I.interior M) (I'.interior N) :=
  Set.mapsTo_iff_subset_preimage.2 (hf.preimage_modelWithCorners_interior I I' hEE').ge

/-- **Topological invariance of the boundary** for a local homeomorphism. A local homeomorphism
`f : M → N` between spaces charted with corners on finite-dimensional spaces of the same
dimension, with models `I` and `I'`, sends a point to the boundary of `N` exactly when the point
is in the boundary of `M`. -/
theorem mem_modelWithCorners_boundary_iff {f : M → N} (hf : IsLocalHomeomorph f)
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') (x : M) :
    f x ∈ I'.boundary N ↔ x ∈ I.boundary M := by
  obtain ⟨e, hx, rfl⟩ := hf x
  exact (e.isBoundaryPoint_iff I I' hEE' hx).symm

/-- A local homeomorphism `f : M → N` between spaces charted with corners on finite-dimensional
spaces of the same dimension pulls the boundary of `N` back to the boundary of `M`. -/
theorem preimage_modelWithCorners_boundary {f : M → N} (hf : IsLocalHomeomorph f)
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    f ⁻¹' I'.boundary N = I.boundary M :=
  Set.ext (hf.mem_modelWithCorners_boundary_iff I I' hEE')

/-- A local homeomorphism `f : M → N` between spaces charted with corners on finite-dimensional
spaces of the same dimension maps the boundary of `M` into the boundary of `N`. -/
theorem mapsTo_modelWithCorners_boundary {f : M → N} (hf : IsLocalHomeomorph f)
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    Set.MapsTo f (I.boundary M) (I'.boundary N) :=
  Set.mapsTo_iff_subset_preimage.2 (hf.preimage_modelWithCorners_boundary I I' hEE').ge

/-- The restriction `I.interior M → I'.interior N` of a continuous local homeomorphism
`f : M → N` between spaces charted with corners on finite-dimensional spaces of the same
dimension, with models `I` and `I'`: by `IsLocalHomeomorph.mapsTo_modelWithCorners_interior`,
`f` maps the interior of `M` into the interior of `N`. Its body is exposed so that the image of a
point `x` is `f x` by definition, for statements that need it to be well typed. -/
@[expose] def restrictModelWithCornersInterior {f : C(M, N)} (hf : IsLocalHomeomorph f)
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') : C(I.interior M, I'.interior N) :=
  f.restrictMapsTo
    (hf.mapsTo_modelWithCorners_interior I I' hEE')

/-- The restriction to the interiors is `ContinuousMap.restrictMapsTo`. -/
theorem restrictModelWithCornersInterior_def {f : C(M, N)} (hf : IsLocalHomeomorph f)
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    hf.restrictModelWithCornersInterior I I' hEE' = f.restrictMapsTo
      (hf.mapsTo_modelWithCorners_interior I I' hEE') :=
  (rfl)

/-- The restriction to the interiors has the same values as the local homeomorphism. -/
@[simp]
theorem coe_restrictModelWithCornersInterior_apply {f : C(M, N)} (hf : IsLocalHomeomorph f)
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') (x : I.interior M) :
    (hf.restrictModelWithCornersInterior I I' hEE' x : N) = f x := by
  rw [restrictModelWithCornersInterior_def, ContinuousMap.coe_restrictMapsTo_apply]

/-- The restriction `I.interior M → I'.interior N` of a local homeomorphism is a local
homeomorphism, since the interior of `M` is the whole preimage of the interior of `N`. -/
theorem isLocalHomeomorph_restrictModelWithCornersInterior {f : C(M, N)}
    (hf : IsLocalHomeomorph f) (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    IsLocalHomeomorph (hf.restrictModelWithCornersInterior I I' hEE') := by
  rw [restrictModelWithCornersInterior_def, ContinuousMap.coe_restrictMapsTo]
  exact hf.mapsToRestrict _ (hf.preimage_modelWithCorners_interior I I' hEE').subset

/-- The restriction `I.boundary M → I'.boundary N` of a continuous local homeomorphism
`f : M → N` between spaces charted with corners on finite-dimensional spaces of the same
dimension, with models `I` and `I'`: by `IsLocalHomeomorph.mapsTo_modelWithCorners_boundary`,
`f` maps the boundary of `M` into the boundary of `N`. Its body is exposed so that the image of a
point `x` is `f x` by definition, for statements that need it to be well typed. -/
@[expose] def restrictModelWithCornersBoundary {f : C(M, N)} (hf : IsLocalHomeomorph f)
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') : C(I.boundary M, I'.boundary N) :=
  f.restrictMapsTo
    (hf.mapsTo_modelWithCorners_boundary I I' hEE')

/-- The restriction to the boundaries is `ContinuousMap.restrictMapsTo`. -/
theorem restrictModelWithCornersBoundary_def {f : C(M, N)} (hf : IsLocalHomeomorph f)
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    hf.restrictModelWithCornersBoundary I I' hEE' = f.restrictMapsTo
      (hf.mapsTo_modelWithCorners_boundary I I' hEE') :=
  (rfl)

/-- The restriction to the boundaries has the same values as the local homeomorphism. -/
@[simp]
theorem coe_restrictModelWithCornersBoundary_apply {f : C(M, N)} (hf : IsLocalHomeomorph f)
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') (x : I.boundary M) :
    (hf.restrictModelWithCornersBoundary I I' hEE' x : N) = f x := by
  rw [restrictModelWithCornersBoundary_def, ContinuousMap.coe_restrictMapsTo_apply]

/-- The restriction `I.boundary M → I'.boundary N` of a local homeomorphism is a local
homeomorphism, since the boundary of `M` is the whole preimage of the boundary of `N`. -/
theorem isLocalHomeomorph_restrictModelWithCornersBoundary {f : C(M, N)}
    (hf : IsLocalHomeomorph f) (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    IsLocalHomeomorph (hf.restrictModelWithCornersBoundary I I' hEE') := by
  rw [restrictModelWithCornersBoundary_def, ContinuousMap.coe_restrictMapsTo]
  exact hf.mapsToRestrict _ (hf.preimage_modelWithCorners_boundary I I' hEE').subset

end

open CategoryTheory in
/-- For a continuous map `f : M → N` that is a local homeomorphism between spaces charted with
corners on finite-dimensional spaces of the same dimension, the restriction of `f` to the
interiors followed by the inclusion `ContinuousMap.subtypeVal` of the interior of `N` is the
inclusion of the interior of `M` followed by `f`, as morphisms of topological spaces. -/
theorem ofHom_restrictModelWithCornersInterior_comp_subtypeVal {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace H' N]
    {f : C(M, N)} (hf : IsLocalHomeomorph f) (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    TopCat.ofHom (hf.restrictModelWithCornersInterior I I' hEE') ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (I'.interior N)) =
      TopCat.ofHom (ContinuousMap.subtypeVal (I.interior M)) ≫ TopCat.ofHom f := by
  have := TopCat.restrictMapsTo_comp_ofHom_subtypeVal (TopCat.ofHom f)
    (hf.mapsTo_modelWithCorners_interior I I' hEE')
  rwa [TopCat.restrictMapsTo_ofHom, ← restrictModelWithCornersInterior_def] at this

open CategoryTheory in
/-- For a continuous map `f : M → N` that is a local homeomorphism between spaces charted with
corners on finite-dimensional spaces of the same dimension, the restriction of `f` to the
boundaries followed by the inclusion `ContinuousMap.subtypeVal` of the boundary of `N` is the
inclusion of the boundary of `M` followed by `f`, as morphisms of topological spaces. -/
theorem ofHom_restrictModelWithCornersBoundary_comp_subtypeVal {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace H' N]
    {f : C(M, N)} (hf : IsLocalHomeomorph f) (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    TopCat.ofHom (hf.restrictModelWithCornersBoundary I I' hEE') ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (I'.boundary N)) =
      TopCat.ofHom (ContinuousMap.subtypeVal (I.boundary M)) ≫ TopCat.ofHom f := by
  have := TopCat.restrictMapsTo_comp_ofHom_subtypeVal (TopCat.ofHom f)
    (hf.mapsTo_modelWithCorners_boundary I I' hEE')
  rwa [TopCat.restrictMapsTo_ofHom, ← restrictModelWithCornersBoundary_def] at this

end IsLocalHomeomorph

namespace Homeomorph

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' H H' M N : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E]
  [FiniteDimensional 𝕜 E'] [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M]
  [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace H' N] (e : M ≃ₜ N)
  (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H')

/-- The restriction `I.interior M ≃ₜ I'.interior N` of a homeomorphism `e : M ≃ₜ N` between
spaces charted with corners on finite-dimensional spaces of the same dimension, with models `I`
and `I'`: by `IsLocalHomeomorph.mem_modelWithCorners_interior_iff`, `e` maps the interior of `M`
onto the interior of `N`. For a single model this is Tau Ceti's `Homeomorph.restrictInterior`
(`Homeomorph.restrictModelWithCornersInterior_self`). Its body is exposed so that the image of a
point `x` is `e x` by definition, for statements that need it to be well typed. -/
@[expose] def restrictModelWithCornersInterior (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    I.interior M ≃ₜ I'.interior N :=
  e.subtype fun x ↦ (e.isLocalHomeomorph.mem_modelWithCorners_interior_iff I I' hEE' x).symm

/-- The restriction to the interiors is `Homeomorph.subtype`. -/
theorem restrictModelWithCornersInterior_def (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    e.restrictModelWithCornersInterior I I' hEE' =
      e.subtype fun x ↦ (e.isLocalHomeomorph.mem_modelWithCorners_interior_iff I I' hEE' x).symm :=
  (rfl)

/-- The restriction to the interiors has the same values as the homeomorphism. -/
@[simp]
theorem coe_restrictModelWithCornersInterior_apply
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') (x : I.interior M) :
    (e.restrictModelWithCornersInterior I I' hEE' x : N) = e x :=
  (rfl)

/-- The inverse of the restriction to the interiors has the same values as the inverse of the
homeomorphism. -/
@[simp]
theorem coe_restrictModelWithCornersInterior_symm_apply
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') (y : I'.interior N) :
    ((e.restrictModelWithCornersInterior I I' hEE').symm y : M) = e.symm y :=
  (rfl)

/-- The restriction of the identity to the interiors is the identity. -/
@[simp]
theorem restrictModelWithCornersInterior_refl :
    (Homeomorph.refl M).restrictModelWithCornersInterior I I rfl = Homeomorph.refl _ := by
  ext x
  simp

/-- The restriction of the inverse to the interiors is the inverse of the restriction. -/
@[simp]
theorem restrictModelWithCornersInterior_symm
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    e.symm.restrictModelWithCornersInterior I' I hEE'.symm =
      (e.restrictModelWithCornersInterior I I' hEE').symm := by
  ext x : 1
  rw [Homeomorph.eq_symm_apply]
  ext
  simp

/-- The restriction of a composite to the interiors is the composite of the restrictions. -/
theorem restrictModelWithCornersInterior_trans {E'' H'' P : Type*} [NormedAddCommGroup E'']
    [NormedSpace 𝕜 E''] [FiniteDimensional 𝕜 E''] [TopologicalSpace H''] [TopologicalSpace P]
    [ChartedSpace H'' P] (I'' : ModelWithCorners 𝕜 E'' H'') (e' : N ≃ₜ P)
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E')
    (hE'E'' : Module.finrank 𝕜 E' = Module.finrank 𝕜 E'') :
    (e.trans e').restrictModelWithCornersInterior I I'' (hEE'.trans hE'E'') =
      (e.restrictModelWithCornersInterior I I' hEE').trans
        (e'.restrictModelWithCornersInterior I' I'' hE'E'') := by
  ext x
  simp

/-- The restriction `I.boundary M ≃ₜ I'.boundary N` of a homeomorphism `e : M ≃ₜ N` between
spaces charted with corners on finite-dimensional spaces of the same dimension, with models `I`
and `I'`: by `IsLocalHomeomorph.mem_modelWithCorners_boundary_iff`, `e` maps the boundary of `M`
onto the boundary of `N`. For a diffeomorphism of manifolds modelled on the half-space, this is
the homeomorphism underlying Tau Ceti's `Diffeomorph.restrictBoundary`
(`Diffeomorph.toHomeomorph_restrictBoundary`). Its body is exposed so that the image of a point
`x` is `e x` by definition, for statements that need it to be well typed. -/
@[expose] def restrictModelWithCornersBoundary (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    I.boundary M ≃ₜ I'.boundary N :=
  e.subtype fun x ↦ (e.isLocalHomeomorph.mem_modelWithCorners_boundary_iff I I' hEE' x).symm

/-- The restriction to the boundaries is `Homeomorph.subtype`. -/
theorem restrictModelWithCornersBoundary_def (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    e.restrictModelWithCornersBoundary I I' hEE' =
      e.subtype fun x ↦ (e.isLocalHomeomorph.mem_modelWithCorners_boundary_iff I I' hEE' x).symm :=
  (rfl)

/-- The restriction to the boundaries has the same values as the homeomorphism. -/
@[simp]
theorem coe_restrictModelWithCornersBoundary_apply
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') (x : I.boundary M) :
    (e.restrictModelWithCornersBoundary I I' hEE' x : N) = e x :=
  (rfl)

/-- The inverse of the restriction to the boundaries has the same values as the inverse of the
homeomorphism. -/
@[simp]
theorem coe_restrictModelWithCornersBoundary_symm_apply
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') (y : I'.boundary N) :
    ((e.restrictModelWithCornersBoundary I I' hEE').symm y : M) = e.symm y :=
  (rfl)

/-- The restriction of the identity to the boundaries is the identity. -/
@[simp]
theorem restrictModelWithCornersBoundary_refl :
    (Homeomorph.refl M).restrictModelWithCornersBoundary I I rfl = Homeomorph.refl _ := by
  ext x
  simp

/-- The restriction of the inverse to the boundaries is the inverse of the restriction. -/
@[simp]
theorem restrictModelWithCornersBoundary_symm
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    e.symm.restrictModelWithCornersBoundary I' I hEE'.symm =
      (e.restrictModelWithCornersBoundary I I' hEE').symm := by
  ext x : 1
  rw [Homeomorph.eq_symm_apply]
  ext
  simp

/-- The restriction of a composite to the boundaries is the composite of the restrictions. -/
theorem restrictModelWithCornersBoundary_trans {E'' H'' P : Type*} [NormedAddCommGroup E'']
    [NormedSpace 𝕜 E''] [FiniteDimensional 𝕜 E''] [TopologicalSpace H''] [TopologicalSpace P]
    [ChartedSpace H'' P] (I'' : ModelWithCorners 𝕜 E'' H'') (e' : N ≃ₜ P)
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E')
    (hE'E'' : Module.finrank 𝕜 E' = Module.finrank 𝕜 E'') :
    (e.trans e').restrictModelWithCornersBoundary I I'' (hEE'.trans hE'E'') =
      (e.restrictModelWithCornersBoundary I I' hEE').trans
        (e'.restrictModelWithCornersBoundary I' I'' hE'E'') := by
  ext x
  simp

/-- For a homeomorphism `e : M ≃ₜ N` between spaces charted with corners on finite-dimensional
spaces of the same dimension, with models `I` and `I'`, the interior of `M` for `I` is its interior
for `I'` and the charts of `N` pulled back to `M` along `e`, `e.symm.chartedSpace`. -/
theorem modelWithCornersInterior_eq_symm_chartedSpace
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    I.interior M = @ModelWithCorners.interior _ _ _ _ _ _ _ I' M _ e.symm.chartedSpace := by
  let : ChartedSpace H' M := e.symm.chartedSpace
  exact (e.isLocalHomeomorph.preimage_modelWithCorners_interior I I' hEE').symm.trans
    (e.isLocalHomeomorph.preimage_modelWithCorners_interior I' I' rfl)

end

/-- For a single model, the restriction to the interiors is Tau Ceti's
`Homeomorph.restrictInterior`. -/
theorem restrictModelWithCornersInterior_self {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [TopologicalSpace H] [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M]
    [ChartedSpace H N] (e : M ≃ₜ N) (I : ModelWithCorners 𝕜 E H) :
    e.restrictModelWithCornersInterior I I rfl = e.restrictInterior I := by
  ext x
  simp

/-- A homeomorphism of a space charted with corners on a finite-dimensional space maps the
boundary into itself. -/
theorem mapsTo_boundary {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (φ : N ≃ₜ N) : MapsTo φ (I.boundary N) (I.boundary N) :=
  φ.isLocalHomeomorph.mapsTo_modelWithCorners_boundary I I rfl

/-- A homeomorphism of a space charted with corners on a finite-dimensional space maps the
interior, as an open subset, into itself. -/
theorem mapsTo_interiorOpens {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] [TopologicalSpace H]
    (I : ModelWithCorners 𝕜 E H) {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (φ : N ≃ₜ N) : MapsTo φ (I.interiorOpens N) (I.interiorOpens N) := by
  rw [ModelWithCorners.coe_interiorOpens]
  exact φ.isLocalHomeomorph.mapsTo_modelWithCorners_interior I I rfl

end Homeomorph

namespace IsHomeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E E' H H' M N : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E]
  [FiniteDimensional 𝕜 E'] [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace M]
  [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace H' N] {f : C(M, N)} (hf : IsHomeomorph f)
  (I : ModelWithCorners 𝕜 E H) (I' : ModelWithCorners 𝕜 E' H')

/-- For a continuous map `f` that is a homeomorphism, its restriction to the interiors as a local
homeomorphism is the continuous map underlying the restriction to the interiors of the
homeomorphism `hf.homeomorph f`. The two maps are equal by definition. -/
theorem restrictModelWithCornersInterior_isLocalHomeomorph
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    hf.isOpenEmbedding.isLocalHomeomorph.restrictModelWithCornersInterior I I' hEE' =
      ((hf.homeomorph f).restrictModelWithCornersInterior I I' hEE').toContinuousMap :=
  (rfl)

/-- The restriction to the interiors of a continuous map that is a homeomorphism is a
homeomorphism. -/
theorem isHomeomorph_restrictModelWithCornersInterior
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    IsHomeomorph
      (hf.isOpenEmbedding.isLocalHomeomorph.restrictModelWithCornersInterior I I' hEE') := by
  rw [IsLocalHomeomorph.restrictModelWithCornersInterior_def, ContinuousMap.coe_restrictMapsTo]
  exact hf.mapsToRestrict _
    (hf.isOpenEmbedding.isLocalHomeomorph.preimage_modelWithCorners_interior I I' hEE').subset

/-- For a continuous map `f` that is a homeomorphism, its restriction to the boundaries as a local
homeomorphism is the continuous map underlying the restriction to the boundaries of the
homeomorphism `hf.homeomorph f`. The two maps are equal by definition, and proofs about stalk maps
along these restrictions, whose types depend on the map, rely on that. -/
theorem restrictModelWithCornersBoundary_isLocalHomeomorph
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    hf.isOpenEmbedding.isLocalHomeomorph.restrictModelWithCornersBoundary I I' hEE' =
      ((hf.homeomorph f).restrictModelWithCornersBoundary I I' hEE').toContinuousMap :=
  (rfl)

/-- The restriction to the boundaries of a continuous map that is a homeomorphism is a
homeomorphism. -/
theorem isHomeomorph_restrictModelWithCornersBoundary
    (hEE' : Module.finrank 𝕜 E = Module.finrank 𝕜 E') :
    IsHomeomorph
      (hf.isOpenEmbedding.isLocalHomeomorph.restrictModelWithCornersBoundary I I' hEE') := by
  rw [IsLocalHomeomorph.restrictModelWithCornersBoundary_def, ContinuousMap.coe_restrictMapsTo]
  exact hf.mapsToRestrict _
    (hf.isOpenEmbedding.isLocalHomeomorph.preimage_modelWithCorners_boundary I I' hEE').subset

end IsHomeomorph

end
