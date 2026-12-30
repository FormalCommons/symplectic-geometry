/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.IsLocalHomeomorph
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
import SymplecticGeometry.Topology.Homeomorph.Subtype.Inter
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Slices cut out by a normal coordinate

Let `𝕜` be a nontrivially normed field, `T` a space charted on `H` with a model with corners
`I : ModelWithCorners 𝕜 E H`, `F` a topological space with a zero, such as a normed space over
`𝕜`, `ν : T → F` a map and `C ⊆ T` a set. A *normal slice chart* of `(ν, C)`
(`SymplecticGeometry.IsNormalSliceChart`) is an open partial homeomorphism `e : T → F × H'`, for
a model with corners `I' : ModelWithCorners 𝕜 E' H'`, such that on the source of `e`

* the first coordinate of `e` is `ν`, the *normal coordinate*;
* `e` flattens `C` onto `{0} × H'` (Tau Ceti's `TauCeti.IsSliceChart`): a point lies in `C`
  exactly when `ν` vanishes at it;
* a point lies in the manifold interior of `T` exactly when the model `I'` sends the second
  coordinate of `e` into the interior of its range: the boundary of `T` is cut out by the second
  factor alone.

The normal coordinate is the *first* factor, as in Tau Ceti's
`TauCeti.localHomologyMap_uliftInt_eq_sign_det_mul_smul_of_slice`, so that its results apply to
these charts without reordering the factors. `ν` is a normal coordinate of `C`
(`SymplecticGeometry.IsNormalCoordinate`) when normal slice charts cover `C`. `C` is then locally
the zero set of `ν`; it need not be all of it, so that `C` can be an open part of `ν⁻¹(0)`.
The union of the sources of the charts chosen at the points of `C` is an open set
(`SymplecticGeometry.IsNormalCoordinate.chartDomain`) that contains `C` and on which `C` is the
zero set of `ν` (`SymplecticGeometry.IsNormalCoordinate.chartDomain_inter`). When `F` has a
single point, as a normed space of dimension zero does, that open set is `C` itself, so `C` is
open (`SymplecticGeometry.IsNormalCoordinate.isOpen_of_subsingleton`). For a normed space of
dimension zero, the inclusion `C → T` is then a local homeomorphism
(`SymplecticGeometry.IsNormalCoordinate.isLocalHomeomorph_subtypeVal_of_finrank_eq_zero`).

Followed by the swap of the factors, a normal slice chart is a slice chart onto `H' × {0}`
(`SymplecticGeometry.IsNormalSliceChart.isSliceChart_trans_prodComm`), the form that Tau Ceti's
`TauCeti.linearSliceChartedSpace` takes. With one chart chosen at each point of `C` this gives
`SymplecticGeometry.IsNormalCoordinate.chartedSpace`, a `ChartedSpace H'` structure on `C` whose
chart at `x` reads `y ↦ (e y).2` (`SymplecticGeometry.IsNormalCoordinate.chartAt_apply`). For it,
the manifold interior and boundary of `C` are the traces on `C` of those of `T`
(`SymplecticGeometry.IsNormalCoordinate.interior_eq` and `boundary_eq`), so the points of the
boundary of `T` that lie in `C` form a space homeomorphic to the boundary of `C`
(`SymplecticGeometry.IsNormalCoordinate.boundarySliceHomeomorph`), and the inclusion of the
interior of `C` into that of `T` is `SymplecticGeometry.IsNormalCoordinate.interiorInclusion`;
with its codomain restricted to the preimage of `C`, it is the homeomorphism
`SymplecticGeometry.IsNormalCoordinate.interiorSliceHomeomorph`.
The same holds for an open subset of `C`, charted as such
(`SymplecticGeometry.IsNormalCoordinate.mem_interior_opens_iff`), and for the slice of a normal
coordinate on an open set of `T`
(`SymplecticGeometry.IsNormalCoordinate.mem_interior_iff_of_opens`).
The charts of `T` enter a normal slice chart only through the manifold interior of `T`, so a
normal slice chart for one charted structure on `T` is one for any other with the same manifold
interior (`SymplecticGeometry.IsNormalSliceChart.of_interior_eq`). Restricted to an open set `V`
of `T`, a normal slice chart of `(ν, C)` is one of `(ν, C₁)` for every `C₁` that has the same
trace on `V` as `C` (`SymplecticGeometry.IsNormalSliceChart.restrOpen_of_inter_eq`).

Normal coordinates pull back along local homeomorphisms. If `f : T' → T` is a local homeomorphism
that respects the manifold interiors, as every local homeomorphism between spaces charted on
finite-dimensional spaces of the same dimension does, then `ν ∘ f` is a normal coordinate of
`f⁻¹(C)` (`SymplecticGeometry.IsNormalCoordinate.comp` and `comp_of_finrank_eq`; for the
inclusion of an open set, `SymplecticGeometry.IsNormalCoordinate.restrict`): an open
partial homeomorphism that agrees with `f`, followed by a normal slice chart of `(ν, C)`, is a
normal slice chart of `(ν ∘ f, f⁻¹(C))` (`SymplecticGeometry.IsNormalSliceChart.trans`). The
restriction `C.restrictPreimage f : f⁻¹(C) → C` is a local homeomorphism
(`IsLocalHomeomorph.restrictPreimage`), and for the charts `chartedSpace` of the two slices it
pulls the manifold interior of `C` back to that of `f⁻¹(C)`
(`SymplecticGeometry.IsNormalCoordinate.preimage_restrictPreimage_interior`). The charts that
`chartedSpace` chooses on `f⁻¹(C)` need not be those that `f` pulls back from `C`, so the
restriction need not read as the identity in them.

Followed by `g × id`, for a homeomorphism `g : F ≃ₜ F'` that fixes `0`, a normal slice chart of
`(ν, C)` becomes one of `(g ∘ ν, C)` (`SymplecticGeometry.IsNormalSliceChart.trans_prodCongr_refl`).
Together with `trans`, this moves a normal slice chart along a homeomorphism of `T` that preserves
`C` and the interior and changes `ν` by such a `g`
(`SymplecticGeometry.IsNormalSliceChart.homeomorph_trans`). Applied at every point of `C`, it
shows that `g ∘ ν` is a normal coordinate of `C` when `ν` is
(`SymplecticGeometry.IsNormalCoordinate.homeomorph_comp`), for instance for a continuous linear
isomorphism `g` (`SymplecticGeometry.IsNormalCoordinate.continuousLinearEquiv_comp`).

The product `F × H'`, with its product charts, with normal coordinate `Prod.fst` and slice
`{0} × H'`, is an example (`SymplecticGeometry.isNormalCoordinate_fst`); for the half-space
`H' = EuclideanHalfSpace n` it is the local form of a slice that meets the boundary.

With `𝕜 = ℝ`, as `SymplecticGeometry.orientationSheaf` takes it, this is the setting of the
slice `Z_IJ = s_(J ∖ I)⁻¹(0)` of the thickening `X_J` of an implicit atlas over the regular locus
of `X_I` (Pardon, Definition 4.1.3). The local product charts of the atlas
(`TauCeti.ImplicitAtlasWithBoundary.exists_openPartialHomeomorph`) have the normal coordinate
`s_(J ∖ I)` as their second factor and the boundary `∂X_J` cut out by their first factor, so
composed with the swap of the factors they are meant to give normal slice charts of the regular
locus of `X_J`; this file does not prove that, and gives the example above.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 (the
  virtual orientation sheaf, whose compatibility with the footprint maps `ψ_IJ` of an implicit atlas
  involves the zero set of `s_(J∖I)` in `X_J^reg` over `X_I^reg`, a slice of the kind cut out here).
-/

public section

open Set Topology TopologicalSpace Manifold

namespace SymplecticGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) {T : Type*} [TopologicalSpace T] [ChartedSpace H T]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  (I' : ModelWithCorners 𝕜 E' H') {F : Type*} [TopologicalSpace F] [Zero F]

/-- An open partial homeomorphism `e : T → F × H'` is a **normal slice chart** of the slice
`C ⊆ T` cut out by the normal coordinate `ν : T → F` when, on the source of `e`, the first
coordinate of `e` is `ν`, `e` flattens `C` onto `{0} × H'`, and a point lies in the manifold
interior of `T` (for the model `I`) exactly when `I'` sends the second coordinate of `e` into the
interior of its range. The normal coordinate is the first factor. -/
structure IsNormalSliceChart (ν : T → F) (C : Set T) (e : OpenPartialHomeomorph T (F × H')) :
    Prop where
  /-- On the source, the first coordinate of the chart is the normal coordinate. -/
  fst_eq : ∀ y ∈ e.source, (e y).1 = ν y
  /-- The chart flattens the slice onto `{0} × H'`. -/
  isSliceChart : TauCeti.IsSliceChart e ({0} ×ˢ univ) C
  /-- On the source, the interior of `T` is cut out by the second coordinate alone. -/
  mem_interior_iff : ∀ y ∈ e.source, y ∈ I.interior T ↔ I' (e y).2 ∈ interior (range I')

/-- `ν : T → F` is a **normal coordinate** of `C ⊆ T` when every point of `C` lies in the source
of a normal slice chart of `(ν, C)` with values in `F × H'`. -/
def IsNormalCoordinate (ν : T → F) (C : Set T) : Prop :=
  ∀ x ∈ C, ∃ e : OpenPartialHomeomorph T (F × H'), x ∈ e.source ∧ IsNormalSliceChart I I' ν C e

variable {I I'} {ν : T → F} {C : Set T}

theorem isNormalCoordinate_iff :
    IsNormalCoordinate I I' ν C ↔
      ∀ x ∈ C, ∃ e : OpenPartialHomeomorph T (F × H'), x ∈ e.source ∧
        IsNormalSliceChart I I' ν C e :=
  Iff.rfl

namespace IsNormalSliceChart

variable {e : OpenPartialHomeomorph T (F × H')} (he : IsNormalSliceChart I I' ν C e)
include he

/-- On the source of a normal slice chart, the slice is the zero set of the normal coordinate. -/
theorem mem_iff {y : T} (hy : y ∈ e.source) : y ∈ C ↔ ν y = 0 := by
  rw [he.isSliceChart.mem_iff hy, ← he.fst_eq y hy]
  simp

/-- On the source of a normal slice chart, the slice is the zero set of the first coordinate of
the chart, the hypothesis of Tau Ceti's `OpenPartialHomeomorph.zeroSliceProdChart`. -/
theorem mem_iff_fst_eq_zero : ∀ y ∈ e.source, y ∈ C ↔ (e y).1 = 0 := fun y hy ↦ by
  rw [he.mem_iff hy, he.fst_eq y hy]

/-- On the source of a normal slice chart, a point lies in the manifold boundary of `T` exactly
when `I'` does not send the second coordinate of the chart into the interior of its range. -/
theorem mem_boundary_iff {y : T} (hy : y ∈ e.source) :
    y ∈ I.boundary T ↔ I' (e y).2 ∉ interior (range I') := by
  rw [← ModelWithCorners.compl_interior, mem_compl_iff, he.mem_interior_iff y hy]

/-- The interior points of `T` in the source of a normal slice chart form an open set: there they
are the points whose second coordinate `I'` sends into the interior of its range. -/
theorem isOpen_source_inter_interior : IsOpen (e.source ∩ I.interior T) := by
  have : e.source ∩ I.interior T = e.source ∩ e ⁻¹' (univ ×ˢ (I' ⁻¹' interior (range I'))) :=
    Set.ext fun y ↦ and_congr_right fun hy ↦ by simp [he.mem_interior_iff y hy]
  rw [this]
  exact e.continuousOn.isOpen_inter_preimage e.open_source
    (isOpen_univ.prod (isOpen_interior.preimage I'.continuous))

/-- On the source of a normal slice chart, a point of the slice is read on `{0} × H'`. -/
theorem mk_zero_snd_eq {y : T} (hy : y ∈ e.source) (hyC : y ∈ C) : ((0 : F), (e y).2) = e y :=
  Prod.ext (by rw [he.fst_eq y hy, (he.mem_iff hy).1 hyC]) rfl

/-- Followed by the swap of the factors, a normal slice chart flattens the slice onto `H' × {0}`,
the form of the slice charts of `TauCeti.linearSliceChartedSpace`. -/
theorem isSliceChart_trans_prodComm :
    TauCeti.IsSliceChart (e.trans (Homeomorph.prodComm F H').toOpenPartialHomeomorph)
      (univ ×ˢ {0}) C := by
  simpa [Homeomorph.coe_prodComm, image_swap_prod] using
    he.isSliceChart.transHomeomorph (Homeomorph.prodComm F H')

/-- **A normal slice chart followed by a change of the normal coordinate.** If `g : F ≃ₜ F'` fixes
`0`, then `e` followed by `g × id` is a normal slice chart of `(g ∘ ν, C)`. -/
theorem trans_prodCongr_refl {F' : Type*} [TopologicalSpace F'] [Zero F'] (g : F ≃ₜ F')
    (hg : g 0 = 0) :
    IsNormalSliceChart I I' (g ∘ ν) C
      (e.trans (g.prodCongr (Homeomorph.refl H')).toOpenPartialHomeomorph) where
  fst_eq y hy := by
    have hy' : y ∈ e.source := by simpa using hy
    simp [he.fst_eq _ hy']
  isSliceChart := by
    refine TauCeti.isSliceChart_iff.2 fun y hy ↦ ?_
    have hy' : y ∈ e.source := by simpa using hy
    rw [he.isSliceChart.mem_iff hy']
    simp [g.injective.eq_iff' hg]
  mem_interior_iff y hy := by
    have hy' : y ∈ e.source := by simpa using hy
    rw [he.mem_interior_iff _ hy']
    simp

/-- **A normal slice chart for another charted structure with the same interior.** The charts of
`T` enter a normal slice chart only through the manifold interior of `T`, so if `T` is also
charted on `H₀`, for a model `J` on `E₀`, with the same manifold interior, then `e` is a normal
slice chart of `(ν, C)` for `J` too. -/
theorem of_interior_eq {E₀ H₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀]
    [TopologicalSpace H₀] {J : ModelWithCorners 𝕜 E₀ H₀} [ChartedSpace H₀ T]
    (h : I.interior T = J.interior T) : IsNormalSliceChart J I' ν C e where
  fst_eq := he.fst_eq
  isSliceChart := he.isSliceChart
  mem_interior_iff y hy := by rw [← h, he.mem_interior_iff y hy]

/-- **A normal slice chart restricted to an open set.** The restriction of a normal slice chart
of `(ν, C)` to an open set `V` is a normal slice chart of `(ν, C₁)` for every `C₁` with the same
trace on `V` as `C`. -/
theorem restrOpen_of_inter_eq {C₁ V : Set T} (hV : IsOpen V) (hC : C₁ ∩ V = C ∩ V) :
    IsNormalSliceChart I I' ν C₁ (e.restrOpen V hV) where
  fst_eq y hy := he.fst_eq y hy.1
  isSliceChart := TauCeti.isSliceChart_iff.2 fun y hy ↦ by
    have h := (he.isSliceChart.restrOpen hV).mem_iff hy
    rwa [← hC, mem_inter_iff, and_iff_left hy.2] at h
  mem_interior_iff y hy := he.mem_interior_iff y hy.1

/-- **A normal slice chart with a normal coordinate in a trivial space.** If `F` has a single
point, then the source of a normal slice chart lies in the slice. -/
theorem source_subset_of_subsingleton [Subsingleton F] : e.source ⊆ C :=
  fun _ hy ↦ (he.mem_iff hy).2 (Subsingleton.elim _ _)

end IsNormalSliceChart

namespace IsNormalCoordinate

variable (h : IsNormalCoordinate I I' ν C)

/-- The normal slice chart that a normal coordinate gives at a point of the slice. -/
noncomputable def chart (x : C) : OpenPartialHomeomorph T (F × H') :=
  (h x x.property).choose

theorem mem_chart_source (x : C) : (x : T) ∈ (h.chart x).source :=
  (h x x.property).choose_spec.1

theorem isNormalSliceChart_chart (x : C) : IsNormalSliceChart I I' ν C (h.chart x) :=
  (h x x.property).choose_spec.2

/-- **The chart domain of a normal coordinate**: the open set of `T` covered by the normal slice
charts `IsNormalCoordinate.chart`, the union of their sources. It contains the slice
(`IsNormalCoordinate.subset_chartDomain`), and on it the slice is the zero set of the normal
coordinate (`IsNormalCoordinate.chartDomain_inter`). -/
noncomputable def chartDomain : Opens T :=
  ⟨⋃ x : C, (h.chart x).source, isOpen_iUnion fun x ↦ (h.chart x).open_source⟩

theorem coe_chartDomain : (h.chartDomain : Set T) = ⋃ x : C, (h.chart x).source :=
  (rfl)

theorem mem_chartDomain_iff {y : T} : y ∈ h.chartDomain ↔ ∃ x : C, y ∈ (h.chart x).source := by
  rw [← SetLike.mem_coe, coe_chartDomain, mem_iUnion]

theorem chart_source_subset_chartDomain (x : C) : (h.chart x).source ⊆ h.chartDomain :=
  fun _ hy ↦ h.mem_chartDomain_iff.2 ⟨x, hy⟩

/-- The chart domain of a normal coordinate contains the slice. -/
theorem subset_chartDomain : C ⊆ h.chartDomain :=
  fun x hx ↦ h.chart_source_subset_chartDomain ⟨x, hx⟩ (h.mem_chart_source ⟨x, hx⟩)

/-- On the chart domain of a normal coordinate `ν`, a point lies in the slice exactly when `ν`
vanishes at it. -/
theorem mem_iff_of_mem_chartDomain {y : T} (hy : y ∈ h.chartDomain) : y ∈ C ↔ ν y = 0 := by
  obtain ⟨x, hx⟩ := h.mem_chartDomain_iff.1 hy
  exact (h.isNormalSliceChart_chart x).mem_iff hx

/-- On the chart domain of a normal coordinate `ν`, the slice is the zero set of `ν`. -/
theorem chartDomain_inter :
    (h.chartDomain : Set T) ∩ C = (h.chartDomain : Set T) ∩ {y | ν y = 0} :=
  Set.ext fun _ ↦ and_congr_right h.mem_iff_of_mem_chartDomain

/-- If the normal coordinate takes values in a space with a single point, the chart domain is the
slice itself. -/
theorem coe_chartDomain_of_subsingleton [Subsingleton F] : (h.chartDomain : Set T) = C :=
  (iUnion_subset fun x ↦ (h.isNormalSliceChart_chart x).source_subset_of_subsingleton).antisymm
    h.subset_chartDomain

include h in
/-- **A slice cut out by a normal coordinate in a trivial space is open.** If the normal
coordinate takes values in a space with a single point, such as a normed space of dimension zero,
then the slice is open, being the union of the sources of its normal slice charts. -/
theorem isOpen_of_subsingleton [Subsingleton F] : IsOpen C :=
  h.coe_chartDomain_of_subsingleton ▸ h.chartDomain.isOpen

/-- **The inclusion of a slice whose normal space has dimension zero is a local homeomorphism.**
If the normal coordinate takes values in a finite-dimensional normed space of dimension zero, then
the inclusion `C → T` is a local homeomorphism, since `C` is open. -/
theorem isLocalHomeomorph_subtypeVal_of_finrank_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F] {ν : T → F} (h : IsNormalCoordinate I I' ν C)
    (hF : Module.finrank 𝕜 F = 0) : IsLocalHomeomorph (ContinuousMap.subtypeVal C) := by
  have : Subsingleton F := Module.finrank_zero_iff.1 hF
  rw [funext (ContinuousMap.subtypeVal_apply C)]
  exact h.isOpen_of_subsingleton.isOpenEmbedding_subtypeVal.isLocalHomeomorph

/-- **The charts of a slice** `C` cut out by a normal coordinate `ν`: at each point `x` of `C`,
the chart `y ↦ (e y).2` of `C` for the normal slice chart `e` that `ν` gives at `x`. It is Tau
Ceti's `TauCeti.linearSliceChartedSpace` for these charts followed by the swap of the factors. -/
@[instance_reducible]
noncomputable def chartedSpace : ChartedSpace H' C :=
  TauCeti.linearSliceChartedSpace
    (fun x ↦ (h.chart x).trans (Homeomorph.prodComm F H').toOpenPartialHomeomorph)
    (fun x ↦ (h.isNormalSliceChart_chart x).isSliceChart_trans_prodComm)
    (fun x ↦ by simpa using h.mem_chart_source x)

/-- The chart of the slice at `x` reads the second coordinate of the normal slice chart at `x`. -/
theorem chartAt_apply (x y : C) :
    letI := h.chartedSpace
    chartAt H' x y = (h.chart x y).2 := by
  rw [chartedSpace, TauCeti.linearSliceChartedSpace_chartAt, TauCeti.linearSliceChart_apply]
  simp

/-- The source of the chart of the slice at `x` is the part of the slice in the source of the
normal slice chart at `x`. -/
theorem chartAt_source (x : C) :
    letI := h.chartedSpace
    (chartAt H' x).source = Subtype.val ⁻¹' (h.chart x).source := by
  rw [chartedSpace, TauCeti.linearSliceChartedSpace_chartAt, TauCeti.linearSliceChart_source]
  simp

/-- A point of the slice lies in its manifold interior, for the charts `chartedSpace`, exactly
when it lies in the manifold interior of `T`. -/
theorem mem_interior_iff (x : C) :
    letI := h.chartedSpace
    x ∈ I'.interior C ↔ (x : T) ∈ I.interior T := by
  let := h.chartedSpace
  rw [(h.isNormalSliceChart_chart x).mem_interior_iff _ (h.mem_chart_source x),
    ModelWithCorners.interior, mem_ofPred_eq, ModelWithCorners.IsInteriorPoint, extChartAt_coe,
    Function.comp_apply, h.chartAt_apply]

/-- A point of the slice that lies in the manifold interior of `T` is off the manifold boundary
of the slice, for the charts `chartedSpace`. -/
theorem notMem_boundary_of_coe_mem_interior {x : C} (hx : (x : T) ∈ I.interior T) :
    letI := h.chartedSpace
    x ∉ I'.boundary C :=
  letI := h.chartedSpace
  disjoint_left.1 I'.disjoint_interior_boundary ((h.mem_interior_iff x).2 hx)

/-- **The manifold interior of the slice**, for the charts `chartedSpace`, is its trace on the
manifold interior of `T`. -/
theorem interior_eq :
    letI := h.chartedSpace
    I'.interior C = Subtype.val ⁻¹' I.interior T :=
  Set.ext h.mem_interior_iff

/-- **The manifold boundary of the slice**, for the charts `chartedSpace`, is its trace on the
manifold boundary of `T`. -/
theorem boundary_eq :
    letI := h.chartedSpace
    I'.boundary C = Subtype.val ⁻¹' I.boundary T := by
  let := h.chartedSpace
  rw [← ModelWithCorners.compl_interior, ← ModelWithCorners.compl_interior, h.interior_eq,
    preimage_compl]

/-- **The boundary of the slice as a slice of the boundary.** For the charts `chartedSpace` of
the slice, the points of the manifold boundary of `T` that lie in `C` form a space homeomorphic
to the manifold boundary of `C`, by the map that keeps the underlying point of `T`: the swap
of subspaces `Homeomorph.Set.preimageValComm` followed by the retyping along
`IsNormalCoordinate.boundary_eq`. -/
noncomputable def boundarySliceHomeomorph :
    letI := h.chartedSpace
    {x : I.boundary T | (x : T) ∈ C} ≃ₜ I'.boundary C :=
  letI := h.chartedSpace
  (Homeomorph.Set.preimageValComm (I.boundary T) C).trans
    (Homeomorph.setCongr h.boundary_eq.symm)

/-- `IsNormalCoordinate.boundarySliceHomeomorph` keeps the underlying point of `T`. -/
@[simp]
theorem coe_coe_boundarySliceHomeomorph_apply
    (x : letI := h.chartedSpace; {x : I.boundary T | (x : T) ∈ C}) :
    ((h.boundarySliceHomeomorph x : C) : T) = x := by
  let := h.chartedSpace
  rw [boundarySliceHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  rw [Homeomorph.Set.preimageValComm_apply]

/-- The inverse of `IsNormalCoordinate.boundarySliceHomeomorph` keeps the underlying point
of `T`. -/
@[simp]
theorem coe_coe_boundarySliceHomeomorph_symm_apply
    (y : letI := h.chartedSpace; I'.boundary C) :
    ((h.boundarySliceHomeomorph.symm y : I.boundary T) : T) = y := by
  let := h.chartedSpace
  rw [boundarySliceHomeomorph, Homeomorph.symm_trans_apply, Homeomorph.setCongr_symm_apply,
    Homeomorph.Set.preimageValComm_symm, Homeomorph.Set.preimageValComm_apply]

/-- **The inclusion of the interior of the slice into the interior of `T`**, for the charts
`chartedSpace` of the slice: a point of the manifold interior of `C` lies in the manifold interior
of `T` (`IsNormalCoordinate.mem_interior_iff`). -/
@[expose] def interiorInclusion :
    letI := h.chartedSpace
    C(I'.interior C, I.interior T) where
  toFun x := ⟨x.val.val, (h.mem_interior_iff x.val).1 x.property⟩
  continuous_toFun := by fun_prop

/-- The inclusion of the interior of the slice into the interior of `T` sends a point to itself. -/
@[simp]
theorem coe_interiorInclusion_apply
    (x : letI := h.chartedSpace; I'.interior C) :
    (h.interiorInclusion x : T) = x :=
  (rfl)

/-- **The interior of the slice as the preimage of the slice in the interior of `T`.** For the
charts `chartedSpace` of the slice, the manifold interior of `C` is homeomorphic to the preimage of
`C` under the inclusion of the manifold interior of `T`, by the map that keeps the underlying point
of `T`: the retyping along `IsNormalCoordinate.interior_eq` followed by the swap of subspaces
`Homeomorph.Set.preimageValComm`. It is the interior counterpart of
`IsNormalCoordinate.boundarySliceHomeomorph`. -/
noncomputable def interiorSliceHomeomorph :
    letI := h.chartedSpace
    I'.interior C ≃ₜ ContinuousMap.subtypeVal (I.interior T) ⁻¹' C :=
  letI := h.chartedSpace
  (Homeomorph.setCongr h.interior_eq).trans (Homeomorph.Set.preimageValComm C (I.interior T))

/-- `IsNormalCoordinate.interiorSliceHomeomorph` is `IsNormalCoordinate.interiorInclusion` with
its codomain restricted. -/
theorem interiorSliceHomeomorph_apply
    (y : letI := h.chartedSpace; I'.interior C) :
    h.interiorSliceHomeomorph y = ⟨h.interiorInclusion y, y.val.property⟩ := by
  let := h.chartedSpace
  -- the codomain is the preimage under `ContinuousMap.subtypeVal`, which `preimageValComm_apply`
  -- states for `Subtype.val`
  exact Homeomorph.Set.preimageValComm_apply C (I.interior T) (Homeomorph.setCongr h.interior_eq y)

/-- `IsNormalCoordinate.interiorSliceHomeomorph` keeps the point of the interior of `T`. -/
@[simp]
theorem coe_interiorSliceHomeomorph_apply
    (y : letI := h.chartedSpace; I'.interior C) :
    (h.interiorSliceHomeomorph y : I.interior T) = h.interiorInclusion y := by
  rw [interiorSliceHomeomorph_apply]

/-- The inverse of `IsNormalCoordinate.interiorSliceHomeomorph` keeps the underlying point
of `T`. -/
@[simp]
theorem coe_coe_interiorSliceHomeomorph_symm_apply
    (z : ContinuousMap.subtypeVal (I.interior T) ⁻¹' C) :
    letI := h.chartedSpace
    ((h.interiorSliceHomeomorph.symm z : C) : T) = ((z : I.interior T) : T) := by
  let := h.chartedSpace
  obtain ⟨y, rfl⟩ := h.interiorSliceHomeomorph.surjective z
  rw [Homeomorph.symm_apply_apply, coe_interiorSliceHomeomorph_apply, coe_interiorInclusion_apply]

/-- `IsNormalCoordinate.interiorSliceHomeomorph`, followed by the map from the preimage of `C` in
the interior of `T` to `C`, is the inclusion of the interior of `C` into `C`. -/
theorem restrictPreimage_comp_interiorSliceHomeomorph :
    letI := h.chartedSpace
    ((ContinuousMap.subtypeVal (I.interior T)).restrictPreimage C).comp
        h.interiorSliceHomeomorph.toContinuousMap =
      ContinuousMap.subtypeVal (I'.interior C) := by
  ext y
  simp [interiorSliceHomeomorph_apply]

/-- A point of an open subset `U` of the slice, charted as an open subset of the slice with its
charts `chartedSpace`, lies in the manifold interior of `U` exactly when it lies in the manifold
interior of `T`. -/
theorem mem_interior_opens_iff {U : Opens C} (x : U) :
    letI := h.chartedSpace
    x ∈ I'.interior U ↔ ((x : C) : T) ∈ I.interior T := by
  let := h.chartedSpace
  rw [ModelWithCorners.interior_open, mem_preimage, h.mem_interior_iff]

end IsNormalCoordinate

/-! ### Pulling a normal coordinate back along a local homeomorphism -/

section LocalHomeomorph

variable {E₀ H₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace 𝕜 E₀] [TopologicalSpace H₀]
  {I₀ : ModelWithCorners 𝕜 E₀ H₀} {T' : Type*} [TopologicalSpace T'] [ChartedSpace H₀ T']

/-- **A normal slice chart pulled back along an open partial homeomorphism.** Let
`g : T' → T` be an open partial homeomorphism such that, on its source, a point lies in the
manifold interior of `T'` (model `I₀`) exactly when its image lies in that of `T` (model `I`).
Then `g` followed by a normal slice chart `e` of `(ν, C)` is a normal slice chart of
`(ν ∘ g, g⁻¹(C))`, for `I₀` and the same `I'`. -/
theorem IsNormalSliceChart.trans {e : OpenPartialHomeomorph T (F × H')}
    (he : IsNormalSliceChart I I' ν C e) (g : OpenPartialHomeomorph T' T)
    (hint : ∀ y ∈ g.source, g y ∈ I.interior T ↔ y ∈ I₀.interior T') :
    IsNormalSliceChart I₀ I' (ν ∘ g) (g ⁻¹' C) (g.trans e) where
  fst_eq y hy := he.fst_eq (g y) hy.2
  isSliceChart := TauCeti.isSliceChart_iff.2 fun _ hy ↦ he.isSliceChart.mem_iff hy.2
  mem_interior_iff y hy := (hint y hy.1).symm.trans (he.mem_interior_iff (g y) hy.2)

/-- **A normal slice chart transported along a homeomorphism.** Let `φ : T ≃ₜ T` map `C` onto
`C` and the manifold interior of `T` onto itself, and move the normal coordinate by a
homeomorphism `g` of `F` fixing `0`: `ν (φ y) = g (ν y)`. Then `y ↦ (g⁻¹ (e (φ y)).1, (e (φ y)).2)`
is again a normal slice chart of `(ν, C)`, with source `φ⁻¹` of that of `e`. -/
theorem IsNormalSliceChart.homeomorph_trans {e : OpenPartialHomeomorph T (F × H')}
    (he : IsNormalSliceChart I I' ν C e) (φ : T ≃ₜ T) (g : F ≃ₜ F) (hg : g 0 = 0)
    (hC : ∀ y, φ y ∈ C ↔ y ∈ C) (hint : ∀ y, φ y ∈ I.interior T ↔ y ∈ I.interior T)
    (hν : ∀ y, ν (φ y) = g (ν y)) :
    IsNormalSliceChart I I' ν C (φ.toOpenPartialHomeomorph.trans
      (e.trans (g.symm.prodCongr (Homeomorph.refl H')).toOpenPartialHomeomorph)) := by
  have hφ := he.trans φ.toOpenPartialHomeomorph fun y _ ↦ hint y
  rw [show ν ∘ φ.toOpenPartialHomeomorph = g ∘ ν from funext fun y ↦ by simp [hν],
    show φ.toOpenPartialHomeomorph ⁻¹' C = C from Set.ext fun y ↦ by simp [hC]] at hφ
  have := hφ.trans_prodCongr_refl g.symm (by rw [g.symm_apply_eq, hg])
  rwa [← Function.comp_assoc, g.symm_comp_self, Function.id_comp,
    OpenPartialHomeomorph.trans_assoc] at this

namespace IsNormalCoordinate

/-- **A normal coordinate followed by a homeomorphism.** If `ν` is a normal coordinate of
`C ⊆ T` and `g : F ≃ₜ F'` fixes `0`, then `g ∘ ν` is a normal coordinate of the same `C`, for the
same models: at each point, a normal slice chart of `ν` followed by `g × id` is one of `g ∘ ν`
(`IsNormalSliceChart.trans_prodCongr_refl`). -/
theorem homeomorph_comp (h : IsNormalCoordinate I I' ν C) {F' : Type*} [TopologicalSpace F']
    [Zero F'] (g : F ≃ₜ F') (hg : g 0 = 0) : IsNormalCoordinate I I' (g ∘ ν) C := fun x hx ↦
  ⟨_, by simpa using h.mem_chart_source ⟨x, hx⟩,
    (h.isNormalSliceChart_chart ⟨x, hx⟩).trans_prodCongr_refl g hg⟩

/-- **A normal coordinate followed by a linear isomorphism.** If `ν` is a normal coordinate of
`C ⊆ T` and `L : F₁ ≃L[R] F₂` is a continuous linear isomorphism, then `L ∘ ν` is a normal
coordinate of the same `C`, for the same models. -/
theorem continuousLinearEquiv_comp {R F₁ F₂ : Type*} [Semiring R] [TopologicalSpace F₁]
    [AddCommMonoid F₁] [Module R F₁] [TopologicalSpace F₂] [AddCommMonoid F₂] [Module R F₂]
    {ν : T → F₁} (h : IsNormalCoordinate I I' ν C) (L : F₁ ≃L[R] F₂) :
    IsNormalCoordinate I I' (L ∘ ν) C :=
  h.homeomorph_comp L.toHomeomorph (map_zero L)

/-- **A normal coordinate pulled back along a local homeomorphism.** Let `f : T' → T` be a local
homeomorphism that sends a point to the manifold interior of `T` (model `I`) exactly when the
point lies in that of `T'` (model `I₀`). If `ν` is a normal coordinate of `C ⊆ T`, then `ν ∘ f`
is a normal coordinate of `f⁻¹(C)`, for `I₀` and the same `I'`: at each point, an open partial
homeomorphism that agrees with `f` there, followed by a normal slice chart of `(ν, C)`, is a
normal slice chart (`IsNormalSliceChart.trans`). For finite-dimensional models of the same
dimension the hypothesis on interiors always holds (`IsNormalCoordinate.comp_of_finrank_eq`). -/
theorem comp (h : IsNormalCoordinate I I' ν C) {f : T' → T} (hf : IsLocalHomeomorph f)
    (hint : ∀ y, f y ∈ I.interior T ↔ y ∈ I₀.interior T') :
    IsNormalCoordinate I₀ I' (ν ∘ f) (f ⁻¹' C) := by
  intro x hx
  obtain ⟨g, hxg, rfl⟩ := hf x
  obtain ⟨e, hgx, he⟩ := h (g x) hx
  exact ⟨g.trans e, ⟨hxg, hgx⟩, he.trans g fun y _ ↦ hint y⟩

/-- **A normal coordinate pulled back along a local homeomorphism**, for finite-dimensional
models of the same dimension. If `ν` is a normal coordinate of `C ⊆ T` and `f : T' → T` is a
local homeomorphism, then `ν ∘ f` is a normal coordinate of `f⁻¹(C)`: by the topological
invariance of the interior (`IsLocalHomeomorph.mem_modelWithCorners_interior_iff`), `f` respects
the manifold interiors. -/
theorem comp_of_finrank_eq [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E₀]
    (h : IsNormalCoordinate I I' ν C) {f : T' → T} (hf : IsLocalHomeomorph f)
    (hE : Module.finrank 𝕜 E₀ = Module.finrank 𝕜 E) :
    IsNormalCoordinate I₀ I' (ν ∘ f) (f ⁻¹' C) :=
  h.comp hf (hf.mem_modelWithCorners_interior_iff I₀ I hE)

/-- **A normal coordinate restricted to an open set.** If `ν` is a normal coordinate of `C ⊆ T`,
then for every open set `U` of `T`, charted as an open subset, the restriction of `ν` to `U` is a
normal coordinate of the trace of `C` on `U`, for the same models: the inclusion of `U` is a
local homeomorphism that respects the manifold interiors (`ModelWithCorners.interior_open`). -/
theorem restrict (h : IsNormalCoordinate I I' ν C) (U : Opens T) :
    IsNormalCoordinate I I' (ν ∘ Subtype.val : U → F) (Subtype.val ⁻¹' C) :=
  h.comp U.isOpenEmbedding'.isLocalHomeomorph fun _ ↦ by
    rw [ModelWithCorners.interior_open, mem_preimage]

/-- **The interior of a slice of an open set.** Let `U` be an open set of `T`, charted as an open
subset, and `ν'` a normal coordinate of `C' ⊆ U`, such as the restriction of a normal coordinate
of `T` (`IsNormalCoordinate.restrict`). For the charts `chartedSpace` of `C'`, a point of `C'`
lies in its manifold interior exactly when it lies in the manifold interior of `T`. -/
theorem mem_interior_iff_of_opens {U : Opens T} {ν' : U → F} {C' : Set U}
    (h : IsNormalCoordinate I I' ν' C') (x : C') :
    letI := h.chartedSpace
    x ∈ I'.interior C' ↔ ((x : U) : T) ∈ I.interior T := by
  rw [h.mem_interior_iff, ModelWithCorners.interior_open, mem_preimage]

/-- **The restriction to the slices respects their interiors.** Let `f : T' → T` send a point to
the manifold interior of `T` exactly when the point lies in that of `T'`, and let `ν` and `ν ∘ f`
be normal coordinates of `C` and of `f⁻¹(C)`. For the charts `chartedSpace` of both slices, the
restriction `f⁻¹(C) → C` of `f` sends a point to the manifold interior of `C` exactly when the
point lies in that of `f⁻¹(C)`. -/
theorem restrictPreimage_mem_interior_iff (h : IsNormalCoordinate I I' ν C) {f : T' → T}
    (h' : IsNormalCoordinate I₀ I' (ν ∘ f) (f ⁻¹' C))
    (hint : ∀ y, f y ∈ I.interior T ↔ y ∈ I₀.interior T') (x : f ⁻¹' C) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    C.restrictPreimage f x ∈ I'.interior C ↔ x ∈ I'.interior (f ⁻¹' C) := by
  rw [h.mem_interior_iff, h'.mem_interior_iff]
  exact hint x

/-- **The restriction to the slices pulls back the interior**: under the hypotheses of
`IsNormalCoordinate.restrictPreimage_mem_interior_iff`, the preimage of the manifold interior of
`C` under the restriction `f⁻¹(C) → C` of `f` is the manifold interior of `f⁻¹(C)`. -/
theorem preimage_restrictPreimage_interior (h : IsNormalCoordinate I I' ν C) {f : T' → T}
    (h' : IsNormalCoordinate I₀ I' (ν ∘ f) (f ⁻¹' C))
    (hint : ∀ y, f y ∈ I.interior T ↔ y ∈ I₀.interior T') :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    C.restrictPreimage f ⁻¹' I'.interior C = I'.interior (f ⁻¹' C) :=
  Set.ext (h.restrictPreimage_mem_interior_iff h' hint)

end IsNormalCoordinate

end LocalHomeomorph

/-- **A product is sliced by its first coordinate.** In `F × H'`, with its product charts for the
model `𝓘(𝕜, F).prod I'`, the first projection is a normal coordinate of the slice `{0} × H'`,
with the identity as normal slice chart: the boundary of `F × H'` is `F` times the boundary of
`H'`. -/
theorem isNormalCoordinate_fst {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] :
    IsNormalCoordinate (𝓘(𝕜, F).prod I') I' (Prod.fst : F × H' → F) {p | p.1 = 0} := by
  refine fun x _ ↦ ⟨OpenPartialHomeomorph.refl _, mem_univ x,
    ⟨fun _ _ ↦ rfl, TauCeti.isSliceChart_iff.2 fun y _ ↦ ?_, fun y _ ↦ ?_⟩⟩
  · simp
  · rw [ModelWithCorners.interior_prod, ModelWithCorners.interior_eq_univ, univ_prod, mem_preimage]
    simp [ModelWithCorners.interior, ModelWithCorners.IsInteriorPoint]

end SymplecticGeometry

end
