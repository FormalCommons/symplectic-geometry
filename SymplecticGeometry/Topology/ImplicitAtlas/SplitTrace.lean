/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.SplitCoordinate
import SymplecticGeometry.Topology.ImplicitAtlas.SplitOverlap

/-!
# The common trace of the first slice and of `C_JK` on the common chart domain

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J ⊆ K`. Write `h` for the split normal
coordinate of `C_IK`
(`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff`), and
`U` for the common chart domain `TauCeti.ImplicitAtlasWithBoundary.regLocusSplitDomain hIJ hJK`,
an open set of `X_K^reg` charted as an open subset. On `U`, the first slice `h.fstSlice` and the
slice `C_JK` have the same trace, since both are the zero set of `s_(K ∖ J)` there
(`regLocusSplitDomain_inter_fstSlice_eq_inter_regLocusSlice`). This file names
that trace, its two chart structures and its maps to the two slices, so that statements about
them need not repeat their construction:

* `TauCeti.ImplicitAtlasWithBoundary.regLocusSplitTrace`: the trace `W ⊆ U` of `C_JK`, equal to
  that of the first slice (`regLocusSplitTrace_eq_preimage_fstSlice`).
* `TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_fstSlice_regLocusSplitTrace` and
  `isNormalCoordinate_regLocusSlice_regLocusSplitTrace`: `s_(K ∖ J)` on `U` is a normal
  coordinate of `W` for the model `𝓘(ℝ, E_(J ∖ I)).prod` of that of `X_I^reg`, and for the model
  of `X_J^reg`. Their `SymplecticGeometry.IsNormalCoordinate.chartedSpace` are the two chart
  structures of `W`; they have the same manifold interior, the trace of that of `X_K^reg`
  (`interior_regLocusSplitTrace_fstSlice_eq_regLocusSlice`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocusSplitTraceToFstSlice` and
  `regLocusSplitTraceToRegLocusSlice`: the maps `g₁ : W → h.fstSlice` and `g₂ : W → C_JK` that
  keep each point of `X_K^reg`. Both are open embeddings, as restrictions of the inclusion of
  `U` (`Topology.IsOpenEmbedding.restrictPreimage`), hence local homeomorphisms. For the charts
  of the second step on the first slice (`h.isNormalCoordinate_fstSlice.chartedSpace`, as in
  `SymplecticGeometry.IsNormalCoordinate.twoStepSliceOrientationSheafIso`) and those of
  `isNormalCoordinate_regLocusSlice hJK` on `C_JK`, each sends a point into the manifold interior
  of its target exactly when the point lies in the manifold interior of `W` for the matching chart
  structure (`regLocusSplitTraceToFstSlice_mem_interior_iff` and
  `regLocusSplitTraceToRegLocusSlice_mem_interior_iff`).
* `TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_sndSlice_regLocusSplitTrace` and
  `isNormalCoordinate_regLocusSliceFootprint_regLocusSplitTrace`: the two second-step normal
  coordinates, pulled back to `W` along `g₁` and `g₂`
  (`SymplecticGeometry.IsNormalCoordinate.comp`). The first is the second component of the split
  coordinate, a normal coordinate of `g₁⁻¹(h.sndSlice)` for the first chart structure of `W`. The
  second is `s_(J ∖ I) ∘ ψ_JK ∘ g₂`, a normal coordinate of `g₂⁻¹(ψ_JK⁻¹(C_IJ))` for the second
  chart structure of `W`.
* `kuranishiSdiff_regLocusSliceFootprint_comp_regLocusSplitTraceToRegLocusSlice`
  and `preimage_regLocusSplitTraceToRegLocusSlice_eq_preimage_sndSlice`: the two have the same
  function and the same subset of `W`, the points of `C_IK`
  (`preimage_regLocusSplitTraceToFstSlice_sndSlice`,
  `preimage_regLocusSplitTraceToRegLocusSlice_regLocusSliceFootprint`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceSndSliceSplitTraceHomeomorph` and
  `regLocusSliceFootprintSplitTraceHomeomorph`: `C_IK` is homeomorphic to each of these two
  subsets of `W`, by maps `φ₁`, `φ₂` that keep each point of `X_K^reg`. Followed by the
  restrictions of `g₁` and `g₂`, they are the inverse of
  `SymplecticGeometry.IsNormalCoordinate.sndSliceHomeomorph` of `h`, and
  `regLocusSlicePreimageHomeomorph` itself; followed by the inclusions of the two subsets, both
  are the inclusion `regLocusSliceToRegLocusSplitTrace` of `C_IK` into `W`. These are the
  equations that the lemma of `SymplecticGeometry.IsNormalCoordinate`
  `pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'`
  asks of its map `φ`, so that `C_IK` can serve there as the space `C''` for either normal
  coordinate on `W`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  (implicit atlases with boundary) and 4.1.3 (the compatibility of the isomorphisms of the virtual
  orientation sheaf with the footprint maps `ψ_IJ`; this file serves its consistency with
  `ψ_IJ ψ_JK = ψ_IK` for `I ⊆ J ⊆ K`).
-/

public section

open Set Topology TopologicalSpace Manifold SymplecticGeometry

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K)

/-! ### The trace -/

/-- **The common trace of the first slice and of `C_JK`.** For `I ⊆ J ⊆ K`, the points of the
common chart domain `regLocusSplitDomain hIJ hJK` that lie in the slice `C_JK` of `X_K^reg` over
`X_J^reg`; they are also those that lie in the first slice of the split normal coordinate of
`C_IK` (`regLocusSplitTrace_eq_preimage_fstSlice`). -/
noncomputable def regLocusSplitTrace : Set (𝒜.regLocusSplitDomain hIJ hJK) :=
  Subtype.val ⁻¹' 𝒜.regLocusSlice hJK

theorem regLocusSplitTrace_def :
    𝒜.regLocusSplitTrace hIJ hJK = Subtype.val ⁻¹' 𝒜.regLocusSlice hJK :=
  (rfl)

@[simp]
theorem mem_regLocusSplitTrace_iff (y : 𝒜.regLocusSplitDomain hIJ hJK) :
    y ∈ 𝒜.regLocusSplitTrace hIJ hJK ↔ (y : 𝒜.regLocus K) ∈ 𝒜.regLocusSlice hJK :=
  Iff.rfl

/-- The common trace is the trace of the first slice of the split normal coordinate of `C_IK` on
the common chart domain. -/
theorem regLocusSplitTrace_eq_preimage_fstSlice :
    letI := 𝒜.regLocusChartedSpace K
    𝒜.regLocusSplitTrace hIJ hJK =
      Subtype.val ⁻¹' (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice :=
  (Subtype.preimage_coe_eq_preimage_coe_iff.2
    (𝒜.regLocusSplitDomain_inter_fstSlice_eq_inter_regLocusSlice hIJ hJK)).symm

/-- The common trace is the trace of the overlap `regLocusSplitOverlap hIJ hJK` of the first slice
and of `C_JK` on the common chart domain. -/
theorem regLocusSplitTrace_eq_preimage_regLocusSplitOverlap :
    𝒜.regLocusSplitTrace hIJ hJK = Subtype.val ⁻¹' 𝒜.regLocusSplitOverlap hIJ hJK := by
  ext y
  rw [mem_regLocusSplitTrace_iff, mem_preimage, regLocusSplitOverlap_eq_regLocusSlice_inter]
  exact (and_iff_left y.property).symm

/-! ### The two chart structures -/

/-- **`s_(K ∖ J)` is a normal coordinate of the common trace for the model of the first slice.**
For `I ⊆ J ⊆ K`, with the common chart domain charted as an open subset of `X_K^reg`, the
restriction of `s_(K ∖ J)` to it is a normal coordinate of `regLocusSplitTrace hIJ hJK` for the
model `𝓘(ℝ, E_(J ∖ I)).prod` of the model of `X_I^reg`. -/
theorem isNormalCoordinate_fstSlice_regLocusSplitTrace :
    letI := 𝒜.regLocusChartedSpace K
    IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
      (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))
      (fun y : 𝒜.regLocusSplitDomain hIJ hJK ↦
        kuranishiSdiff 𝒜.kuranishi J K ((y : 𝒜.regLocus K) : T K))
      (𝒜.regLocusSplitTrace hIJ hJK) := by
  let := 𝒜.regLocusChartedSpace K
  rw [regLocusSplitTrace_eq_preimage_fstSlice]
  exact (𝒜.isNormalCoordinate_kuranishiSdiff_fstSlice hIJ hJK).restrict
    (𝒜.regLocusSplitDomain hIJ hJK)

/-- **`s_(K ∖ J)` is a normal coordinate of the common trace for the model of `C_JK`.** For
`I ⊆ J ⊆ K`, with the common chart domain charted as an open subset of `X_K^reg`, the restriction
of `s_(K ∖ J)` to it is a normal coordinate of `regLocusSplitTrace hIJ hJK` for the model of
`X_J^reg`. -/
theorem isNormalCoordinate_regLocusSlice_regLocusSplitTrace :
    letI := 𝒜.regLocusChartedSpace K
    IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
      (fun y : 𝒜.regLocusSplitDomain hIJ hJK ↦
        kuranishiSdiff 𝒜.kuranishi J K ((y : 𝒜.regLocus K) : T K))
      (𝒜.regLocusSplitTrace hIJ hJK) := by
  let := 𝒜.regLocusChartedSpace K
  rw [regLocusSplitTrace_def]
  exact (𝒜.isNormalCoordinate_regLocusSlice hJK).restrict (𝒜.regLocusSplitDomain hIJ hJK)

/-- A point of the common trace lies in its manifold interior, for the chart structure of
`isNormalCoordinate_fstSlice_regLocusSplitTrace`, exactly when it lies in the manifold interior of
`X_K^reg`. -/
theorem mem_interior_regLocusSplitTrace_fstSlice_iff (y : 𝒜.regLocusSplitTrace hIJ hJK) :
    letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    y ∈ (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))).interior
        (𝒜.regLocusSplitTrace hIJ hJK) ↔
      ((y : 𝒜.regLocusSplitDomain hIJ hJK) : 𝒜.regLocus K) ∈
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K)).interior (𝒜.regLocus K) := by
  let := 𝒜.regLocusChartedSpace K
  exact (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).mem_interior_iff_of_opens y

/-- A point of the common trace lies in its manifold interior, for the chart structure of
`isNormalCoordinate_regLocusSlice_regLocusSplitTrace`, exactly when it lies in the manifold
interior of `X_K^reg`. -/
theorem mem_interior_regLocusSplitTrace_regLocusSlice_iff (y : 𝒜.regLocusSplitTrace hIJ hJK) :
    letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    y ∈ (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)).interior
        (𝒜.regLocusSplitTrace hIJ hJK) ↔
      ((y : 𝒜.regLocusSplitDomain hIJ hJK) : 𝒜.regLocus K) ∈
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K)).interior (𝒜.regLocus K) := by
  let := 𝒜.regLocusChartedSpace K
  exact (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).mem_interior_iff_of_opens y

/-- **The two chart structures of the common trace have the same manifold interior.** For
`I ⊆ J ⊆ K`, the manifold interior of `regLocusSplitTrace hIJ hJK` for the chart structure of
`isNormalCoordinate_fstSlice_regLocusSplitTrace` is its manifold interior for that of
`isNormalCoordinate_regLocusSlice_regLocusSplitTrace`. -/
theorem interior_regLocusSplitTrace_fstSlice_eq_regLocusSlice :
    letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))).interior
        (𝒜.regLocusSplitTrace hIJ hJK) =
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)).interior
        (𝒜.regLocusSplitTrace hIJ hJK) :=
  Set.ext fun y ↦ (𝒜.mem_interior_regLocusSplitTrace_fstSlice_iff hIJ hJK y).trans
    (𝒜.mem_interior_regLocusSplitTrace_regLocusSlice_iff hIJ hJK y).symm

/-! ### The maps to the first slice and to `C_JK` -/

/-- **The common trace in the first slice.** For `I ⊆ J ⊆ K`, the map from
`regLocusSplitTrace hIJ hJK` to the first slice of the split normal coordinate of `C_IK` that keeps
each point of `X_K^reg` (`coe_regLocusSplitTraceToFstSlice_apply`): the restriction of the
inclusion of the common chart domain. -/
noncomputable def regLocusSplitTraceToFstSlice :
    letI := 𝒜.regLocusChartedSpace K
    C(𝒜.regLocusSplitTrace hIJ hJK,
      (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice) :=
  letI := 𝒜.regLocusChartedSpace K
  ((ContinuousMap.subtypeVal (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K))
    ).restrictPreimage _).comp
    (Homeomorph.setCongr (𝒜.regLocusSplitTrace_eq_preimage_fstSlice hIJ hJK)).toContinuousMap

@[simp]
theorem coe_regLocusSplitTraceToFstSlice_apply (y : 𝒜.regLocusSplitTrace hIJ hJK) :
    ((𝒜.regLocusSplitTraceToFstSlice hIJ hJK y : (letI := 𝒜.regLocusChartedSpace K
        (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice)) :
        𝒜.regLocus K) =
      ((y : 𝒜.regLocusSplitDomain hIJ hJK) : 𝒜.regLocus K) :=
  (rfl)

/-- The map from the common trace to the first slice, followed by the inclusion of the first
slice, is the inclusion of the common trace into `X_K^reg`. -/
theorem subtypeVal_comp_regLocusSplitTraceToFstSlice :
    letI := 𝒜.regLocusChartedSpace K
    (ContinuousMap.subtypeVal _).comp (𝒜.regLocusSplitTraceToFstSlice hIJ hJK) =
      (ContinuousMap.subtypeVal (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K))).comp
        (ContinuousMap.subtypeVal (𝒜.regLocusSplitTrace hIJ hJK)) :=
  ContinuousMap.ext (𝒜.coe_regLocusSplitTraceToFstSlice_apply hIJ hJK)

open CategoryTheory in
/-- `subtypeVal_comp_regLocusSplitTraceToFstSlice` as an equality of morphisms of topological
spaces. -/
theorem ofHom_regLocusSplitTraceToFstSlice_comp_subtypeVal :
    letI := 𝒜.regLocusChartedSpace K
    TopCat.ofHom (𝒜.regLocusSplitTraceToFstSlice hIJ hJK) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal
          (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice) =
      TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSplitTrace hIJ hJK)) ≫
        TopCat.ofHom
          (ContinuousMap.subtypeVal (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K))) := by
  let := 𝒜.regLocusChartedSpace K
  rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp, subtypeVal_comp_regLocusSplitTraceToFstSlice]

/-- The map from the common trace to the first slice is an open embedding. -/
theorem isOpenEmbedding_regLocusSplitTraceToFstSlice :
    IsOpenEmbedding (𝒜.regLocusSplitTraceToFstSlice hIJ hJK) := by
  let := 𝒜.regLocusChartedSpace K
  exact ((𝒜.regLocusSplitDomain hIJ hJK).isOpenEmbedding'.restrictPreimage _).comp
    (Homeomorph.setCongr (𝒜.regLocusSplitTrace_eq_preimage_fstSlice hIJ hJK)).isOpenEmbedding

/-- The map from the common trace to the first slice is a local homeomorphism. -/
theorem isLocalHomeomorph_regLocusSplitTraceToFstSlice :
    IsLocalHomeomorph (𝒜.regLocusSplitTraceToFstSlice hIJ hJK) :=
  (𝒜.isOpenEmbedding_regLocusSplitTraceToFstSlice hIJ hJK).isLocalHomeomorph

/-- **The map to the first slice respects the interiors.** For `I ⊆ J ⊆ K`, with the first slice
of the split normal coordinate `h` of `C_IK` charted by `h.isNormalCoordinate_fstSlice.chartedSpace`
and the common trace by `isNormalCoordinate_fstSlice_regLocusSplitTrace`, the map
`regLocusSplitTraceToFstSlice` sends a point into the manifold interior of the first slice exactly
when the point lies in the manifold interior of the common trace. -/
theorem regLocusSplitTraceToFstSlice_mem_interior_iff (y : 𝒜.regLocusSplitTrace hIJ hJK) :
    letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
      ).isNormalCoordinate_fstSlice.chartedSpace
    letI := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    𝒜.regLocusSplitTraceToFstSlice hIJ hJK y ∈
        (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
          (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))).interior
          (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice ↔
      y ∈ (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))).interior
        (𝒜.regLocusSplitTrace hIJ hJK) := by
  let := 𝒜.regLocusChartedSpace K
  rw [IsNormalCoordinate.mem_interior_iff, mem_interior_regLocusSplitTrace_fstSlice_iff,
    coe_regLocusSplitTraceToFstSlice_apply]

/-- **The common trace in `C_JK`.** For `I ⊆ J ⊆ K`, the map from `regLocusSplitTrace hIJ hJK` to
the slice `C_JK` of `X_K^reg` over `X_J^reg` that keeps each point of `X_K^reg`
(`coe_regLocusSplitTraceToRegLocusSlice_apply`): the restriction of the inclusion of the common
chart domain. -/
noncomputable def regLocusSplitTraceToRegLocusSlice :
    C(𝒜.regLocusSplitTrace hIJ hJK, 𝒜.regLocusSlice hJK) :=
  (ContinuousMap.subtypeVal (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K))
    ).restrictPreimage _

@[simp]
theorem coe_regLocusSplitTraceToRegLocusSlice_apply (y : 𝒜.regLocusSplitTrace hIJ hJK) :
    ((𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK y : 𝒜.regLocusSlice hJK) : 𝒜.regLocus K) =
      ((y : 𝒜.regLocusSplitDomain hIJ hJK) : 𝒜.regLocus K) :=
  (rfl)

/-- The map from the common trace to `C_JK`, followed by the inclusion of `C_JK`, is the inclusion
of the common trace into `X_K^reg`. -/
theorem subtypeVal_comp_regLocusSplitTraceToRegLocusSlice :
    (ContinuousMap.subtypeVal _).comp (𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK) =
      (ContinuousMap.subtypeVal (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K))).comp
        (ContinuousMap.subtypeVal (𝒜.regLocusSplitTrace hIJ hJK)) :=
  ContinuousMap.ext (𝒜.coe_regLocusSplitTraceToRegLocusSlice_apply hIJ hJK)

open CategoryTheory in
/-- `subtypeVal_comp_regLocusSplitTraceToRegLocusSlice` as an equality of morphisms of topological
spaces. -/
theorem ofHom_regLocusSplitTraceToRegLocusSlice_comp_subtypeVal :
    TopCat.ofHom (𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK) ≫
        TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hJK)) =
      TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSplitTrace hIJ hJK)) ≫
        TopCat.ofHom
          (ContinuousMap.subtypeVal (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K))) := by
  rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp, subtypeVal_comp_regLocusSplitTraceToRegLocusSlice]

/-- The map from the common trace to `C_JK` is an open embedding. -/
theorem isOpenEmbedding_regLocusSplitTraceToRegLocusSlice :
    IsOpenEmbedding (𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK) :=
  (𝒜.regLocusSplitDomain hIJ hJK).isOpenEmbedding'.restrictPreimage _

/-- The map from the common trace to `C_JK` is a local homeomorphism. -/
theorem isLocalHomeomorph_regLocusSplitTraceToRegLocusSlice :
    IsLocalHomeomorph (𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK) :=
  (𝒜.isOpenEmbedding_regLocusSplitTraceToRegLocusSlice hIJ hJK).isLocalHomeomorph

/-- **The map to `C_JK` respects the interiors.** For `I ⊆ J ⊆ K`, with `C_JK` charted by
`isNormalCoordinate_regLocusSlice hJK` and the common trace by
`isNormalCoordinate_regLocusSlice_regLocusSplitTrace`, the map `regLocusSplitTraceToRegLocusSlice`
sends a point into the manifold interior of `C_JK` exactly when the point lies in the manifold
interior of the common trace. -/
theorem regLocusSplitTraceToRegLocusSlice_mem_interior_iff (y : 𝒜.regLocusSplitTrace hIJ hJK) :
    letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK y ∈
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)).interior (𝒜.regLocusSlice hJK) ↔
      y ∈ (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)).interior
        (𝒜.regLocusSplitTrace hIJ hJK) := by
  let := 𝒜.regLocusChartedSpace K
  exact (𝒜.isNormalCoordinate_regLocusSlice hJK).restrictPreimage_mem_interior_iff
    (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK)
    (fun _ ↦ by rw [ModelWithCorners.interior_open, mem_preimage]) y

/-! ### The two second-step normal coordinates -/

/-- **The second step of the split coordinate on the common trace.** For `I ⊆ J ⊆ K`, write `h`
for the split normal coordinate `L ∘ s_(K ∖ I)` of `C_IK`. With the first slice charted by
`h.isNormalCoordinate_fstSlice.chartedSpace` and the common trace by
`isNormalCoordinate_fstSlice_regLocusSplitTrace`, the second component `ν` of `L ∘ s_(K ∖ I)` on
the first slice, composed with `g₁ = regLocusSplitTraceToFstSlice`, is a normal coordinate of
`g₁⁻¹(h.sndSlice)`, for the model `𝓘(ℝ, E_(J ∖ I)).prod` of that of `X_I^reg` and the model of
`X_I^reg`. It has the form `ν ∘ g₁` that `IsNormalCoordinate.comp` gives. -/
theorem isNormalCoordinate_sndSlice_regLocusSplitTrace :
    letI := 𝒜.regLocusChartedSpace K
    let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
    letI := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    IsNormalCoordinate
      (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      ((fun x : h.fstSlice ↦
          (LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK
            (kuranishiSdiff 𝒜.kuranishi I K ((x : 𝒜.regLocus K) : T K))).2) ∘
        𝒜.regLocusSplitTraceToFstSlice hIJ hJK)
      (𝒜.regLocusSplitTraceToFstSlice hIJ hJK ⁻¹' h.sndSlice) := by
  let := 𝒜.regLocusChartedSpace K
  let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  let := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
  exact h.isNormalCoordinate_sndSlice.comp
    (𝒜.isLocalHomeomorph_regLocusSplitTraceToFstSlice hIJ hJK)
    (𝒜.regLocusSplitTraceToFstSlice_mem_interior_iff hIJ hJK)

/-- **`s_(J ∖ I) ∘ ψ_JK` on the common trace.** For `I ⊆ J ⊆ K`, with `C_JK` charted by
`isNormalCoordinate_regLocusSlice hJK` and the common trace by
`isNormalCoordinate_regLocusSlice_regLocusSplitTrace`, the map `s_(J ∖ I) ∘ ψ_JK ∘ g₂`, for
`g₂ = regLocusSplitTraceToRegLocusSlice`, is a normal coordinate of `g₂⁻¹(ψ_JK⁻¹(C_IJ))`, for the
model of `X_J^reg` and that of `X_I^reg`. -/
theorem isNormalCoordinate_regLocusSliceFootprint_regLocusSplitTrace :
    letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (fun y : 𝒜.regLocusSplitTrace hIJ hJK ↦ kuranishiSdiff 𝒜.kuranishi I J
        (𝒜.regLocusSliceFootprint hJK (𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK y) : T J))
      (𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK ⁻¹'
        (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)) := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace K
  let := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
  let := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
  exact (𝒜.isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint hIJ hJK).comp
    (𝒜.isLocalHomeomorph_regLocusSplitTraceToRegLocusSlice hIJ hJK)
    (𝒜.regLocusSplitTraceToRegLocusSlice_mem_interior_iff hIJ hJK)

/-! ### The two second-step normal coordinates agree -/

/-- **The two second-step normal coordinates have the same function.** For `I ⊆ J ⊆ K`, the
function `s_(J ∖ I) ∘ ψ_JK ∘ g₂` of `isNormalCoordinate_regLocusSliceFootprint_regLocusSplitTrace`
is the function `ν ∘ g₁` of `isNormalCoordinate_sndSlice_regLocusSplitTrace`, the component along
`E_(J ∖ I)` of `s_(K ∖ I)` on the first slice composed with `g₁ = regLocusSplitTraceToFstSlice`
(`kuranishiSdiff_regLocusSliceFootprint_eq_snd`). -/
theorem kuranishiSdiff_regLocusSliceFootprint_comp_regLocusSplitTraceToRegLocusSlice :
    letI := 𝒜.regLocusChartedSpace K
    (fun y : 𝒜.regLocusSplitTrace hIJ hJK ↦ kuranishiSdiff 𝒜.kuranishi I J
        (𝒜.regLocusSliceFootprint hJK (𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK y) : T J)) =
      (fun x : (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice ↦
          (LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK
            (kuranishiSdiff 𝒜.kuranishi I K ((x : 𝒜.regLocus K) : T K))).2) ∘
        𝒜.regLocusSplitTraceToFstSlice hIJ hJK :=
  funext fun y ↦ by
    rw [kuranishiSdiff_regLocusSliceFootprint_eq_snd, coe_regLocusSplitTraceToRegLocusSlice_apply,
      Function.comp_apply, coe_regLocusSplitTraceToFstSlice_apply]

/-- The preimage of the second slice of the split normal coordinate of `C_IK` under the map to
the first slice is the set of points of the common trace that lie in `C_IK`. -/
theorem preimage_regLocusSplitTraceToFstSlice_sndSlice :
    letI := 𝒜.regLocusChartedSpace K
    𝒜.regLocusSplitTraceToFstSlice hIJ hJK ⁻¹'
        (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).sndSlice =
      Subtype.val ⁻¹' (Subtype.val ⁻¹' 𝒜.regLocusSlice (hIJ.trans hJK)) := by
  let := 𝒜.regLocusChartedSpace K
  ext y
  rw [mem_preimage, IsNormalCoordinate.mem_sndSlice_iff, coe_regLocusSplitTraceToFstSlice_apply,
    mem_preimage, mem_preimage]

/-- The preimage of `ψ_JK⁻¹(C_IJ)` under the map from the common trace to `C_JK` is the set of
points of the common trace that lie in `C_IK`. -/
theorem preimage_regLocusSplitTraceToRegLocusSlice_regLocusSliceFootprint :
    𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK ⁻¹'
        (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ) =
      Subtype.val ⁻¹' (Subtype.val ⁻¹' 𝒜.regLocusSlice (hIJ.trans hJK)) := by
  rw [𝒜.preimage_regLocusSliceFootprint_regLocusSlice hIJ hJK, range_inclusion]
  ext y
  rw [mem_preimage, mem_ofPred_eq, coe_regLocusSplitTraceToRegLocusSlice_apply, mem_preimage,
    mem_preimage]

/-- **The two second slices agree on the common trace.** For `I ⊆ J ⊆ K`, the preimage of
`ψ_JK⁻¹(C_IJ)` under the map to `C_JK` is the preimage of the second slice of the split normal
coordinate of `C_IK` under the map to the first slice: both are the points of `C_IK`. -/
theorem preimage_regLocusSplitTraceToRegLocusSlice_eq_preimage_sndSlice :
    letI := 𝒜.regLocusChartedSpace K
    𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK ⁻¹'
        (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ) =
      𝒜.regLocusSplitTraceToFstSlice hIJ hJK ⁻¹'
        (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).sndSlice := by
  rw [preimage_regLocusSplitTraceToRegLocusSlice_regLocusSliceFootprint,
    preimage_regLocusSplitTraceToFstSlice_sndSlice]

/-! ### `C_IK` in the common trace -/

/-- The slice `C_IK` of `X_K^reg` over `X_I^reg`, seen in the common chart domain, lies in the
common trace. -/
theorem preimage_regLocusSlice_subset_regLocusSplitTrace :
    (Subtype.val ⁻¹' 𝒜.regLocusSlice (hIJ.trans hJK) : Set (𝒜.regLocusSplitDomain hIJ hJK)) ⊆
      𝒜.regLocusSplitTrace hIJ hJK :=
  fun _ hy ↦ 𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK hy

/-- **`C_IK` as a subspace of the common trace.** For `I ⊆ J ⊆ K`, the homeomorphism from the
slice `C_IK` of `X_K^reg` over `X_I^reg` onto the set of points of the common trace that lie in
`C_IK`, keeping each point of `X_K^reg` (`coe_regLocusSliceSplitTraceHomeomorph_apply`). -/
noncomputable def regLocusSliceSplitTraceHomeomorph :
    𝒜.regLocusSlice (hIJ.trans hJK) ≃ₜ
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' 𝒜.regLocusSlice (hIJ.trans hJK)) :
        Set (𝒜.regLocusSplitTrace hIJ hJK)) :=
  ((Homeomorph.Set.preimageVal (𝒜.preimage_regLocusSlice_subset_regLocusSplitTrace hIJ hJK)).trans
    (Homeomorph.Set.preimageVal (𝒜.regLocusSlice_subset_regLocusSplitDomain hIJ hJK))).symm

@[simp]
theorem coe_regLocusSliceSplitTraceHomeomorph_apply (x : 𝒜.regLocusSlice (hIJ.trans hJK)) :
    (((𝒜.regLocusSliceSplitTraceHomeomorph hIJ hJK x : 𝒜.regLocusSplitTrace hIJ hJK) :
        𝒜.regLocusSplitDomain hIJ hJK) : 𝒜.regLocus K) = x := by
  rw [regLocusSliceSplitTraceHomeomorph, Homeomorph.symm_trans_apply,
    Homeomorph.Set.preimageVal_symm_apply, Homeomorph.Set.preimageVal_symm_apply]

@[simp]
theorem coe_regLocusSliceSplitTraceHomeomorph_symm_apply
    (y : (Subtype.val ⁻¹' (Subtype.val ⁻¹' 𝒜.regLocusSlice (hIJ.trans hJK)) :
      Set (𝒜.regLocusSplitTrace hIJ hJK))) :
    ((𝒜.regLocusSliceSplitTraceHomeomorph hIJ hJK).symm y : 𝒜.regLocus K) =
      ((y : 𝒜.regLocusSplitTrace hIJ hJK) : 𝒜.regLocusSplitDomain hIJ hJK) := by
  rw [regLocusSliceSplitTraceHomeomorph, Homeomorph.symm_symm, Homeomorph.trans_apply,
    Homeomorph.Set.preimageVal_apply, Homeomorph.Set.preimageVal_apply]

/-- **The inclusion of `C_IK` into the common trace.** For `I ⊆ J ⊆ K`, the map from the slice
`C_IK` of `X_K^reg` over `X_I^reg` to the common trace that keeps each point of `X_K^reg`
(`coe_regLocusSliceToRegLocusSplitTrace_apply`). -/
noncomputable def regLocusSliceToRegLocusSplitTrace :
    C(𝒜.regLocusSlice (hIJ.trans hJK), 𝒜.regLocusSplitTrace hIJ hJK) :=
  (ContinuousMap.subtypeVal _).comp (𝒜.regLocusSliceSplitTraceHomeomorph hIJ hJK).toContinuousMap

@[simp]
theorem coe_regLocusSliceToRegLocusSplitTrace_apply (x : 𝒜.regLocusSlice (hIJ.trans hJK)) :
    ((𝒜.regLocusSliceToRegLocusSplitTrace hIJ hJK x : 𝒜.regLocusSplitDomain hIJ hJK) :
        𝒜.regLocus K) = x := by
  simp [regLocusSliceToRegLocusSplitTrace]

/-- **`C_IK` onto the preimage of the second slice.** For `I ⊆ J ⊆ K`, write `h` for the split
normal coordinate of `C_IK` and `g₁` for `regLocusSplitTraceToFstSlice`. The homeomorphism from
`C_IK` onto `g₁⁻¹(h.sndSlice)` that keeps each point of `X_K^reg`
(`coe_regLocusSliceSndSliceSplitTraceHomeomorph_apply`). -/
noncomputable def regLocusSliceSndSliceSplitTraceHomeomorph :
    letI := 𝒜.regLocusChartedSpace K
    𝒜.regLocusSlice (hIJ.trans hJK) ≃ₜ
      (𝒜.regLocusSplitTraceToFstSlice hIJ hJK ⁻¹'
        (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).sndSlice) :=
  letI := 𝒜.regLocusChartedSpace K
  (𝒜.regLocusSliceSplitTraceHomeomorph hIJ hJK).trans
    (Homeomorph.setCongr (𝒜.preimage_regLocusSplitTraceToFstSlice_sndSlice hIJ hJK).symm)

@[simp]
theorem coe_regLocusSliceSndSliceSplitTraceHomeomorph_apply
    (x : 𝒜.regLocusSlice (hIJ.trans hJK)) :
    (𝒜.regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK x : 𝒜.regLocusSplitTrace hIJ hJK) =
      𝒜.regLocusSliceToRegLocusSplitTrace hIJ hJK x := by
  simp [regLocusSliceSndSliceSplitTraceHomeomorph, regLocusSliceToRegLocusSplitTrace]

@[simp]
theorem coe_regLocusSliceSndSliceSplitTraceHomeomorph_symm_apply :
    letI := 𝒜.regLocusChartedSpace K
    ∀ y : (𝒜.regLocusSplitTraceToFstSlice hIJ hJK ⁻¹'
        (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).sndSlice),
      ((𝒜.regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK).symm y : 𝒜.regLocus K) =
        ((y : 𝒜.regLocusSplitTrace hIJ hJK) : 𝒜.regLocusSplitDomain hIJ hJK) := by
  let := 𝒜.regLocusChartedSpace K
  intro y
  simp [regLocusSliceSndSliceSplitTraceHomeomorph]

/-- The homeomorphism `regLocusSliceSndSliceSplitTraceHomeomorph`, followed by the restriction of
`g₁ = regLocusSplitTraceToFstSlice` to the preimage of the second slice, is the inverse of
`IsNormalCoordinate.sndSliceHomeomorph` of the split normal coordinate of `C_IK`. -/
theorem restrictPreimage_comp_regLocusSliceSndSliceSplitTraceHomeomorph :
    letI := 𝒜.regLocusChartedSpace K
    ((𝒜.regLocusSplitTraceToFstSlice hIJ hJK).restrictPreimage
        (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).sndSlice).comp
        (𝒜.regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK).toContinuousMap =
      (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
        ).sndSliceHomeomorph.symm.toContinuousMap := by
  let := 𝒜.regLocusChartedSpace K
  ext x
  simp

/-- The homeomorphism `regLocusSliceSndSliceSplitTraceHomeomorph`, followed by the inclusion of
the preimage of the second slice, is the inclusion `regLocusSliceToRegLocusSplitTrace` of `C_IK`
into the common trace. -/
theorem subtypeVal_comp_regLocusSliceSndSliceSplitTraceHomeomorph :
    letI := 𝒜.regLocusChartedSpace K
    (ContinuousMap.subtypeVal _).comp
        (𝒜.regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK).toContinuousMap =
      𝒜.regLocusSliceToRegLocusSplitTrace hIJ hJK :=
  ContinuousMap.ext (𝒜.coe_regLocusSliceSndSliceSplitTraceHomeomorph_apply hIJ hJK)

/-- The inclusion `j = regLocusSliceToRegLocusSplitTrace` of `C_IK` into the common trace,
followed by `g₁ = regLocusSplitTraceToFstSlice`, is the inverse of
`IsNormalCoordinate.sndSliceHomeomorph` of the split normal coordinate of `C_IK`, followed by the
inclusion of the second slice into the first: both send a point of `C_IK` to itself. -/
theorem regLocusSplitTraceToFstSlice_comp_regLocusSliceToRegLocusSplitTrace :
    letI := 𝒜.regLocusChartedSpace K
    (𝒜.regLocusSplitTraceToFstSlice hIJ hJK).comp (𝒜.regLocusSliceToRegLocusSplitTrace hIJ hJK) =
      (ContinuousMap.subtypeVal
          (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).sndSlice).comp
        (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
          ).sndSliceHomeomorph.symm.toContinuousMap := by
  let := 𝒜.regLocusChartedSpace K
  rw [← 𝒜.restrictPreimage_comp_regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK,
    ← 𝒜.subtypeVal_comp_regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK]
  ext x
  simp

/-- For `I ⊆ J ⊆ K`, the inclusion `regLocusSliceToRegLocusSplitTrace` of `C_IK` in the common
trace, followed by `regLocusSplitTraceToRegLocusSlice`, is the inclusion of `C_IK` in `C_JK`. -/
theorem regLocusSplitTraceToRegLocusSlice_comp_regLocusSliceToRegLocusSplitTrace :
    (𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK).comp
        (𝒜.regLocusSliceToRegLocusSplitTrace hIJ hJK) =
      ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK) := by
  ext x
  simp

open CategoryTheory in
/-- `regLocusSplitTraceToFstSlice_comp_regLocusSliceToRegLocusSplitTrace` as an equality of
morphisms of topological spaces: `j = regLocusSliceToRegLocusSplitTrace` followed by
`g₁ = regLocusSplitTraceToFstSlice` is the inverse of `IsNormalCoordinate.sndSliceHomeomorph` of
the split normal coordinate of `C_IK`, followed by the inclusion of the second slice. -/
theorem ofHom_regLocusSliceToRegLocusSplitTrace_comp_regLocusSplitTraceToFstSlice :
    letI := 𝒜.regLocusChartedSpace K
    TopCat.ofHom (𝒜.regLocusSliceToRegLocusSplitTrace hIJ hJK) ≫
        TopCat.ofHom (𝒜.regLocusSplitTraceToFstSlice hIJ hJK) =
      TopCat.ofHom (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
          ).sndSliceHomeomorph.symm.toContinuousMap ≫
        TopCat.ofHom (ContinuousMap.subtypeVal
          (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).sndSlice) := by
  let := 𝒜.regLocusChartedSpace K
  rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
    regLocusSplitTraceToFstSlice_comp_regLocusSliceToRegLocusSplitTrace]

open CategoryTheory in
/-- `regLocusSplitTraceToRegLocusSlice_comp_regLocusSliceToRegLocusSplitTrace` as an equality of
morphisms of topological spaces, with the inclusion of `C_IK` in `C_JK` written as
`regLocusSlicePreimageHomeomorph` followed by the inclusion of `ψ_JK⁻¹(C_IJ)`
(`ofHom_regLocusSlicePreimageHomeomorph_comp_subtypeVal`). -/
theorem ofHom_regLocusSliceToRegLocusSplitTrace_comp_regLocusSplitTraceToRegLocusSlice :
    TopCat.ofHom (𝒜.regLocusSliceToRegLocusSplitTrace hIJ hJK) ≫
        TopCat.ofHom (𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK) =
      TopCat.ofHom (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap ≫
        TopCat.ofHom
          (ContinuousMap.subtypeVal (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)) := by
  rw [ofHom_regLocusSlicePreimageHomeomorph_comp_subtypeVal, ← TopCat.ofHom_comp,
    regLocusSplitTraceToRegLocusSlice_comp_regLocusSliceToRegLocusSplitTrace]

/-- **`C_IK` onto the preimage of `ψ_JK⁻¹(C_IJ)`.** For `I ⊆ J ⊆ K`, write `g₂` for
`regLocusSplitTraceToRegLocusSlice`. The homeomorphism from `C_IK` onto `g₂⁻¹(ψ_JK⁻¹(C_IJ))` that
keeps each point of `X_K^reg` (`coe_regLocusSliceFootprintSplitTraceHomeomorph_apply`). -/
noncomputable def regLocusSliceFootprintSplitTraceHomeomorph :
    𝒜.regLocusSlice (hIJ.trans hJK) ≃ₜ
      (𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK ⁻¹'
        (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)) :=
  (𝒜.regLocusSliceSplitTraceHomeomorph hIJ hJK).trans (Homeomorph.setCongr
    (𝒜.preimage_regLocusSplitTraceToRegLocusSlice_regLocusSliceFootprint hIJ hJK).symm)

@[simp]
theorem coe_regLocusSliceFootprintSplitTraceHomeomorph_apply
    (x : 𝒜.regLocusSlice (hIJ.trans hJK)) :
    (𝒜.regLocusSliceFootprintSplitTraceHomeomorph hIJ hJK x : 𝒜.regLocusSplitTrace hIJ hJK) =
      𝒜.regLocusSliceToRegLocusSplitTrace hIJ hJK x := by
  simp [regLocusSliceFootprintSplitTraceHomeomorph, regLocusSliceToRegLocusSplitTrace]

@[simp]
theorem coe_regLocusSliceFootprintSplitTraceHomeomorph_symm_apply
    (y : (𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK ⁻¹'
      (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ))) :
    ((𝒜.regLocusSliceFootprintSplitTraceHomeomorph hIJ hJK).symm y : 𝒜.regLocus K) =
      ((y : 𝒜.regLocusSplitTrace hIJ hJK) : 𝒜.regLocusSplitDomain hIJ hJK) := by
  simp [regLocusSliceFootprintSplitTraceHomeomorph]

/-- The homeomorphism `regLocusSliceFootprintSplitTraceHomeomorph`, followed by the restriction of
`g₂ = regLocusSplitTraceToRegLocusSlice` to the preimage of `ψ_JK⁻¹(C_IJ)`, is
`regLocusSlicePreimageHomeomorph`. -/
theorem restrictPreimage_comp_regLocusSliceFootprintSplitTraceHomeomorph :
    ((𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK).restrictPreimage
        (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)).comp
        (𝒜.regLocusSliceFootprintSplitTraceHomeomorph hIJ hJK).toContinuousMap =
      (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap := by
  ext x
  simp

/-- The homeomorphism `regLocusSliceFootprintSplitTraceHomeomorph`, followed by the inclusion of
the preimage of `ψ_JK⁻¹(C_IJ)`, is the inclusion `regLocusSliceToRegLocusSplitTrace` of `C_IK`
into the common trace. -/
theorem subtypeVal_comp_regLocusSliceFootprintSplitTraceHomeomorph :
    (ContinuousMap.subtypeVal _).comp
        (𝒜.regLocusSliceFootprintSplitTraceHomeomorph hIJ hJK).toContinuousMap =
      𝒜.regLocusSliceToRegLocusSplitTrace hIJ hJK :=
  ContinuousMap.ext (𝒜.coe_regLocusSliceFootprintSplitTraceHomeomorph_apply hIJ hJK)

end TauCeti.ImplicitAtlasWithBoundary

end
