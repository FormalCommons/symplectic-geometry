/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.SplitCoordinate

/-!
# The common trace of the first slice and of `C_JK` on the common chart domain

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J ⊆ K`. Write `h` for the split normal
coordinate of `C_IK`
(`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff`), and
`U` for the common chart domain `TauCeti.ImplicitAtlasWithBoundary.regLocusSplitDomain hIJ hJK`,
an open set of `X_K^reg` charted as an open subset. On `U`, the first slice `h.fstSlice` and the
slice `C_JK` have the same trace (`preimage_fstSlice_eq_preimage_regLocusSlice`). This file names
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

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034,
  Definitions 4.1.1–4.1.3.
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
  (𝒜.preimage_fstSlice_eq_preimage_regLocusSlice hIJ hJK).symm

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
  exact 𝒜.isNormalCoordinate_fstSlice_regLocusSplitDomain hIJ hJK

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
  exact 𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitDomain hIJ hJK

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
  rw [IsNormalCoordinate.mem_interior_iff, ModelWithCorners.interior_open, mem_preimage]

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
  rw [IsNormalCoordinate.mem_interior_iff, ModelWithCorners.interior_open, mem_preimage]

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

end TauCeti.ImplicitAtlasWithBoundary

end
