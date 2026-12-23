/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.LocallyFlat.SliceOfSlice
public import SymplecticGeometry.Topology.ImplicitAtlas.NormalCoordinate

/-!
# The normal coordinate of `Z_IK` split along `I ⊆ J ⊆ K`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J ⊆ K`. The slice `C_IK` of `X_K^reg` over
`X_I^reg` (`TauCeti.ImplicitAtlasWithBoundary.regLocusSlice`) has the normal coordinate
`s_(K ∖ I) : X_K^reg → E_(K ∖ I)`
(`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice`). To cut `C_IK` out of
`X_K^reg` in two steps, first by `s_(K ∖ J)` and then by the components of `s_K` along `J ∖ I`,
as `SymplecticGeometry.IsNormalCoordinate.fstSlice` and
`SymplecticGeometry.IsNormalCoordinate.sndSlice` do for a normal coordinate valued in a product,
this file moves `s_(K ∖ I)` to `E_(K ∖ J) × E_(J ∖ I)` by the linear isomorphism
`LinearEquiv.piFinsetSdiffSdiff`.

* `TauCeti.fst_piFinsetSdiffSdiff_kuranishiSdiff` and
  `TauCeti.snd_piFinsetSdiffSdiff_kuranishiSdiff`: for any family of Kuranishi maps, the two
  components of `s_(K ∖ I)` after the splitting are `s_(K ∖ J)` and the components of `s_K` along
  `J ∖ I`.
* `TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff`: the
  split map is a normal coordinate of `C_IK`
  (`SymplecticGeometry.IsNormalCoordinate.continuousLinearEquiv_comp`).

The slice isomorphism of `s_(K ∖ I)` on `C_IK` is then the twist by the identification of the
orientation lines along this isomorphism followed by the two-step slice isomorphism of the split
map: this is
`IsNormalCoordinate.sliceOrientationSheafIso_hom_eq_pre_comp_twoStepSliceOrientationSheafIso_hom`
applied to the unsplit normal coordinate `s_(K ∖ I)` of `C_IK`
(`isNormalCoordinate_regLocusSlice` for `I ⊆ K`) and to
`L = (LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK).toContinuousLinearEquiv`.

## The first slice and `C_JK`

The first slice of the split normal coordinate
(`SymplecticGeometry.IsNormalCoordinate.fstSlice`) and the slice `C_JK` of `X_K^reg` over
`X_J^reg` are both cut out by `s_(K ∖ J)`, but each only on its own open set: the union of the
sources of the normal slice charts of its normal coordinate
(`SymplecticGeometry.IsNormalCoordinate.chartDomain`). Neither needs to contain the other.

* `TauCeti.ImplicitAtlasWithBoundary.regLocusSplitDomain`: the open set `U` of `X_K^reg` where
  both unions meet. It contains `C_IK` (`regLocusSlice_subset_regLocusSplitDomain`), and in it
  both sets are the zero set of `s_(K ∖ J)` (`regLocusSplitDomain_inter_fstSlice` and
  `regLocusSplitDomain_inter_regLocusSlice`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocusSplitOverlap`: the set `W` of points in both the
  first slice and `C_JK`. It contains `C_IK`, it is the trace of `U` on each of them
  (`regLocusSplitOverlap_eq_fstSlice_inter` and `regLocusSplitOverlap_eq_regLocusSlice_inter`),
  and so its inclusions into each are open embeddings
  (`isOpenEmbedding_inclusion_regLocusSplitOverlap_fstSlice` and
  `isOpenEmbedding_inclusion_regLocusSplitOverlap_regLocusSlice`), hence local homeomorphisms by
  `Topology.IsOpenEmbedding.isLocalHomeomorph`.
* With `U` charted as an open subset of `X_K^reg`, `s_(K ∖ J)` restricted to `U` is a normal
  coordinate both of the trace of the first slice, for the model `𝓘(ℝ, E_(J ∖ I)).prod` of that
  of `X_I^reg` (`isNormalCoordinate_fstSlice_regLocusSplitDomain`), and of the trace of `C_JK`,
  for the model of `X_J^reg` (`isNormalCoordinate_regLocusSlice_regLocusSplitDomain`), and these
  traces are equal (`preimage_fstSlice_eq_preimage_regLocusSlice`). Both are restrictions to `U`
  of normal coordinates on `X_K^reg`, by `SymplecticGeometry.IsNormalCoordinate.restrict`.
  On the first slice this is `isNormalCoordinate_kuranishiSdiff_fstSlice`, in which the first
  component of the split coordinate is rewritten to `s_(K ∖ J)` by
  `TauCeti.fst_piFinsetSdiffSdiff_kuranishiSdiff`. Counting dimensions in a normal slice chart
  of each (`SymplecticGeometry.IsNormalCoordinate.finrank_eq_add`), the model spaces of the two
  slices have the same dimension as soon as they meet
  (`finrank_fstSliceModel_eq_of_mem_regLocusSplitOverlap`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034,
  Definitions 4.1.1–4.1.3 and Definition A.6.2.
-/

public section

open Set Topology TopologicalSpace Manifold SymplecticGeometry

universe w

namespace TauCeti

variable {A : Type*} [DecidableEq A] {T : Finset A → Type*} {E : A → Type*}
  (R : Type*) [Semiring R] [∀ α, AddCommMonoid (E α)] [∀ α, Module R (E α)]
  (s : ∀ (J : Finset A) (α : J), T J → E α) {I J K : Finset A}

/-- For `I ⊆ J ⊆ K`, the component along `E_(K ∖ J)` of `s_(K ∖ I)`, for the splitting
`E_(K ∖ I) ≃ E_(K ∖ J) × E_(J ∖ I)` of `LinearEquiv.piFinsetSdiffSdiff`, is `s_(K ∖ J)`. -/
@[simp]
theorem fst_piFinsetSdiffSdiff_kuranishiSdiff (hIJ : I ⊆ J) (hJK : J ⊆ K) (y : T K) :
    (LinearEquiv.piFinsetSdiffSdiff R E hIJ hJK (kuranishiSdiff s I K y)).1 =
      kuranishiSdiff s J K y := by
  ext α
  simp

/-- For `I ⊆ J ⊆ K`, the component along `E_(J ∖ I)` of `s_(K ∖ I)`, for the splitting
`E_(K ∖ I) ≃ E_(K ∖ J) × E_(J ∖ I)` of `LinearEquiv.piFinsetSdiffSdiff`, is made of the
components `s_(K, α)` of `s_K` for `α ∈ J ∖ I`. -/
@[simp]
theorem snd_piFinsetSdiffSdiff_kuranishiSdiff (hIJ : I ⊆ J) (hJK : J ⊆ K) (y : T K) :
    (LinearEquiv.piFinsetSdiffSdiff R E hIJ hJK (kuranishiSdiff s I K y)).2 =
      fun α : (J \ I : Finset A) ↦ s K ⟨α, hJK (Finset.mem_sdiff.1 α.property).1⟩ y := by
  ext α
  simp

end TauCeti

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- **The split normal coordinate of `C_IK`.** For `I ⊆ J ⊆ K`, the map
`X_K^reg → E_(K ∖ J) × E_(J ∖ I)` that sends `y` to `s_(K ∖ I)(y)` split by
`LinearEquiv.piFinsetSdiffSdiff`, that is to `(s_(K ∖ J)(y), (s_(K, α)(y))_(α ∈ J ∖ I))`, is a
normal coordinate of the slice of `X_K^reg` over `X_I^reg`, for the charts `regLocusChartedSpace`
of `X_K^reg` and the model of `X_I^reg`. -/
theorem isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff {I J K : Finset A} (hIJ : I ⊆ J)
    (hJK : J ⊆ K) :
    letI := 𝒜.regLocusChartedSpace K
    IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (fun y : 𝒜.regLocus K ↦
        LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK (kuranishiSdiff 𝒜.kuranishi I K y))
      (𝒜.regLocusSlice (hIJ.trans hJK)) := by
  let := 𝒜.regLocusChartedSpace K
  simpa [Function.comp_def] using
    (𝒜.isNormalCoordinate_regLocusSlice (hIJ.trans hJK)).continuousLinearEquiv_comp
      (LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK).toContinuousLinearEquiv

/-! ### The first slice of the split coordinate and `C_JK` -/

section Overlap

variable {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K)

/-- **The common chart domain of the split coordinate and of `s_(K ∖ J)`.** For `I ⊆ J ⊆ K`,
the open set of `X_K^reg` where the chart domains (`IsNormalCoordinate.chartDomain`) of the split
normal coordinate of `C_IK` (`isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff`) and of the
normal coordinate `s_(K ∖ J)` of `C_JK` (`isNormalCoordinate_regLocusSlice`) meet. -/
noncomputable def regLocusSplitDomain : Opens (𝒜.regLocus K) :=
  letI := 𝒜.regLocusChartedSpace K
  (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).chartDomain ⊓
    (𝒜.isNormalCoordinate_regLocusSlice hJK).chartDomain

theorem regLocusSplitDomain_def :
    letI := 𝒜.regLocusChartedSpace K
    𝒜.regLocusSplitDomain hIJ hJK =
      (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).chartDomain ⊓
        (𝒜.isNormalCoordinate_regLocusSlice hJK).chartDomain :=
  (rfl)

theorem regLocusSplitDomain_le_chartDomain_left :
    letI := 𝒜.regLocusChartedSpace K
    𝒜.regLocusSplitDomain hIJ hJK ≤
      (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).chartDomain := by
  rw [regLocusSplitDomain_def]
  exact inf_le_left

theorem regLocusSplitDomain_le_chartDomain_right :
    letI := 𝒜.regLocusChartedSpace K
    𝒜.regLocusSplitDomain hIJ hJK ≤ (𝒜.isNormalCoordinate_regLocusSlice hJK).chartDomain := by
  rw [regLocusSplitDomain_def]
  exact inf_le_right

/-- On the common chart domain, the first slice of the split coordinate of `C_IK` is the zero set
of `s_(K ∖ J)`. -/
theorem regLocusSplitDomain_inter_fstSlice :
    letI := 𝒜.regLocusChartedSpace K
    (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K)) ∩
        (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice =
      (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K)) ∩
        {y | kuranishiSdiff 𝒜.kuranishi J K y = 0} := by
  let := 𝒜.regLocusChartedSpace K
  ext y
  refine and_congr_right fun hy ↦ ?_
  rw [IsNormalCoordinate.mem_fstSlice_iff, and_iff_right
    (𝒜.regLocusSplitDomain_le_chartDomain_left hIJ hJK hy)]
  simp

/-- On the common chart domain, the slice `C_JK` of `X_K^reg` over `X_J^reg` is the zero set of
`s_(K ∖ J)`. -/
theorem regLocusSplitDomain_inter_regLocusSlice :
    (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K)) ∩ 𝒜.regLocusSlice hJK =
      (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K)) ∩
        {y | kuranishiSdiff 𝒜.kuranishi J K y = 0} := by
  let := 𝒜.regLocusChartedSpace K
  exact Set.ext fun _ ↦ and_congr_right fun hy ↦
    (𝒜.isNormalCoordinate_regLocusSlice hJK).mem_iff_of_mem_chartDomain
      (𝒜.regLocusSplitDomain_le_chartDomain_right hIJ hJK hy)

/-- On the common chart domain, the first slice of the split coordinate of `C_IK` and the slice
`C_JK` agree. -/
theorem regLocusSplitDomain_inter_fstSlice_eq_inter_regLocusSlice :
    letI := 𝒜.regLocusChartedSpace K
    (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K)) ∩
        (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice =
      (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K)) ∩ 𝒜.regLocusSlice hJK := by
  rw [regLocusSplitDomain_inter_fstSlice, regLocusSplitDomain_inter_regLocusSlice]

/-- The common chart domain contains the slice `C_IK` of `X_K^reg` over `X_I^reg`. -/
theorem regLocusSlice_subset_regLocusSplitDomain :
    𝒜.regLocusSlice (hIJ.trans hJK) ⊆ 𝒜.regLocusSplitDomain hIJ hJK := by
  let := 𝒜.regLocusChartedSpace K
  rw [regLocusSplitDomain_def, Opens.coe_inf]
  exact subset_inter
    (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).subset_chartDomain
    ((𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK).trans
      (𝒜.isNormalCoordinate_regLocusSlice hJK).subset_chartDomain)

/-- **The overlap of the first slice and `C_JK`.** For `I ⊆ J ⊆ K`, the points of `X_K^reg` that
lie both in the first slice of the split normal coordinate of `C_IK`
(`IsNormalCoordinate.fstSlice`) and in the slice `C_JK` of `X_K^reg` over `X_J^reg`. -/
noncomputable def regLocusSplitOverlap : Set (𝒜.regLocus K) :=
  letI := 𝒜.regLocusChartedSpace K
  (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice ∩
    𝒜.regLocusSlice hJK

theorem regLocusSplitOverlap_def :
    letI := 𝒜.regLocusChartedSpace K
    𝒜.regLocusSplitOverlap hIJ hJK =
      (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice ∩
        𝒜.regLocusSlice hJK :=
  (rfl)

theorem regLocusSplitOverlap_subset_fstSlice :
    letI := 𝒜.regLocusChartedSpace K
    𝒜.regLocusSplitOverlap hIJ hJK ⊆
      (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice :=
  inter_subset_left

theorem regLocusSplitOverlap_subset_regLocusSlice :
    𝒜.regLocusSplitOverlap hIJ hJK ⊆ 𝒜.regLocusSlice hJK :=
  inter_subset_right

/-- The overlap of the first slice and `C_JK` is the trace of the common chart domain on the
first slice. -/
theorem regLocusSplitOverlap_eq_fstSlice_inter :
    letI := 𝒜.regLocusChartedSpace K
    𝒜.regLocusSplitOverlap hIJ hJK =
      (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice ∩
        𝒜.regLocusSplitDomain hIJ hJK := by
  let := 𝒜.regLocusChartedSpace K
  set h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
  rw [regLocusSplitOverlap_def]
  refine Subset.antisymm (fun y ⟨hy₁, hy₂⟩ ↦ ⟨hy₁, ?_⟩) fun y ⟨hy₁, hy₂⟩ ↦ ⟨hy₁, ?_⟩
  · rw [regLocusSplitDomain_def, Opens.coe_inf]
    exact ⟨(h.mem_fstSlice_iff.1 hy₁).1,
      (𝒜.isNormalCoordinate_regLocusSlice hJK).subset_chartDomain hy₂⟩
  · exact ((𝒜.regLocusSplitDomain_inter_fstSlice_eq_inter_regLocusSlice hIJ hJK).subset
      ⟨hy₂, hy₁⟩).2

/-- The overlap of the first slice and `C_JK` is the trace of the common chart domain on `C_JK`. -/
theorem regLocusSplitOverlap_eq_regLocusSlice_inter :
    𝒜.regLocusSplitOverlap hIJ hJK =
      𝒜.regLocusSlice hJK ∩ 𝒜.regLocusSplitDomain hIJ hJK := by
  let := 𝒜.regLocusChartedSpace K
  rw [regLocusSplitOverlap_eq_fstSlice_inter, inter_comm,
    regLocusSplitDomain_inter_fstSlice_eq_inter_regLocusSlice,
    inter_comm]

/-- The overlap of the first slice and `C_JK` contains the slice `C_IK`. -/
theorem regLocusSlice_subset_regLocusSplitOverlap :
    𝒜.regLocusSlice (hIJ.trans hJK) ⊆ 𝒜.regLocusSplitOverlap hIJ hJK := by
  rw [regLocusSplitOverlap_eq_regLocusSlice_inter]
  exact subset_inter (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)
    (𝒜.regLocusSlice_subset_regLocusSplitDomain hIJ hJK)

/-- The overlap of the first slice and `C_JK` is open in the first slice: its inclusion into the
first slice is an open embedding. -/
theorem isOpenEmbedding_inclusion_regLocusSplitOverlap_fstSlice :
    letI := 𝒜.regLocusChartedSpace K
    IsOpenEmbedding (inclusion (𝒜.regLocusSplitOverlap_subset_fstSlice hIJ hJK)) := by
  let := 𝒜.regLocusChartedSpace K
  refine .inclusion _ ?_
  rw [regLocusSplitOverlap_eq_fstSlice_inter, preimage_inter, Subtype.coe_preimage_self, univ_inter]
  exact (𝒜.regLocusSplitDomain hIJ hJK).isOpen.preimage continuous_subtypeVal

/-- The overlap of the first slice and `C_JK` is open in `C_JK`: its inclusion into `C_JK` is an
open embedding. -/
theorem isOpenEmbedding_inclusion_regLocusSplitOverlap_regLocusSlice :
    IsOpenEmbedding (inclusion (𝒜.regLocusSplitOverlap_subset_regLocusSlice hIJ hJK)) := by
  refine .inclusion _ ?_
  rw [regLocusSplitOverlap_eq_regLocusSlice_inter, preimage_inter, Subtype.coe_preimage_self,
    univ_inter]
  exact (𝒜.regLocusSplitDomain hIJ hJK).isOpen.preimage continuous_subtypeVal

/-- On the common chart domain, the traces of the first slice of the split coordinate of `C_IK`
and of the slice `C_JK` are equal. -/
theorem preimage_fstSlice_eq_preimage_regLocusSlice :
    letI := 𝒜.regLocusChartedSpace K
    (Subtype.val : 𝒜.regLocusSplitDomain hIJ hJK → 𝒜.regLocus K) ⁻¹'
        (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice =
      Subtype.val ⁻¹' 𝒜.regLocusSlice hJK :=
  Subtype.preimage_coe_eq_preimage_coe_iff.2
    (𝒜.regLocusSplitDomain_inter_fstSlice_eq_inter_regLocusSlice hIJ hJK)

/-- **`s_(K ∖ J)` is a normal coordinate of the first slice.** For `I ⊆ J ⊆ K`, the map
`s_(K ∖ J)` on `X_K^reg` is a normal coordinate of the first slice of the split normal coordinate
of `C_IK`, for the charts `regLocusChartedSpace` of `X_K^reg` and the model
`𝓘(ℝ, E_(J ∖ I)).prod` of the model of `X_I^reg`. -/
theorem isNormalCoordinate_kuranishiSdiff_fstSlice :
    letI := 𝒜.regLocusChartedSpace K
    IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
      (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))
      (fun y : 𝒜.regLocus K ↦ kuranishiSdiff 𝒜.kuranishi J K y)
      (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice := by
  let := 𝒜.regLocusChartedSpace K
  convert (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
    ).isNormalCoordinate_fstSlice using 1
  funext y
  simp

/-- **The two slice models have the same dimension where the slices meet.** For `I ⊆ J ⊆ K`, if
the first slice of the split normal coordinate of `C_IK` and the slice `C_JK` have a common point,
then the model space `E_(J ∖ I) × ℝ^(dim X_I^reg)` of the first and the model space
`ℝ^(dim X_J^reg)` of the second have the same dimension. -/
theorem finrank_fstSliceModel_eq_of_mem_regLocusSplitOverlap {x : 𝒜.regLocus K}
    (hx : x ∈ 𝒜.regLocusSplitOverlap hIJ hJK) :
    Module.finrank ℝ
        (((α : ↥(J \ I)) → E α) × ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) =
      Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J)))) := by
  let := 𝒜.regLocusChartedSpace K
  rw [regLocusSplitOverlap_def] at hx
  have : Nonempty (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice :=
    ⟨⟨x, hx.1⟩⟩
  have : Nonempty (𝒜.regLocusSlice hJK) := ⟨⟨x, hx.2⟩⟩
  have h₁ := (𝒜.isNormalCoordinate_kuranishiSdiff_fstSlice hIJ hJK).finrank_eq_add
  have h₂ := (𝒜.isNormalCoordinate_regLocusSlice hJK).finrank_eq_add
  omega

/-- **`s_(K ∖ J)` is a normal coordinate of the first slice on the common chart domain.** For
`I ⊆ J ⊆ K`, with the common chart domain charted as an open subset of `X_K^reg`, the restriction
of `s_(K ∖ J)` to it is a normal coordinate of the trace of the first slice of the split normal
coordinate of `C_IK`, for the model `𝓘(ℝ, E_(J ∖ I)).prod` of the model of `X_I^reg`. -/
theorem isNormalCoordinate_fstSlice_regLocusSplitDomain :
    letI := 𝒜.regLocusChartedSpace K
    IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
      (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))
      (fun y : 𝒜.regLocusSplitDomain hIJ hJK ↦
        kuranishiSdiff 𝒜.kuranishi J K ((y : 𝒜.regLocus K) : T K))
      (Subtype.val ⁻¹'
        (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice) := by
  let := 𝒜.regLocusChartedSpace K
  exact (𝒜.isNormalCoordinate_kuranishiSdiff_fstSlice hIJ hJK).restrict
    (𝒜.regLocusSplitDomain hIJ hJK)

/-- **`s_(K ∖ J)` is a normal coordinate of `C_JK` on the common chart domain.** For
`I ⊆ J ⊆ K`, with the common chart domain charted as an open subset of `X_K^reg`, the restriction
of `s_(K ∖ J)` to it is a normal coordinate of the trace of the slice `C_JK` of `X_K^reg` over
`X_J^reg`, for the model of `X_J^reg`. -/
theorem isNormalCoordinate_regLocusSlice_regLocusSplitDomain :
    letI := 𝒜.regLocusChartedSpace K
    IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
      (fun y : 𝒜.regLocusSplitDomain hIJ hJK ↦
        kuranishiSdiff 𝒜.kuranishi J K ((y : 𝒜.regLocus K) : T K))
      (Subtype.val ⁻¹' 𝒜.regLocusSlice hJK) := by
  let := 𝒜.regLocusChartedSpace K
  exact (𝒜.isNormalCoordinate_regLocusSlice hJK).restrict (𝒜.regLocusSplitDomain hIJ hJK)

end Overlap

end TauCeti.ImplicitAtlasWithBoundary

end
