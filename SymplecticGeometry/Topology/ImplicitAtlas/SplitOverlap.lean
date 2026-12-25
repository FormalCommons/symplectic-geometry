/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.SplitCoordinate

/-!
# The second step of the split coordinate and `s_(J ∖ I) ∘ ψ_JK` on the overlap

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J ⊆ K`. Write `h` for the split normal
coordinate `L ∘ s_(K ∖ I)` of `C_IK`
(`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff`), with
values in `E_(K ∖ J) × E_(J ∖ I)`. The slice `C_IK` is cut out in two ways:

* on the first slice `h.fstSlice` (`SymplecticGeometry.IsNormalCoordinate.fstSlice`), charted by
  `h.isNormalCoordinate_fstSlice.chartedSpace`, by the second component of `L ∘ s_(K ∖ I)`
  (`SymplecticGeometry.IsNormalCoordinate.isNormalCoordinate_sndSlice`);
* on the slice `C_JK`, charted by `isNormalCoordinate_regLocusSlice hJK`, by `s_(J ∖ I) ∘ ψ_JK`
  (`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint`
  in `NormalCoordinate.lean`).

The two ambient spaces meet in the set `W = regLocusSplitOverlap hIJ hJK` of `X_K^reg`, which is
open in each. This file puts both normal coordinates on `W`:

* `TauCeti.ImplicitAtlasWithBoundary.kuranishiSdiff_regLocusSliceFootprint_eq_snd`: on `C_JK`,
  `s_(J ∖ I) ∘ ψ_JK` is the second component of `L ∘ s_(K ∖ I)`.
* `TauCeti.ImplicitAtlasWithBoundary.regLocusSplitOverlapFstSlice` and
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSplitOverlapRegLocusSlice`: `W` as an open set of the
  first slice and of `C_JK`, each charted as an open subset, and
  `TauCeti.ImplicitAtlasWithBoundary.regLocusSplitOverlapHomeomorph` between them, which keeps
  each point of `X_K^reg`, made of two copies of Tau Ceti's `Homeomorph.Set.preimageVal`.
* `TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_sndSlice_regLocusSplitOverlap` and
  `isNormalCoordinate_regLocusSliceFootprint_regLocusSplitOverlap`:
  the two normal coordinates restricted to `W` (`SymplecticGeometry.IsNormalCoordinate.restrict`).
  The homeomorphism matches their slices
  (`preimage_regLocusSplitOverlapHomeomorph_regLocusSliceFootprint`) and their functions
  (`kuranishiSdiff_regLocusSliceFootprint_regLocusSplitOverlapHomeomorph`).
* `TauCeti.ImplicitAtlasWithBoundary.regLocusSplitOverlapHomeomorph_mem_interior_iff` and
  `preimage_regLocusSplitOverlapHomeomorph_interior`: the homeomorphism matches the manifold
  interiors of the two open sets, both being the points of the manifold interior of `X_K^reg`.
  The two ambient model spaces have the same dimension where `W` is nonempty, by
  `finrank_fstSliceModel_eq_of_mem_regLocusSplitOverlap`.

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

/-- **The two second coordinates agree.** For `I ⊆ J ⊆ K` and `y` in the slice `C_JK`, the
obstruction `s_(J ∖ I)` at the footprint `ψ_JK(y)` is the component along `E_(J ∖ I)` of
`s_(K ∖ I)(y)`, for the splitting `E_(K ∖ I) ≃ E_(K ∖ J) × E_(J ∖ I)` of
`LinearEquiv.piFinsetSdiffSdiff`. -/
theorem kuranishiSdiff_regLocusSliceFootprint_eq_snd (y : 𝒜.regLocusSlice hJK) :
    kuranishiSdiff 𝒜.kuranishi I J (𝒜.regLocusSliceFootprint hJK y : T J) =
      (LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK
        (kuranishiSdiff 𝒜.kuranishi I K ((y : 𝒜.regLocus K) : T K))).2 := by
  rw [kuranishiSdiff_regLocusSliceFootprint]
  ext α
  simp

/-! ### The overlap in each ambient space -/

/-- **The overlap as an open set of the first slice.** For `I ⊆ J ⊆ K`, the points of the first
slice of the split normal coordinate of `C_IK` that lie in `regLocusSplitOverlap hIJ hJK`, that
is, in `C_JK`. -/
noncomputable def regLocusSplitOverlapFstSlice :
    letI := 𝒜.regLocusChartedSpace K
    Opens (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice :=
  letI := 𝒜.regLocusChartedSpace K
  ⟨Subtype.val ⁻¹' 𝒜.regLocusSplitOverlap hIJ hJK, by
    have := (𝒜.isOpenEmbedding_inclusion_regLocusSplitOverlap_fstSlice hIJ hJK).isOpen_range
    rwa [range_inclusion] at this⟩

theorem coe_regLocusSplitOverlapFstSlice :
    letI := 𝒜.regLocusChartedSpace K
    SetLike.coe (𝒜.regLocusSplitOverlapFstSlice hIJ hJK) =
      Subtype.val ⁻¹' 𝒜.regLocusSplitOverlap hIJ hJK :=
  (rfl)

@[simp]
theorem mem_regLocusSplitOverlapFstSlice_iff
    (y : letI := 𝒜.regLocusChartedSpace K
      (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice) :
    y ∈ 𝒜.regLocusSplitOverlapFstSlice hIJ hJK ↔
      (y : 𝒜.regLocus K) ∈ 𝒜.regLocusSplitOverlap hIJ hJK :=
  Iff.rfl

/-- **The overlap as an open set of `C_JK`.** For `I ⊆ J ⊆ K`, the points of the slice `C_JK` of
`X_K^reg` over `X_J^reg` that lie in `regLocusSplitOverlap hIJ hJK`, that is, in the first slice
of the split normal coordinate of `C_IK`. -/
noncomputable def regLocusSplitOverlapRegLocusSlice : Opens (𝒜.regLocusSlice hJK) :=
  ⟨Subtype.val ⁻¹' 𝒜.regLocusSplitOverlap hIJ hJK, by
    have := (𝒜.isOpenEmbedding_inclusion_regLocusSplitOverlap_regLocusSlice hIJ hJK).isOpen_range
    rwa [range_inclusion] at this⟩

theorem coe_regLocusSplitOverlapRegLocusSlice :
    (𝒜.regLocusSplitOverlapRegLocusSlice hIJ hJK : Set (𝒜.regLocusSlice hJK)) =
      Subtype.val ⁻¹' 𝒜.regLocusSplitOverlap hIJ hJK :=
  (rfl)

@[simp]
theorem mem_regLocusSplitOverlapRegLocusSlice_iff (y : 𝒜.regLocusSlice hJK) :
    y ∈ 𝒜.regLocusSplitOverlapRegLocusSlice hIJ hJK ↔
      (y : 𝒜.regLocus K) ∈ 𝒜.regLocusSplitOverlap hIJ hJK :=
  Iff.rfl

/-- **The overlap seen from the first slice and from `C_JK`.** For `I ⊆ J ⊆ K`, the
homeomorphism between `regLocusSplitOverlapFstSlice` and `regLocusSplitOverlapRegLocusSlice`
that keeps each point of `X_K^reg` (`coe_regLocusSplitOverlapHomeomorph_apply`). -/
noncomputable def regLocusSplitOverlapHomeomorph :
    letI := 𝒜.regLocusChartedSpace K
    𝒜.regLocusSplitOverlapFstSlice hIJ hJK ≃ₜ 𝒜.regLocusSplitOverlapRegLocusSlice hIJ hJK :=
  letI := 𝒜.regLocusChartedSpace K
  (Homeomorph.Set.preimageVal (𝒜.regLocusSplitOverlap_subset_fstSlice hIJ hJK)).trans
    (Homeomorph.Set.preimageVal (𝒜.regLocusSplitOverlap_subset_regLocusSlice hIJ hJK)).symm

@[simp]
theorem coe_regLocusSplitOverlapHomeomorph_apply
    (y : letI := 𝒜.regLocusChartedSpace K; 𝒜.regLocusSplitOverlapFstSlice hIJ hJK) :
    ((𝒜.regLocusSplitOverlapHomeomorph hIJ hJK y : 𝒜.regLocusSlice hJK) : 𝒜.regLocus K) =
      ((y : (letI := 𝒜.regLocusChartedSpace K
        (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice)) :
        𝒜.regLocus K) := by
  let := 𝒜.regLocusChartedSpace K
  -- `y` lies in an `Opens`, whose carrier is not reducibly the preimage that
  -- `Homeomorph.Set.preimageVal` takes, so `rw` cannot match `Homeomorph.trans_apply` here.
  rw [regLocusSplitOverlapHomeomorph]
  exact (congrArg (Subtype.val ∘ Subtype.val) ((Homeomorph.trans_apply _ _ y).trans
    (Homeomorph.Set.preimageVal_symm_apply _ _))).trans
      (congrArg Subtype.val (Homeomorph.Set.preimageVal_apply _ _))

@[simp]
theorem coe_regLocusSplitOverlapHomeomorph_symm_apply
    (y : 𝒜.regLocusSplitOverlapRegLocusSlice hIJ hJK) :
    (((𝒜.regLocusSplitOverlapHomeomorph hIJ hJK).symm y : (letI := 𝒜.regLocusChartedSpace K
        (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice)) :
        𝒜.regLocus K) =
      ((y : 𝒜.regLocusSlice hJK) : 𝒜.regLocus K) := by
  let := 𝒜.regLocusChartedSpace K
  -- As in `coe_regLocusSplitOverlapHomeomorph_apply`, `rw` cannot match
  -- `Homeomorph.symm_trans_apply` at a point of an `Opens`.
  rw [regLocusSplitOverlapHomeomorph]
  exact (congrArg (Subtype.val ∘ Subtype.val) ((Homeomorph.symm_trans_apply _ _ y).trans
    (Homeomorph.Set.preimageVal_symm_apply _ _))).trans
      (congrArg Subtype.val (Homeomorph.Set.preimageVal_apply _ _))

/-! ### The two normal coordinates restricted to the overlap -/

/-- **The second step of the split coordinate on the overlap.** For `I ⊆ J ⊆ K`, on the overlap
`regLocusSplitOverlapFstSlice`, charted as an open subset of the first slice of the split normal
coordinate `L ∘ s_(K ∖ I)` of `C_IK` (with the charts of
`IsNormalCoordinate.isNormalCoordinate_fstSlice`), the second component of `L ∘ s_(K ∖ I)` is a
normal coordinate of the trace of the second slice, for the model `𝓘(ℝ, E_(J ∖ I)).prod` of that
of `X_I^reg` and the model of `X_I^reg`. -/
theorem isNormalCoordinate_sndSlice_regLocusSplitOverlap :
    letI := 𝒜.regLocusChartedSpace K
    let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    IsNormalCoordinate
      (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (fun y : 𝒜.regLocusSplitOverlapFstSlice hIJ hJK ↦
        (LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK
          (kuranishiSdiff 𝒜.kuranishi I K (((y : h.fstSlice) : 𝒜.regLocus K) : T K))).2)
      (Subtype.val ⁻¹' h.sndSlice) := by
  let := 𝒜.regLocusChartedSpace K
  let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  exact h.isNormalCoordinate_sndSlice.restrict (𝒜.regLocusSplitOverlapFstSlice hIJ hJK)

/-- **`s_(J ∖ I) ∘ ψ_JK` on the overlap.** For `I ⊆ J ⊆ K`, on the overlap
`regLocusSplitOverlapRegLocusSlice`, charted as an open subset of `C_JK` (with the charts of
`isNormalCoordinate_regLocusSlice hJK`), the map `s_(J ∖ I) ∘ ψ_JK` is a normal coordinate of the
trace of `ψ_JK⁻¹(C_IJ)`, for the model of `X_J^reg` and that of `X_I^reg`. -/
theorem isNormalCoordinate_regLocusSliceFootprint_regLocusSplitOverlap :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (fun y : 𝒜.regLocusSplitOverlapRegLocusSlice hIJ hJK ↦
        kuranishiSdiff 𝒜.kuranishi I J (𝒜.regLocusSliceFootprint hJK y : T J))
      (Subtype.val ⁻¹' (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)) := by
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace K
  let := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
  exact (𝒜.isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint hIJ hJK).restrict
    (𝒜.regLocusSplitOverlapRegLocusSlice hIJ hJK)

/-- **The two slices on the overlap agree.** For `I ⊆ J ⊆ K`, the homeomorphism
`regLocusSplitOverlapHomeomorph` pulls the trace of `ψ_JK⁻¹(C_IJ)` back to the trace of the
second slice of the split normal coordinate of `C_IK`: both are the points of `C_IK`. -/
theorem preimage_regLocusSplitOverlapHomeomorph_regLocusSliceFootprint :
    letI := 𝒜.regLocusChartedSpace K
    𝒜.regLocusSplitOverlapHomeomorph hIJ hJK ⁻¹'
        (Subtype.val ⁻¹' (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)) =
      Subtype.val ⁻¹'
        (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).sndSlice := by
  let := 𝒜.regLocusChartedSpace K
  ext y
  rw [mem_preimage, mem_preimage, 𝒜.preimage_regLocusSliceFootprint_regLocusSlice hIJ hJK,
    mem_preimage, IsNormalCoordinate.mem_sndSlice_iff, ← coe_regLocusSplitOverlapHomeomorph_apply]
  refine ⟨?_, fun hy ↦ ⟨⟨_, hy⟩, Subtype.ext rfl⟩⟩
  rintro ⟨z, hz⟩
  rw [← hz]
  exact z.property

/-- **The two second coordinates agree on the overlap.** For `I ⊆ J ⊆ K` and `y` in the overlap,
seen in the first slice, `s_(J ∖ I) ∘ ψ_JK` at the image of `y` under
`regLocusSplitOverlapHomeomorph` is the second component of `L ∘ s_(K ∖ I)` at `y`
(`kuranishiSdiff_regLocusSliceFootprint_eq_snd`). -/
theorem kuranishiSdiff_regLocusSliceFootprint_regLocusSplitOverlapHomeomorph
    (y : letI := 𝒜.regLocusChartedSpace K; 𝒜.regLocusSplitOverlapFstSlice hIJ hJK) :
    kuranishiSdiff 𝒜.kuranishi I J
        (𝒜.regLocusSliceFootprint hJK (𝒜.regLocusSplitOverlapHomeomorph hIJ hJK y) : T J) =
      (LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK
        (kuranishiSdiff 𝒜.kuranishi I K
          (((y : (letI := 𝒜.regLocusChartedSpace K
            (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice)) :
            𝒜.regLocus K) : T K))).2 := by
  rw [kuranishiSdiff_regLocusSliceFootprint_eq_snd, coe_regLocusSplitOverlapHomeomorph_apply]

/-! ### The interiors -/

/-- A point of the overlap, charted as an open subset of the first slice of the split normal
coordinate of `C_IK`, lies in its manifold interior exactly when it lies in the manifold interior
of `X_K^reg`. -/
theorem mem_interior_regLocusSplitOverlapFstSlice_iff
    (y : letI := 𝒜.regLocusChartedSpace K; 𝒜.regLocusSplitOverlapFstSlice hIJ hJK) :
    letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
      ).isNormalCoordinate_fstSlice.chartedSpace
    y ∈ (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))).interior
        (𝒜.regLocusSplitOverlapFstSlice hIJ hJK) ↔
      ((y : (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice) :
        𝒜.regLocus K) ∈
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K)).interior (𝒜.regLocus K) := by
  let := 𝒜.regLocusChartedSpace K
  exact (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
    ).isNormalCoordinate_fstSlice.mem_interior_opens_iff y

/-- A point of the overlap, charted as an open subset of `C_JK`, lies in its manifold interior
exactly when it lies in the manifold interior of `X_K^reg`. -/
theorem mem_interior_regLocusSplitOverlapRegLocusSlice_iff
    (y : 𝒜.regLocusSplitOverlapRegLocusSlice hIJ hJK) :
    letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    y ∈ (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)).interior
        (𝒜.regLocusSplitOverlapRegLocusSlice hIJ hJK) ↔
      ((y : 𝒜.regLocusSlice hJK) : 𝒜.regLocus K) ∈
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K)).interior (𝒜.regLocus K) := by
  let := 𝒜.regLocusChartedSpace K
  exact (𝒜.isNormalCoordinate_regLocusSlice hJK).mem_interior_opens_iff y

/-- **The homeomorphism of the overlap respects the interiors.** For `I ⊆ J ⊆ K`, a point of the
overlap, charted as an open subset of the first slice of the split normal coordinate of `C_IK`,
lies in its manifold interior exactly when its image under `regLocusSplitOverlapHomeomorph`,
charted as an open subset of `C_JK`, lies in its manifold interior. -/
theorem regLocusSplitOverlapHomeomorph_mem_interior_iff
    (y : letI := 𝒜.regLocusChartedSpace K; 𝒜.regLocusSplitOverlapFstSlice hIJ hJK) :
    letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
      ).isNormalCoordinate_fstSlice.chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    𝒜.regLocusSplitOverlapHomeomorph hIJ hJK y ∈
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)).interior
          (𝒜.regLocusSplitOverlapRegLocusSlice hIJ hJK) ↔
      y ∈ (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))).interior
        (𝒜.regLocusSplitOverlapFstSlice hIJ hJK) := by
  rw [mem_interior_regLocusSplitOverlapRegLocusSlice_iff,
    mem_interior_regLocusSplitOverlapFstSlice_iff, coe_regLocusSplitOverlapHomeomorph_apply]

/-- **The homeomorphism of the overlap pulls back the interior**: the preimage under
`regLocusSplitOverlapHomeomorph` of the manifold interior of the overlap charted in `C_JK` is the
manifold interior of the overlap charted in the first slice. -/
theorem preimage_regLocusSplitOverlapHomeomorph_interior :
    letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
      ).isNormalCoordinate_fstSlice.chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    𝒜.regLocusSplitOverlapHomeomorph hIJ hJK ⁻¹'
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)).interior
          (𝒜.regLocusSplitOverlapRegLocusSlice hIJ hJK) =
      (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))).interior
        (𝒜.regLocusSplitOverlapFstSlice hIJ hJK) :=
  Set.ext (𝒜.regLocusSplitOverlapHomeomorph_mem_interior_iff hIJ hJK)

end TauCeti.ImplicitAtlasWithBoundary

end
