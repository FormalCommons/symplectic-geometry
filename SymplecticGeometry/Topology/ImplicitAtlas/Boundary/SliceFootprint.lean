/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.SliceSign

/-!
# The footprint side of the slice square of the regular loci

Draft.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed TopologicalSpace Opposite Manifold
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

theorem isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    IsNormalCoordinate
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners
        (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf))
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
      (fun y : 𝒜.regLocus J ↦ kuranishiSdiff 𝒜.kuranishi I J y) (𝒜.regLocusSlice h) := by
  rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero,
    halfSpaceModelWithCorners_halfSpaceFunctionalOrZero]
  exact 𝒜.isNormalCoordinate_regLocusSlice h

def regLocusSliceBoundaryHomeomorph {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
    ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocusSlice h) ≃ₜ
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
  (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).boundarySliceHomeomorph.symm.trans
    ((𝒜.regLocusBoundaryHomeomorph J
      (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)).subtype fun x ↦
        (Set.ext_iff.1 (𝒜.regLocusBoundaryHomeomorph_preimage_regLocusSlice h
          (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf)) x).symm)

@[simp]
theorem regLocusSliceBoundaryAtlasInclusion_regLocusSliceBoundaryHomeomorph_apply
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (x : letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocusSlice h)) :
    𝒜.regLocusSliceBoundaryAtlasInclusion h (𝒜.regLocusSliceBoundaryHomeomorph h hf x) = x := by
  apply Subtype.ext
  simp [regLocusSliceBoundaryHomeomorph,
    regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply]

theorem ofHom_regLocusSliceBoundaryHomeomorph_comp_regLocusSliceBoundaryAtlasInclusion
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
    TopCat.ofHom (𝒜.regLocusSliceBoundaryHomeomorph h hf).toContinuousMap ≫
        TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h) =
      TopCat.ofHom (ContinuousMap.subtypeVal
        (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
          (𝒜.regLocusSlice h))) := by
  ext x
  simp

/-- The restriction `∂ψ` of the footprint map of the slice to the manifold boundaries. -/
abbrev regLocusSliceFootprintBoundary {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
    C(((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocusSlice h),
      ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus I)) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
  (𝒜.isLocalHomeomorph_regLocusSliceFootprint h).restrictModelWithCornersBoundary
    ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf)
    ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf) rfl

theorem ofHom_regLocusSliceFootprintBoundary_comp_regLocusBoundaryHomeomorph
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    TopCat.ofHom (𝒜.regLocusSliceFootprintBoundary h hf) ≫
        TopCat.ofHom (𝒜.regLocusBoundaryHomeomorph I hf).toContinuousMap =
      TopCat.ofHom (𝒜.regLocusSliceBoundaryHomeomorph h hf).toContinuousMap ≫
        TopCat.ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h) := by
  refine TopCat.ext fun x ↦ ?_
  apply (𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I).injective
  have e := congrArg (· (𝒜.regLocusSliceBoundaryHomeomorph h hf x))
    (𝒜.regLocusSliceFootprint_comp_regLocusSliceBoundaryAtlasInclusion h)
  simp only [ContinuousMap.comp_apply,
    regLocusSliceBoundaryAtlasInclusion_regLocusSliceBoundaryHomeomorph_apply] at e
  simp [← e, regLocusBoundaryAtlasInclusion_regLocusBoundaryHomeomorph_apply]

variable (k : Type w) [CommRing k]

def regLocusSliceBoundaryOrientationSheafMap {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
        (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
          (𝒜.regLocusSlice h))))).obj
        (orientationSheaf k
          (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
            (𝒜.regLocusSlice h))
          𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
            ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))) ⟶
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h))).obj
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))) :=
  letI := 𝒜.regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice_halfSpaceModelWithCorners h hf).chartedSpace
  letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
      (((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocusSlice h))))).map
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
          ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
        𝓘(ℝ, LinearMap.ker (halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) :
          ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))) →ₗ[ℝ] ℝ))
        (𝒜.regLocusSliceFootprintBoundary h hf)
        ((𝒜.isLocalHomeomorph_regLocusSliceFootprint h).isLocalHomeomorph_restrictModelWithCornersBoundary
          _ _ rfl)).inv ≫
    (TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
      (𝒜.ofHom_regLocusSliceBoundaryHomeomorph_comp_regLocusSliceBoundaryAtlasInclusion h hf)).inv.app
      _ ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map
      ((TopCat.Sheaf.pullbackPushforwardBaseChangeIso (ModuleCat.{w} k)
        (𝒜.ofHom_regLocusSliceFootprintBoundary_comp_regLocusBoundaryHomeomorph h hf)
        (𝒜.regLocusBoundaryHomeomorph I hf).isInducing
        (𝒜.regLocusSliceBoundaryHomeomorph h hf).isInducing
        (𝒜.regLocusSliceBoundaryHomeomorph h hf).surjective).inv.app _) ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regLocusSliceBoundaryAtlasInclusion h))).map
      ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceFootprint h))).map
        (𝒜.regLocusBoundaryOrientationSheafIso k I hf).hom)

end TauCeti.ImplicitAtlasWithBoundary

end
