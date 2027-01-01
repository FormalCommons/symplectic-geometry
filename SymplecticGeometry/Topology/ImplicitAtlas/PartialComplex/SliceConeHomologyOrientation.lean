/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.DimZeroConeSliceOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceRelativeConeInvariantKSheaf
import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Slice.Footprint
import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SliceSupportCompact

/-!
# Draft
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite TopCat TopologicalSpace
  SymplecticGeometry
open scoped TensorProduct Manifold

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type w} [DecidableEq A] {Γ : A → Type w} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]

variable {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B)

theorem regLocusSliceRelativeConeHomology_ihom_eq {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α))
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice hIJ)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice hIJ)
    (KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj (𝒜.regLocusSliceRelativeConeHomology k hIJ hJB a) ⋙
          (evaluation _ _).obj (SingleObj.star _) ⋙ 𝕆ₑ[k, E] I =
      (KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint hIJ)
        (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ)).obj
        ((KSheaf.compose 𝕆ₑ[k, E] I).obj
          ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap hIJ)
              (𝒜.injective_regZeroSetOverlapSliceMap hIJ)).obj
            (relativeConeHomologyZeroKSheaf (ModuleCat.of k k)
              (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1)
                (𝒜.regLocusSlice hIJ))))).obj := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice hIJ)
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice hIJ)
  have hn : (a : ℤ) = ((𝒜.regLocusDim I - 1 : ℕ) + 1 : ℤ) := by
    have h0 := halfSpaceFunctionalOrZero_ne_zero_iff.1 hf
    rw [𝒜.regLocusDim_eq_of_natCast_eq ha] at h0 ⊢
    omega
  have h1 : (KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj (𝒜.regLocusSliceRelativeConeHomology k hIJ hJB a) ⋙
          (evaluation _ _).obj (SingleObj.star _) ⋙ 𝕆ₑ[k, E] I =
      (KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj (relativeConeKPresheafOf (ModuleCat.of k k)
        (Set.range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
        (𝒜.deformationSliceZeroSupportHom hIJ hJB) a) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 ⋙
        𝕆ₑ[k, E] I := rfl
  have h2 : (KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint hIJ)
        (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ)).obj
        ((KSheaf.compose 𝕆ₑ[k, E] I).obj
          ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap hIJ)
              (𝒜.injective_regZeroSetOverlapSliceMap hIJ)).obj
            (relativeConeHomologyZeroKSheaf (ModuleCat.of k k)
              (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1)
                (𝒜.regLocusSlice hIJ))))).obj =
      (KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint hIJ)
        (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ)).obj
        ((KPresheaf.pullback (𝒜.regZeroSetOverlapSliceMap hIJ)).obj
          (relativeConeHomologyZeroKSheaf (ModuleCat.of k k)
              (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1)
                (𝒜.regLocusSlice hIJ))).obj) ⋙ 𝕆ₑ[k, E] I := rfl
  rw [relativeConeHomologyZeroKSheaf_obj] at h2
  have h3 : (KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint hIJ)
        (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ)).obj
        ((KPresheaf.pullback (𝒜.regZeroSetOverlapSliceMap hIJ)).obj
          (relativeConeKPresheafOf (ModuleCat.of k k)
            ((𝓡∂ (𝒜.regLocusDim I - 1 + 1)).boundary (𝒜.regLocusSlice hIJ))
            (Compacts.coeOrderHom (TopCat.of (𝒜.regLocusSlice hIJ)))
            ((𝒜.regLocusDim I - 1 : ℕ) + 1 : ℤ) ⋙
          HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)) ⋙
          𝕆ₑ[k, E] I =
      (KPresheaf.pushforward (TopCat.ofHom (𝒜.regZeroSetOverlapFootprint hIJ).hom)
        (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ)).obj
        ((KPresheaf.pullback (𝒜.regZeroSetOverlapSliceMap hIJ)).obj
          (relativeConeKPresheafOf (ModuleCat.of k k)
            ((𝓡∂ (𝒜.regLocusDim I - 1 + 1)).boundary (𝒜.regLocusSlice hIJ))
            (Compacts.coeOrderHom (TopCat.of (𝒜.regLocusSlice hIJ)))
            ((𝒜.regLocusDim I - 1 : ℕ) + 1 : ℤ))) ⋙
          HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 ⋙
          𝕆ₑ[k, E] I := rfl
  rw [h1, h2, h3, pullback_obj_relativeConeKPresheafOf, pullback_obj_relativeConeKPresheafOf,
    pushforward_obj_relativeConeKPresheafOf]
  have key : ∀ (Z Z' : Compacts (TopCat.of (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X))) →o Set (𝒜.regLocusSlice hIJ)), Z = Z' →
      ∀ (N N' : Set (𝒜.regLocusSlice hIJ)), N = N' → ∀ n n' : ℤ, n = n' →
      relativeConeKPresheafOf (ModuleCat.of k k) N Z n ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 ⋙
        𝕆ₑ[k, E] I =
      relativeConeKPresheafOf (ModuleCat.of k k) N' Z' n' ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 ⋙
        𝕆ₑ[k, E] I := by
    rintro Z _ rfl N _ rfl n _ rfl
    rfl
  refine key _ _ (OrderHom.ext _ _ (funext fun K ↦
      (𝒜.coe_map_properPreimage_regZeroSetOverlapFootprint hIJ hJB K).symm))
    _ _ (𝒜.boundary_regLocusSlice_eq_range_regLocusSliceBoundaryAtlasInclusion hIJ hf).symm
    _ _ hn

end TauCeti.ImplicitAtlasWithBoundary

end
