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
# The invariant twisted `H⁰` of the relative cone of the slice as the virtual orientation sheaf

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on `X`, `k` a commutative
ring, `I ⊆ J ⊆ B` finite sets of indices, `W = V_I ⊓ V_J`, `Y_IJ = regLocusSlice hIJ` with its
boundary `∂Y_IJ` (the range of the slice of the boundary atlas), `o_I = k ⊗ o(E_I)` and
`a = d + dim E_I`, a natural number. K-presheaves on `X` are restricted to `W` by
`TopCat.KPresheaf.pullback` along the inclusion `W → X`, and `L_K ⊆ Y_IJ` is the support
`deformationSliceZeroSupportHom hIJ hJB K` of the slice at the image of a compact `K ⊆ W`.

This file identifies, naturally in `K`, the `Γ_J`-invariants
`(H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨)^(Γ_J)`, the limit of
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedRelativeConeHomology`, with the sections
over `K` of the restriction to `W` of the virtual orientation sheaf `virtualOrientationSheaf 𝒜 k`.
It is the absolute counterpart of
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedLocalHomologyVirtualRelBoundaryIso`
(`PartialComplex/SliceHomologyOrientation.lean`), and is built in the same way. For `a > 0` the
isomorphism composes:

* the twist `CategoryTheory.Functor.limTensorDualIsoFixedSubfunctor`, which writes the invariants
  of `M ⊗ o_I^∨` as the elements of `Hom(o_I, M)` fixed by every `ψ ↦ a_g ∘ ψ ∘ τ(g⁻¹)`;
* the equality of the K-presheaf `K ↦ Hom(o_I, H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k))` with the
  pushforward along the footprint `φ` of the twisted pullback along
  `c = regZeroSetOverlapSliceMap` of `relativeConeHomologyZeroKSheaf` of `Y_IJ`, read in
  `EuclideanHalfSpace (a - 1 + 1)`: here `c(φ⁻¹ K) = L_K`
  (`coe_map_properPreimage_regZeroSetOverlapFootprint`), the boundary of `Y_IJ` as a manifold is
  `∂Y_IJ` (`boundary_regLocusSlice_eq_range_regLocusSliceBoundaryAtlasInclusion`) and
  `regLocusDim I = a`. Under it the two actions of `Γ_J` agree
  (`regZeroSetOverlapSliceRelativeConeKAction_app_comp`);
* the inverse of `regZeroSetOverlapSliceRelativeConeInvariantKIso`.

For `a = 0` it is
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedRelativeConeHomologyZeroLimIso`
(`PartialComplex/DimZeroConeSliceOrientation.lean`), and the two cases are put together by cases
on `a`.

The comparison of the actions moves the component of a map of relative cones at a compact set
between support maps on different spaces, by
`SymplecticGeometry.relativeConeKPresheafOfMap_app_eq_of_eq` (`RelativeCone/Map.lean`) and
`SymplecticGeometry.relativeConeKPresheafOfMap_app_eq_comp_pushforwardIsoOfHomeomorph`
(`RelativeCone/Homeomorph.lean`).

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceRelativeConeHomology_ihom_eq` and
  `TauCeti.ImplicitAtlasWithBoundary.whiskerLeft_ihomConjAction_comp_eqToHom_relativeCone`: the
  K-presheaf `K ↦ Hom(o_I, H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k))` as a pushforward, compatibly with
  the actions of `Γ_J`.
* `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedRelativeConeHomologyLimIso`: the
  isomorphism of K-presheaves on `W` for `a > 0`, with
  `regLocusSliceTwistedRelativeConeHomologyLimIso_hom_app_apply` on sections.
* `TauCeti.ImplicitAtlasWithBoundary.regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso`:
  the isomorphism for every natural `a = d + dim E_I`, with its descriptions on sections
  `regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso_hom_app_apply` (for `a > 0`)
  and `regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso_zero_hom_app_apply`
  (for `a = 0`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3 (the
  local computation of the partial virtual complexes) and Lemma A.6.4 (the relative cone), as
  context.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite TopCat TopologicalSpace
  HomologicalComplex SymplecticGeometry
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
/-- **The twisted `H⁰` of the relative cone of the slice as a pushforward.** For
`a = d + dim E_I` and `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, the K-presheaf
`K ↦ Hom(o_I, H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k))` on the compact sets `K ⊆ W = V_I ⊓ V_J`, the
pullback to `W` of `regLocusSliceRelativeConeHomology` followed by `Hom(o_I, -)`, is the pushforward
along the footprint `φ = regZeroSetOverlapFootprint hIJ` of the twisted pullback along
`c = regZeroSetOverlapSliceMap hIJ` of `relativeConeHomologyZeroKSheaf` of `Y_IJ`, read in
`EuclideanHalfSpace (regLocusDim I - 1 + 1)`: both are `H⁰` of the relative cone of `Y_IJ` along
its boundary (`boundary_regLocusSlice_eq_range_regLocusSliceBoundaryAtlasInclusion`), in degree
`a = regLocusDim I`, along `L_K = c(φ⁻¹ K)` (`coe_map_properPreimage_regZeroSetOverlapFootprint`),
twisted by `o_I`. -/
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
  have hn := 𝒜.natCast_eq_regLocusDim_sub_one_add_one ha
    (halfSpaceFunctionalOrZero_ne_zero_iff.1 hf)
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

/-- At a compact `K ⊆ W`, the map of relative cones along `L_K` induced by the action of
`g ∈ Γ_J` on `Y_IJ` is the restriction of the cone of `Y_IJ` along its boundary from
`C = c(φ⁻¹ K)` to `g⁻¹(C)`, followed by the component at `C` of
`relativeConeKPresheafOfPushforwardIsoOfHomeomorph` for `g`, read through any equalities of the
cones. -/
private theorem relativeConeKPresheafOfMap_regLocusSlice_app_eq {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α))
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : J) → Γ α)
    (K : Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)))))
    (e₁ e₂) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice hIJ)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice hIJ)
    (relativeConeKPresheafOfMap
      ((𝒜.regLocusAct J).restrictHomeomorph _ (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ)
        g).toContinuousMap
      (𝒜.mapsTo_regLocusAct_range_regLocusSliceBoundaryAtlasInclusion hIJ g)
      (𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB g) a
      (ModuleCat.of k k)).app (op (K.map Subtype.val continuous_subtypeVal)) =
    eqToHom e₁ ≫
      (relativeConeKPresheafOf (ModuleCat.of k k)
          ((𝓡∂ (𝒜.regLocusDim I - 1 + 1)).boundary (𝒜.regLocusSlice hIJ))
          (Compacts.coeOrderHom (TopCat.of (𝒜.regLocusSlice hIJ)))
          ((𝒜.regLocusDim I - 1 : ℕ) + 1 : ℤ)).map
        (homOfLE (𝒜.preimage_restrictAction_regZeroSetOverlapSliceMap_image_subset hIJ g K)).op ≫
      (relativeConeKPresheafOfPushforwardIsoOfHomeomorph (ModuleCat.of k k)
          ((𝒜.regLocusDim I - 1 : ℕ) + 1 : ℤ)
          (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
            (𝒜.regLocusSlice hIJ) (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g)
          ((restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
            (𝒜.regLocusSlice hIJ) (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g).mapsTo_boundary
              (𝓡∂ (𝒜.regLocusDim I - 1 + 1)))
          ((restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
            (𝒜.regLocusSlice hIJ) (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g).symm.mapsTo_boundary
              (𝓡∂ (𝒜.regLocusDim I - 1 + 1)))).hom.app
        (op ((Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ) K).map
          (𝒜.regZeroSetOverlapSliceMap hIJ) (𝒜.regZeroSetOverlapSliceMap hIJ).hom.continuous)) ≫
      eqToHom e₂ := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice hIJ)
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice hIJ)
  have hn := 𝒜.natCast_eq_regLocusDim_sub_one_add_one ha
    (halfSpaceFunctionalOrZero_ne_zero_iff.1 hf)
  refine (relativeConeKPresheafOfMap_app_congr (ModuleCat.of k k)
    (g₂ := (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
      (𝒜.regLocusSlice hIJ) (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g).toContinuousMap)
    (ContinuousMap.ext fun x ↦ by rw [restrictAction_def])
    (𝒜.boundary_regLocusSlice_eq_range_regLocusSliceBoundaryAtlasInclusion hIJ hf).symm
    (𝒜.boundary_regLocusSlice_eq_range_regLocusSliceBoundaryAtlasInclusion hIJ hf).symm hn
    _ ((restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
      (𝒜.regLocusSlice hIJ) (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g).mapsTo_boundary
        (𝓡∂ (𝒜.regLocusDim I - 1 + 1))) _
    (by
      rw [restrictAction_def]
      exact 𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB g) _).trans ?_
  let Z₁ : Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X)))) →o Set (𝒜.regLocusSlice hIJ) :=
    (Compacts.coeOrderHom _).comp
      ((⟨Compacts.map (𝒜.regZeroSetOverlapSliceMap hIJ)
          (𝒜.regZeroSetOverlapSliceMap hIJ).hom.continuous, Compacts.map_mono _ _⟩ :
          Compacts _ →o Compacts _).comp
        (Compacts.properPreimageOrderHom (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ)))
  have hL : 𝒜.deformationSliceZeroSupportHom hIJ hJB (K.map Subtype.val continuous_subtypeVal) =
      Z₁ K := (𝒜.coe_map_properPreimage_regZeroSetOverlapFootprint hIJ hJB K).symm
  have e3 := relativeConeKPresheafOfMap_app_eq_of_eq
    (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
      (𝒜.regLocusSlice hIJ) (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g).toContinuousMap
    ((restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
      (𝒜.regLocusSlice hIJ) (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g).mapsTo_boundary
        (𝓡∂ (𝒜.regLocusDim I - 1 + 1)))
    (by
      rw [restrictAction_def]
      exact 𝒜.preimage_regLocusAct_deformationSliceZeroSupportHom_subset hIJ hJB g)
    ((𝒜.regLocusDim I - 1 : ℕ) + 1 : ℤ) (ModuleCat.of k k) (Z₂ := Z₁) (Z₂' := Z₁)
    (𝒜.preimage_restrictAction_regZeroSetOverlapSliceMap_image_subset hIJ g)
    (K := op (K.map Subtype.val continuous_subtypeVal)) (K₂ := op K) hL hL
  have e4 := relativeConeKPresheafOfMap_app_eq_comp_pushforwardIsoOfHomeomorph
    (ModuleCat.of k k) ((𝒜.regLocusDim I - 1 : ℕ) + 1 : ℤ)
    (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
      (𝒜.regLocusSlice hIJ) (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g)
    ((restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
      (𝒜.regLocusSlice hIJ) (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g).mapsTo_boundary
        (𝓡∂ (𝒜.regLocusDim I - 1 + 1)))
    ((restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
      (𝒜.regLocusSlice hIJ) (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g).symm.mapsTo_boundary
        (𝓡∂ (𝒜.regLocusDim I - 1 + 1)))
    (𝒜.preimage_restrictAction_regZeroSetOverlapSliceMap_image_subset hIJ g K)
    (Z₂ := Z₁) (𝒜.preimage_restrictAction_regZeroSetOverlapSliceMap_image_subset hIJ g)
    (K₂ := op K) rfl
  rw [e3, e4]
  have key : ∀ {C : Type (w + 1)} [Category.{w} C] {X₀ X₁ X₂ P R Q X₃ X₄ X₅ : C} (r : P ⟶ R)
      (t : R ⟶ Q) (a : X₀ = X₁) (b : X₁ = X₂) (c : X₂ = P) (d : Q = X₃) (e : X₃ = X₄)
      (f : X₄ = X₅) (e₁ : X₀ = P) (e₂ : Q = X₅),
      eqToHom a ≫ (eqToHom b ≫ (eqToHom c ≫ r ≫ t ≫ eqToHom d) ≫ eqToHom e) ≫ eqToHom f =
        eqToHom e₁ ≫ r ≫ t ≫ eqToHom e₂ := by
    intro C _ X₀ X₁ X₂ P R Q X₃ X₄ X₅ r t a b c d e f e₁ e₂
    subst a b c d e f
    simp
  exact key _ _ _ _ _ _ _ _ _ _

/-- Under `regLocusSliceRelativeConeHomology_ihom_eq`, the action `ψ ↦ a_g ∘ ψ ∘ τ(g⁻¹)` of
`g ∈ Γ_J` on `Hom(o_I, H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k))`, where `a_g` is induced by the action
of `g` on `Y_IJ` and `τ` is the action on `o_I` through `Γ_J → Γ_I`, is
`regZeroSetOverlapSliceRelativeConeKAction` of `g`. -/
theorem whiskerLeft_ihomConjAction_comp_eqToHom_relativeCone {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α))
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : J) → Γ α) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice hIJ)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice hIJ)
    Functor.whiskerLeft ((KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓
        𝒜.footprintOpens J : Opens (TopCat.of X)).subtypeVal)).obj
          (𝒜.regLocusSliceRelativeConeHomology k hIJ hJB a))
        (ModuleCat.ihomConjAction
          (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
            (Finset.restrict₂MonoidHom Γ hIJ)) g) ≫
      eqToHom (𝒜.regLocusSliceRelativeConeHomology_ihom_eq k hIJ hJB ha hf) =
    eqToHom (𝒜.regLocusSliceRelativeConeHomology_ihom_eq k hIJ hJB ha hf) ≫
      𝒜.regZeroSetOverlapSliceRelativeConeKAction k hIJ hf g := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice hIJ)
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice hIJ)
  ext K : 2
  have hK := 𝒜.regZeroSetOverlapSliceRelativeConeKAction_app_comp k hIJ hf g K.unop
  simp only [eqToHom_map, eqToHom_trans, eqToHom_trans_assoc] at hK
  replace hK := (comp_eqToHom_iff _ _ _).1 hK
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, Functor.whiskerLeft_app,
    ModuleCat.ihomConjAction_app]
  rw [hK]
  have hn := 𝒜.natCast_eq_regLocusDim_sub_one_add_one ha
    (halfSpaceFunctionalOrZero_ne_zero_iff.1 hf)
  have E1 : (relativeConeKPresheafOf (ModuleCat.of k k)
      (Set.range (𝒜.regLocusSliceBoundaryAtlasInclusion hIJ))
      (𝒜.deformationSliceZeroSupportHom hIJ hJB) a).obj
        (op (K.unop.map Subtype.val continuous_subtypeVal)) =
      (relativeConeKPresheafOf (ModuleCat.of k k)
        ((𝓡∂ (𝒜.regLocusDim I - 1 + 1)).boundary (𝒜.regLocusSlice hIJ))
        (Compacts.coeOrderHom (TopCat.of (𝒜.regLocusSlice hIJ)))
        ((𝒜.regLocusDim I - 1 : ℕ) + 1 : ℤ)).obj
        (op ((Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ) K.unop).map
          (𝒜.regZeroSetOverlapSliceMap hIJ) (𝒜.regZeroSetOverlapSliceMap hIJ).hom.continuous)) := by
    rw [𝒜.boundary_regLocusSlice_eq_range_regLocusSliceBoundaryAtlasInclusion hIJ hf, ← hn]
    exact relativeConeKPresheafOf_obj_eq_of_eq _ _
      (𝒜.coe_map_properPreimage_regZeroSetOverlapFootprint hIJ hJB K.unop)
  have hP := (congrArg (fun C ↦ HomologicalComplex.homology C 0) E1).trans
    (congrArg (fun F ↦ F.obj (op ((Compacts.properPreimage
      (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ) K.unop).map
        (𝒜.regZeroSetOverlapSliceMap hIJ) (𝒜.regZeroSetOverlapSliceMap hIJ).hom.continuous)))
      (relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k)
        (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1)
          (𝒜.regLocusSlice hIJ)))).symm
  have huv : (((KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X)).subtypeVal)).obj
        (𝒜.regLocusSliceRelativeConeHomology k hIJ hJB a)).obj K).map
          (X := SingleObj.star _) (Y := SingleObj.star _) g =
      eqToHom hP ≫ (eqToHom (congrArg (fun F ↦ F.obj (op ((Compacts.properPreimage
      (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ) K.unop).map
        (𝒜.regZeroSetOverlapSliceMap hIJ) (𝒜.regZeroSetOverlapSliceMap hIJ).hom.continuous)))
      (relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k)
        (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1)
          (𝒜.regLocusSlice hIJ)))) ≫
        homologyMap ((relativeConeKPresheafOf (ModuleCat.of k k)
          ((𝓡∂ (𝒜.regLocusDim I - 1 + 1)).boundary (𝒜.regLocusSlice hIJ))
          (Compacts.coeOrderHom (TopCat.of (𝒜.regLocusSlice hIJ)))
          ((𝒜.regLocusDim I - 1 : ℕ) + 1 : ℤ)).map
        (homOfLE (𝒜.preimage_restrictAction_regZeroSetOverlapSliceMap_image_subset hIJ g
          K.unop)).op) 0 ≫
        homologyMap ((relativeConeKPresheafOfPushforwardIsoOfHomeomorph (ModuleCat.of k k)
          ((𝒜.regLocusDim I - 1 : ℕ) + 1 : ℤ)
          (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
            (𝒜.regLocusSlice hIJ) (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g)
          ((restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
            (𝒜.regLocusSlice hIJ) (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g).mapsTo_boundary
              (𝓡∂ (𝒜.regLocusDim I - 1 + 1)))
          ((restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
            (𝒜.regLocusSlice hIJ) (𝒜.mapsTo_regLocusAct_regLocusSlice hIJ) g).symm.mapsTo_boundary
              (𝓡∂ (𝒜.regLocusDim I - 1 + 1)))).hom.app
        (op ((Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ) K.unop).map
          (𝒜.regZeroSetOverlapSliceMap hIJ)
            (𝒜.regZeroSetOverlapSliceMap hIJ).hom.continuous))) 0 ≫
        eqToHom (congrArg (fun F ↦ F.obj (op ((Compacts.properPreimage
      (𝒜.isProperMap_regZeroSetOverlapFootprint hIJ) K.unop).map
        (𝒜.regZeroSetOverlapSliceMap hIJ) (𝒜.regZeroSetOverlapSliceMap hIJ).hom.continuous)))
      (relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k)
        (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1)
          (𝒜.regLocusSlice hIJ)))).symm) ≫ eqToHom hP.symm := by
    -- By the definition of `KPresheaf.pullback`, the left side is the action on the value of
    -- `regLocusSliceRelativeConeHomology` at the image of `K`; a rewrite with
    -- `KPresheaf.pullback_obj_obj` would not be type-correct, as the right side depends on it.
    refine (𝒜.regLocusSliceRelativeConeHomology_obj_map k hIJ hJB a
      (op (K.unop.map Subtype.val continuous_subtypeVal)) g).trans ?_
    rw [𝒜.relativeConeKPresheafOfMap_regLocusSlice_app_eq k hIJ hJB ha hf g K.unop E1 E1.symm,
      Functor.map_comp, Functor.map_comp, Functor.map_comp]
    have key : ∀ (F : HomologicalComplex (ModuleCat.{w} k) (ComplexShape.up ℤ) ⥤ ModuleCat.{w} k)
        {X₀ P R Q X₁ : HomologicalComplex (ModuleCat.{w} k) (ComplexShape.up ℤ)}
        {Y₀ Y₁ : ModuleCat.{w} k} (r : P ⟶ R) (t : R ⟶ Q)
        (x : X₀ = P) (y : Q = X₁) (a : F.obj X₀ = Y₀)
        (b : Y₀ = F.obj P) (c : F.obj Q = Y₁) (d : Y₁ = F.obj X₁),
        F.map (eqToHom x) ≫ F.map r ≫ F.map t ≫ F.map (eqToHom y) =
          eqToHom a ≫ (eqToHom b ≫ F.map r ≫ F.map t ≫ eqToHom c) ≫ eqToHom d := by
      intro F X₀ P R Q X₁ Y₀ Y₁ r t x y a b c d
      subst x y a c
      simp
    exact key (HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)
      _ _ _ _ _ _ _ _
  have key : ∀ (P₁ P₂ : ModuleCat.{w} k) (hP : P₁ = P₂) (u : P₁ ⟶ P₁) (v : P₂ ⟶ P₂),
      u = eqToHom hP ≫ v ≫ eqToHom hP.symm → ∀ {Q : ModuleCat.{w} k}
      (p p' : (𝕆ₑ[k, E] I).obj P₁ = Q) (q₁ : Q = (𝕆ₑ[k, E] I).obj P₂)
      (q₂ : (𝕆ₑ[k, E] I).obj P₂ = Q),
      ((𝕆ₑ[k, E] I).map u ≫ (pre (ModuleCat.ofHom
          ((((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
            (Finset.restrict₂MonoidHom Γ hIJ)) g⁻¹))).app P₁) ≫ eqToHom (Y := Q) p =
        eqToHom p' ≫ (eqToHom q₁ ≫ (𝕆ₑ[k, E] I).map v ≫ (pre (ModuleCat.ofHom
          ((((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
            (Finset.restrict₂MonoidHom Γ hIJ)) g⁻¹))).app P₂) ≫ eqToHom q₂ := by
    rintro P₁ _ rfl u v rfl Q p p' q₁ q₂
    simp
  exact key _ _ hP _ _ huv _ _ _ _

/-- **The invariant twisted `H⁰` of the relative cone of the slice as the virtual orientation
sheaf, in positive dimension.** Let `I ⊆ J ⊆ B`, `W = V_I ⊓ V_J` and `a = d + dim E_I` with
`halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`. The K-presheaf on `W` of the `Γ_J`-invariants
`(H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨)^(Γ_J)`, the pullback to `W` along the inclusion of
the limit of `regLocusSliceTwistedRelativeConeHomology`, is isomorphic to the K-presheaf of the
restriction to `W` of the virtual orientation sheaf `virtualOrientationSheaf 𝒜 k`.

It is `CategoryTheory.Functor.limTensorDualIsoFixedSubfunctor`, then the identification
`regLocusSliceRelativeConeHomology_ihom_eq` of the fixed elements, then the inverse of
`regZeroSetOverlapSliceRelativeConeInvariantKIso`. On sections it is described by
`regLocusSliceTwistedRelativeConeHomologyLimIso_hom_app_apply`. -/
noncomputable def regLocusSliceTwistedRelativeConeHomologyLimIso {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α))
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    (KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj
        (𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a ⋙ lim) ≅
      Presheaf.toKPresheaf ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationSheaf k)).obj :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
  letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice hIJ)
  haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice hIJ)
  ((KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj
      (𝒜.regLocusSliceRelativeConeHomology k hIJ hJB a)).limTensorDualIsoFixedSubfunctor
        (σ := ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ hIJ)) (e := Iso.refl _)
        (Representation.dualOrientationLine_map_mapHom_comm k _ _) ≪≫
    Functor.fixedSubfunctorIso
      (eqToIso (𝒜.regLocusSliceRelativeConeHomology_ihom_eq k hIJ hJB ha hf))
      (𝒜.whiskerLeft_ihomConjAction_comp_eqToHom_relativeCone k hIJ hJB ha hf) ≪≫
    (𝒜.regZeroSetOverlapSliceRelativeConeInvariantKIso k hIJ hf).symm

theorem regLocusSliceTwistedRelativeConeHomologyLimIso_def {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α))
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regLocusSliceTwistedRelativeConeHomologyLimIso k hIJ hJB ha hf =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
      letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
        (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)
        (𝒜.regLocusSlice hIJ)
      haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (𝒜.regLocusSlice hIJ)
      ((KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
            Opens (TopCat.of X)).subtypeVal)).obj
          (𝒜.regLocusSliceRelativeConeHomology k hIJ hJB a)).limTensorDualIsoFixedSubfunctor
            (σ := ((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
              (Finset.restrict₂MonoidHom Γ hIJ)) (e := Iso.refl _)
            (Representation.dualOrientationLine_map_mapHom_comm k _ _) ≪≫
        Functor.fixedSubfunctorIso
          (eqToIso (𝒜.regLocusSliceRelativeConeHomology_ihom_eq k hIJ hJB ha hf))
          (𝒜.whiskerLeft_ihomConjAction_comp_eqToHom_relativeCone k hIJ hJB ha hf) ≪≫
        (𝒜.regZeroSetOverlapSliceRelativeConeInvariantKIso k hIJ hf).symm :=
  (rfl)

/-- **`regLocusSliceTwistedRelativeConeHomologyLimIso` on sections.** An invariant `x`, with image
`∑ mᵢ ⊗ λᵢ` in `H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨`, goes to the section over `K` whose
image under `regZeroSetOverlapSliceRelativeConeInvariantKIso` is the homomorphism
`v ↦ ∑ λᵢ(v) • mᵢ` from `o_I` (Mathlib's `dualTensorHom`), read through
`regLocusSliceRelativeConeHomology_ihom_eq`. Together with
`coe_regZeroSetOverlapSliceRelativeConeInvariantKIso_hom_app_kGerm_apply`, this computes the
isomorphism on germs of sections. -/
theorem regLocusSliceTwistedRelativeConeHomologyLimIso_hom_app_apply
    {a : ℕ} (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α))
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (K : (Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X)))))ᵒᵖ)
    (x : ((KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj
        (𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a ⋙ lim)).obj K) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice hIJ)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice hIJ)
    ((𝒜.regZeroSetOverlapSliceRelativeConeInvariantKIso k hIJ hf).hom.app K
        ((𝒜.regLocusSliceTwistedRelativeConeHomologyLimIso k hIJ hJB ha hf).hom.app K x)).val =
      (eqToHom (Functor.congr_obj
          (𝒜.regLocusSliceRelativeConeHomology_ihom_eq k hIJ hJB ha hf) K)).hom
        (ModuleCat.ofHom (dualTensorHom k (k ⊗[ℤ] orientationModule ((α : I) → E α)) _
          (TensorProduct.comm _ _ _ (limit.π (((KPresheaf.pullback (TopCat.ofHom
            (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).subtypeVal)).obj
              (𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a)).obj K)
                (SingleObj.star _) x)))) := by
  rw [regLocusSliceTwistedRelativeConeHomologyLimIso_def, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, NatTrans.comp_app]
  -- `rw` cannot rewrite inside the composite: abstracting it gives an ill-typed motive, since the
  -- twist hypothesis types `Iso.refl _` only up to unfolding `partialVirtualCoefficients`.
  erw [ModuleCat.comp_apply, ModuleCat.comp_apply, Iso.inv_hom_id_app_apply,
    Functor.coe_fixedSubfunctorIso_hom_app_apply]
  rw [eqToIso.hom, eqToHom_app]
  congr 1
  refine ModuleCat.hom_ext ?_
  erw [Functor.limTensorDualIsoFixedSubfunctor_hom_app_apply, Iso.refl_hom, ModuleCat.hom_id,
    LinearMap.lTensor_id]
  -- The sides differ only by `LinearMap.id_apply` at the same ill-typed position.
  rfl

/-- **The invariant twisted `H⁰` of the relative cone of the slice as the virtual orientation
sheaf, in every degree.** Let `I ⊆ J ⊆ B`, `W = V_I ⊓ V_J` and `a = d + dim E_I` a natural
number. The K-presheaf on `W` of the `Γ_J`-invariants
`(H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨)^(Γ_J)`, the pullback to `W` along the inclusion of
the limit of `regLocusSliceTwistedRelativeConeHomology`, is isomorphic to the K-presheaf of the
restriction to `W` of `virtualOrientationSheaf 𝒜 k`.

Since `regLocusDim I = a`, the cases `a = 0` and `a > 0` are those where
`halfSpaceFunctionalOrZero (regLocusDim I)` vanishes or not. For `a = 0` the isomorphism is
`regLocusSliceTwistedRelativeConeHomologyZeroLimIso`
(`regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso_zero`), and for `a > 0` it is
`regLocusSliceTwistedRelativeConeHomologyLimIso`
(`regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso_eq`). On sections it is described
by `regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso_zero_hom_app_apply` and
`regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso_hom_app_apply`. -/
noncomputable def regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α)) :
    (KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj
        (𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a ⋙ lim) ≅
      Presheaf.toKPresheaf ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationSheaf k)).obj :=
  match a, ha with
  | 0, ha => 𝒜.regLocusSliceTwistedRelativeConeHomologyZeroLimIso k hIJ hJB
    (𝒜.regLocusDim_eq_of_natCast_eq ha)
  | a + 1, ha => 𝒜.regLocusSliceTwistedRelativeConeHomologyLimIso k hIJ hJB ha (by
      rw [𝒜.regLocusDim_eq_of_natCast_eq ha]
      exact halfSpaceFunctionalOrZero_succ_ne_zero a)

/-- In degree `0`, `regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso` is
`regLocusSliceTwistedRelativeConeHomologyZeroLimIso`. -/
theorem regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso_zero
    (ha : ((0 : ℕ) : ℤ) = d + Module.finrank ℝ ((α : I) → E α)) (h0 : 𝒜.regLocusDim I = 0) :
    𝒜.regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso k hIJ hJB ha =
      𝒜.regLocusSliceTwistedRelativeConeHomologyZeroLimIso k hIJ hJB h0 :=
  (rfl)

/-- When `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, that is in positive degree,
`regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso` is
`regLocusSliceTwistedRelativeConeHomologyLimIso`. -/
theorem regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso_eq {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α))
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso k hIJ hJB ha =
      𝒜.regLocusSliceTwistedRelativeConeHomologyLimIso k hIJ hJB ha hf := by
  cases a with
  | zero =>
    rw [𝒜.regLocusDim_eq_of_natCast_eq ha, halfSpaceFunctionalOrZero_zero] at hf
    exact absurd rfl hf
  | succ a => rfl

/-- **`regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso` on sections, in positive
degree.** For `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, an invariant `x`, with image
`∑ mᵢ ⊗ λᵢ` in `H⁰(cone(∂Y_IJ ⊆ Y_IJ) along L_K; k) ⊗ o_I^∨`, goes to the section over `K` whose
image under `regZeroSetOverlapSliceRelativeConeInvariantKIso` is `v ↦ ∑ λᵢ(v) • mᵢ`, read through
`regLocusSliceRelativeConeHomology_ihom_eq`. -/
theorem regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso_hom_app_apply {a : ℕ}
    (ha : (a : ℤ) = d + Module.finrank ℝ ((α : I) → E α))
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (K : (Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X)))))ᵒᵖ)
    (x : ((KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj
        (𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a ⋙ lim)).obj K) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice hIJ)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice hIJ)
    ((𝒜.regZeroSetOverlapSliceRelativeConeInvariantKIso k hIJ hf).hom.app K
        ((𝒜.regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso k hIJ hJB ha).hom.app K
          x)).val =
      (eqToHom (Functor.congr_obj
          (𝒜.regLocusSliceRelativeConeHomology_ihom_eq k hIJ hJB ha hf) K)).hom
        (ModuleCat.ofHom (dualTensorHom k (k ⊗[ℤ] orientationModule ((α : I) → E α)) _
          (TensorProduct.comm _ _ _ (limit.π (((KPresheaf.pullback (TopCat.ofHom
            (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).subtypeVal)).obj
              (𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB a)).obj K)
                (SingleObj.star _) x)))) := by
  rw [regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso_eq _ _ _ _ _ hf]
  exact 𝒜.regLocusSliceTwistedRelativeConeHomologyLimIso_hom_app_apply k hIJ hJB ha hf K x

/-- **`regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso` on sections, in degree
`0`.** It is `regLocusSliceTwistedRelativeConeHomologyZeroLimIso`, which
`regLocusSliceTwistedRelativeConeHomologyZeroLimIso_hom_app_apply` describes. -/
theorem regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso_zero_hom_app_apply
    (ha : ((0 : ℕ) : ℤ) = d + Module.finrank ℝ ((α : I) → E α)) (h0 : 𝒜.regLocusDim I = 0)
    (K : (Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X)))))ᵒᵖ)
    (x : ((KPresheaf.pullback (TopCat.ofHom (𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).subtypeVal)).obj
        (𝒜.regLocusSliceTwistedRelativeConeHomology k hIJ hJB 0 ⋙ lim)).obj K) :
    (𝒜.regLocusSliceTwistedRelativeConeHomologyVirtualOrientationIso k hIJ hJB ha).hom.app K x =
      (Presheaf.toKPresheafFunctor.map ((sheafToPresheaf _ _).map
        ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)).sheafRestrict.map
          (𝒜.virtualOrientationRelBoundaryι k)))).app K
        ((𝒜.regLocusSliceTwistedLocalHomologyZeroLimIso k hIJ hJB h0).hom.app K
          (lim.map ((𝒜.regLocusSliceTwistedRelativeConeLocalHomologyIso k hIJ hJB h0).hom.app
            (op (K.unop.map Subtype.val continuous_subtypeVal))) x)) :=
  𝒜.regLocusSliceTwistedRelativeConeHomologyZeroLimIso_hom_app_apply k hIJ hJB h0 K x

end TauCeti.ImplicitAtlasWithBoundary

end
