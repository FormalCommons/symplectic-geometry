/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceKSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf.Equivariant
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Slice.Footprint
import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.PullbackKSheaf

/-!
# The K-sheaf of `𝓞_IJ` as a twisted pullback of `H⁰` of the relative cone of `∂Y_IJ ⊆ Y_IJ`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J`, with `a = regLocusDim I > 0`. Notation as
in `PartialComplex/OverlapSliceKSheaf.lean`: `L` is the set of zeros above `V_I ∩ V_J`,
`Y_IJ = regLocusSlice h` the slice of `X_J^reg` over `X_I^reg`,
`c = regZeroSetOverlapSliceMap h : L → Y_IJ` the inclusion,
`𝓞_IJ = regZeroSetOverlapSliceOrientationSheaf k h` and `o = k ⊗ o(E_I)`. As `a > 0`, the slice
`Y_IJ` is charted on the half-space of `f = halfSpaceFunctionalOrZero a`, so it is read as an
`a`-manifold with boundary in `EuclideanHalfSpace (a - 1 + 1)`
(`ContinuousLinearMap.euclideanHalfSpaceChartedSpace`). Its orientation sheaf is then the sheaf of
`H⁰` of the relative cone of `∂Y_IJ ⊆ Y_IJ` (`SymplecticGeometry.orientationSheafRelativeConeIso`).

This file reads `𝓞_IJ` itself as a K-sheaf on `L` through that cone: its value on a compact
`L' ⊆ L` is `Hom(o, H⁰(cone(∂Y_IJ ⊆ Y_IJ) along c(L'); k))`, naturally in `L'` and compatibly with
the actions of `Γ_J`. It is the counterpart, with the absolute orientation sheaf and the cone in
place of the relative orientation sheaf, of
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceRelBoundaryKSheafIso`, and is built in the
same way as `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceKSheafIso`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.boundary_regLocusSlice_eq_range_regLocusSliceBoundaryAtlasInclusion`:
  the boundary of `Y_IJ`, read in `EuclideanHalfSpace (a - 1 + 1)`, is the range of the inclusion
  `regLocusSliceBoundaryAtlasInclusion h` of the slice of the boundary atlas, the set along which
  `regLocusSliceRelativeConeHomology` (`PartialComplex/ConeSliceTwist.lean`) takes its cones.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceRelativeConeKSheafIso k h hf`: the
  isomorphism from the K-sheaf (`TopCat.sheafEquivKSheaf`) of `𝓞_IJ` to the twist `Hom(o, c^* -)`
  (`TopCat.KSheaf.compose` of `ihom o` and `TopCat.KSheaf.pullback` along `c`) of
  `relativeConeHomologyZeroKSheaf (ModuleCat.of k k)` of `Y_IJ` at `N = ∂Y_IJ`. It is the K-sheaf
  of the twisted pullback along `c` of `orientationSheafRelativeConeIso`, read through
  `TopCat.KSheaf.sheafComposePullbackIso` and the counit of `TopCat.sheafEquivKSheaf`.
* `regZeroSetOverlapSliceRelativeConeKSheafIso_hom_app_kGerm`, in the same namespace: the
  isomorphism on germs.
* `kPushforwardAction_app_comp_regZeroSetOverlapSliceRelativeConeKSheafIso_hom_app`, in the same
  namespace: the isomorphism is `Γ_J`-equivariant on germs along `φ⁻¹(K)`,
  `φ = regZeroSetOverlapFootprint h`. On the cone side `g` acts by the map on `H⁰` that the action
  of `g` on `Y_IJ` induces (`SymplecticGeometry.relativeConeKPresheafOfPushforwardIsoOfHomeomorph`,
  made of `SymplecticGeometry.relativeConeKPresheafOfMap`), composed with `ψ ↦ a ∘ ψ ∘ τ(g⁻¹)` as
  in `kPushforwardAction_app_comp_regZeroSetOverlapSliceRelBoundaryKSheafIso_hom_app`. It follows
  from `SymplecticGeometry.EquivariantStructure.twist_pullback_kPushforwardAction_app_comp_of_iso`,
  the equivariance of `orientationSheafRelativeConeIso`
  (`SymplecticGeometry.isHom_orientationSheafRelativeConeIso_hom`) and the action on the cone sheaf
  on components at compact sets
  (`SymplecticGeometry.relativeConeHomologyZeroSheafBoundaryEquivariantStructure_iso_hom_app_kRestrict`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Lemma A.1.8
  (the equivalence of sheaves with K-sheaves), Lemma A.6.4 (the relative cone) and Section 4.3
  (the local computation of the partial virtual complexes), as context.
-/

public section

open CategoryTheory Opposite TopCat TopologicalSpace SymplecticGeometry Set
open scoped TensorProduct Manifold

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- **The boundary of the slice is the range of the slice of the boundary atlas.** For `I ⊆ J`
with `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, the boundary of the slice
`Y_IJ = regLocusSlice h`, charted by `isNormalCoordinate_regLocusSlice` and read in
`EuclideanHalfSpace (regLocusDim I - 1 + 1)` (`ContinuousLinearMap.euclideanHalfSpaceChartedSpace`),
is the range of the inclusion `regLocusSliceBoundaryAtlasInclusion h` of the slice of the boundary
atlas. -/
theorem boundary_regLocusSlice_eq_range_regLocusSliceBoundaryAtlasInclusion {I J : Finset A}
    (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
    (𝓡∂ (𝒜.regLocusDim I - 1 + 1)).boundary (𝒜.regLocusSlice h) =
      range (𝒜.regLocusSliceBoundaryAtlasInclusion h) := by
  let := 𝒜.regLocusChartedSpace J
  rw [ContinuousLinearMap.boundary_euclideanHalfSpaceChartedSpace]
  -- The charts of `Y_IJ` come from a normal coordinate for the models
  -- `modelWithCornersHalfSpaceOrSelf`, those of `regLocusSliceBoundaryHomeomorph` from one for the
  -- half-space models, which are equal to them but not by definition; so both models are
  -- generalized and then identified.
  have key : ∀ {I₁ : ModelWithCorners ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))
      (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))}
      {J₁ : ModelWithCorners ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))))
      (HalfSpaceOrSelf.{w} (𝒜.regLocusDim J))}
      (p : IsNormalCoordinate J₁ I₁ (fun y : 𝒜.regLocus J ↦ kuranishiSdiff 𝒜.kuranishi I J y)
        (𝒜.regLocusSlice h)),
      (halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf = I₁ →
      (halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners
        (𝒜.halfSpaceFunctionalOrZero_regLocusDim_ne_zero_of_subset h hf) = J₁ →
      (letI := p.chartedSpace;
        ((halfSpaceFunctionalOrZero (𝒜.regLocusDim I)).halfSpaceModelWithCorners hf).boundary
          (𝒜.regLocusSlice h)) = range (𝒜.regLocusSliceBoundaryAtlasInclusion h) := by
    rintro I₁ J₁ p rfl rfl
    let := p.chartedSpace
    refine Subset.antisymm (fun x hx ↦ ⟨𝒜.regLocusSliceBoundaryHomeomorph h hf ⟨x, hx⟩, ?_⟩) ?_
    · exact
        (𝒜.regLocusSliceBoundaryAtlasInclusion_regLocusSliceBoundaryHomeomorph_apply h hf ⟨x, hx⟩)
    · rintro _ ⟨y, rfl⟩
      obtain ⟨x, rfl⟩ := (𝒜.regLocusSliceBoundaryHomeomorph h hf).surjective y
      rw [𝒜.regLocusSliceBoundaryAtlasInclusion_regLocusSliceBoundaryHomeomorph_apply h hf x]
      exact x.property
  exact key (𝒜.isNormalCoordinate_regLocusSlice h)
    (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf)
    (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero _)

variable (k : Type w) [CommRing k]

/-- For `I ⊆ J` with `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, the model
`modelWithCornersHalfSpaceOrSelf (regLocusDim I)` of the slice `Y_IJ = regLocusSlice h` gives it
the interior that it has when read in `EuclideanHalfSpace (regLocusDim I - 1 + 1)`
(`ContinuousLinearMap.interiorOpens_euclideanHalfSpaceChartedSpace`): the hypothesis of
`SymplecticGeometry.orientationSheafRelativeConeIso` for `Y_IJ`. -/
theorem interiorOpens_regLocusSlice_eq_interiorOpens_euclideanHalfSpace {I J : Finset A}
    (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
    (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).interiorOpens (𝒜.regLocusSlice h) =
      (𝓡∂ (𝒜.regLocusDim I - 1 + 1)).interiorOpens (𝒜.regLocusSlice h) := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
  exact (congrArg (fun I' : ModelWithCorners ℝ
      (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        ↦ I'.interiorOpens (𝒜.regLocusSlice h))
    (halfSpaceModelWithCorners_halfSpaceFunctionalOrZero hf)).symm.trans
    (ContinuousLinearMap.interiorOpens_euclideanHalfSpaceChartedSpace hf _ _).symm

/-- **The K-sheaf of `𝓞_IJ` as a twisted pullback of `H⁰` of the relative cone of
`∂Y_IJ ⊆ Y_IJ`**, for `I ⊆ J` with `f = halfSpaceFunctionalOrZero (regLocusDim I)` nonzero. Read
the slice `Y_IJ = regLocusSlice h` in `EuclideanHalfSpace (regLocusDim I - 1 + 1)`
(`ContinuousLinearMap.euclideanHalfSpaceChartedSpace`). With
`c = regZeroSetOverlapSliceMap h : L → Y_IJ` and `o = k ⊗ o(E_I)`, this is the isomorphism of
K-sheaves on `L` from the K-sheaf (`TopCat.sheafEquivKSheaf`) of
`𝓞_IJ = regZeroSetOverlapSliceOrientationSheaf k h` to the K-sheaf `L' ↦ Hom(o, R(c(L')))`, where
`R` is the K-sheaf `relativeConeHomologyZeroKSheaf (ModuleCat.of k k)` of `Y_IJ` at the tame
boundary subset `N = ∂Y_IJ`: its value on a compact `K ⊆ Y_IJ` is `H⁰` of the mapping cone of
`C_(a - •)(∂Y_IJ, ∂Y_IJ ∖ K; k) ⟶ C_(a - •)(Y_IJ, Y_IJ ∖ K; k)`, `a = regLocusDim I`.

It is the K-sheaf of the twist of the pullback along `c` of
`SymplecticGeometry.orientationSheafRelativeConeIso` for `Y_IJ`, followed by
`TopCat.KSheaf.sheafComposePullbackIso` for the twisted pullback along the injective `c`
(`injective_regZeroSetOverlapSliceMap`), and by the counit of `TopCat.sheafEquivKSheaf`. On germs
it is described by `regZeroSetOverlapSliceRelativeConeKSheafIso_hom_app_kGerm`. -/
noncomputable def regZeroSetOverlapSliceRelativeConeKSheafIso {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    (sheafEquivKSheaf (ModuleCat.{w} k) _).functor.obj
        (𝒜.regZeroSetOverlapSliceOrientationSheaf k h) ≅
      (KSheaf.compose 𝕆ₑ[k, E] I).obj
        ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
            (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
          (relativeConeHomologyZeroKSheaf (ModuleCat.of k k)
            (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1) (𝒜.regLocusSlice h)))) :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
  haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  (sheafEquivKSheaf (ModuleCat.{w} k) _).functor.mapIso
      ((sheafCompose _ 𝕆ₑ[k, E] I).mapIso
          ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).mapIso
              (orientationSheafRelativeConeIso k
                  (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)
                  (𝒜.interiorOpens_regLocusSlice_eq_interiorOpens_euclideanHalfSpace h hf) ≪≫
                eqToIso (relativeConeHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj _ _))) ≪≫
        KSheaf.sheafComposePullbackIso _ (𝒜.injective_regZeroSetOverlapSliceMap h) _) ≪≫
    (sheafEquivKSheaf (ModuleCat.{w} k) _).counitIso.app _

theorem regZeroSetOverlapSliceRelativeConeKSheafIso_def {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regZeroSetOverlapSliceRelativeConeKSheafIso k h hf =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
        (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
      haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (𝒜.regLocusSlice h)
      (sheafEquivKSheaf (ModuleCat.{w} k) _).functor.mapIso
          ((sheafCompose _ 𝕆ₑ[k, E] I).mapIso
              ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).mapIso
                  (orientationSheafRelativeConeIso k
                      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)
                      (𝒜.interiorOpens_regLocusSlice_eq_interiorOpens_euclideanHalfSpace h hf) ≪≫
                    eqToIso (relativeConeHomologyZeroSheaf_eq_sheafEquivKSheaf_inverse_obj _ _))) ≪≫
            KSheaf.sheafComposePullbackIso _ (𝒜.injective_regZeroSetOverlapSliceMap h) _) ≪≫
        (sheafEquivKSheaf (ModuleCat.{w} k) _).counitIso.app _ :=
  (rfl)

/-- **`regZeroSetOverlapSliceRelativeConeKSheafIso` on germs**, for `I ⊆ J` with
`halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`. Let `V` be an open of `Y_IJ` and `L'` a compact
subset of `c⁻¹(V)`, `c = regZeroSetOverlapSliceMap h`. Take a section over `V` of the orientation
sheaf `orientationSheaf` of `Y_IJ`, pull it back to `c⁻¹(V)` by the unit of the adjunction and
apply `Hom(o, -)`, `o = k ⊗ o(E_I)`: this is a section of `𝓞_IJ` over `c⁻¹(V)`. Its germ along
`L'`, sent by the isomorphism to `Hom(o, H⁰(cone(∂Y_IJ ⊆ Y_IJ) along c(L'); k))` (through
`TopCat.KSheaf.compose_obj_obj_obj`), is `Hom(o, -)` applied to the component on `c(L')` of the
section, read as a section of the cohomology sheaf of the relative cone by
`SymplecticGeometry.orientationSheafRelativeConeIso`, and then as a value of the pulled-back
K-sheaf on `L'` (`TopCat.KSheaf.pullback_obj_obj_obj`). -/
theorem regZeroSetOverlapSliceRelativeConeKSheafIso_hom_app_kGerm {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (V : Opens (TopCat.of (𝒜.regLocusSlice h)))
    (L' : Compacts (TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
      (𝒜.footprintInter J I))))
    (hL : (L' : Set (TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
      (𝒜.footprintInter J I)))) ⊆ (Opens.map (𝒜.regZeroSetOverlapSliceMap h)).obj V) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    (𝕆ₑ[k, E] I).map
        ((Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetOverlapSliceMap h)
          (orientationSheaf k (𝒜.regLocusSlice h)
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))).app (op V)) ≫
      Presheaf.kGerm (𝒜.regZeroSetOverlapSliceOrientationSheaf k h).presheaf L'
        ((Opens.map (𝒜.regZeroSetOverlapSliceMap h)).obj V) hL ≫
      (𝒜.regZeroSetOverlapSliceRelativeConeKSheafIso k h hf).hom.hom.app (op L') ≫
      eqToHom (KSheaf.compose_obj_obj_obj _ _ (op L')) =
    (𝕆ₑ[k, E] I).map
      ((orientationSheafRelativeConeIso k
          (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf)
          (𝒜.interiorOpens_regLocusSlice_eq_interiorOpens_euclideanHalfSpace h hf)).hom.hom.app
          (op V) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op V))
          (relativeConeHomologyZeroSheaf_presheaf (ModuleCat.of k k)
            (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1) (𝒜.regLocusSlice h)))) ≫
        (relativeConeHomologyZeroKSheaf (ModuleCat.of k k)
            (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1)
              (𝒜.regLocusSlice h))).obj.kRestrict V
          (L'.map _ (𝒜.regZeroSetOverlapSliceMap h).hom.continuous)
          (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL) ≫
        eqToHom (KSheaf.pullback_obj_obj_obj
          (𝒜.injective_regZeroSetOverlapSliceMap h) _ L').symm) := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  rw [regZeroSetOverlapSliceRelativeConeKSheafIso_def, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom]
  refine (whisker_eq _
    (kGerm_sheafEquivKSheaf_functor_map_comp_counitIso_hom_app_assoc (C := ModuleCat.{w} k) _ L' _
      hL _)).trans ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  rw [sheafCompose_map_hom, Functor.whiskerRight_app]
  erw [Category.assoc, ← Functor.map_comp_assoc, ← Sheaf.pullbackPushforwardUnit_naturality_app,
    Functor.map_comp, Category.assoc, eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp,
    KSheaf.sheafComposePullbackIso_hom_hom_app_kRestrict, ← Functor.map_comp]
  congr 1
  rw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc, eqToIso.hom,
    TopCat.Sheaf.eqToHom_hom_app, eqToHom_trans_assoc]

end TauCeti.ImplicitAtlasWithBoundary

end
