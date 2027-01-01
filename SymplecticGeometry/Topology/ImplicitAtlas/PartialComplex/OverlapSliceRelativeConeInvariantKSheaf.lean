/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceRelativeConeKSheaf

/-!
# Sections over compact sets of `V_I ∩ V_J` of the virtual orientation sheaf, through the cone

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J`, with `a = regLocusDim I > 0`. Notation as
in `PartialComplex/OverlapSliceKSheaf.lean`: `W = V_I ⊓ V_J`, `L` the zeros above it,
`φ = regZeroSetOverlapFootprint h : L → W` the proper footprint map, whose fibres are the orbits of
`Γ_J`, `Y_IJ = regLocusSlice h`, read as a manifold with boundary in
`EuclideanHalfSpace (a - 1 + 1)`, `c = regZeroSetOverlapSliceMap h : L → Y_IJ` the inclusion,
`𝓞_IJ = regZeroSetOverlapSliceOrientationSheaf k h` and `o = k ⊗ o(E_I)`.

This file computes the sections over a compact `K ⊆ W` of the restriction to `W` of the virtual
orientation sheaf `virtualOrientationSheaf 𝒜 k`, naturally in `K`: they are the elements of
`Hom(o, H⁰(cone(∂Y_IJ ⊆ Y_IJ) along c(φ⁻¹ K); k))` that `Γ_J` fixes, where `g ∈ Γ_J` acts by
`ψ ↦ β ∘ ψ ∘ τ(g⁻¹)`, `β` the map on `H⁰` of the cone that the action of `g` on `Y_IJ` induces
and `τ` the action on `o` through `Γ_J → Γ_I`. The compact `c(φ⁻¹ K)` is the support `L_K` of
the slice (`coe_map_properPreimage_regZeroSetOverlapFootprint`).

It is the counterpart for the absolute sheaf of
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceRelBoundaryInvariantKIso`, and is built
as `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceInvariantKIso` is, with the K-sheaf
isomorphism `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceRelativeConeKSheafIso` of
`PartialComplex/OverlapSliceRelativeConeKSheaf.lean` in place of
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceKSheafIso`, and without the step through
`virtualOrientationRelBoundaryι`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceRelativeConeKAction`: the action of
  `g ∈ Γ_J` on the K-presheaf `K ↦ Hom(o, H⁰(cone(∂Y_IJ ⊆ Y_IJ) along c(φ⁻¹ K); k))` on `W`,
  conjugate to `SymplecticGeometry.EquivariantStructure.kPushforwardAction`, with `…_one`,
  `…_mul` and `…_app_comp`, its value `ψ ↦ β ∘ ψ ∘ τ(g⁻¹)`.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceRelativeConeInvariantKIso`: the
  isomorphism from the K-presheaf of the restriction to `W` of `virtualOrientationSheaf 𝒜 k` to
  the subfunctor of the elements that the action fixes, with
  `coe_regZeroSetOverlapSliceRelativeConeInvariantKIso_hom_app_kGerm_apply`, its value on the germ
  of a section.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A
  (sheaves, K-sheaves, equivariant sheaves, and the relative cone of Lemma A.6.4) and Section 4.3
  (the local computation of the partial virtual complexes), as context.
-/

public section

open CategoryTheory Opposite TopCat TopologicalSpace SymplecticGeometry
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

variable (k : Type w) [CommRing k]

/-- **The action of `Γ_J` on the twisted `H⁰` of the relative cone of `∂Y_IJ ⊆ Y_IJ` along the
zeros above compact sets of `V_I ∩ V_J`**, for `I ⊆ J` with
`halfSpaceFunctionalOrZero (regLocusDim I)` nonzero. With `φ = regZeroSetOverlapFootprint h`,
`W = V_I ⊓ V_J`, `c = regZeroSetOverlapSliceMap h` and `o = k ⊗ o(E_I)`, this is the endomorphism
of the K-presheaf `K ↦ Hom(o, H⁰(cone(∂Y_IJ ⊆ Y_IJ) along c(φ⁻¹ K); k))` on `W`, the pushforward
along the proper `φ` of the twisted pullback along `c` of `relativeConeHomologyZeroKSheaf`,
induced by `g`: the action `SymplecticGeometry.EquivariantStructure.kPushforwardAction` of `g` on
the germs of `𝓞_IJ` along `φ⁻¹(K)`, carried over by `regZeroSetOverlapSliceRelativeConeKSheafIso`.
On each value it is `ψ ↦ β ∘ ψ ∘ τ(g⁻¹)` (`regZeroSetOverlapSliceRelativeConeKAction_app_comp`). -/
noncomputable def regZeroSetOverlapSliceRelativeConeKAction {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : J) → Γ α) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    (KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h)).obj
        ((KSheaf.compose 𝕆ₑ[k, E] I).obj
          ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
              (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (relativeConeHomologyZeroKSheaf (ModuleCat.of k k)
              (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1)
                (𝒜.regLocusSlice h))))).obj ⟶
      (KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h)).obj
        ((KSheaf.compose 𝕆ₑ[k, E] I).obj
          ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
              (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (relativeConeHomologyZeroKSheaf (ModuleCat.of k k)
              (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1)
                (𝒜.regLocusSlice h))))).obj :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
  haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
      (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
      ((ObjectProperty.ι _).mapIso (𝒜.regZeroSetOverlapSliceRelativeConeKSheafIso k h hf))).inv ≫
    ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).kPushforwardAction
        (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h) g) ≫
    ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
      (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
      ((ObjectProperty.ι _).mapIso (𝒜.regZeroSetOverlapSliceRelativeConeKSheafIso k h hf))).hom

theorem regZeroSetOverlapSliceRelativeConeKAction_def {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : J) → Γ α) :
    𝒜.regZeroSetOverlapSliceRelativeConeKAction k h hf g =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
        (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
      haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (𝒜.regLocusSlice h)
      ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
          (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
          ((ObjectProperty.ι _).mapIso
            (𝒜.regZeroSetOverlapSliceRelativeConeKSheafIso k h hf))).inv ≫
        ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).kPushforwardAction
            (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
            (𝒜.isProperMap_regZeroSetOverlapFootprint h) g) ≫
        ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
          (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
          ((ObjectProperty.ι _).mapIso
            (𝒜.regZeroSetOverlapSliceRelativeConeKSheafIso k h hf))).hom :=
  (rfl)

/-- The unit of `Γ_J` acts trivially: `regZeroSetOverlapSliceRelativeConeKAction` of `1` is the
identity. -/
@[simp]
theorem regZeroSetOverlapSliceRelativeConeKAction_one {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regZeroSetOverlapSliceRelativeConeKAction k h hf 1 = 𝟙 _ := by
  rw [regZeroSetOverlapSliceRelativeConeKAction_def, EquivariantStructure.kPushforwardAction_one]
  -- `erw`: the composite is taken in the K-presheaves on `W`, a synonym of the functor category
  erw [Category.id_comp, Iso.inv_hom_id]
  -- the two sides differ only in the implicit K-presheaves, written `(ObjectProperty.ι _).obj F`
  -- on one side and `F.obj` on the other
  rfl

/-- `regZeroSetOverlapSliceRelativeConeKAction` is a left action: `g * g'` acts as `g'` followed
by `g`. -/
theorem regZeroSetOverlapSliceRelativeConeKAction_mul {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g g' : (α : J) → Γ α) :
    𝒜.regZeroSetOverlapSliceRelativeConeKAction k h hf (g * g') =
      𝒜.regZeroSetOverlapSliceRelativeConeKAction k h hf g' ≫
        𝒜.regZeroSetOverlapSliceRelativeConeKAction k h hf g := by
  rw [regZeroSetOverlapSliceRelativeConeKAction_def,
    regZeroSetOverlapSliceRelativeConeKAction_def, regZeroSetOverlapSliceRelativeConeKAction_def,
    EquivariantStructure.kPushforwardAction_mul]
  -- `erw`: the composite is taken in the K-presheaves on `W`, a synonym of the functor category
  erw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  -- the two sides differ only in the implicit K-presheaves, written `(ObjectProperty.ι _).obj F`
  -- on one side and `F.obj` on the other
  rfl

/-- **The action of `Γ_J` on `Hom(o, H⁰(cone(∂Y_IJ ⊆ Y_IJ) along C; k))`**, for `I ⊆ J` with
`halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, a compact `K ⊆ W = V_I ⊓ V_J` and
`C = c(φ⁻¹(K))`: read through `TopCat.KSheaf.compose_obj_obj_obj` and
`TopCat.KSheaf.pullback_obj_obj_obj`, `regZeroSetOverlapSliceRelativeConeKAction` of `g` at `K`
is `ψ ↦ β ∘ ψ ∘ τ(g⁻¹)`. Here `β`, read through
`SymplecticGeometry.relativeConeHomologyZeroKSheaf_obj`, is the restriction of the cone from `C`
to `ρ_g⁻¹(C) ⊆ C` followed by the map on `H⁰` of the cones that the action `ρ_g` of `g` on `Y_IJ`
induces (`SymplecticGeometry.relativeConeKPresheafOfPushforwardIsoOfHomeomorph`), and `τ` is the
action of `Γ_J` on `o = k ⊗ o(E_I)` through `Γ_J → Γ_I`. -/
theorem regZeroSetOverlapSliceRelativeConeKAction_app_comp {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : J) → Γ α)
    (K : Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X))))) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    (𝒜.regZeroSetOverlapSliceRelativeConeKAction k h hf g).app (op K) ≫
      eqToHom (KSheaf.compose_obj_obj_obj 𝕆ₑ[k, E] I
        ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
          (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (relativeConeHomologyZeroKSheaf (ModuleCat.of k k)
              (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1) (𝒜.regLocusSlice h))))
        (op (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K))) ≫
      (𝕆ₑ[k, E] I).map
        (eqToHom (KSheaf.pullback_obj_obj_obj (𝒜.injective_regZeroSetOverlapSliceMap h) _ _)) =
    eqToHom (KSheaf.compose_obj_obj_obj 𝕆ₑ[k, E] I
        ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
          (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (relativeConeHomologyZeroKSheaf (ModuleCat.of k k)
              (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1) (𝒜.regLocusSlice h))))
        (op (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K))) ≫
      (𝕆ₑ[k, E] I).map
        (eqToHom (KSheaf.pullback_obj_obj_obj (𝒜.injective_regZeroSetOverlapSliceMap h) _ _)) ≫
      (𝕆ₑ[k, E] I).map
        (eqToHom (congrArg (fun P ↦ P.obj (op ((Compacts.properPreimage
            (𝒜.isProperMap_regZeroSetOverlapFootprint h) K).map (𝒜.regZeroSetOverlapSliceMap h)
              (𝒜.regZeroSetOverlapSliceMap h).hom.continuous)))
            (relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k)
              (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1) (𝒜.regLocusSlice h)))) ≫
          HomologicalComplex.homologyMap
            ((relativeConeKPresheafOf (ModuleCat.of k k)
              ((𝓡∂ (𝒜.regLocusDim I - 1 + 1)).boundary (𝒜.regLocusSlice h))
              (Compacts.coeOrderHom (TopCat.of (𝒜.regLocusSlice h)))
              ((𝒜.regLocusDim I - 1 : ℕ) + 1 : ℤ)).map
              (homOfLE (𝒜.preimage_restrictAction_regZeroSetOverlapSliceMap_image_subset h g
                K)).op) 0 ≫
          HomologicalComplex.homologyMap
            ((relativeConeKPresheafOfPushforwardIsoOfHomeomorph (ModuleCat.of k k)
              ((𝒜.regLocusDim I - 1 : ℕ) + 1 : ℤ)
              (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
                (𝒜.regLocusSlice h) (𝒜.mapsTo_regLocusAct_regLocusSlice h) g)
              ((restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
                (𝒜.regLocusSlice h) (𝒜.mapsTo_regLocusAct_regLocusSlice h) g).mapsTo_boundary
                  (𝓡∂ (𝒜.regLocusDim I - 1 + 1)))
              ((restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J)
                (𝒜.regLocusSlice h) (𝒜.mapsTo_regLocusAct_regLocusSlice h) g).symm.mapsTo_boundary
                  (𝓡∂ (𝒜.regLocusDim I - 1 + 1)))).hom.app
              (op ((Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K).map
                (𝒜.regZeroSetOverlapSliceMap h)
                (𝒜.regZeroSetOverlapSliceMap h).hom.continuous))) 0 ≫
          eqToHom (congrArg (fun P ↦ P.obj (op ((Compacts.properPreimage
            (𝒜.isProperMap_regZeroSetOverlapFootprint h) K).map (𝒜.regZeroSetOverlapSliceMap h)
              (𝒜.regZeroSetOverlapSliceMap h).hom.continuous)))
            (relativeConeHomologyZeroKSheaf_obj (ModuleCat.of k k)
              (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1)
                (𝒜.regLocusSlice h)))).symm) ≫
      (MonoidalClosed.pre (ModuleCat.ofHom
        ((((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ h)) g⁻¹))).app _ := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  rw [regZeroSetOverlapSliceRelativeConeKAction_def]
  -- `erw`: the composite is taken in the K-presheaves on `W`, a synonym of the functor category
  erw [NatTrans.comp_app, NatTrans.comp_app]
  simp only [Category.assoc]
  erw [𝒜.kPushforwardAction_app_comp_regZeroSetOverlapSliceRelativeConeKSheafIso_hom_app k h hf g
    K]
  -- `erw`: the component at `K` of the pushforward of the K-sheaf isomorphism is its component at
  -- `φ⁻¹(K)`
  erw [Iso.inv_hom_id_app_assoc]

/-- **The sections over compact sets of `V_I ∩ V_J` of the virtual orientation sheaf as
`Γ_J`-invariants of the twisted `H⁰` of the relative cone**, for `I ⊆ J` with
`halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`. With `φ = regZeroSetOverlapFootprint h : L → W`,
`W = V_I ⊓ V_J`, `c = regZeroSetOverlapSliceMap h` and `o = k ⊗ o(E_I)`, this is the isomorphism,
natural in the compact `K ⊆ W`, from the value at `K` of the K-presheaf of the restriction to `W`
of `virtualOrientationSheaf 𝒜 k` to the submodule of
`Hom(o, H⁰(cone(∂Y_IJ ⊆ Y_IJ) along c(φ⁻¹ K); k))` of the elements that every
`regZeroSetOverlapSliceRelativeConeKAction` of `g ∈ Γ_J` fixes, that is, every
`ψ ↦ β ∘ ψ ∘ τ(g⁻¹)` (`regZeroSetOverlapSliceRelativeConeKAction_app_comp`).

It is the K-presheaf of the inverse of `regZeroSetOverlapSliceVirtualOrientationIso`, followed by
`SymplecticGeometry.EquivariantStructure.toKPresheafInvariantPushforwardIso` along the proper `φ`,
whose fibres are `Γ_J`-orbits, and by the restriction to fixed elements
(`CategoryTheory.Functor.fixedSubfunctorIsoConj`) of the pushforward of
`regZeroSetOverlapSliceRelativeConeKSheafIso`. On germs it is described by
`coe_regZeroSetOverlapSliceRelativeConeInvariantKIso_hom_app_kGerm_apply`. -/
noncomputable def regZeroSetOverlapSliceRelativeConeInvariantKIso {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    Presheaf.toKPresheaf ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationSheaf k)).obj ≅
      ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h)).obj
        ((KSheaf.compose 𝕆ₑ[k, E] I).obj
          ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
              (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (relativeConeHomologyZeroKSheaf (ModuleCat.of k k)
              (isTameBoundarySubset_boundary (n := 𝒜.regLocusDim I - 1)
                (𝒜.regLocusSlice h))))).obj).fixedSubfunctor
        (𝒜.regZeroSetOverlapSliceRelativeConeKAction k h hf) :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
  haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  Presheaf.toKPresheafFunctor.mapIso
      ((sheafToPresheaf _ _).mapIso (𝒜.regZeroSetOverlapSliceVirtualOrientationIso k h).symm) ≪≫
    EquivariantStructure.toKPresheafInvariantPushforwardIso
        (𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h)
        (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h) ≪≫
    Functor.fixedSubfunctorIsoConj
      ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
        ((ObjectProperty.ι _).mapIso (𝒜.regZeroSetOverlapSliceRelativeConeKSheafIso k h hf)))
      (𝒜.regZeroSetOverlapSliceRelativeConeKAction_def k h hf)

theorem regZeroSetOverlapSliceRelativeConeInvariantKIso_def {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regZeroSetOverlapSliceRelativeConeInvariantKIso k h hf =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
        (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
      haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (𝒜.regLocusSlice h)
      Presheaf.toKPresheafFunctor.mapIso
          ((sheafToPresheaf _ _).mapIso (𝒜.regZeroSetOverlapSliceVirtualOrientationIso k h).symm) ≪≫
        EquivariantStructure.toKPresheafInvariantPushforwardIso
            (𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h)
            (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
            (𝒜.isProperMap_regZeroSetOverlapFootprint h) ≪≫
        Functor.fixedSubfunctorIsoConj
          ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
            (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
            ((ObjectProperty.ι _).mapIso
              (𝒜.regZeroSetOverlapSliceRelativeConeKSheafIso k h hf)))
          (𝒜.regZeroSetOverlapSliceRelativeConeKAction_def k h hf) :=
  (rfl)

/-- **`regZeroSetOverlapSliceRelativeConeInvariantKIso` on germs.** The germ along a compact
`K ⊆ W` of a section `s` over an open `U ⊇ K` of the restriction to `W` of the virtual
orientation sheaf goes to the image under `regZeroSetOverlapSliceRelativeConeKSheafIso` of the
germ along `φ⁻¹(K)` of the section of `𝓞_IJ` over `φ⁻¹(U)` that `s` is, through
`regZeroSetOverlapSliceVirtualOrientationIso`. For a section that comes from one of the
orientation sheaf of `Y_IJ`, `regZeroSetOverlapSliceRelativeConeKSheafIso_hom_app_kGerm` computes
that image through the cone. -/
theorem coe_regZeroSetOverlapSliceRelativeConeInvariantKIso_hom_app_kGerm_apply
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (K : Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)))))
    (U : Opens (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)))))
    (hU : (K : Set (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X))))) ⊆ U)
    (s : ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationSheaf k)).obj.obj (op U)) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    letI := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
      (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    ((𝒜.regZeroSetOverlapSliceRelativeConeInvariantKIso k h hf).hom.app (op K)
        (Presheaf.kGerm ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
          Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationSheaf k)).obj
          K U hU s)).val =
      (𝒜.regZeroSetOverlapSliceRelativeConeKSheafIso k h hf).hom.hom.app
        (op (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K))
        (Presheaf.kGerm (𝒜.regZeroSetOverlapSliceOrientationSheaf k h).obj
          (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K)
          ((Opens.map (𝒜.regZeroSetOverlapFootprint h)).obj U) (Set.preimage_mono hU)
          ((Sheaf.pushforwardObjObjIso (𝒜.regZeroSetOverlapFootprint h)
            (𝒜.regZeroSetOverlapSliceOrientationSheaf k h) U).hom
            (((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).invariantPushforwardι
                (𝒜.regZeroSetOverlapFootprint h)
                (𝒜.regZeroSetOverlapFootprint_restrictAction h)).hom.app (op U)
              ((𝒜.regZeroSetOverlapSliceVirtualOrientationIso k h).inv.hom.app (op U) s)))) := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  let := ContinuousLinearMap.euclideanHalfSpaceChartedSpace hf
    (finrank_eq_sub_one_add_one_of_halfSpaceFunctionalOrZero_ne_zero hf) (𝒜.regLocusSlice h)
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  rw [regZeroSetOverlapSliceRelativeConeInvariantKIso_def, Iso.trans_hom, Iso.trans_hom]
  refine (congrArg Subtype.val (NatTrans.comp_app_apply (C := (Compacts _)ᵒᵖ)
    (D := ModuleCat.{w} k) _ _ (op K) _)).trans ?_
  refine (Functor.coe_fixedSubfunctorIsoConj_hom_app_apply _ _ _).trans ?_
  -- `erw`: the K-presheaf maps are applied to germs of sheaves on `W` and on `L`, the same only
  -- after unfolding `sheafToPresheaf` and `KPresheaf.pushforward`
  erw [Presheaf.kGerm_toKPresheafFunctorMapApp_apply]
  erw [EquivariantStructure.coe_toKPresheafInvariantPushforwardIso_hom_app_kGerm_apply]
  -- the two sides differ only in how the inverse of `regZeroSetOverlapSliceVirtualOrientationIso`
  -- is written
  rfl

end TauCeti.ImplicitAtlasWithBoundary

end
