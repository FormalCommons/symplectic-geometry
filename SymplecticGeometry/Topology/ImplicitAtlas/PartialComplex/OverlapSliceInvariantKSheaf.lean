/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceKSheaf

/-!
# Sections over compact sets of `V_I ∩ V_J` of the relative virtual orientation sheaf

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J`. Notation as in
`PartialComplex/OverlapSliceKSheaf.lean`: `W = V_I ⊓ V_J`, `L` the zeros above it,
`φ = regZeroSetOverlapFootprint h : L → W` the proper footprint map, whose fibres are the orbits of
`Γ_J`, `Y_IJ = regLocusSlice h`, `c = regZeroSetOverlapSliceMap h : L → Y_IJ` the inclusion,
`𝓞_IJ = regZeroSetOverlapSliceOrientationSheaf k h` and `o = k ⊗ o(E_I)`.

This file computes the sections over a compact `K ⊆ W` of the restriction to `W` of the virtual
orientation sheaf relative to the boundary, `virtualOrientationRelBoundary 𝒜 k`, naturally in `K`:
they are the elements of `Hom(o, M(c(φ⁻¹ K)))` fixed by `Γ_J`, where `M` is the orientation K-sheaf
of `Y_IJ` relative to its boundary where `regLocusDim I ≠ 0`, and Tau Ceti's orientation K-sheaf of
`Y_IJ` where `regLocusDim I = 0`, and `g ∈ Γ_J` acts by `ψ ↦ a ∘ ψ ∘ τ(g⁻¹)`, `a` induced on local
homology by the action of `g` on `Y_IJ` and `τ` the action on `o` through `Γ_J → Γ_I`. The compact
`c(φ⁻¹ K)` is the support `L_K = deformationSliceZeroSupportHom hIJ hJB K` of the slice
(`coe_map_properPreimage_regZeroSetOverlapFootprint`, in `PartialComplex/SliceSupportCompact.lean`).

The isomorphisms compose `regZeroSetOverlapSliceVirtualRelBoundaryIso` (or, in dimension `0`,
`regZeroSetOverlapSliceVirtualOrientationIso`), the description of the K-presheaf of an invariant
pushforward along a proper map as invariant germs
(`SymplecticGeometry.EquivariantStructure.toKPresheafInvariantPushforwardIso`), and the K-sheaf
isomorphisms of `PartialComplex/OverlapSliceKSheaf.lean`, whose equivariance gives the action.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceRelBoundaryKAction` and
  `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceKAction`: the action of `g ∈ Γ_J` on the
  K-presheaf `K ↦ Hom(o, M(c(φ⁻¹ K)))` on `W`, conjugate to `kPushforwardAction`, with `…_one` and
  `…_mul`, and `…_app_comp`, its value `ψ ↦ a ∘ ψ ∘ τ(g⁻¹)`.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceRelBoundaryInvariantKIso` (for
  `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`) and
  `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceInvariantKIso` (for
  `regLocusDim I = 0`): the isomorphism from the K-presheaf of the restriction to `W` of
  `virtualOrientationRelBoundary 𝒜 k` to the subfunctor of the elements that the action fixes,
  with `coe_…_hom_app_kGerm_apply`, its value on the germ of a section.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A
  (sheaves, K-sheaves and equivariant sheaves) and Section 4.3 (the local computation of the
  partial virtual complexes), as context.
-/

public section

open CategoryTheory Opposite TopCat TopologicalSpace SymplecticGeometry
open scoped TensorProduct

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

section RelBoundary

/-- **The action of `Γ_J` on the twisted relative orientation K-sheaf of `Y_IJ` along the zeros
above compact sets of `V_I ∩ V_J`**, for `I ⊆ J` with `halfSpaceFunctionalOrZero (regLocusDim I)`
nonzero. With `φ = regZeroSetOverlapFootprint h : L → W`, `W = V_I ⊓ V_J`,
`c = regZeroSetOverlapSliceMap h` and `o = k ⊗ o(E_I)`, this is the endomorphism of the
K-presheaf `K ↦ Hom(o, Hₙ(Y_IJ, Y_IJ ∖ c(φ⁻¹ K); k))` on `W`, the pushforward along the proper
`φ` of the twisted pullback along `c` of `orientationRelBoundaryKSheaf`, induced by `g`: the
action `SymplecticGeometry.EquivariantStructure.kPushforwardAction` of `g` on the germs of
`j_! j^* 𝓞_IJ` along `φ⁻¹(K)`, carried over by `regZeroSetOverlapSliceRelBoundaryKSheafIso`. On
each value it is `ψ ↦ a ∘ ψ ∘ τ(g⁻¹)` (`regZeroSetOverlapSliceRelBoundaryKAction_app_comp`). -/
noncomputable def regZeroSetOverlapSliceRelBoundaryKAction {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : J) → Γ α) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    (KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h)).obj
        ((KSheaf.compose (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
              (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf))).obj ⟶
      (KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h)).obj
        ((KSheaf.compose (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
              (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf))).obj :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
      (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
      ((ObjectProperty.ι _).mapIso (𝒜.regZeroSetOverlapSliceRelBoundaryKSheafIso k h hf))).inv ≫
    (((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).extendByZeroRestrict
          (𝒜.regZeroSetOverlapInteriorOpens I J)
          (𝒜.mapsTo_restrictAction_regZeroSetOverlapInteriorOpens h)).kPushforwardAction
        (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h) g) ≫
    ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
      (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
      ((ObjectProperty.ι _).mapIso (𝒜.regZeroSetOverlapSliceRelBoundaryKSheafIso k h hf))).hom

theorem regZeroSetOverlapSliceRelBoundaryKAction_def {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : J) → Γ α) :
    𝒜.regZeroSetOverlapSliceRelBoundaryKAction k h hf g =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (𝒜.regLocusSlice h)
      ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
          (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
          ((ObjectProperty.ι _).mapIso (𝒜.regZeroSetOverlapSliceRelBoundaryKSheafIso k h hf))).inv ≫
        (((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).extendByZeroRestrict
              (𝒜.regZeroSetOverlapInteriorOpens I J)
              (𝒜.mapsTo_restrictAction_regZeroSetOverlapInteriorOpens h)).kPushforwardAction
            (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
            (𝒜.isProperMap_regZeroSetOverlapFootprint h) g) ≫
        ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
          (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
          ((ObjectProperty.ι _).mapIso
            (𝒜.regZeroSetOverlapSliceRelBoundaryKSheafIso k h hf))).hom :=
  (rfl)
/-- The unit of `Γ_J` acts trivially: `regZeroSetOverlapSliceRelBoundaryKAction` of `1` is the
identity. -/
@[simp]
theorem regZeroSetOverlapSliceRelBoundaryKAction_one {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regZeroSetOverlapSliceRelBoundaryKAction k h hf 1 = 𝟙 _ := by
  rw [regZeroSetOverlapSliceRelBoundaryKAction_def, EquivariantStructure.kPushforwardAction_one]
  -- `erw`: the composite is taken in the K-presheaves on `W`, a synonym of the functor category
  erw [Category.id_comp, Iso.inv_hom_id]
  -- the two sides differ only in the implicit K-presheaves, written `(ObjectProperty.ι _).obj F`
  -- on one side and `F.obj` on the other
  rfl

/-- `regZeroSetOverlapSliceRelBoundaryKAction` is a left action: `g * g'` acts as `g'` followed
by `g`. -/
theorem regZeroSetOverlapSliceRelBoundaryKAction_mul {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g g' : (α : J) → Γ α) :
    𝒜.regZeroSetOverlapSliceRelBoundaryKAction k h hf (g * g') =
      𝒜.regZeroSetOverlapSliceRelBoundaryKAction k h hf g' ≫
        𝒜.regZeroSetOverlapSliceRelBoundaryKAction k h hf g := by
  rw [regZeroSetOverlapSliceRelBoundaryKAction_def, regZeroSetOverlapSliceRelBoundaryKAction_def,
    regZeroSetOverlapSliceRelBoundaryKAction_def, EquivariantStructure.kPushforwardAction_mul]
  -- `erw`: the composite is taken in the K-presheaves on `W`, a synonym of the functor category
  erw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  -- the two sides differ only in the implicit K-presheaves, written `(ObjectProperty.ι _).obj F`
  -- on one side and `F.obj` on the other
  rfl

/-- **The action of `Γ_J` on `Hom(o, Hₙ(Y_IJ, Y_IJ ∖ C; k))`**, for `I ⊆ J` with
`halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, a compact `K ⊆ W = V_I ⊓ V_J` and
`C = c(φ⁻¹(K))`: read through `TopCat.KSheaf.compose_obj_obj_obj` and
`TopCat.KSheaf.pullback_obj_obj_obj`, `regZeroSetOverlapSliceRelBoundaryKAction` of `g` at `K`
is `ψ ↦ a ∘ ψ ∘ τ(g⁻¹)`, where `a` is `TauCeti.localHomologyMap` of the action of `g` on `Y_IJ`
and `τ` is the action of `Γ_J` on `o = k ⊗ o(E_I)` through `Γ_J → Γ_I`. -/
theorem regZeroSetOverlapSliceRelBoundaryKAction_app_comp {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) (g : (α : J) → Γ α)
    (K : Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X))))) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    (𝒜.regZeroSetOverlapSliceRelBoundaryKAction k h hf g).app (op K) ≫
      eqToHom (KSheaf.compose_obj_obj_obj
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
        ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
          (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf))
        (op (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K))) ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
        (eqToHom (KSheaf.pullback_obj_obj_obj (𝒜.injective_regZeroSetOverlapSliceMap h) _ _)) =
    eqToHom (KSheaf.compose_obj_obj_obj
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
        ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
          (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf))
        (op (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K))) ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
        (eqToHom (KSheaf.pullback_obj_obj_obj (𝒜.injective_regZeroSetOverlapSliceMap h) _ _)) ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
        (TauCeti.localHomologyMap (ModuleCat.of k k)
          (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regLocusSlice h)
            (𝒜.mapsTo_regLocusAct_regLocusSlice h) g).toContinuousMap
          (𝒜.preimage_restrictAction_regZeroSetOverlapSliceMap_image_subset h g K) _) ≫
      (MonoidalClosed.pre (ModuleCat.ofHom
        ((((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ h)) g⁻¹))).app _ := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  rw [regZeroSetOverlapSliceRelBoundaryKAction_def]
  -- `erw`: the composite is taken in the K-presheaves on `W`, a synonym of the functor category
  erw [NatTrans.comp_app, NatTrans.comp_app]
  simp only [Category.assoc]
  erw [𝒜.kPushforwardAction_app_comp_regZeroSetOverlapSliceRelBoundaryKSheafIso_hom_app k h hf g K]
  -- `erw`: the component at `K` of the pushforward of the K-sheaf isomorphism is its component at
  -- `φ⁻¹(K)`
  erw [Iso.inv_hom_id_app_assoc]

/-- **The sections over compact sets of `V_I ∩ V_J` of the virtual orientation sheaf relative to
the boundary as `Γ_J`-invariants**, for `I ⊆ J` with `halfSpaceFunctionalOrZero (regLocusDim I)`
nonzero. With `φ = regZeroSetOverlapFootprint h : L → W`, `W = V_I ⊓ V_J`,
`c = regZeroSetOverlapSliceMap h` and `o = k ⊗ o(E_I)`, this is the isomorphism, natural in the
compact `K ⊆ W`, from the value at `K` of the K-presheaf of the restriction to `W` of
`virtualOrientationRelBoundary 𝒜 k` to the submodule of `Hom(o, Hₙ(Y_IJ, Y_IJ ∖ c(φ⁻¹ K); k))`
of the elements that every `regZeroSetOverlapSliceRelBoundaryKAction` of `g ∈ Γ_J` fixes, that is,
every `ψ ↦ a ∘ ψ ∘ τ(g⁻¹)` (`regZeroSetOverlapSliceRelBoundaryKAction_app_comp`). The compact
`c(φ⁻¹ K)` is the support `L_K` (`coe_map_properPreimage_regZeroSetOverlapFootprint`).

It is the K-presheaf of the inverse of `regZeroSetOverlapSliceVirtualRelBoundaryIso`, followed by
`SymplecticGeometry.EquivariantStructure.toKPresheafInvariantPushforwardIso` along the proper `φ`,
whose fibres are `Γ_J`-orbits, and by the restriction to fixed elements
(`CategoryTheory.Functor.fixedSubfunctorIsoConj`) of the pushforward of
`regZeroSetOverlapSliceRelBoundaryKSheafIso`. On germs it is described by
`coe_regZeroSetOverlapSliceRelBoundaryInvariantKIso_hom_app_kGerm_apply`. -/
noncomputable def regZeroSetOverlapSliceRelBoundaryInvariantKIso {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    Presheaf.toKPresheaf ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationRelBoundary k)).obj ≅
      ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h)).obj
        ((KSheaf.compose (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
              (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf))).obj).fixedSubfunctor
        (𝒜.regZeroSetOverlapSliceRelBoundaryKAction k h hf) :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  Presheaf.toKPresheafFunctor.mapIso
      ((sheafToPresheaf _ _).mapIso (𝒜.regZeroSetOverlapSliceVirtualRelBoundaryIso k h).symm) ≪≫
    EquivariantStructure.toKPresheafInvariantPushforwardIso
          ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).extendByZeroRestrict
            (𝒜.regZeroSetOverlapInteriorOpens I J)
            (𝒜.mapsTo_restrictAction_regZeroSetOverlapInteriorOpens h))
        (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h) ≪≫
    Functor.fixedSubfunctorIsoConj
      ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
        ((ObjectProperty.ι _).mapIso (𝒜.regZeroSetOverlapSliceRelBoundaryKSheafIso k h hf)))
      (𝒜.regZeroSetOverlapSliceRelBoundaryKAction_def k h hf)

theorem regZeroSetOverlapSliceRelBoundaryInvariantKIso_def {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regZeroSetOverlapSliceRelBoundaryInvariantKIso k h hf =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (𝒜.regLocusSlice h)
      Presheaf.toKPresheafFunctor.mapIso
          ((sheafToPresheaf _ _).mapIso (𝒜.regZeroSetOverlapSliceVirtualRelBoundaryIso k h).symm) ≪≫
        EquivariantStructure.toKPresheafInvariantPushforwardIso
              ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).extendByZeroRestrict
                (𝒜.regZeroSetOverlapInteriorOpens I J)
                (𝒜.mapsTo_restrictAction_regZeroSetOverlapInteriorOpens h))
            (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
            (𝒜.isProperMap_regZeroSetOverlapFootprint h) ≪≫
        Functor.fixedSubfunctorIsoConj
          ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
            (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
            ((ObjectProperty.ι _).mapIso (𝒜.regZeroSetOverlapSliceRelBoundaryKSheafIso k h hf)))
          (𝒜.regZeroSetOverlapSliceRelBoundaryKAction_def k h hf) :=
  (rfl)

/-- **`regZeroSetOverlapSliceRelBoundaryInvariantKIso` on germs.** The germ along a compact
`K ⊆ W` of a section `s` over an open `U ⊇ K` of the restriction to `W` of the virtual
orientation sheaf relative to the boundary goes to the image under
`regZeroSetOverlapSliceRelBoundaryKSheafIso` of the germ along `φ⁻¹(K)` of the section of
`j_! j^* 𝓞_IJ` over `φ⁻¹(U)` that `s` is, through `regZeroSetOverlapSliceVirtualRelBoundaryIso`.
For a section that comes from one of the relative orientation sheaf of `Y_IJ`,
`regZeroSetOverlapSliceRelBoundaryKSheafIso_hom_app_kGerm` computes that image as the component
of the section on `c(φ⁻¹ K)`. -/
theorem coe_regZeroSetOverlapSliceRelBoundaryInvariantKIso_hom_app_kGerm_apply {I J : Finset A}
    (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (K : Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)))))
    (U : Opens (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)))))
    (hU : (K : Set (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X))))) ⊆ U)
    (s : ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationRelBoundary k)).obj.obj
          (op U)) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    ((𝒜.regZeroSetOverlapSliceRelBoundaryInvariantKIso k h hf).hom.app (op K)
        (Presheaf.kGerm ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
          Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationRelBoundary k)).obj
          K U hU s)).val =
      (𝒜.regZeroSetOverlapSliceRelBoundaryKSheafIso k h hf).hom.hom.app
        (op (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K))
        (Presheaf.kGerm ((Sheaf.extendByZeroRestrictFunctor
            (𝒜.regZeroSetOverlapSliceOrientationSheaf k h)).obj
              (𝒜.regZeroSetOverlapInteriorOpens I J)).obj
          (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K)
          ((Opens.map (𝒜.regZeroSetOverlapFootprint h)).obj U) (Set.preimage_mono hU)
          ((Sheaf.pushforwardObjObjIso (𝒜.regZeroSetOverlapFootprint h)
            ((Sheaf.extendByZeroRestrictFunctor (𝒜.regZeroSetOverlapSliceOrientationSheaf k h)).obj
              (𝒜.regZeroSetOverlapInteriorOpens I J)) U).hom
            ((((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).extendByZeroRestrict
              (𝒜.regZeroSetOverlapInteriorOpens I J)
              (𝒜.mapsTo_restrictAction_regZeroSetOverlapInteriorOpens h)).invariantPushforwardι
                (𝒜.regZeroSetOverlapFootprint h)
                (𝒜.regZeroSetOverlapFootprint_restrictAction h)).hom.app (op U)
              ((𝒜.regZeroSetOverlapSliceVirtualRelBoundaryIso k h).inv.hom.app (op U) s)))) := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  rw [regZeroSetOverlapSliceRelBoundaryInvariantKIso_def, Iso.trans_hom, Iso.trans_hom]
  refine (congrArg Subtype.val (NatTrans.comp_app_apply (C := (Compacts _)ᵒᵖ)
    (D := ModuleCat.{w} k) _ _ (op K) _)).trans ?_
  refine (Functor.coe_fixedSubfunctorIsoConj_hom_app_apply _ _ _).trans ?_
  -- `erw`: the K-presheaf maps are applied to germs of sheaves on `W` and on `L`, the same only
  -- after unfolding `sheafToPresheaf` and `KPresheaf.pushforward`
  erw [Presheaf.kGerm_toKPresheafFunctorMapApp_apply]
  erw [EquivariantStructure.coe_toKPresheafInvariantPushforwardIso_hom_app_kGerm_apply]
  -- the two sides differ only in how the extension by zero and the inverse of
  -- `regZeroSetOverlapSliceVirtualRelBoundaryIso` are written
  rfl

end RelBoundary

section DimensionZero

/-- **The action of `Γ_J` on the twisted orientation K-sheaf of `Y_IJ` along the zeros above
compact sets of `V_I ∩ V_J`**, for `I ⊆ J` with `regLocusDim I = 0`, where `Y_IJ` has no
boundary. With `φ`, `c` and `o` as in `regZeroSetOverlapSliceRelBoundaryKAction`, this is the
endomorphism of the K-presheaf `K ↦ Hom(o, H₀(Y_IJ, Y_IJ ∖ c(φ⁻¹ K); k))` on `W`, the
pushforward along `φ` of the twisted pullback along `c` of `TauCeti.orientationKSheaf`, induced
by `g`: the action `SymplecticGeometry.EquivariantStructure.kPushforwardAction` of `g` on the
germs of `𝓞_IJ` along `φ⁻¹(K)`, carried over by `regZeroSetOverlapSliceKSheafIso`. On each value
it is `ψ ↦ a ∘ ψ ∘ τ(g⁻¹)` (`regZeroSetOverlapSliceKAction_app_comp`). -/
noncomputable def regZeroSetOverlapSliceKAction {I J : Finset A} (h : I ⊆ J)
    (h0 : 𝒜.regLocusDim I = 0) (g : (α : J) → Γ α) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
    letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
      (𝒜.regLocusSlice h)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    (KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h)).obj
        ((KSheaf.compose (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
              (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (𝒜.regLocusSlice h)
              (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))))).obj ⟶
      (KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h)).obj
        ((KSheaf.compose (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
              (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (𝒜.regLocusSlice h)
              (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))))).obj :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
  letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
    (𝒜.regLocusSlice h)
  haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
      (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
      ((ObjectProperty.ι _).mapIso (𝒜.regZeroSetOverlapSliceKSheafIso k h h0))).inv ≫
    ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).kPushforwardAction
        (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h) g) ≫
    ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
      (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
      ((ObjectProperty.ι _).mapIso (𝒜.regZeroSetOverlapSliceKSheafIso k h h0))).hom

theorem regZeroSetOverlapSliceKAction_def {I J : Finset A} (h : I ⊆ J)
    (h0 : 𝒜.regLocusDim I = 0) (g : (α : J) → Γ α) :
    𝒜.regZeroSetOverlapSliceKAction k h h0 g =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
      letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
        (𝒜.regLocusSlice h)
      haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (𝒜.regLocusSlice h)
      ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
          (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
          ((ObjectProperty.ι _).mapIso (𝒜.regZeroSetOverlapSliceKSheafIso k h h0))).inv ≫
        ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).kPushforwardAction
            (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
            (𝒜.isProperMap_regZeroSetOverlapFootprint h) g) ≫
        ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
          (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
          ((ObjectProperty.ι _).mapIso (𝒜.regZeroSetOverlapSliceKSheafIso k h h0))).hom :=
  (rfl)
/-- The unit of `Γ_J` acts trivially: `regZeroSetOverlapSliceKAction` of `1` is the identity. -/
@[simp]
theorem regZeroSetOverlapSliceKAction_one {I J : Finset A} (h : I ⊆ J)
    (h0 : 𝒜.regLocusDim I = 0) :
    𝒜.regZeroSetOverlapSliceKAction k h h0 1 = 𝟙 _ := by
  rw [regZeroSetOverlapSliceKAction_def, EquivariantStructure.kPushforwardAction_one]
  -- `erw`: the composite is taken in the K-presheaves on `W`, a synonym of the functor category
  erw [Category.id_comp, Iso.inv_hom_id]
  -- the two sides differ only in the implicit K-presheaves, written `(ObjectProperty.ι _).obj F`
  -- on one side and `F.obj` on the other
  rfl

/-- `regZeroSetOverlapSliceKAction` is a left action: `g * g'` acts as `g'` followed by `g`. -/
theorem regZeroSetOverlapSliceKAction_mul {I J : Finset A} (h : I ⊆ J)
    (h0 : 𝒜.regLocusDim I = 0) (g g' : (α : J) → Γ α) :
    𝒜.regZeroSetOverlapSliceKAction k h h0 (g * g') =
      𝒜.regZeroSetOverlapSliceKAction k h h0 g' ≫ 𝒜.regZeroSetOverlapSliceKAction k h h0 g := by
  rw [regZeroSetOverlapSliceKAction_def, regZeroSetOverlapSliceKAction_def,
    regZeroSetOverlapSliceKAction_def, EquivariantStructure.kPushforwardAction_mul]
  -- `erw`: the composite is taken in the K-presheaves on `W`, a synonym of the functor category
  erw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  -- the two sides differ only in the implicit K-presheaves, written `(ObjectProperty.ι _).obj F`
  -- on one side and `F.obj` on the other
  rfl

/-- **The action of `Γ_J` on `Hom(o, H₀(Y_IJ, Y_IJ ∖ C; k))`**, for `I ⊆ J` with
`regLocusDim I = 0`, a compact `K ⊆ W = V_I ⊓ V_J` and `C = c(φ⁻¹(K))`: read through
`TopCat.KSheaf.compose_obj_obj_obj`, `TopCat.KSheaf.pullback_obj_obj_obj` and
`TauCeti.orientationKSheaf_obj`, `regZeroSetOverlapSliceKAction` of `g` at `K` is
`ψ ↦ a ∘ ψ ∘ τ(g⁻¹)`, with `a` and `τ` as in
`regZeroSetOverlapSliceRelBoundaryKAction_app_comp`. -/
theorem regZeroSetOverlapSliceKAction_app_comp {I J : Finset A} (h : I ⊆ J)
    (h0 : 𝒜.regLocusDim I = 0) (g : (α : J) → Γ α)
    (K : Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X))))) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
    letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
      (𝒜.regLocusSlice h)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    (𝒜.regZeroSetOverlapSliceKAction k h h0 g).app (op K) ≫
      eqToHom (KSheaf.compose_obj_obj_obj
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
        ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
          (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (𝒜.regLocusSlice h)
              (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))))
        (op (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K))) ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
        (eqToHom (KSheaf.pullback_obj_obj_obj (𝒜.injective_regZeroSetOverlapSliceMap h) _ _) ≫
          eqToHom (congrArg (fun P ↦ P.obj (op ((Compacts.properPreimage
              (𝒜.isProperMap_regZeroSetOverlapFootprint h) K).map (𝒜.regZeroSetOverlapSliceMap h)
                (𝒜.regZeroSetOverlapSliceMap h).hom.continuous)))
            (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) (𝒜.regLocusSlice h)
              (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))))) =
    eqToHom (KSheaf.compose_obj_obj_obj
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
        ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
          (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (𝒜.regLocusSlice h)
              (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))))
        (op (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K))) ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
        (eqToHom (KSheaf.pullback_obj_obj_obj (𝒜.injective_regZeroSetOverlapSliceMap h) _ _) ≫
          eqToHom (congrArg (fun P ↦ P.obj (op ((Compacts.properPreimage
              (𝒜.isProperMap_regZeroSetOverlapFootprint h) K).map (𝒜.regZeroSetOverlapSliceMap h)
                (𝒜.regZeroSetOverlapSliceMap h).hom.continuous)))
            (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) (𝒜.regLocusSlice h)
              (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))))) ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
        (TauCeti.localHomologyMap (ModuleCat.of k k)
          (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regLocusSlice h)
            (𝒜.mapsTo_regLocusAct_regLocusSlice h) g).toContinuousMap
          (𝒜.preimage_restrictAction_regZeroSetOverlapSliceMap_image_subset h g K) _) ≫
      (MonoidalClosed.pre (ModuleCat.ofHom
        ((((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
          (Finset.restrict₂MonoidHom Γ h)) g⁻¹))).app _ := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  have := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
  let := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
    (𝒜.regLocusSlice h)
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  rw [regZeroSetOverlapSliceKAction_def]
  -- `erw`: the composite is taken in the K-presheaves on `W`, a synonym of the functor category
  erw [NatTrans.comp_app, NatTrans.comp_app]
  simp only [Category.assoc]
  erw [𝒜.kPushforwardAction_app_comp_regZeroSetOverlapSliceKSheafIso_hom_app k h h0 g K]
  -- `erw`: the component at `K` of the pushforward of the K-sheaf isomorphism is its component at
  -- `φ⁻¹(K)`
  erw [Iso.inv_hom_id_app_assoc]

/-- **The sections over compact sets of `V_I ∩ V_J` of the virtual orientation sheaf relative to
the boundary as `Γ_J`-invariants, in dimension `0`**: for `I ⊆ J` with `regLocusDim I = 0`, the
isomorphism, natural in the compact `K ⊆ W = V_I ⊓ V_J`, from the value at `K` of the K-presheaf
of the restriction to `W` of `virtualOrientationRelBoundary 𝒜 k` to the submodule of
`Hom(o, H₀(Y_IJ, Y_IJ ∖ c(φ⁻¹ K); k))`, for Tau Ceti's `orientationKSheaf` of `Y_IJ`, of the
elements that every `regZeroSetOverlapSliceKAction` of `g ∈ Γ_J` fixes, that is, every
`ψ ↦ a ∘ ψ ∘ τ(g⁻¹)` (`regZeroSetOverlapSliceKAction_app_comp`).

Here `W` misses `∂X` (`footprintOpens_inf_footprintOpens_le_baseInteriorOpens`), so the
restriction to `W` of `virtualOrientationRelBoundaryι` is an isomorphism
(`isIso_sheafRestrict_map_virtualOrientationRelBoundaryι_of_le`); it is followed by the inverse of
`regZeroSetOverlapSliceVirtualOrientationIso`, by
`SymplecticGeometry.EquivariantStructure.toKPresheafInvariantPushforwardIso` along `φ`, and by the
restriction to fixed elements of the pushforward of `regZeroSetOverlapSliceKSheafIso`. On germs it
is described by `coe_regZeroSetOverlapSliceInvariantKIso_hom_app_kGerm_apply`. -/
noncomputable def regZeroSetOverlapSliceInvariantKIso {I J : Finset A} (h : I ⊆ J)
    (h0 : 𝒜.regLocusDim I = 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
    letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
      (𝒜.regLocusSlice h)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    Presheaf.toKPresheaf ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationRelBoundary k)).obj ≅
      ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h)).obj
        ((KSheaf.compose (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
          ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
              (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
            (TauCeti.orientationKSheaf (ModuleCat.of k k) (𝒜.regLocusSlice h)
              (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))))).obj).fixedSubfunctor
        (𝒜.regZeroSetOverlapSliceKAction k h h0) :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
  letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
    (𝒜.regLocusSlice h)
  haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  Presheaf.toKPresheafFunctor.mapIso ((sheafToPresheaf _ _).mapIso
      (@asIso _ _ _ _ ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
          Opens (TopCat.of X)).sheafRestrict.map
          (𝒜.virtualOrientationRelBoundaryι k))
          (𝒜.isIso_sheafRestrict_map_virtualOrientationRelBoundaryι_of_le k
            (𝒜.footprintOpens_inf_footprintOpens_le_baseInteriorOpens h h0)) ≪≫
        (𝒜.regZeroSetOverlapSliceVirtualOrientationIso k h).symm)) ≪≫
    EquivariantStructure.toKPresheafInvariantPushforwardIso
          (𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h)
        (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h) ≪≫
    Functor.fixedSubfunctorIsoConj
      ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
        ((ObjectProperty.ι _).mapIso (𝒜.regZeroSetOverlapSliceKSheafIso k h h0)))
      (𝒜.regZeroSetOverlapSliceKAction_def k h h0)

theorem regZeroSetOverlapSliceInvariantKIso_def {I J : Finset A} (h : I ⊆ J)
    (h0 : 𝒜.regLocusDim I = 0) :
    𝒜.regZeroSetOverlapSliceInvariantKIso k h h0 =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
      letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
        (𝒜.regLocusSlice h)
      haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (𝒜.regLocusSlice h)
      Presheaf.toKPresheafFunctor.mapIso ((sheafToPresheaf _ _).mapIso
          (@asIso _ _ _ _ ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
          Opens (TopCat.of X)).sheafRestrict.map
              (𝒜.virtualOrientationRelBoundaryι k))
              (𝒜.isIso_sheafRestrict_map_virtualOrientationRelBoundaryι_of_le k
                (𝒜.footprintOpens_inf_footprintOpens_le_baseInteriorOpens h h0)) ≪≫
            (𝒜.regZeroSetOverlapSliceVirtualOrientationIso k h).symm)) ≪≫
        EquivariantStructure.toKPresheafInvariantPushforwardIso
          (𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h)
            (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
            (𝒜.isProperMap_regZeroSetOverlapFootprint h) ≪≫
        Functor.fixedSubfunctorIsoConj
          ((KPresheaf.pushforward (𝒜.regZeroSetOverlapFootprint h)
            (𝒜.isProperMap_regZeroSetOverlapFootprint h)).mapIso
            ((ObjectProperty.ι _).mapIso (𝒜.regZeroSetOverlapSliceKSheafIso k h h0)))
          (𝒜.regZeroSetOverlapSliceKAction_def k h h0) :=
  (rfl)

/-- **`regZeroSetOverlapSliceInvariantKIso` on germs.** The germ along a compact `K ⊆ W` of a
section `s` over an open `U ⊇ K` of the restriction to `W` of the virtual orientation sheaf
relative to the boundary goes to the image under `regZeroSetOverlapSliceKSheafIso` of the germ along
`φ⁻¹(K)` of the section of `𝓞_IJ` over `φ⁻¹(U)` that `s` is, through
`virtualOrientationRelBoundaryι` and `regZeroSetOverlapSliceVirtualOrientationIso`. For a section
that comes from one of the orientation sheaf of `Y_IJ`,
`regZeroSetOverlapSliceKSheafIso_hom_app_kGerm` computes that image as the component of the
section on `c(φ⁻¹ K)`. -/
theorem coe_regZeroSetOverlapSliceInvariantKIso_hom_app_kGerm_apply {I J : Finset A}
    (h : I ⊆ J) (h0 : 𝒜.regLocusDim I = 0)
    (K : Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)))))
    (U : Opens (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X)))))
    (hU : (K : Set (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
      Opens (TopCat.of X))))) ⊆ U)
    (s : ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
        Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationRelBoundary k)).obj.obj
          (op U)) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
    letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
      (𝒜.regLocusSlice h)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    ((𝒜.regZeroSetOverlapSliceInvariantKIso k h h0).hom.app (op K)
        (Presheaf.kGerm ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
          Opens (TopCat.of X)).sheafRestrict.obj (𝒜.virtualOrientationRelBoundary k)).obj
          K U hU s)).val =
      (𝒜.regZeroSetOverlapSliceKSheafIso k h h0).hom.hom.app
        (op (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K))
        (Presheaf.kGerm (𝒜.regZeroSetOverlapSliceOrientationSheaf k h).obj
          (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K)
          ((Opens.map (𝒜.regZeroSetOverlapFootprint h)).obj U) (Set.preimage_mono hU)
          ((Sheaf.pushforwardObjObjIso (𝒜.regZeroSetOverlapFootprint h)
            (𝒜.regZeroSetOverlapSliceOrientationSheaf k h) U).hom
            (((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).invariantPushforwardι
                (𝒜.regZeroSetOverlapFootprint h)
                (𝒜.regZeroSetOverlapFootprint_restrictAction h)).hom.app (op U)
              ((𝒜.regZeroSetOverlapSliceVirtualOrientationIso k h).inv.hom.app (op U)
                (((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J :
                  Opens (TopCat.of X)).sheafRestrict.map
                    (𝒜.virtualOrientationRelBoundaryι k)).hom.app (op U) s))))) := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  have := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
  let := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
    (𝒜.regLocusSlice h)
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  rw [regZeroSetOverlapSliceInvariantKIso_def, Iso.trans_hom, Iso.trans_hom]
  refine (congrArg Subtype.val (NatTrans.comp_app_apply (C := (Compacts _)ᵒᵖ)
    (D := ModuleCat.{w} k) _ _ (op K) _)).trans ?_
  refine (Functor.coe_fixedSubfunctorIsoConj_hom_app_apply _ _ _).trans ?_
  -- `erw`: the K-presheaf maps are applied to germs of sheaves on `W` and on `L`, the same only
  -- after unfolding `sheafToPresheaf` and `KPresheaf.pushforward`
  erw [Presheaf.kGerm_toKPresheafFunctorMapApp_apply]
  erw [EquivariantStructure.coe_toKPresheafInvariantPushforwardIso_hom_app_kGerm_apply]
  rfl
end DimensionZero

end TauCeti.ImplicitAtlasWithBoundary

end
