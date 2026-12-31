/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceRelBoundary
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pullback
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Compose
public import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Closed
public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph

/-!
# The K-sheaves of `j_! j^* 𝓞_IJ` and `𝓞_IJ` on the zeros above `V_I ∩ V_J`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J`. Notation as in
`PartialComplex/OverlapSliceRelBoundary.lean`: `L` is the preimage in `Z_J` of the open
`footprintInter J I` of `V_J`, `Y_IJ = regLocusSlice h` the slice of `X_J^reg` over `X_I^reg`,
`c = regZeroSetOverlapSliceMap h : L → Y_IJ` the inclusion,
`𝓞_IJ = regZeroSetOverlapSliceOrientationSheaf k h`, `L° = regZeroSetOverlapInteriorOpens I J`,
and `o = k ⊗ o(E_I)`. Where `regLocusDim I ≠ 0`, `Y_IJ` is charted on a half-space and has an
orientation K-sheaf relative to its boundary, `K ↦ Hₙ(Y_IJ, Y_IJ ∖ K; k)`
(`SymplecticGeometry.orientationRelBoundaryKSheaf`). Where `regLocusDim I = 0`, `Y_IJ` has no
boundary, and it has Tau Ceti's orientation K-sheaf `K ↦ H₀(Y_IJ, Y_IJ ∖ K; k)`
(`TauCeti.orientationKSheaf`) for the charts on `ULift (EuclideanSpace ℝ (Fin (regLocusDim I)))`,
a space of dimension `0`, that the boundaryless model gives (`ModelWithCorners.toHomeomorph`,
`Homeomorph.chartedSpaceComp`).

This file reads the extension by zero `j_! j^* 𝓞_IJ` from `L°` as a K-sheaf on `L`: its value on a
compact `L' ⊆ L` is `Hom(o, Hₙ(Y_IJ, Y_IJ ∖ c(L'); k))`, naturally in `L'`; and, where
`regLocusDim I = 0`, it reads `𝓞_IJ` itself in the same way, with the orientation K-sheaf of
`Y_IJ`. It uses that `L` is locally compact
(`TauCeti.ImplicitAtlasWithBoundary.locallyCompactSpace_regZeroSetOverlap`), so
that sheaves on `L` are K-sheaves (`TopCat.sheafEquivKSheaf`), and that `c` is injective
(`TauCeti.ImplicitAtlasWithBoundary.injective_regZeroSetOverlapSliceMap`), both in
`PartialComplex/OverlapSliceOrientation.lean`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceRelBoundaryKSheafIso k h hf`: for
  `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`, the isomorphism from the K-sheaf of
  `j_! j^* 𝓞_IJ` to the twist `Hom(o, c^* -)` (`TopCat.KSheaf.compose` of `ihom o` and
  `TopCat.KSheaf.pullback` along `c`) of the relative orientation K-sheaf of `Y_IJ`. It is the
  K-sheaf of the inverse of `regZeroSetOverlapSliceRelBoundaryIso`, read through
  `TopCat.Sheaf.sheafEquivKSheafInversePullbackIso` for the injective `c` and
  `TopCat.KSheaf.sheafComposeIso` for the twist, followed by the counit of
  `TopCat.sheafEquivKSheaf`.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceRelBoundaryKSheafIso_hom_app_kGerm`:
  the isomorphism on germs. A section over an open `V` of `Y_IJ` of the relative orientation
  sheaf, pulled back along `c`, twisted, and carried to `j_! j^* 𝓞_IJ` over `c⁻¹(V)` by
  `regZeroSetOverlapSliceRelBoundaryIso`, has as germ along a compact `L' ⊆ c⁻¹(V)` the element
  of `Hom(o, Hₙ(Y_IJ, Y_IJ ∖ c(L'); k))` given by the component of the section on `c(L')`.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceKSheafIso k h h0`: for
  `regLocusDim I = 0`, the isomorphism from the K-sheaf of `𝓞_IJ` to the twist `Hom(o, c^* -)`
  of the orientation K-sheaf of `Y_IJ`. It is the K-sheaf of the twisted pullback along `c` of
  `SymplecticGeometry.orientationSheafIsoOfBoundarylessManifold`, read through the same
  isomorphisms as above.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceKSheafIso_hom_app_kGerm`: the
  isomorphism on germs. A section over an open `V` of `Y_IJ` of the orientation sheaf, pulled
  back along `c` and twisted, a section of `𝓞_IJ` over `c⁻¹(V)`, has as germ along a compact
  `L' ⊆ c⁻¹(V)` the element of `Hom(o, H₀(Y_IJ, Y_IJ ∖ c(L'); k))` given by the component on
  `c(L')` of the section, read in the orientation K-sheaf.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Lemma A.1.8
  (the equivalence of sheaves with K-sheaves), Definition A.6.2 (the orientation
  sheaf relative to the boundary) and Section 4.3 (the local computation of the partial virtual
  complexes), as context.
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

/-- **The K-sheaf of `j_! j^* 𝓞_IJ` as a twisted pullback of the relative orientation K-sheaf of
`Y_IJ`**, for `I ⊆ J` with `f = halfSpaceFunctionalOrZero (regLocusDim I)` nonzero. With
`c = regZeroSetOverlapSliceMap h : L → Y_IJ` and `o = k ⊗ o(E_I)`, this is the isomorphism of
K-sheaves on `L` from the K-sheaf (`TopCat.sheafEquivKSheaf`) of the extension by zero from
`L° = regZeroSetOverlapInteriorOpens I J` of the restriction of
`𝓞_IJ = regZeroSetOverlapSliceOrientationSheaf k h` to the K-sheaf `L' ↦ Hom(o, R(c(L')))`, where
`R` is the orientation K-sheaf `K ↦ Hₙ(Y_IJ, Y_IJ ∖ K; k)` of `Y_IJ` relative to its boundary
(`SymplecticGeometry.orientationRelBoundaryKSheaf`), for the charts
`isNormalCoordinate_regLocusSlice` of `Y_IJ`.

It is the K-sheaf of the inverse of `regZeroSetOverlapSliceRelBoundaryIso`, followed by
`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso` for the injective `c`
(`injective_regZeroSetOverlapSliceMap`) inside the twist, by `TopCat.KSheaf.sheafComposeIso`, and
by the counit of `TopCat.sheafEquivKSheaf`. On germs it is described by
`regZeroSetOverlapSliceRelBoundaryKSheafIso_hom_app_kGerm`. -/
noncomputable def regZeroSetOverlapSliceRelBoundaryKSheafIso {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    (sheafEquivKSheaf (ModuleCat.{w} k) _).functor.obj
        ((Sheaf.extendByZeroRestrictFunctor (𝒜.regZeroSetOverlapSliceOrientationSheaf k h)).obj
          (𝒜.regZeroSetOverlapInteriorOpens I J)) ≅
      (KSheaf.compose (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
            (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
          (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf)) :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  (sheafEquivKSheaf (ModuleCat.{w} k) _).functor.mapIso
      ((𝒜.regZeroSetOverlapSliceRelBoundaryIso k h hf).symm ≪≫
        (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
          ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).mapIso
              (eqToIso (orientationRelBoundarySheaf_def k (𝒜.regLocusSlice h) hf)) ≪≫
            (Sheaf.sheafEquivKSheafInversePullbackIso
              (𝒜.injective_regZeroSetOverlapSliceMap h)).app
                (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf)) ≪≫
        (KSheaf.sheafComposeIso _).app _) ≪≫
    (sheafEquivKSheaf (ModuleCat.{w} k) _).counitIso.app _

theorem regZeroSetOverlapSliceRelBoundaryKSheafIso_def {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    𝒜.regZeroSetOverlapSliceRelBoundaryKSheafIso k h hf =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (𝒜.regLocusSlice h)
      (sheafEquivKSheaf (ModuleCat.{w} k) _).functor.mapIso
          ((𝒜.regZeroSetOverlapSliceRelBoundaryIso k h hf).symm ≪≫
            (sheafCompose _
                (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
              ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).mapIso
                  (eqToIso (orientationRelBoundarySheaf_def k (𝒜.regLocusSlice h) hf)) ≪≫
                (Sheaf.sheafEquivKSheafInversePullbackIso
                  (𝒜.injective_regZeroSetOverlapSliceMap h)).app
                    (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf)) ≪≫
            (KSheaf.sheafComposeIso _).app _) ≪≫
        (sheafEquivKSheaf (ModuleCat.{w} k) _).counitIso.app _ :=
  (rfl)

/-- **`regZeroSetOverlapSliceRelBoundaryKSheafIso` on germs**, for `I ⊆ J` with
`halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`. Let `V` be an open of `Y_IJ` and `L'` a compact
subset of `c⁻¹(V)`, `c = regZeroSetOverlapSliceMap h`. Take a section over `V` of the relative
orientation sheaf `orientationRelBoundarySheaf` of `Y_IJ`, pull it back to `c⁻¹(V)` by the unit of
the adjunction, apply `Hom(o, -)`, `o = k ⊗ o(E_I)`, and carry the result to `j_! j^* 𝓞_IJ` by
`regZeroSetOverlapSliceRelBoundaryIso`. Its germ along `L'`, sent by the isomorphism to
`Hom(o, Hₙ(Y_IJ, Y_IJ ∖ c(L'); k))` (through `TopCat.KSheaf.compose_obj_obj_obj`), is `Hom(o, -)`
applied to the component of the section on `c(L')`, read as a value of the pulled-back K-sheaf on
`L'` (`TopCat.KSheaf.pullback_obj_obj_obj`). The section of the relative orientation sheaf is read
as a section of the local homology K-presheaf by `orientationRelBoundarySheaf_presheaf`. -/
theorem regZeroSetOverlapSliceRelBoundaryKSheafIso_hom_app_kGerm {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (V : Opens (TopCat.of (𝒜.regLocusSlice h)))
    (L' : Compacts (TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
      (𝒜.footprintInter J I))))
    (hL : (L' : Set (TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
      (𝒜.footprintInter J I)))) ⊆ (Opens.map (𝒜.regZeroSetOverlapSliceMap h)).obj V) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
        ((Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetOverlapSliceMap h)
          (orientationRelBoundarySheaf k (𝒜.regLocusSlice h) hf)).app (op V)) ≫
      (𝒜.regZeroSetOverlapSliceRelBoundaryIso k h hf).hom.hom.app
        (op ((Opens.map (𝒜.regZeroSetOverlapSliceMap h)).obj V)) ≫
      Presheaf.kGerm _ L' _ hL ≫
      (𝒜.regZeroSetOverlapSliceRelBoundaryKSheafIso k h hf).hom.hom.app (op L') ≫
      eqToHom (KSheaf.compose_obj_obj_obj _ _ (op L')) =
    (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
      (eqToHom (congrArg (fun P ↦ P.obj (op V))
          (orientationRelBoundarySheaf_presheaf k (𝒜.regLocusSlice h) hf)) ≫
        (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf).obj.kRestrict V
          (L'.map _ (𝒜.regZeroSetOverlapSliceMap h).hom.continuous)
          (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL) ≫
        eqToHom (KSheaf.pullback_obj_obj_obj
          (𝒜.injective_regZeroSetOverlapSliceMap h) _ L').symm) := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  rw [regZeroSetOverlapSliceRelBoundaryKSheafIso_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    ObjectProperty.FullSubcategory.comp_hom]
  -- `erw` here and below: the sheaves on `L` are those on `TopCat.of L`, and the composites are
  -- taken there, while `extendByZeroRestrictFunctor` and `sheafCompose` give sheaves on `L` for the
  -- topology of the subtype, the same only by unfolding `TopCat.of`. The counit of
  -- `sheafEquivKSheaf` sends the germ along `L'` to the component on `L'`.
  erw [NatTrans.comp_app, sheafEquivKSheaf_functor_map_hom,
    sheafEquivKSheaf_counitIso_hom_app_hom, Category.assoc, Presheaf.toKPresheafFunctorMap_app,
    Presheaf.kGerm_toKPresheafFunctorMapApp_assoc, KPresheaf.kGerm_toPresheafCounit_app_assoc]
  -- the isomorphism `regZeroSetOverlapSliceRelBoundaryIso` cancels with its inverse
  have hcancel : ∀ {P Q R : Sheaf (Opens.grothendieckTopology (TopCat.of
      ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))))
        (ModuleCat.{w} k)}
      (e : P ≅ Q) (g : P ⟶ R) (U), e.hom.hom.app U ≫ (e.inv ≫ g).hom.app U = g.hom.app U :=
    fun e g U ↦ by
      rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_assoc]
  erw [Iso.symm_hom,
    ← Category.assoc ((𝒜.regZeroSetOverlapSliceRelBoundaryIso k h hf).hom.hom.app _), hcancel]
  -- the twist commutes with taking components on compact sets
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    KSheaf.sheafComposeIso_hom_app_hom_app_kRestrict]
  rw [sheafCompose_map_hom, Functor.whiskerRight_app]
  erw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  -- moving the `eqToHom` of `orientationRelBoundarySheaf_def` before the unit
  have hunit : ∀ (P : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of (𝒜.regLocusSlice h)))
      (e : P = (sheafEquivKSheaf (ModuleCat.{w} k) _).inverse.obj
        (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf)),
      (Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetOverlapSliceMap h) P).app (op V) ≫
        ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).map
          (eqToHom e)).hom.app (op ((Opens.map (𝒜.regZeroSetOverlapSliceMap h)).obj V)) =
      eqToHom (congrArg (fun P ↦ P.presheaf.obj (op V)) e) ≫
        (Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetOverlapSliceMap h) _).app (op V) := by
    rintro _ rfl
    simp
  -- the pullback along `c` reads a section on `c⁻¹(V)` through its components on `c(L')`
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, eqToIso.hom, Category.assoc,
    reassoc_of% (hunit _ (orientationRelBoundarySheaf_def k (𝒜.regLocusSlice h) hf)),
    Sheaf.sheafEquivKSheafInversePullbackIso_hom_app_kRestrict]
  rw [eqToHom_trans_assoc]
  -- the two sides differ only in how the map `c` and the `eqToHom` between equal objects are
  -- written
  rfl

/-- **The K-sheaf of `𝓞_IJ` as a twisted pullback of the orientation K-sheaf of `Y_IJ`**, for
`I ⊆ J` with `regLocusDim I = 0`. Then the model of `Y_IJ = regLocusSlice h` is boundaryless
(`modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero`), so `Y_IJ` is a manifold without
boundary, and it is also charted on `ULift (EuclideanSpace ℝ (Fin (regLocusDim I)))`, a space of
dimension `0`, through the model (`ModelWithCorners.toHomeomorph` and
`Homeomorph.chartedSpaceComp`). With
`c = regZeroSetOverlapSliceMap h : L → Y_IJ` and `o = k ⊗ o(E_I)`, this is the isomorphism of
K-sheaves on `L` from the K-sheaf (`TopCat.sheafEquivKSheaf`) of
`𝓞_IJ = regZeroSetOverlapSliceOrientationSheaf k h` to the K-sheaf `L' ↦ Hom(o, R(c(L')))`, where
`R` is Tau Ceti's orientation K-sheaf `K ↦ H₀(Y_IJ, Y_IJ ∖ K; k)` of `Y_IJ`
(`TauCeti.orientationKSheaf`) for those charts.

It is the K-sheaf of the twist of the pullback along `c` of
`SymplecticGeometry.orientationSheafIsoOfBoundarylessManifold`, followed by
`TopCat.Sheaf.sheafEquivKSheafInversePullbackIso` for the injective `c`
(`injective_regZeroSetOverlapSliceMap`) inside the twist, by `TopCat.KSheaf.sheafComposeIso`, and
by the counit of `TopCat.sheafEquivKSheaf`. On germs it is described by
`regZeroSetOverlapSliceKSheafIso_hom_app_kGerm`. -/
noncomputable def regZeroSetOverlapSliceKSheafIso {I J : Finset A} (h : I ⊆ J)
    (h0 : 𝒜.regLocusDim I = 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
    letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
      (𝒜.regLocusSlice h)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    (sheafEquivKSheaf (ModuleCat.{w} k) _).functor.obj
        (𝒜.regZeroSetOverlapSliceOrientationSheaf k h) ≅
      (KSheaf.compose (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        ((KSheaf.pullback (𝒜.regZeroSetOverlapSliceMap h)
            (𝒜.injective_regZeroSetOverlapSliceMap h)).obj
          (TauCeti.orientationKSheaf (ModuleCat.of k k) (𝒜.regLocusSlice h)
            (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))))) :=
  letI := 𝒜.regLocusChartedSpace J
  letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
  letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
    (𝒜.regLocusSlice h)
  haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  (sheafEquivKSheaf (ModuleCat.{w} k) _).functor.mapIso
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
          ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).mapIso
              (orientationSheafIsoOfBoundarylessManifold k (𝒜.regLocusSlice h)
                (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))) ≪≫
            (Sheaf.sheafEquivKSheafInversePullbackIso
              (𝒜.injective_regZeroSetOverlapSliceMap h)).app _) ≪≫
        (KSheaf.sheafComposeIso _).app _) ≪≫
    (sheafEquivKSheaf (ModuleCat.{w} k) _).counitIso.app _

theorem regZeroSetOverlapSliceKSheafIso_def {I J : Finset A} (h : I ⊆ J)
    (h0 : 𝒜.regLocusDim I = 0) :
    𝒜.regZeroSetOverlapSliceKSheafIso k h h0 =
      letI := 𝒜.regLocusChartedSpace J
      letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
      haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
      letI := (modelWithCornersHalfSpaceOrSelf.{w}
        (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp (𝒜.regLocusSlice h)
      haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
        (𝒜.regLocusSlice h)
      (sheafEquivKSheaf (ModuleCat.{w} k) _).functor.mapIso
          ((sheafCompose _
                (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
              ((Sheaf.pullback (ModuleCat.{w} k) (𝒜.regZeroSetOverlapSliceMap h)).mapIso
                  (orientationSheafIsoOfBoundarylessManifold k (𝒜.regLocusSlice h)
                    (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))) ≪≫
                (Sheaf.sheafEquivKSheafInversePullbackIso
                  (𝒜.injective_regZeroSetOverlapSliceMap h)).app _) ≪≫
            (KSheaf.sheafComposeIso _).app _) ≪≫
        (sheafEquivKSheaf (ModuleCat.{w} k) _).counitIso.app _ :=
  (rfl)

/-- **`regZeroSetOverlapSliceKSheafIso` on germs**, for `I ⊆ J` with `regLocusDim I = 0`. Let `V`
be an open of `Y_IJ` and `L'` a compact subset of `c⁻¹(V)`, `c = regZeroSetOverlapSliceMap h`.
Take a section over `V` of the orientation sheaf `orientationSheaf` of `Y_IJ`, pull it back to
`c⁻¹(V)` by the unit of the adjunction and apply `Hom(o, -)`, `o = k ⊗ o(E_I)`: this is a section
of `𝓞_IJ` over `c⁻¹(V)`. Its germ along `L'`, sent by the isomorphism to
`Hom(o, H₀(Y_IJ, Y_IJ ∖ c(L'); k))` (through `TopCat.KSheaf.compose_obj_obj_obj`), is `Hom(o, -)`
applied to the component on `c(L')` of the section, read as a section of the orientation K-sheaf
of `Y_IJ` by `SymplecticGeometry.orientationSheafIsoOfBoundarylessManifold`, and then as a value
of the pulled-back K-sheaf on `L'` (`TopCat.KSheaf.pullback_obj_obj_obj`). -/
theorem regZeroSetOverlapSliceKSheafIso_hom_app_kGerm {I J : Finset A} (h : I ⊆ J)
    (h0 : 𝒜.regLocusDim I = 0) (V : Opens (TopCat.of (𝒜.regLocusSlice h)))
    (L' : Compacts (TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
      (𝒜.footprintInter J I))))
    (hL : (L' : Set (TopCat.of ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj
      (𝒜.footprintInter J I)))) ⊆ (Opens.map (𝒜.regZeroSetOverlapSliceMap h)).obj V) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
    letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
      (𝒜.regLocusSlice h)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
        ((Sheaf.pullbackPushforwardUnit (𝒜.regZeroSetOverlapSliceMap h)
          (orientationSheaf k (𝒜.regLocusSlice h)
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))).app (op V)) ≫
      Presheaf.kGerm (𝒜.regZeroSetOverlapSliceOrientationSheaf k h).presheaf L'
        ((Opens.map (𝒜.regZeroSetOverlapSliceMap h)).obj V) hL ≫
      (𝒜.regZeroSetOverlapSliceKSheafIso k h h0).hom.hom.app (op L') ≫
      eqToHom (KSheaf.compose_obj_obj_obj _ _ (op L')) =
    (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
      ((orientationSheafIsoOfBoundarylessManifold k (𝒜.regLocusSlice h)
          (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))).hom.hom.app (op V) ≫
        eqToHom (sheafEquivKSheaf_inverse_obj_obj_obj _ _ _ V) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) (𝒜.regLocusSlice h)
            (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))).obj.kRestrict V
          (L'.map _ (𝒜.regZeroSetOverlapSliceMap h).hom.continuous)
          (by rw [Compacts.coe_map]; exact Set.image_subset_iff.2 hL) ≫
        eqToHom (KSheaf.pullback_obj_obj_obj
          (𝒜.injective_regZeroSetOverlapSliceMap h) _ L').symm) := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  have := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
  let := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
    (𝒜.regLocusSlice h)
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  rw [regZeroSetOverlapSliceKSheafIso_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    ObjectProperty.FullSubcategory.comp_hom]
  -- `erw` here and below, as in `regZeroSetOverlapSliceRelBoundaryKSheafIso_hom_app_kGerm`: the
  -- composites are taken in sheaves on `TopCat.of L`, while `sheafCompose` gives sheaves on `L`
  -- for the topology of the subtype. The counit of `sheafEquivKSheaf` sends the germ along `L'`
  -- to the component on `L'`.
  erw [NatTrans.comp_app, sheafEquivKSheaf_functor_map_hom,
    sheafEquivKSheaf_counitIso_hom_app_hom, Category.assoc, Presheaf.toKPresheafFunctorMap_app,
    Presheaf.kGerm_toKPresheafFunctorMapApp_assoc, KPresheaf.kGerm_toPresheafCounit_app_assoc]
  -- the twist commutes with taking components on compact sets
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    KSheaf.sheafComposeIso_hom_app_hom_app_kRestrict]
  rw [sheafCompose_map_hom, Functor.whiskerRight_app]
  erw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  -- the comparison of the orientation sheaves passes through the unit by naturality, and the
  -- pullback along `c` reads a section on `c⁻¹(V)` through its components on `c(L')`; the two
  -- sides then agree up to unfolding, and `erw` closes the goal by `rfl`
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc,
    ← Sheaf.pullbackPushforwardUnit_naturality_app_assoc,
    Sheaf.sheafEquivKSheafInversePullbackIso_hom_app_kRestrict]

end TauCeti.ImplicitAtlasWithBoundary

end
