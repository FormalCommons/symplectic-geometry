/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.OverlapSliceRelBoundary
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Pullback
public import SymplecticGeometry.Topology.Sheaves.KSheaf.Compose
public import SymplecticGeometry.Topology.Sheaves.Equivariant.InvariantPushforwardKSheaf
public import SymplecticGeometry.Algebra.Category.ModuleCat.Monoidal.Closed
public import TauCeti.Geometry.Manifold.ModelTransport.Homeomorph
import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.PullbackKSheaf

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
  `TopCat.KSheaf.sheafComposePullbackIso` for the twisted pullback along the injective `c`,
  followed by the counit of `TopCat.sheafEquivKSheaf`.
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOverlapSliceRelBoundaryKSheafIso_hom_app_kGerm`:
  the isomorphism on germs. A section over an open `V` of `Y_IJ` of the relative orientation
  sheaf, pulled back along `c`, twisted, and carried to `j_! j^* 𝓞_IJ` over `c⁻¹(V)` by
  `regZeroSetOverlapSliceRelBoundaryIso`, has as germ along a compact `L' ⊆ c⁻¹(V)` the element
  of `Hom(o, Hₙ(Y_IJ, Y_IJ ∖ c(L'); k))` given by the component of the section on `c(L')`.
* `kPushforwardAction_app_comp_regZeroSetOverlapSliceRelBoundaryKSheafIso_hom_app`, in the same
  namespace: the isomorphism is `Γ_J`-equivariant on germs. For a compact `K ⊆ W = V_I ⊓ V_J`,
  with `φ = regZeroSetOverlapFootprint h`, the action of `g ∈ Γ_J` on the germs of
  `j_! j^* 𝓞_IJ` along `φ⁻¹(K)` (`SymplecticGeometry.EquivariantStructure.kPushforwardAction`)
  becomes, on `Hom(o, Hₙ(Y_IJ, Y_IJ ∖ c(φ⁻¹ K); k))`, the map `ψ ↦ a ∘ ψ ∘ τ(g⁻¹)`, where `a`
  is induced on local homology by the action of `g` on `Y_IJ` and `τ` is the action on `o`
  through `Γ_J → Γ_I`. It follows from the equivariance of `regZeroSetOverlapSliceRelBoundaryIso`
  (`isHom_regZeroSetOverlapSliceRelBoundaryIso_hom`) and the computation of the action on the
  K-sheaf of a twisted pullback
  (`SymplecticGeometry.EquivariantStructure.twist_pullback_kPushforwardAction_app_comp`).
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
* `kPushforwardAction_app_comp_regZeroSetOverlapSliceKSheafIso_hom_app`, in the same namespace:
  this isomorphism is `Γ_J`-equivariant on germs, as in the case `regLocusDim I ≠ 0` above. On
  `Hom(o, H₀(Y_IJ, Y_IJ ∖ c(φ⁻¹ K); k))`, read through `TauCeti.orientationKSheaf_obj`, the action
  of `g` on the germs of `𝓞_IJ` along `φ⁻¹(K)` becomes `ψ ↦ a ∘ ψ ∘ τ(g⁻¹)`, with `a` and `τ` as
  there. It follows from the computation of the action on the K-sheaf of a twisted pullback, for a
  sheaf isomorphic to that of a K-sheaf
  (`SymplecticGeometry.EquivariantStructure.twist_pullback_kPushforwardAction_app_comp_of_iso`),
  and from the action of `SymplecticGeometry.orientationSheafEquivariantStructure` on components
  at compact sets (`SymplecticGeometry.orientationSheafEquivariantStructure_iso_hom_app_kRestrict`).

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
`TopCat.KSheaf.sheafComposePullbackIso` for the twisted pullback along the injective `c`
(`injective_regZeroSetOverlapSliceMap`), and by the counit of `TopCat.sheafEquivKSheaf`. On germs
it is described by `regZeroSetOverlapSliceRelBoundaryKSheafIso_hom_app_kGerm`. -/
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
        KSheaf.sheafComposePullbackIso _ (𝒜.injective_regZeroSetOverlapSliceMap h)
          (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf)) ≪≫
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
            KSheaf.sheafComposePullbackIso _ (𝒜.injective_regZeroSetOverlapSliceMap h)
              (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf)) ≪≫
        (sheafEquivKSheaf (ModuleCat.{w} k) _).counitIso.app _ :=
  (rfl)

/-- The morphism of `regZeroSetOverlapSliceRelBoundaryKSheafIso` as a composite of three: the
K-sheaf morphism of the inverse of `regZeroSetOverlapSliceRelBoundaryIso`, that of
`TopCat.KSheaf.sheafComposePullbackIso`, and the counit of `TopCat.sheafEquivKSheaf`. -/
-- Proved by a term, not by `rw` or `simp`: the inverse of `regZeroSetOverlapSliceRelBoundaryIso`
-- ends at the relative orientation sheaf and `KSheaf.sheafComposePullbackIso` starts at the sheaf
-- of `orientationRelBoundaryKSheaf`, which agree only by unfolding `orientationRelBoundarySheaf`,
-- so `Functor.map_comp` cannot be rewritten at the junction.
theorem regZeroSetOverlapSliceRelBoundaryKSheafIso_hom {I J : Finset A} (h : I ⊆ J)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    (𝒜.regZeroSetOverlapSliceRelBoundaryKSheafIso k h hf).hom =
      (sheafEquivKSheaf (ModuleCat.{w} k) _).functor.map
          (𝒜.regZeroSetOverlapSliceRelBoundaryIso k h hf).inv ≫
        (sheafEquivKSheaf (ModuleCat.{w} k) _).functor.map
          (KSheaf.sheafComposePullbackIso _ (𝒜.injective_regZeroSetOverlapSliceMap h)
            (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf)).hom ≫
        (sheafEquivKSheaf (ModuleCat.{w} k) _).counitIso.hom.app _ := by
  let := 𝒜.regLocusChartedSpace J
  let := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
  have := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    (𝒜.regLocusSlice h)
  rw [regZeroSetOverlapSliceRelBoundaryKSheafIso_def]
  exact (eq_whisker (Functor.map_comp (sheafEquivKSheaf (ModuleCat.{w} k) _).functor
      (𝒜.regZeroSetOverlapSliceRelBoundaryIso k h hf).inv
      (KSheaf.sheafComposePullbackIso _ (𝒜.injective_regZeroSetOverlapSliceMap h)
        (orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf)).hom) _).trans
    (Category.assoc _ _ _)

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
  rw [regZeroSetOverlapSliceRelBoundaryKSheafIso_def, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom]
  -- The counit of `sheafEquivKSheaf` sends the germ along `L'` to the component on `L'`. The
  -- sheaves on `L` are those on `TopCat.of L`, and the composites are taken there, while
  -- `extendByZeroRestrictFunctor` and `sheafCompose` give sheaves on `L` for the topology of the
  -- subtype, the same only by unfolding `TopCat.of`; so `rw` cannot use the lemma, `refine`
  -- applies it behind the maps before the germ, and `erw` is used below.
  refine (whisker_eq _ (whisker_eq _
    (kGerm_sheafEquivKSheaf_functor_map_comp_counitIso_hom_app_assoc (C := ModuleCat.{w} k) _ L' _
      hL _))).trans ?_
  -- the isomorphism `regZeroSetOverlapSliceRelBoundaryIso` cancels with its inverse
  have hcancel : ∀ {P Q R : Sheaf (Opens.grothendieckTopology (TopCat.of
      ((Opens.map (ofHom (𝒜.regZeroSetFootprint J))).obj (𝒜.footprintInter J I))))
        (ModuleCat.{w} k)}
      (e : P ≅ Q) (g : P ⟶ R) (U), e.hom.hom.app U ≫ (e.inv ≫ g).hom.app U = g.hom.app U :=
    fun e g U ↦ by
      rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_assoc]
  erw [Iso.trans_hom, Iso.symm_hom,
    ← Category.assoc ((𝒜.regZeroSetOverlapSliceRelBoundaryIso k h hf).hom.hom.app _), hcancel]
  -- the twisted pullback along `c` reads a section on `c⁻¹(V)` through its components on `c(L')`;
  -- `exact`: the lemma is about the unit at the sheaf of `orientationRelBoundaryKSheaf`, which is
  -- the relative orientation sheaf by unfolding it (`orientationRelBoundarySheaf_def`)
  rw [eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp]
  exact KSheaf.sheafComposePullbackIso_hom_hom_app_kRestrict _ _ _ V L' hL

/-- For `I ⊆ J`, a compact `K ⊆ W = V_I ⊓ V_J` and `g ∈ Γ_J`, the preimage under the action of
`g` on `Y_IJ` of the image `c(φ⁻¹(K))` of the zeros above `K`, `c = regZeroSetOverlapSliceMap h`
and `φ = regZeroSetOverlapFootprint h`, lies in `c(φ⁻¹(K))`. -/
theorem preimage_restrictAction_regZeroSetOverlapSliceMap_image_subset {I J : Finset A}
    (h : I ⊆ J) (g : (α : J) → Γ α)
    (K : Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X))))) :
    restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regLocusSlice h)
        (𝒜.mapsTo_regLocusAct_regLocusSlice h) g ⁻¹'
      ((Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K).map
        (𝒜.regZeroSetOverlapSliceMap h) (𝒜.regZeroSetOverlapSliceMap h).hom.continuous :
          Set (𝒜.regLocusSlice h)) ⊆
      ((Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K).map
        (𝒜.regZeroSetOverlapSliceMap h) (𝒜.regZeroSetOverlapSliceMap h).hom.continuous :
          Set (𝒜.regLocusSlice h)) := by
  intro y hy
  rw [Set.mem_preimage, Compacts.coe_map] at hy
  obtain ⟨x, hx, hxy⟩ := hy
  rw [Compacts.coe_map]
  refine ⟨𝒜.regZeroSetOverlapAct I J g⁻¹ x, ?_, ?_⟩
  · have hp := 𝒜.regZeroSetOverlapFootprint_restrictAction h g⁻¹ x
    simp only [Opens.mk_inf_mk, map_inv, Homeomorph.inv_apply] at hp
    simpa [hp] using hx
  · rw [𝒜.regZeroSetOverlapSliceMap_restrictAction h, hxy]
    simp

/-- **`regZeroSetOverlapSliceRelBoundaryKSheafIso` intertwines the actions of `Γ_J`**, for
`I ⊆ J` with `halfSpaceFunctionalOrZero (regLocusDim I) ≠ 0`. Let `K` be a compact subset of
`W = V_I ⊓ V_J`, `φ = regZeroSetOverlapFootprint h : L → W`, `c = regZeroSetOverlapSliceMap h`,
`C = c(φ⁻¹(K))`, and `g ∈ Γ_J`. On the germs of `j_! j^* 𝓞_IJ` along `φ⁻¹(K)`, `g` acts by
`SymplecticGeometry.EquivariantStructure.kPushforwardAction` for the structure
`SymplecticGeometry.EquivariantStructure.extendByZeroRestrict` induced from
`regZeroSetOverlapSliceOrientationEquivariantStructure`. The component at `φ⁻¹(K)` of the
isomorphism, read in `Hom(o, Hₙ(Y_IJ, Y_IJ ∖ C; k))`, `o = k ⊗ o(E_I)`, through
`TopCat.KSheaf.compose_obj_obj_obj` and `TopCat.KSheaf.pullback_obj_obj_obj`, takes this action
to `ψ ↦ a ∘ ψ ∘ τ(g⁻¹)`. Here `a` is the map `TauCeti.localHomologyMap` induced on the local
homology along `C` by the action of `g` on `Y_IJ` restricted from `X_J^reg`, which maps the
complement of `C` into itself (`preimage_restrictAction_regZeroSetOverlapSliceMap_image_subset`),
and `τ` is the action of `Γ_J` on `o` through `Γ_J → Γ_I`, the twist of
`regZeroSetOverlapSliceOrientationEquivariantStructure`. -/
theorem kPushforwardAction_app_comp_regZeroSetOverlapSliceRelBoundaryKSheafIso_hom_app
    {I J : Finset A} (h : I ⊆ J) (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim I) ≠ 0)
    (g : (α : J) → Γ α)
    (K : Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X))))) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    (((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).extendByZeroRestrict
          (𝒜.regZeroSetOverlapInteriorOpens I J)
          (𝒜.mapsTo_restrictAction_regZeroSetOverlapInteriorOpens h)).kPushforwardAction
        (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h) g).app (op K) ≫
      (𝒜.regZeroSetOverlapSliceRelBoundaryKSheafIso k h hf).hom.hom.app
        (op (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K)) ≫
      eqToHom (KSheaf.compose_obj_obj_obj _ _ _) ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
        (eqToHom (KSheaf.pullback_obj_obj_obj (𝒜.injective_regZeroSetOverlapSliceMap h) _ _)) =
    (𝒜.regZeroSetOverlapSliceRelBoundaryKSheafIso k h hf).hom.hom.app
        (op (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K)) ≫
      eqToHom (KSheaf.compose_obj_obj_obj _ _ _) ≫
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
  -- the inverse of `regZeroSetOverlapSliceRelBoundaryIso` is equivariant, so it moves the action
  -- to the twisted pullback of the structure of the relative orientation sheaf
  have h1 := NatTrans.congr_app ((𝒜.isHom_regZeroSetOverlapSliceRelBoundaryIso_hom k h hf).inv
    |>.kPushforwardAction_comp (𝒜.regZeroSetOverlapFootprint h)
      (𝒜.regZeroSetOverlapFootprint_restrictAction h)
      (𝒜.isProperMap_regZeroSetOverlapFootprint h) g) (op K)
  -- there the action is computed on the components, where `g` acts by `localHomologyMap`
  have h2 := EquivariantStructure.twist_pullback_kPushforwardAction_app_comp
    (R := orientationRelBoundaryKSheaf k (𝒜.regLocusSlice h) hf)
    (𝒜.injective_regZeroSetOverlapSliceMap h) (𝒜.regZeroSetOverlapSliceMap_restrictAction h)
    (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
    (𝒜.isProperMap_regZeroSetOverlapFootprint h)
    (orientationRelBoundarySheafEquivariantStructure k (𝒜.regLocusSlice h) hf
      (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regLocusSlice h)
        (𝒜.mapsTo_regLocusAct_regLocusSlice h)))
    (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
      (Finset.restrict₂MonoidHom Γ h)) g K _
    (fun V hV hV' ↦ by
      rw [eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp,
        eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp]
      -- `exact`: the sections of the relative orientation sheaf are those of the sheaf of
      -- `orientationRelBoundaryKSheaf` by unfolding it (`orientationRelBoundarySheaf_def`)
      exact orientationRelBoundarySheafEquivariantStructure_iso_hom_app_kRestrict k
        (𝒜.regLocusSlice h) hf _ g V _ hV _ hV'
        (𝒜.preimage_restrictAction_regZeroSetOverlapSliceMap_image_subset h g K))
  rw [NatTrans.comp_app, NatTrans.comp_app] at h1
  -- the isomorphism is the K-sheaf of the inverse of `regZeroSetOverlapSliceRelBoundaryIso`,
  -- followed by the identification of the twisted pullback that `h2` is about
  rw [regZeroSetOverlapSliceRelBoundaryKSheafIso_hom, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app]
  -- a term, not `rw`: the composites meet at the junction of
  -- `regZeroSetOverlapSliceRelBoundaryKSheafIso_hom`. The component at
  -- `φ⁻¹(K)` of the K-sheaf morphism of a morphism of sheaves is the component at `K` of its
  -- pushforward to `W`, which `h1` is about, by definition only.
  exact (whisker_eq _ (Category.assoc _ _ _)).trans <| (Category.assoc _ _ _).symm.trans <|
    (eq_whisker h1 _).trans <| (Category.assoc _ _ _).trans <| (whisker_eq _ h2).trans
      (Category.assoc _ _ _).symm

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
`TopCat.KSheaf.sheafComposePullbackIso` for the twisted pullback along the injective `c`
(`injective_regZeroSetOverlapSliceMap`), and by the counit of `TopCat.sheafEquivKSheaf`. On germs
it is described by `regZeroSetOverlapSliceKSheafIso_hom_app_kGerm`. -/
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
                (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))) ≪≫
        KSheaf.sheafComposePullbackIso _ (𝒜.injective_regZeroSetOverlapSliceMap h) _) ≪≫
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
                    (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))) ≪≫
            KSheaf.sheafComposePullbackIso _ (𝒜.injective_regZeroSetOverlapSliceMap h) _) ≪≫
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
  rw [regZeroSetOverlapSliceKSheafIso_def, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  -- The counit of `sheafEquivKSheaf` sends the germ along `L'` to the component on `L'`. As in
  -- `regZeroSetOverlapSliceRelBoundaryKSheafIso_hom_app_kGerm`, the composites are taken in
  -- sheaves on `TopCat.of L`, while `sheafCompose` gives sheaves on `L` for the topology of the
  -- subtype; so `refine` applies the lemma behind the map before the germ, and `erw` is used
  -- below.
  refine (whisker_eq _
    (kGerm_sheafEquivKSheaf_functor_map_comp_counitIso_hom_app_assoc (C := ModuleCat.{w} k) _ L' _
      hL _)).trans ?_
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  -- the comparison of the orientation sheaves passes through the unit by naturality, and the
  -- twisted pullback along `c` reads a section on `c⁻¹(V)` through its components on `c(L')`;
  -- the two sides then agree up to unfolding, and `erw` closes the goal by `rfl`
  erw [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app]
  rw [sheafCompose_map_hom, Functor.whiskerRight_app]
  erw [Category.assoc, ← Functor.map_comp_assoc, ← Sheaf.pullbackPushforwardUnit_naturality_app,
    Functor.map_comp, Category.assoc, eqToHom_sheafEquivKSheaf_inverse_obj_obj_obj_comp,
    KSheaf.sheafComposePullbackIso_hom_hom_app_kRestrict, ← Functor.map_comp]


/-- **`regZeroSetOverlapSliceKSheafIso` intertwines the actions of `Γ_J`**, for `I ⊆ J` with
`regLocusDim I = 0`. Let `K` be a compact subset of `W = V_I ⊓ V_J`,
`φ = regZeroSetOverlapFootprint h : L → W`, `c = regZeroSetOverlapSliceMap h`, `C = c(φ⁻¹(K))`,
and `g ∈ Γ_J`. On the germs of `𝓞_IJ` along `φ⁻¹(K)`, `g` acts by
`SymplecticGeometry.EquivariantStructure.kPushforwardAction` for the structure
`regZeroSetOverlapSliceOrientationEquivariantStructure`. The component at `φ⁻¹(K)` of the
isomorphism, read in `Hom(o, H₀(Y_IJ, Y_IJ ∖ C; k))`, `o = k ⊗ o(E_I)`, through
`TopCat.KSheaf.compose_obj_obj_obj`, `TopCat.KSheaf.pullback_obj_obj_obj` and
`TauCeti.orientationKSheaf_obj`, takes this action to `ψ ↦ a ∘ ψ ∘ τ(g⁻¹)`. Here `a` is the map
`TauCeti.localHomologyMap` induced on the local homology along `C` by the action of `g` on `Y_IJ`
restricted from `X_J^reg`, which maps the complement of `C` into itself
(`preimage_restrictAction_regZeroSetOverlapSliceMap_image_subset`), and `τ` is the action of
`Γ_J` on `o` through `Γ_J → Γ_I`, the twist of
`regZeroSetOverlapSliceOrientationEquivariantStructure`. -/
theorem kPushforwardAction_app_comp_regZeroSetOverlapSliceKSheafIso_hom_app
    {I J : Finset A} (h : I ⊆ J) (h0 : 𝒜.regLocusDim I = 0) (g : (α : J) → Γ α)
    (K : Compacts (TopCat.of ((𝒜.footprintOpens I ⊓ 𝒜.footprintOpens J : Opens (TopCat.of X))))) :
    letI := 𝒜.regLocusChartedSpace J
    letI := (𝒜.isNormalCoordinate_regLocusSlice h).chartedSpace
    haveI := modelWithCornersHalfSpaceOrSelf_boundaryless_of_eq_zero.{w} h0
    letI := (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)).toHomeomorph.chartedSpaceComp
      (𝒜.regLocusSlice h)
    haveI := ChartedSpace.locallyCompactSpace (HalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (𝒜.regLocusSlice h)
    ((𝒜.regZeroSetOverlapSliceOrientationEquivariantStructure k h).kPushforwardAction
        (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
        (𝒜.isProperMap_regZeroSetOverlapFootprint h) g).app (op K) ≫
      (𝒜.regZeroSetOverlapSliceKSheafIso k h h0).hom.hom.app
        (op (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K)) ≫
      eqToHom (KSheaf.compose_obj_obj_obj _ _ _) ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
        (eqToHom (KSheaf.pullback_obj_obj_obj (𝒜.injective_regZeroSetOverlapSliceMap h) _ _) ≫
          eqToHom (congrArg (fun P ↦ P.obj (op ((Compacts.properPreimage
              (𝒜.isProperMap_regZeroSetOverlapFootprint h) K).map (𝒜.regZeroSetOverlapSliceMap h)
                (𝒜.regZeroSetOverlapSliceMap h).hom.continuous)))
            (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) (𝒜.regLocusSlice h)
              (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I))))))) =
    (𝒜.regZeroSetOverlapSliceKSheafIso k h h0).hom.hom.app
        (op (Compacts.properPreimage (𝒜.isProperMap_regZeroSetOverlapFootprint h) K)) ≫
      eqToHom (KSheaf.compose_obj_obj_obj _ _ _) ≫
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
  have h2 := EquivariantStructure.twist_pullback_kPushforwardAction_app_comp_of_iso
    (𝒜.injective_regZeroSetOverlapSliceMap h) (𝒜.regZeroSetOverlapSliceMap_restrictAction h)
    (𝒜.regZeroSetOverlapFootprint h) (𝒜.regZeroSetOverlapFootprint_restrictAction h)
    (𝒜.isProperMap_regZeroSetOverlapFootprint h)
    (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
      (Finset.restrict₂MonoidHom Γ h))
    (orientationSheafIsoOfBoundarylessManifold k (𝒜.regLocusSlice h)
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))
    (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (restrictAction (Y := TopCat.of (𝒜.regLocus J)) (𝒜.regLocusAct J) (𝒜.regLocusSlice h)
        (𝒜.mapsTo_regLocusAct_regLocusSlice h))) g K _
    (fun V hV hV' ↦ orientationSheafEquivariantStructure_iso_hom_app_kRestrict k
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)) _ g V _ hV _ hV'
      (𝒜.preimage_restrictAction_regZeroSetOverlapSliceMap_image_subset h g K))
  -- `a` above is the map of local homology, read in the orientation K-sheaf; compose with the
  -- identification `TauCeti.orientationKSheaf_obj` at `C` to read it in local homology
  have h3 := h2 =≫ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
    (eqToHom (congrArg (fun P ↦ P.obj (op ((Compacts.properPreimage
      (𝒜.isProperMap_regZeroSetOverlapFootprint h) K).map (𝒜.regZeroSetOverlapSliceMap h)
        (𝒜.regZeroSetOverlapSliceMap h).hom.continuous)))
    (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) (𝒜.regLocusSlice h)
      (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))))))
  rw [regZeroSetOverlapSliceKSheafIso_def,
    regZeroSetOverlapSliceOrientationEquivariantStructure_def,
    Functor.map_comp (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
  -- the two sides of `h3` and of the goal differ only in how their composites are bracketed, and,
  -- on the right, in the identification at `C`, which `key` moves past `MonoidalClosed.pre`
  refine Eq.trans ?_ (h3.trans ?_)
  · refine Eq.trans (whisker_eq _ ?_) (Category.assoc _ _ _).symm
    refine Eq.trans (whisker_eq _ ?_) (Category.assoc _ _ _).symm
    exact (Category.assoc _ _ _).symm
  · have key : ∀ {P Q : ModuleCat.{w} k} (e : P = Q) (l : Q ⟶ Q),
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map
            (eqToHom e ≫ l ≫ eqToHom e.symm) ≫
          (MonoidalClosed.pre (ModuleCat.ofHom
            ((((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
              (Finset.restrict₂MonoidHom Γ h)) g⁻¹))).app P ≫
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map (eqToHom e) =
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map (eqToHom e) ≫
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))).map l ≫
          (MonoidalClosed.pre (ModuleCat.ofHom
            ((((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp
              (Finset.restrict₂MonoidHom Γ h)) g⁻¹))).app Q := by
      rintro _ _ rfl l
      simp
    refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
    refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
    refine (Category.assoc _ _ _).trans (Eq.trans (whisker_eq _ ?_) (Category.assoc _ _ _).symm)
    exact (Category.assoc _ _ _).trans (key _ _)

end TauCeti.ImplicitAtlasWithBoundary

end
