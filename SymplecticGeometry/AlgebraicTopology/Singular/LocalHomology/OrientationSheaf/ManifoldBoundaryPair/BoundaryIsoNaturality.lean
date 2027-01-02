/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
public import SymplecticGeometry.Topology.Sheaves.Pullback.Comp

/-!
# Naturality of the boundary isomorphism of a manifold with boundary, as sheaves

For Tau Ceti's manifolds with boundary `TauCeti.IsManifoldBoundaryPair Y' B' n'` and
`TauCeti.IsManifoldBoundaryPair Y B n` with `n' = n`, a homeomorphism `φ : Y' ≃ₜ Y` and a
homeomorphism `ψ : B' ≃ₜ B` that agrees with `φ` on `B'`, this file shows that the isomorphism
`orientationSheafBoundaryIso` from the inverse image of the orientation sheaf along the
inclusion of the boundary to the orientation sheaf of the boundary commutes with the transports
of orientation sheaves along `φ` and `ψ`, as an equation of morphisms of sheaves on `B'`. The
library had this only on stalks
(`TauCeti.IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafBoundaryIso_hom_naturality`).

## Main results

Both results are in the namespace `TauCeti.IsManifoldBoundaryPair`.

* `orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_inv`: the inverse of the stalk
  isomorphism `orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair` is the stalk map of
  the inverse-image transport `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`,
  read on its source through `TopCat.Sheaf.stalkPullbackIso`.
* `orientationSheafBoundaryIso_hom_naturality`: the naturality of `orientationSheafBoundaryIso`
  under homeomorphisms of pairs, as morphisms of sheaves. Both sides map into the orientation
  sheaf of the boundary `B'`, a manifold without boundary, so they are compared on stalks
  (`orientationSheaf_hom_ext`). There the transports are read through the lemma above, the
  identification `TopCat.Sheaf.pullbackCompIsoOfComm` through
  `TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfComm_hom_app`,
  and the claim becomes `stalkFunctor_map_orientationSheafBoundaryIso_hom_naturality`.
  The statement follows the form of its half-space analogue
  `SymplecticGeometry.orientationSheafBoundaryIso_hom_naturality`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6
  (Definition A.6.2).
-/

public section

open CategoryTheory Manifold Module SymplecticGeometry Topology

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {n : ℤ} {X' : Type w} [TopologicalSpace X'] {Y' B' : Set X'} [T2Space Y']

/-- For a homeomorphism `φ : Y' ≃ₜ Y` between manifolds with boundary of equal dimensions and a
point `y` of `Y'`, the inverse of the stalk isomorphism
`orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair` at `y` is the map on stalks at `y`
of the inverse-image transport `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`,
read on its source through `TopCat.Sheaf.stalkPullbackIso`. -/
theorem orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_inv
    (h : IsManifoldBoundaryPair Y B n) {n' : ℤ} (h' : IsManifoldBoundaryPair Y' B' n')
    (hn : n' = n) (φ : Y' ≃ₜ Y) (y : Y') :
    (h.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn φ y).inv =
      (TopCat.Sheaf.stalkPullbackIso _
          (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom
          (h.orientationSheaf k) y).hom ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
          (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn φ).hom.hom :=
    by
  refine Eq.symm ?_
  have hP : (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn φ).hom =
      ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).homEquiv _ _).symm
        (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn φ).inv := by
    rw [← homEquiv_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom,
      Equiv.symm_apply_apply]
  have hPush :=
    stalkFunctor_map_orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_hom k h h'
      hn φ y _ rfl
  simp only [TopCat.Presheaf.stalkSpecializes_refl, eqToHom_refl, Category.id_comp,
    Category.comp_id] at hPush
  rw [hP, TopCat.Sheaf.stalkFunctor_map_homEquiv_symm_eq_stalkPushforward, Iso.hom_inv_id_assoc]
  refine ((Iso.eq_comp_inv _).2 ?_).trans (Category.id_comp _)
  refine (Category.assoc _ _ _).trans ((whisker_eq _ hPush.symm).trans ?_)
  refine ((TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k)
    ((TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom y)).map_comp
      (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn φ).inv.hom
      (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn φ).hom.hom
      ).symm.trans ?_
  rw [← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id,
    ObjectProperty.FullSubcategory.id_hom]
  exact CategoryTheory.Functor.map_id _ _

/-- **`orientationSheafBoundaryIso` is natural under homeomorphisms of pairs, as morphisms of
sheaves.** Let `(Y', B')` and `(Y, B)` be Hausdorff manifolds with boundary of dimensions `n'` and
`n`, with `n' = n`, in spaces `X'` and `X`, let `φ : Y' ≃ₜ Y` be a homeomorphism, and
`ψ : B' ≃ₜ B` one with `ι' ≫ φ = ψ ≫ ι` for the inclusions `ι' : B' → Y'` and `ι : B → Y`,
that is, one that agrees with `φ` on `B'`. Then, as morphisms of sheaves on `B'` from `ι'^* φ^*` of
the orientation sheaf of `Y` to the orientation sheaf of `B'`: the inverse image along `ι'` of
the transport `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair` of `φ`, followed
by `orientationSheafBoundaryIso` of `(Y', B')`, equals the identification
`ι'^* φ^* ≅ ψ^* ι^*` of `TopCat.Sheaf.pullbackCompIsoOfComm`, followed by the inverse image
along `ψ` of `orientationSheafBoundaryIso` of `(Y, B)` and by the transport of `ψ` between the
orientation sheaves of the boundaries. -/
theorem orientationSheafBoundaryIso_hom_naturality
    {n' : ℤ} (h' : IsManifoldBoundaryPair Y' B' n') (h : IsManifoldBoundaryPair Y B n)
    (hn : n' = n) (φ : Y' ≃ₜ Y) (ψ : B' ≃ₜ B)
    (hsq : TopCat.ofHom (ContinuousMap.inclusion h'.subset) ≫
        (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom =
      (TopCat.isoOfHomeo (X := TopCat.of B') (Y := TopCat.of B) ψ).hom ≫
        TopCat.ofHom (ContinuousMap.inclusion h.subset)) :
    haveI := h.t2Space_boundary
    haveI := h'.t2Space_boundary
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion h'.subset))).map
        (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn φ).hom ≫
      (h'.orientationSheafBoundaryIso k).hom =
    (TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) hsq).hom.app (h.orientationSheaf k) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of B') (Y := TopCat.of B) ψ).hom).map
        (h.orientationSheafBoundaryIso k).hom ≫
      (h.boundary.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h'.boundary
        (by rw [hn]) ψ).hom := by
  have := h.t2Space_boundary
  have := h'.t2Space_boundary
  have hψ : ∀ z, (ψ z : X) = φ (Set.inclusion h'.subset z) := fun z ↦
    congrArg Subtype.val (ConcreteCategory.congr_hom hsq z).symm
  refine h'.boundary.orientationSheaf_hom_ext k fun z _ ↦ ?_
  rw [← cancel_epi ((TopCat.Sheaf.stalkPullbackIso _
      (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom (h.orientationSheaf k)
      (TopCat.ofHom (ContinuousMap.inclusion h'.subset) z)).hom ≫
    (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom (ContinuousMap.inclusion h'.subset)) _ z).hom)]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
  -- `orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_inv`, followed by a morphism
  have hA {Z : ModuleCat.{w} k} (y : Y') (g : (h'.orientationSheaf k).presheaf.stalk y ⟶ Z) :
      (TopCat.Sheaf.stalkPullbackIso _
          (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom
          (h.orientationSheaf k) y).hom ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) y).map
          (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn φ).hom.hom ≫
            g =
      (h.orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn φ y).inv ≫ g :=
    (Category.assoc _ _ _).symm.trans (eq_whisker
      (orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_inv k h h' hn φ y).symm g)
  rw [← TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc, hA,
    TopCat.Sheaf.stalkPullbackIso_hom_comp_stalkFunctor_map_pullbackCompIsoOfComm_hom_app_assoc,
    ← TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc,
    ← orientationSheafStalkIsoOfHomeomorphOfIsManifoldBoundaryPair_inv]
  refine (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 ((Category.assoc _ _ _).trans
    (stalkFunctor_map_orientationSheafBoundaryIso_hom_naturality k h' h hn φ ψ hψ z))).trans ?_)
  simp only [Category.assoc]
  -- `rfl`: the points `ψ z` and `(TopCat.isoOfHomeo ψ).hom z` of `B`, at which the two sides
  -- take the stalks, agree only by unfolding `TopCat.isoOfHomeo`
  rfl

end TauCeti.IsManifoldBoundaryPair

end
