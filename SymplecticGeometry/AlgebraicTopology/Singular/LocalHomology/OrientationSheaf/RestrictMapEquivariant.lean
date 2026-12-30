/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapHomeomorph

/-!
# Equivariance of the restriction map of orientation sheaves

Let `(Y, B)` be a Hausdorff manifold with boundary of dimension `n` inside a Hausdorff space `N`
charted with corners on a model of dimension `n.toNat`, with `Y ∖ B` open in `N`, and let a group
`G` act on `N` through `ρ` and on `Y` through `σ`, compatibly with the inclusion `Y → N`. This
file shows that the restriction map
`TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap`, read in the library's orientation
sheaf of `Y` through `orientationSheaf_def`, is equivariant: from the pullback along the
inclusion of the equivariant structure `SymplecticGeometry.orientationSheafEquivariantStructure`
of the orientation sheaf of `N` for `ρ`, to that of the orientation sheaf of `Y` for `σ`
(`TauCeti.IsManifoldBoundaryPair.isHom_orientationSheafRestrictMap`).

Both sides of the square of an element `g` are morphisms into the orientation sheaf of `Y`, so
they agree once they agree on the stalks at the points of the manifold interior
(`SymplecticGeometry.orientationSheaf_hom_ext`). On the stalk at `σ g x`, the isomorphisms of `g`
of both structures are the stalk isomorphisms along `σ g` and `ρ g`
(`SymplecticGeometry.stalkIsoOfPushforwardIso_orientationSheafEquivariantStructure_iso_hom`),
after `TopCat.Sheaf.stalkPullbackIso` for the pulled-back structure
(`EquivariantStructure.stalkPullbackIso_hom_comp_stalkIsoOfPushforwardIso_pullback_iso_hom`),
and the square is the naturality of the restriction map under homeomorphisms,
`TauCeti.IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafRestrictMap_hom_naturality`, for
`ρ g` and `σ g`.

## Main results

* `TauCeti.IsManifoldBoundaryPair.isHom_orientationSheafRestrictMap`: the restriction map of
  orientation sheaves is equivariant.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Manifold Module SymplecticGeometry Topology

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {n : ℤ} {N : Set X} [T2Space N] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H N]

/-- **The restriction map of orientation sheaves is equivariant.** Let `(Y, B)` be a Hausdorff
manifold with boundary of dimension `n` inside a Hausdorff space `N` charted with corners on a
model `I` whose vector space has dimension `n.toNat`, with `Y ∖ B` open in `N`, and let a group
`G` act on `N` and on `Y` by homeomorphisms, through `ρ` and `σ`, with
`inclusion (σ g y) = ρ g (inclusion y)`. Then `orientationSheafRestrictMap`, read in the library's
orientation sheaf of `Y` for the charts `h.chartedSpace` through `orientationSheaf_def`, is
equivariant, from the pullback along the inclusion `Y → N` of the equivariant structure of the
orientation sheaf of `N` for `ρ` to the equivariant structure of the orientation sheaf of `Y` for
`σ`. -/
theorem isHom_orientationSheafRestrictMap {G : Type*} [Group G]
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat) (ρ : G →* (N ≃ₜ N)) (σ : G →* (Y ≃ₜ Y))
    (hρσ : ∀ g y, ContinuousMap.inclusion hYN (σ g y) = ρ g (ContinuousMap.inclusion hYN y)) :
    letI := h.chartedSpace
    EquivariantStructure.IsHom
      ((orientationSheafEquivariantStructure k I ρ).pullback
        (TopCat.ofHom (ContinuousMap.inclusion hYN)) hρσ)
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) σ)
      (h.orientationSheafRestrictMap k I hYN hopen hE ≫ eqToHom (h.orientationSheaf_def k)) := by
  let := h.chartedSpace
  let f := TopCat.ofHom (ContinuousMap.inclusion hYN)
  set ψ := h.orientationSheafRestrictMap k I hYN hopen hE ≫ eqToHom (h.orientationSheaf_def k)
  refine ⟨fun g ↦ ?_⟩
  -- the two sides of the square of `g`, as morphisms of sheaves into the orientation sheaf of `Y`
  suffices key : (ObjectProperty.homMk ((TopCat.Presheaf.pushforward _
        (TopCat.actionHom (Y := TopCat.of Y) σ g)).map ψ.hom ≫
      ((orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
        σ).iso g).hom) : (TopCat.Sheaf.pushforward _ (TopCat.actionHom (Y := TopCat.of Y) σ g)).obj
          ((TopCat.Sheaf.pullback _ f).obj (SymplecticGeometry.orientationSheaf k N I)) ⟶ _) =
      ObjectProperty.homMk ((((orientationSheafEquivariantStructure k I ρ).pullback f hρσ).iso
        g).hom ≫ ψ.hom) from congrArg (·.hom) key
  refine SymplecticGeometry.orientationSheaf_hom_ext k Y _ fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨x, rfl⟩ := (σ g).surjective y
  simp only [ObjectProperty.homMk_hom]
  have hR := TopCat.Presheaf.stalkFunctor_map_pushforward_map_comp_iso_hom
    (f := TopCat.actionHom (Y := TopCat.of Y) σ g) (σ g).isInducing
    (((orientationSheafEquivariantStructure k I ρ).pullback f hρσ).iso g) (𝟙 _) x
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hR
  refine (TopCat.Presheaf.stalkFunctor_map_pushforward_map_comp_iso_hom
    (f := TopCat.actionHom (Y := TopCat.of Y) σ g) (σ g).isInducing _ ψ.hom
    x).trans ?_
  refine Eq.trans ?_ (CategoryTheory.Functor.map_comp _ _ _).symm
  refine Eq.trans ?_ (eq_whisker hR _).symm
  simp only [Category.assoc]
  refine whisker_eq _ (Eq.trans ?_ (Category.id_comp _).symm)
  refine (cancel_epi (TopCat.Sheaf.stalkPullbackIso _ f
    (SymplecticGeometry.orientationSheaf k N I) x).hom).1 ?_
  refine Eq.trans ?_
    (EquivariantStructure.stalkPullbackIso_hom_comp_stalkIsoOfPushforwardIso_pullback_iso_hom_assoc
    (orientationSheafEquivariantStructure k I ρ) f hρσ g x _).symm
  simp only [stalkIsoOfPushforwardIso_orientationSheafEquivariantStructure_iso_hom]
  have hx : (x : X) ∉ B := by
    have hx' := (σ g).symm.isLocalHomeomorph.mapsTo_modelWithCorners_interior
      (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
      rfl hy
    rw [Homeomorph.symm_apply_apply, h.interior_chartedSpace] at hx'
    exact hx'
  have hψ : ∀ z : Y, (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) z).map ψ.hom =
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) z).map
        (h.orientationSheafRestrictMap k I hYN hopen hE).hom ≫
      (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) z).map
        (eqToHom (h.orientationSheaf_def k)).hom := fun z ↦ by
    rw [ObjectProperty.FullSubcategory.comp_hom, CategoryTheory.Functor.map_comp]
  simp only [hψ]
  refine (whisker_eq _ (Category.assoc _ _ _)).trans ?_
  refine (whisker_eq _ (whisker_eq _
    (orientationSheaf_def_comp_orientationSheafStalkIsoOfFinrankEqOfHomeomorph k h h (σ g)
      x))).trans ?_
  refine (stalkFunctor_map_orientationSheafRestrictMap_hom_naturality_assoc k I I h hYN hopen hE h
    hYN hopen hE (ρ g) (σ g) (fun y ↦ (hρσ g y).symm) x hx _).trans ?_
  -- `exact`: the two sides differ in their association and in the spelling of the points
  -- `actionHom σ g x` and `σ g x`, and of `f x` and `inclusion hYN x`, equal by unfolding
  exact ((Category.assoc _ _ _).trans (whisker_eq _ (Category.assoc _ _ _))).symm

end TauCeti.IsManifoldBoundaryPair

end
