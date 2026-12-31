/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapHomeomorph
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapIso
import SymplecticGeometry.Topology.Homeomorph.RestrictAction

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
(`SymplecticGeometry.orientationSheaf_hom_ext`). On the stalk at `σ g x`, the square commutes once
the restriction map commutes with the stalk isomorphisms of `g`
(`EquivariantStructure.stalkFunctor_map_pushforward_map_comp_iso_hom_eq_iff`). Those of both
structures are the stalk isomorphisms along `σ g` and `ρ g`
(`SymplecticGeometry.stalkIsoOfPushforwardIso_orientationSheafEquivariantStructure_iso_hom`),
after `TopCat.Sheaf.stalkPullbackIso` for the pulled-back structure
(`EquivariantStructure.stalkPullbackIso_hom_comp_stalkIsoOfPushforwardIso_pullback_iso_hom`),
and the square is the naturality of the restriction map under homeomorphisms,
`TauCeti.IsManifoldBoundaryPair.stalkFunctor_map_orientationSheafRestrictMap_hom_naturality`, for
`ρ g` and `σ g`.

For a manifold with boundary `(Y, B)` of full dimension inside a charted space `X`, the
isomorphism `TauCeti.IsManifoldBoundaryPair.pullbackOrientationSheafIso` from the inverse image of
the orientation sheaf of `X` to that of `Y` is then equivariant as well
(`TauCeti.IsManifoldBoundaryPair.isHom_pullbackOrientationSheafIso_hom`). It is the composite of
the comparison `TopCat.Sheaf.pullbackCompIsoOfEq`
(`EquivariantStructure.IsHom.pullbackCompIsoOfEq_inv_app_of_eq`), the inverse image of the
comparison along the open embedding `⊤ → X`
(`SymplecticGeometry.isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom`), and the
restriction map from `⊤`, on which `G` acts by restriction (`MonoidHom.restrictHomeomorph`).

## Main results

* `TauCeti.IsManifoldBoundaryPair.isHom_orientationSheafRestrictMap`: the restriction map of
  orientation sheaves is equivariant.
* `TauCeti.IsManifoldBoundaryPair.isHom_pullbackOrientationSheafIso_hom`: the identification of
  the orientation sheaf of a manifold with boundary of full dimension with the inverse image of
  that of the ambient space is equivariant.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Manifold Module SymplecticGeometry Topology TopologicalSpace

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
  refine (EquivariantStructure.stalkFunctor_map_pushforward_map_comp_iso_hom_eq_iff ψ g x).2 ?_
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

/-- **The orientation sheaf of a manifold with boundary of full dimension, equivariantly.** Let
`(Y, B)` be a Hausdorff manifold with boundary of dimension `n` inside a Hausdorff space `X`
charted with corners on a model `I` whose vector space has dimension `n.toNat`, with `Y ∖ B` open
in `X`, and let a group `G` act on `X` and on `Y` by homeomorphisms, through `ρ` and `σ`, with
`(σ g y : X) = ρ g y`. Then the isomorphism `pullbackOrientationSheafIso`, read in the library's
orientation sheaf of `Y` for the charts `h.chartedSpace` through `orientationSheaf_def`, is
equivariant, from the pullback along the inclusion `Y → X` of the equivariant structure of the
orientation sheaf of `X` for `ρ` to the equivariant structure of the orientation sheaf of `Y` for
`σ`. -/
theorem isHom_pullbackOrientationSheafIso_hom [T2Space X] [ChartedSpace H X] {G : Type*}
    [Group G] (h : IsManifoldBoundaryPair Y B n) (hopen : IsOpen (Y \ B))
    (hE : finrank ℝ E = n.toNat) (ρ : G →* (X ≃ₜ X)) (σ : G →* (Y ≃ₜ Y))
    (hρσ : ∀ g y, ContinuousMap.subtypeVal Y (σ g y) = ρ g (ContinuousMap.subtypeVal Y y)) :
    letI := h.chartedSpace
    EquivariantStructure.IsHom
      ((orientationSheafEquivariantStructure k I ρ).pullback
        (TopCat.ofHom (ContinuousMap.subtypeVal Y)) hρσ)
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) σ)
      ((h.pullbackOrientationSheafIso k I hopen hE).hom ≫ eqToHom (h.orientationSheaf_def k)) := by
  let := h.chartedSpace
  let : ChartedSpace H ((⊤ : Opens X) : Set X) := Opens.instChartedSpace ⊤
  -- the action of `G` on the open subset `⊤` of `X`
  let ρ' := ρ.restrictHomeomorph ((⊤ : Opens X) : Set X) fun _ _ _ ↦ trivial
  have hT : ∀ g x, ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X) (ρ' g x) =
      ρ g (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X) x) :=
    ρ.restrictHomeomorph_apply_coe _ _
  have hYT : ∀ g y, ContinuousMap.inclusion (Set.subset_univ Y) (σ g y) =
      ρ' g (ContinuousMap.inclusion (Set.subset_univ Y) y) :=
    fun g y ↦ Subtype.ext ((hρσ g y).trans (ρ.restrictHomeomorph_apply_coe _ (fun _ _ _ ↦ trivial)
      g (ContinuousMap.inclusion (Set.subset_univ Y) y)).symm)
  -- the comparison of the inverse images along `Y → X` and `Y → ⊤ → X`
  have h1 := EquivariantStructure.IsHom.pullbackCompIsoOfEq_inv_app_of_eq
    (e'' := orientationSheafEquivariantStructure k I ρ) (π := MonoidHom.id G)
    (π' := MonoidHom.id G) (p := TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ Y)))
    (p' := TopCat.ofHom (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X)))
    (q := TopCat.ofHom (ContinuousMap.subtypeVal Y)) hYT hT hρσ rfl
  simp only [MonoidHom.comp_id, EquivariantStructure.comap_id] at h1
  -- the inverse image along `Y → ⊤` of the comparison along the open embedding `⊤ → X`
  have hloc : IsLocalHomeomorph (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X)) :=
    (Opens.isOpenEmbedding' (⊤ : Opens X)).isLocalHomeomorph
  have h2 := (isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom k I I ρ' ρ
    (MonoidHom.id G) _ hloc hT).pullback
    (TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ Y))) hYT
  simp only [EquivariantStructure.comap_id] at h2
  -- `pullbackOrientationSheafIso_hom`, with the proof `hloc` of `IsLocalHomeomorph` for the map
  -- `ContinuousMap.subtypeVal ⊤` as written, so that `rw` can rewrite inside the result
  have key : (h.pullbackOrientationSheafIso k I hopen hE).hom =
      ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ Y)))
          (g := TopCat.ofHom (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X)))
          (h := TopCat.ofHom (ContinuousMap.subtypeVal Y)) rfl).app _).inv ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ Y)))).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I _ hloc).hom ≫
        h.orientationSheafRestrictMap k I (N := ((⊤ : Opens X) : Set X)) (Set.subset_univ Y)
          (hopen.preimage continuous_subtypeVal) hE :=
    pullbackOrientationSheafIso_hom k I h hopen hE
  rw [key, Category.assoc, Category.assoc]
  exact h1.comp (h2.comp (isHom_orientationSheafRestrictMap k I h (Set.subset_univ Y)
    (hopen.preimage continuous_subtypeVal) hE ρ' σ hYT))

end TauCeti.IsManifoldBoundaryPair

end
