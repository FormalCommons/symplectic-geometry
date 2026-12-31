/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic

/-!
# Equivariance of the orientation sheaf of a manifold with boundary

For Tau Ceti's manifolds with boundary `TauCeti.IsManifoldBoundaryPair Y B n`, with the
orientation sheaf `TauCeti.IsManifoldBoundaryPair.orientationSheaf k h` of the charts
`h.chartedSpace`, this file shows that the transports between two of them along a homeomorphism
are morphisms of equivariant sheaves, and moves equivariance across the identification
`orientationSheaf_def` with the library's orientation sheaf for those charts.

## Main results

* `isHom_comp_eqToHom_orientationSheaf_def_iff`,
  `isHom_eqToHom_orientationSheaf_def_symm_comp_iff`: a morphism into or out of
  `h.orientationSheaf k` is equivariant for
  `TauCeti.IsManifoldBoundaryPair.orientationSheafEquivariantStructure` exactly when its composite
  with the identification `orientationSheaf_def` is equivariant for
  `SymplecticGeometry.orientationSheafEquivariantStructure` of the charts `h.chartedSpace`.
* `isHom_orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_hom`: in the namespace
  `TauCeti.IsManifoldBoundaryPair`, for actions of a monoid on `Y'` and `Y` that `φ : Y' ≃ₜ Y`
  intertwines, the pair-to-pair transport is a morphism of equivariant sheaves for
  `TauCeti.IsManifoldBoundaryPair.orientationSheafEquivariantStructure` of the two pairs, by
  `SymplecticGeometry.isHom_orientationSheafPushforwardIsoOfHomeomorph_hom` and
  `isHom_comp_eqToHom_orientationSheaf_def_iff`.
* `isHom_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom`: for group
  actions, intertwined by `φ` through a homomorphism of the groups, the inverse-image comparison,
  read through `orientationSheaf_def` in the structures for the charts of the two pairs, is one as
  well, also between dimensions equal only up to a proof, by
  `SymplecticGeometry.isHom_orientationSheafPullbackIsoOfFinrankEq_hom`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Manifold Module SymplecticGeometry Topology

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {n : ℤ}

/-! ### Moving equivariance across `orientationSheaf_def` -/

section Def

variable (h : IsManifoldBoundaryPair Y B n) {G : Type*} [Monoid G] (ρ : G →* (Y ≃ₜ Y))

/-- A morphism `φ` into `h.orientationSheaf k` is equivariant for
`h.orientationSheafEquivariantStructure k ρ` if and only if `φ ≫ eqToHom (orientationSheaf_def)`
is equivariant for the structure for the charts `h.chartedSpace`. -/
theorem isHom_comp_eqToHom_orientationSheaf_def_iff
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of Y)} {e : EquivariantStructure ρ F}
    {φ : F ⟶ h.orientationSheaf k} :
    letI := h.chartedSpace
    EquivariantStructure.IsHom e
        (SymplecticGeometry.orientationSheafEquivariantStructure k
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) ρ)
        (φ ≫ eqToHom (h.orientationSheaf_def k)) ↔
      EquivariantStructure.IsHom e (h.orientationSheafEquivariantStructure k ρ) φ := by
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ hφ.comp (h.isHom_eqToHom_orientationSheaf_def k ρ)⟩
  simpa using hφ.comp (h.isHom_eqToHom_orientationSheaf_def_symm k ρ)

/-- A morphism `φ` out of `h.orientationSheaf k` is equivariant for
`h.orientationSheafEquivariantStructure k ρ` if and only if the composite
`eqToHom (orientationSheaf_def).symm ≫ φ` is equivariant for the structure for `h.chartedSpace`. -/
theorem isHom_eqToHom_orientationSheaf_def_symm_comp_iff
    {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of Y)} {e : EquivariantStructure ρ F}
    {φ : h.orientationSheaf k ⟶ F} :
    letI := h.chartedSpace
    EquivariantStructure.IsHom
        (SymplecticGeometry.orientationSheafEquivariantStructure k
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) ρ) e
        (eqToHom (h.orientationSheaf_def k).symm ≫ φ) ↔
      EquivariantStructure.IsHom (h.orientationSheafEquivariantStructure k ρ) e φ := by
  refine ⟨fun hφ ↦ ?_, fun hφ ↦ (h.isHom_eqToHom_orientationSheaf_def_symm k ρ).comp hφ⟩
  simpa using (h.isHom_eqToHom_orientationSheaf_def k ρ).comp hφ

end Def

/-! ### Equivariance of the transport between manifolds with boundary -/

variable {X' : Type w} [TopologicalSpace X'] {Y' B' : Set X'} [T2Space Y']

/-- **The transport between manifolds with boundary is equivariant.** Let `(Y', B')` and `(Y, B)`
be Hausdorff manifolds with boundary of the same dimension `n`, let a monoid `G` act on `Y'`
through `σ` and on `Y` through `ρ`, and let `φ : Y' ≃ₜ Y` be a homeomorphism that intertwines the
two actions. The transport `orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair`
of `φ` is a morphism of equivariant sheaves: from the pushforward along `φ` of
`h'.orientationSheafEquivariantStructure k σ` to `h.orientationSheafEquivariantStructure k ρ`.
This is `SymplecticGeometry.isHom_orientationSheafPushforwardIsoOfHomeomorph_hom` for the charts
`h'.chartedSpace` and `h.chartedSpace`. -/
theorem isHom_orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_hom
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) {G : Type*}
    [Monoid G] (σ : G →* (Y' ≃ₜ Y')) (ρ : G →* (Y ≃ₜ Y)) (φ : Y' ≃ₜ Y)
    (hφ : ∀ g x, φ (σ g x) = ρ g (φ x)) :
    EquivariantStructure.IsHom
      ((h'.orientationSheafEquivariantStructure k σ).pushforward
        (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom hφ)
      (h.orientationSheafEquivariantStructure k ρ)
      (h.orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair k h' φ).hom := by
  rw [← isHom_comp_eqToHom_orientationSheaf_def_iff,
    orientationSheafPushforwardIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
  let := h'.chartedSpace
  let := h.chartedSpace
  have key := ((h'.isHom_eqToHom_orientationSheaf_def k σ).pushforward _ hφ).comp
    (isHom_orientationSheafPushforwardIsoOfHomeomorph_hom k
      (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
      σ ρ φ hφ)
  simpa only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, ← Functor.map_comp_assoc, CategoryTheory.Functor.map_id,
    Category.id_comp] using key

/-- **The inverse-image transport between manifolds with boundary is equivariant.** Let
`(Y', B')` and `(Y, B)` be Hausdorff manifolds with boundary of dimensions `n'` and `n`, with
`n' = n`, let a group `G` act on `Y'` through `σ` and a group `G'` act on `Y` through `ρ`, let
`π : G →* G'`, and let `φ : Y' ≃ₜ Y` be a homeomorphism with `φ (σ g x) = ρ (π g) (φ x)`. The
isomorphism `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair` of `φ`, read in the
orientation sheaves for the charts `h.chartedSpace` and `h'.chartedSpace` through
`orientationSheaf_def`, is a morphism of equivariant sheaves: from the pullback along `φ` of the
equivariant structure of the orientation sheaf of `Y` for `ρ`, restricted along `π`, to that of
`Y'` for `σ`. This is
`SymplecticGeometry.isHom_orientationSheafPullbackIsoOfFinrankEq_hom` for those charts. -/
theorem isHom_orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom
    (h : IsManifoldBoundaryPair Y B n) {n' : ℤ} (h' : IsManifoldBoundaryPair Y' B' n')
    (hn : n' = n) {G G' : Type*} [Group G] [Group G'] (σ : G →* (Y' ≃ₜ Y'))
    (ρ : G' →* (Y ≃ₜ Y)) (π : G →* G') (φ : Y' ≃ₜ Y) (hφ : ∀ g x, φ (σ g x) = ρ (π g) (φ x)) :
    letI := h'.chartedSpace
    letI := h.chartedSpace
    EquivariantStructure.IsHom
      (((SymplecticGeometry.orientationSheafEquivariantStructure k
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) ρ).comap π).pullback
        (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom hφ)
      (SymplecticGeometry.orientationSheafEquivariantStructure k
        (modelWithCornersHalfSpaceOrSelf.{w} n'.toNat) σ)
      ((TopCat.Sheaf.pullback _
          (TopCat.isoOfHomeo (X := TopCat.of Y') (Y := TopCat.of Y) φ).hom).map
          (eqToHom (h.orientationSheaf_def k).symm) ≫
        (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' hn φ).hom ≫
        eqToHom (h'.orientationSheaf_def k)) := by
  rw [orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc, eqToHom_trans,
    eqToHom_refl, ← Functor.map_comp_assoc, CategoryTheory.Functor.map_id, Category.id_comp]
  let := h'.chartedSpace
  let := h.chartedSpace
  exact (EquivariantStructure.isHom_eqToHom_pullback_of_eq _
    (TopCat.isoOfHomeo_hom (X := TopCat.of Y') (Y := TopCat.of Y) φ) hφ hφ).comp
    (isHom_orientationSheafPullbackIsoOfFinrankEq_hom k
      (modelWithCornersHalfSpaceOrSelf.{w} n'.toNat) (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
      (by rw [hn]) σ ρ π φ hφ)

end TauCeti.IsManifoldBoundaryPair

end
