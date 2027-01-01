/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic

/-!
# Transports of orientation sheaves along homeomorphisms, on the manifold interior

Let `(Y', B')` and `(Y, B)` be Hausdorff manifolds with boundary of the same dimension, let
`φ : Y' ≃ₜ Y` be a homeomorphism, and write `j : Y'° → Y'` for the inclusion of the manifold
interior of `Y'`. The composite `φ ∘ j` is a local homeomorphism, and on `Y'°` the transport
`TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`
is the comparison along `φ ∘ j` of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`.
This is the hypothesis `hθ` of
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_comm_of_isLocalHomeomorph`
(`OrientationSheaf/Slice/InteriorLocalHomeomorph.lean`) for `f = φ`.

* `pullback_map_orientationSheafPullbackIsoOfHomeomorph_hom_comp_pullbackIsoOfIsLocalHomeomorph`:
  in the namespace `TauCeti.IsManifoldBoundaryPair`: the statement above, with the transport read
  in the orientation sheaves of the charts `h.chartedSpace` and `h'.chartedSpace` and as a
  pullback along `TopCat.ofHom φ.toContinuousMap`. It is the case of the inclusion `j` and the
  composite `φ ∘ j` of
  `pullback_map_orientationSheafPullbackIsoOfFinrankEq_hom_comp_pullbackIsoOfIsLocalHomeomorph`
  (`OrientationSheaf/Equivariant.lean`).

This is the analogue, for a homeomorphism in place of the inclusion of a closed stratum, of
`pullback_map_pullbackOrientationSheafIso_hom_comp_pullbackIsoOfIsLocalHomeomorph`
(`OrientationSheaf/RestrictMapIso.lean`, in the namespace `TauCeti.IsManifoldBoundaryPair`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6 and
  Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

open CategoryTheory Manifold Module SymplecticGeometry

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {X' : Type w} [TopologicalSpace X'] {Y' B' : Set X'} [T2Space Y'] {n : ℤ}

/-- **The transport between manifolds with boundary along a homeomorphism, on the manifold
interior.** Let `(Y', B')` and `(Y, B)` be Hausdorff manifolds with boundary of the same dimension
`n`, `φ : Y' ≃ₜ Y` a homeomorphism, and `j : Y'° → Y'` the inclusion of the manifold interior of
`Y'` for the charts `h'.chartedSpace`. Let `θ : φ^* 𝔬_Y ⟶ 𝔬_(Y')` be the morphism of the transport
`orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`, read as a morphism between the
orientation sheaves of the charts `h.chartedSpace` and `h'.chartedSpace` (`orientationSheaf_def`)
and with source the pullback along `TopCat.ofHom φ.toContinuousMap` (`TopCat.isoOfHomeo_hom`).
Then `j^* θ`, followed by the comparison along `j`, is the identification `j^* φ^* ≅ (φ ∘ j)^*`
followed by the comparison along the local homeomorphism `φ ∘ j`, for the charts of `Y'°` on the
model space of the half-space model, and the identity of the orientation sheaf of `Y'°`, written
as `eqToHom`.

This is the hypothesis `hθ` of
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_comm_of_isLocalHomeomorph` for
`f = φ`, with `cY` the charts of `Y'°` on that model space. -/
theorem
    pullback_map_orientationSheafPullbackIsoOfHomeomorph_hom_comp_pullbackIsoOfIsLocalHomeomorph
    (h : IsManifoldBoundaryPair Y B n) (h' : IsManifoldBoundaryPair Y' B' n) (φ : Y' ≃ₜ Y) :
    letI := h.chartedSpace
    letI := h'.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y')))).map
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φ.toContinuousMap)).map
            (eqToHom (h.orientationSheaf_def k).symm) ≫
          eqToHom (congrArg (fun f ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) f).obj
            (h.orientationSheaf k))
            (TopCat.isoOfHomeo_hom (X := TopCat.of Y') (Y := TopCat.of Y) φ).symm) ≫
          (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' rfl φ).hom ≫
          eqToHom (h'.orientationSheaf_def k)) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (ContinuousMap.subtypeVal _)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior
          Y').isLocalHomeomorph).hom =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (f := TopCat.ofHom (ContinuousMap.subtypeVal _))
        (g := TopCat.ofHom φ.toContinuousMap)
        (h := TopCat.ofHom (φ.toContinuousMap.comp (ContinuousMap.subtypeVal
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y'))))
        rfl).hom.app (SymplecticGeometry.orientationSheaf k Y
          (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) _
        (φ.isLocalHomeomorph.comp
          ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior
            Y').isLocalHomeomorph)).hom ≫
      eqToHom (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) rfl
        ModelWithCorners.interior_eq_interior_of_boundaryless) := by
  let := h.chartedSpace
  let := h'.chartedSpace
  -- read in the charts, the transport is `orientationSheafPullbackIsoOfFinrankEq`
  have hθ : (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φ.toContinuousMap)).map
        (eqToHom (h.orientationSheaf_def k).symm) ≫
      eqToHom (congrArg (fun f ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) f).obj
        (h.orientationSheaf k))
        (TopCat.isoOfHomeo_hom (X := TopCat.of Y') (Y := TopCat.of Y) φ).symm) ≫
      (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k h' rfl φ).hom ≫
      eqToHom (h'.orientationSheaf_def k) =
      (orientationSheafPullbackIsoOfFinrankEq k (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) rfl φ).hom := by
    rw [orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_def]
    simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, eqToHom_map, Category.assoc,
      eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [hθ]
  exact pullback_map_orientationSheafPullbackIsoOfFinrankEq_hom_comp_pullbackIsoOfIsLocalHomeomorph
    k _ _ _ _ rfl ModelWithCorners.interior_eq_interior_of_boundaryless φ _ _ _ _ rfl

end TauCeti.IsManifoldBoundaryPair

end
