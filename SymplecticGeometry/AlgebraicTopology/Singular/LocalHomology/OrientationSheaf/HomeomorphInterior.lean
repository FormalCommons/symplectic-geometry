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

Let `φ : M ≃ₜ N` be a homeomorphism between Hausdorff spaces charted with corners on models
`I₁`, `I₂` whose vector spaces have the same dimension, and write `j : M° → M` for the inclusion
of the manifold interior of `M`. The composite `φ ∘ j` is a local homeomorphism, and on `M°` the
transport `φ^* 𝔬_N ≅ 𝔬_M` of `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` is the
comparison along `φ ∘ j` of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`.
This is the hypothesis `hθ` of
`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_comm_of_isLocalHomeomorph`
(`OrientationSheaf/Slice/InteriorLocalHomeomorph.lean`) for `f = φ`.

* `pullback_map_orientationSheafPullbackIsoOfFinrankEq_hom_comp_pullbackIsoOfIsLocalHomeomorph`:
  the statement above, for any charts of `M°` on the vector space of `I₂`. It follows from
  `pullback_map_orientationSheafPullbackIsoOfFinrankEq_inv_comp_pullbackIsoOfIsLocalHomeomorph`
  (`OrientationSheaf/Equivariant.lean`) for the inclusion `j` and the composite `φ ∘ j`.
* `pullback_map_orientationSheafPullbackIsoOfHomeomorph_hom_comp_pullbackIsoOfIsLocalHomeomorph`:
  in the namespace `TauCeti.IsManifoldBoundaryPair`: the same for the transport between manifolds
  with boundary of the same dimension,
  `TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`,
  read in the orientation sheaves of the charts `h.chartedSpace` and `h'.chartedSpace` and as a
  pullback along `TopCat.ofHom φ.toContinuousMap`.

These are the analogues, for a homeomorphism in place of the inclusion of a closed stratum, of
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

namespace SymplecticGeometry

variable (k : Type w) [Ring k] {M : Type w} [TopologicalSpace M] [T2Space M]
  {N : Type w} [TopologicalSpace N] [T2Space N]
  {E₁ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [ChartedSpace H₁ M]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [ChartedSpace H₂ N]

/-- **The transport along a homeomorphism, across models of the same dimension, on the manifold
interior.** Let `φ : M ≃ₜ N` be a homeomorphism, with `M` charted with `I₁` on `E₁` and `N` with
`I₂` on `E₂` of the same finite dimension, and let `j : M° → M` be the inclusion of the manifold
interior of `M`. For any charts `c` of `M°` on `E₂`, two morphisms `j^* φ^* 𝔬_N ⟶ 𝔬_(M°)` agree:

* `j^*` of the isomorphism `φ^* 𝔬_N ≅ 𝔬_M` of `orientationSheafPullbackIsoOfFinrankEq`, followed
  by the comparison along `j` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`;
* the identification `j^* φ^* ≅ (φ ∘ j)^*`, then the comparison along the local homeomorphism
  `φ ∘ j` for the charts `c` of `M°`, then the equality of the orientation sheaves of `M°` for the
  charts `c` and for its own charts on `E₁`.

This is the hypothesis `hθ` of
`IsNormalCoordinate.sliceOrientationSheafIso_comm_of_isLocalHomeomorph` for `f = φ`. -/
theorem pullback_map_orientationSheafPullbackIsoOfFinrankEq_hom_comp_pullbackIsoOfIsLocalHomeomorph
    (hE : finrank ℝ E₂ = finrank ℝ E₁) (φ : M ≃ₜ N) (c : ChartedSpace E₂ (I₁.interior M)) :
    letI := c
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (I₁.interior M)))).map
        (orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ hE.symm φ).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E₁) I₁ (ContinuousMap.subtypeVal _)
        (I₁.isOpenEmbedding_subtypeVal_interior M).isLocalHomeomorph).hom =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (f := TopCat.ofHom (ContinuousMap.subtypeVal (I₁.interior M)))
        (g := TopCat.ofHom φ.toContinuousMap)
        (h := TopCat.ofHom (φ.toContinuousMap.comp (ContinuousMap.subtypeVal (I₁.interior M))))
        rfl).hom.app (orientationSheaf k N I₂) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E₂) I₂ _
        (φ.isLocalHomeomorph.comp
          (I₁.isOpenEmbedding_subtypeVal_interior M).isLocalHomeomorph)).hom ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) hE
        (ModelWithCorners.interior_eq_univ.trans ModelWithCorners.interior_eq_univ.symm)) := by
  let := c
  have key :=
    pullback_map_orientationSheafPullbackIsoOfFinrankEq_inv_comp_pullbackIsoOfIsLocalHomeomorph k
      𝓘(ℝ, E₁) 𝓘(ℝ, E₂) I₁ I₂ hE.symm
      (ModelWithCorners.interior_eq_univ.trans ModelWithCorners.interior_eq_univ.symm) φ
      (φ.toContinuousMap.comp (ContinuousMap.subtypeVal (I₁.interior M)))
      (ContinuousMap.subtypeVal (I₁.interior M))
      (φ.isLocalHomeomorph.comp (I₁.isOpenEmbedding_subtypeVal_interior M).isLocalHomeomorph)
      (I₁.isOpenEmbedding_subtypeVal_interior M).isLocalHomeomorph rfl
  -- `key` says that `j^*` of the inverse of the transport, followed by the right side here
  -- without its last factor, is the left side here without the transport
  have key' := (Iso.inv_comp_eq ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
    (TopCat.ofHom (ContinuousMap.subtypeVal (I₁.interior M)))).mapIso
    (orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ hE.symm φ))).1 key
  rw [reassoc_of% key', Functor.mapIso_hom, eqToHom_trans, eqToHom_refl, Category.comp_id]

end SymplecticGeometry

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
        (ModelWithCorners.interior_eq_univ.trans ModelWithCorners.interior_eq_univ.symm)) := by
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
    k _ _ rfl φ inferInstance

end TauCeti.IsManifoldBoundaryPair

end
