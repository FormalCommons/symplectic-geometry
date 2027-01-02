/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.ConeSliceTwist
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.BoundarySliceShift
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions

/-!
# The boundary projection of the slice cone as a connecting map

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on `(X, ∂X)`, `k` a
commutative ring and `I ⊆ J ⊆ B` finite sets of indices. Write `N ⊆ E_(B ∖ I) × Y_IJ` for the
boundary slice, `o_B^∨` for the coefficients of the partial complexes and take
`n + 1 = d + dim E_B`.
This file computes, at a compact set `K ⊆ X` and before any invariants are taken, the projection
of the absolute slice cone onto its boundary term on `H⁰` through the connecting morphism of the
relative cone of `N`.

* `homologyMap_map_comp_relativeConeHomologyZeroδ_app_comp_localHomologyMap`: the map
  of cones whose components are the inclusions of the invariant chains, followed by
  `SymplecticGeometry.relativeConeHomologyZeroδ` and the map induced by the inverse of
  `deformationSliceBoundaryHomeomorph`, is `-1` times the projection of the cone onto its
  boundary term, followed by `boundaryPartialSliceComplexShiftIso`, the identification of `H⁰`
  with `H_n` and the inclusion of the invariant chains of the boundary atlas.

The proof moves the maps of cones past the connecting maps
(`CochainComplex.mappingCone`'s
`homologyMap_map_comp_map_comp_triangle_mor₃_comp_extendHomologyIso_hom` and
`SymplecticGeometry.homologyMap_comp_eqToHom_comp_relativeConeHomologyZeroδ_app`); the sign `-1`
is that of `boundaryPartialSliceComplexShiftIso` in degree `0`
(`homologyMap_boundaryInvariantChainsShiftIso_inv_app_comp_extendHomologyIso_hom`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3 (the
  local computation of the partial virtual complexes) and Lemma A.6.4 (the relative cone).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set Module TopologicalSpace TauCeti

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core SymplecticGeometry

variable {A : Type w} [DecidableEq A] {Γ : A → Type w} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]

omit [DecidableEq A] [∀ α, Finite (Γ α)] in
/-- The inverse of the boundary reindexing followed by the map of invariant chains along
`τ : P ⟶ P'`, then the identification with `H_n` of the invariant chains of `P'` and the inclusion
into the relative chains of `P'`, is `-1` times the identification of `H⁰` of the shift with `H_n`
of the invariant chains of `P`, followed by the inclusion into the relative chains of `P` and the
map induced by `τ`. A step of
`homologyMap_map_comp_relativeConeHomologyZeroδ_app_comp_localHomologyMap`. -/
private theorem homologyMap_boundaryInvariantChainsShiftIso_inv_app_comp_map_comp
    {B : Finset A} {P P' : SingleObj ((α : B) → Γ α) ⥤ TopPair.{w}} (τ : P ⟶ P') {n : ℕ}
    (h0 : (ComplexShape.embeddingUpIntLE (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f n = 0)
    (h1 : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f n = 1) :
    HomologicalComplex.homologyMap ((boundaryInvariantChainsShiftIso ρ k B d).inv.app P ≫
        (invariantChainsFunctor ρ k B (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map τ) 0 ≫
      ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          P')).extendHomologyIso _ h0).hom ≫
      HomologicalComplex.homologyMap (limit.π _ (SingleObj.star _)) n ≫
      HomologicalComplex.homologyMap (eqToHom (TopPair.diagonalChainAction_obj_eq _ _)) n =
    -(((HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).shiftIso
          (1 : ℤ) 0 1 (add_zero 1)).hom.app
          ((invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj P) ≫
        ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          P)).extendHomologyIso _ h1).hom ≫
      HomologicalComplex.homologyMap (limit.π _ (SingleObj.star _) ≫
        eqToHom (TopPair.diagonalChainAction_obj_eq _ _) ≫
        TopPair.singularChainComplexMap (τ.app (SingleObj.star _))
          ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))) n) := by
  rw [HomologicalComplex.homologyMap_comp, Category.assoc, invariantChainsFunctor_map]
  -- `rw` cannot match `extendHomologyIso_hom_naturality`: the source of the map of invariant
  -- chains is `(invariantChainsFunctor ρ k B _).obj P`, which is the extension of the limit of
  -- the diagonal action only by definition.
  erw [HomologicalComplex.extendHomologyIso_hom_naturality_assoc]
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, lim_map,
    TopPair.limMap_diagonalChainActionMap_π_comp_eqToHom, Category.assoc]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
    (homologyMap_boundaryInvariantChainsShiftIso_inv_app_comp_extendHomologyIso_hom (ρ := ρ) k P
      h0 h1))).trans
    ((Preadditive.neg_comp _ _).trans (congrArg Neg.neg (Category.assoc _ _ _)))

open CochainComplex in
/-- **The boundary projection of the slice cone on `H⁰`, before invariants.** Let `N` be the
boundary slice `deformationSliceBoundary`, `o_B^∨` the coefficients of the partial complexes and
`n + 1 = d + dim E_B`. At a compact set `K ⊆ X`, the following two maps from `H⁰` of the cone
of
the inclusion of the invariant boundary slice chains to `H_n` of the pair on the slice of the
boundary atlas over `K ∩ ∂X` differ by the sign `-1`:

* the map of cones whose components are the inclusions of the invariant chains, read on the
  relative cone of `N` (`absolutePartialSliceConeIso`), followed by the connecting morphism
  `relativeConeHomologyZeroδ` of the relative cone and by the map of local homology induced by
  the inverse of `deformationSliceBoundaryHomeomorph`;
* the projection of the cone onto the shift of its boundary term (the second map of
  `NatTrans.mappingConeInrShortComplex`), followed by `boundaryPartialSliceComplexShiftIso`, the
  identification `HomologicalComplex.extendHomologyIso` of `H⁰` of the boundary atlas's slice
  complex with `H_n` of its invariant chains, and the map on `H_n` of the inclusion of the
  invariant chains into the relative chains.

Both begin with the projection of the cone onto its boundary term; the sign is that of the
reindexing in `boundaryPartialSliceComplexShiftIso`, `(q + 1).negOnePow` in degree `q = 0`
(`homologyMap_boundaryInvariantChainsShiftIso_inv_app_comp_extendHomologyIso_hom`). -/
theorem homologyMap_map_comp_relativeConeHomologyZeroδ_app_comp_localHomologyMap
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) {n : ℕ}
    (hn : ((n + 1 : ℕ) : ℤ) = d + finrank ℝ ((α : B) → E α)) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    HomologicalComplex.homologyMap
          (CochainComplex.mappingCone.map
            ((𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB).app K)
            (((𝒜.absolutePartialSliceChainActionInclusion k hIJ hJB).app K).app
              (SingleObj.star _))
            (((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
              (ModuleCat.{w} k)).map (limit.π _ (SingleObj.star _)))
            (((ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).extendFunctor
              (ModuleCat.{w} k)).map (limit.π _ (SingleObj.star _)))
            (𝒜.boundaryPartialSliceComplexInclusion_app_comp_extendFunctor_map_π k hIJ hJB K))
          0 ≫
        HomologicalComplex.homologyMap ((𝒜.absolutePartialSliceConeIso k hIJ hJB K).hom ≫
          eqToHom (by rw [← natCast_finrank_pi_finset, ← hn, Nat.cast_succ])) 0 ≫
        (relativeConeHomologyZeroδ ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (𝒜.deformationSliceBoundary hIJ hJB) (𝒜.deformationSliceSupportHom hIJ hJB) n).app K ≫
        localHomologyMap ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB).symm.toContinuousMap
          (𝒜.preimage_deformationSliceBoundaryHomeomorph_symm_deformationSliceSupportHom hIJ hJB
            K.unop).subset n =
      -(HomologicalComplex.homologyMap
          ((NatTrans.mappingConeInrShortComplex
            (𝒜.boundaryPartialSliceComplexInclusion k hIJ hJB)).g.app K) 0 ≫
        HomologicalComplex.homologyMap
          ((𝒜.boundaryPartialSliceComplexShiftIso k hIJ hJB).hom.app K) 0 ≫
        ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.deformationSlicePairPresheaf hIJ
            hJB).obj (op (Compacts.properPreimage
              𝒜.isClosed_baseBoundary.isProperMap_subtypeVal K.unop))))).extendHomologyIso
          (ComplexShape.embeddingUpIntLE (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))
          (by rw [ComplexShape.embeddingUpIntLE_f, ← natCast_finrank_pi_finset]; push_cast at hn
              omega)).hom ≫
        HomologicalComplex.homologyMap (limit.π _ (SingleObj.star _)) n ≫
        HomologicalComplex.homologyMap (eqToHom (TopPair.diagonalChainAction_obj_eq _ _))
          n) := by
  have h1 : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f n = 1 := by
    rw [ComplexShape.embeddingUpIntLE_f, ← natCast_finrank_pi_finset]; push_cast at hn; omega
  have h0 :
      (ComplexShape.embeddingUpIntLE (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f n = 0 := by
    rw [ComplexShape.embeddingUpIntLE_f, ← natCast_finrank_pi_finset]; push_cast at hn; omega
  have hp : d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) = n + 1 := by
    rw [← natCast_finrank_pi_finset, ← hn, Nat.cast_succ]
  -- Both sides start with the third map of the triangle of the cone on `H⁰`. First the
  -- connecting morphism of the relative cone is unfolded after the change of degree, and the two
  -- maps of cones are moved past the third map of the triangle; what is left is a square of maps
  -- on `H_n` of the invariant chains, whose sign comes from the reindexing
  -- (`homologyMap_boundaryInvariantChainsShiftIso_inv_app_comp_map_comp`), and whose map of
  -- relative chains is the map of local chains along the inverse homeomorphism. The steps are
  -- written as `Eq.trans` and `congrArg` since the cone is stated as a value of
  -- `relativeConeKPresheafOf` and as a mapping cone at once, which `rw` does not identify.
  refine (congrArg (_ ≫ ·)
    (homologyMap_comp_eqToHom_comp_relativeConeHomologyZeroδ_app_assoc _ _ _ _ hp K _ _)).trans ?_
  rw [absolutePartialSliceConeIso_hom]
  refine (mappingCone.homologyMap_map_comp_map_comp_triangle_mor₃_comp_extendHomologyIso_hom_assoc
    (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) h1 _ _ _ _ _ _ _ _ _
    (limit.π _ (SingleObj.star _) ≫
    eqToHom (TopPair.diagonalChainAction_obj_eq (partialVirtualCoefficients ρ k B)
      (P := (𝒜.deformationSliceBoundaryPairPresheaf hIJ hJB).obj K) (SingleObj.star _)))
    ?_ _).trans ?_
  · exact (Functor.map_comp _ _ _).symm.trans (ComplexShape.Embedding.extendFunctor_map _ _ _)
  rw [boundaryPartialSliceComplexShiftIso_hom_app, NatTrans.mappingConeInrShortComplex_g_app]
  refine Eq.trans ?_ (congrArg (fun t ↦ -(_ ≫ t))
    (homologyMap_boundaryInvariantChainsShiftIso_inv_app_comp_map_comp (ρ := ρ) k
      ((𝒜.deformationSliceBoundaryPairIso hIJ hJB).inv.app K) h0 h1).symm)
  refine Eq.trans ?_
    ((neg_neg _).symm.trans (congrArg Neg.neg (Preadditive.comp_neg _ _).symm))
  refine congrArg (_ ≫ _ ≫ _ ≫ ·) ?_
  refine Eq.trans ?_ ((HomologicalComplex.homologyMap_comp _ _ n).symm.trans
    (congrArg (HomologicalComplex.homologyMap · n) (Category.assoc _ _ _)))
  refine congrArg (_ ≫ ·) ?_
  exact (homologyMap_localChainMap _ _ _ n).symm.trans
    (congrArg (HomologicalComplex.homologyMap · n)
      (𝒜.singularChainComplexMap_deformationSliceBoundaryPairIso_inv_app_app hIJ hJB k K).symm)

end TauCeti.ImplicitAtlasWithBoundary

end
