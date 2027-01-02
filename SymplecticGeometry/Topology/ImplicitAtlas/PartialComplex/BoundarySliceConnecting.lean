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
* `CochainComplex.mappingCone`'s
  `homologyMap_map_comp_map_comp_triangle_mor₃_comp_extendHomologyIso_hom` and
  `SymplecticGeometry.homologyMap_comp_eqToHom_comp_relativeConeHomologyZeroδ_app` are the
  naturality of the connecting maps of mapping cones in maps of cones, for extended complexes.
* `homologyMap_boundaryInvariantChainsShiftIso_inv_app_comp_extendHomologyIso_hom` gives the sign:
  it is Tau Ceti's
  `TauCeti.ImplicitAtlas.homologyMap_invariantChainsFunctorReindexIso_hom_app_comp_shiftIso_hom_app`
  for the reindexing by `-1`, in degree `0`.

The sign `-1` agrees with that of `boundaryPartialSliceComplexShiftIso_hom_app_f` in degree `0`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Section 4.3 (the
  local computation of the partial virtual complexes) and Lemma A.6.4 (the relative cone).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set Module TopologicalSpace TauCeti

universe w

namespace CochainComplex.mappingCone

/-- **Maps of mapping cones and the connecting map on `H⁰`, for extended complexes.** Let
`i : L_b.extend e ⟶ X₂` and `i' : C_b.extend e ⟶ X₂'` be maps out of extensions of chain complexes
along `e = ComplexShape.embeddingUpIntLE p`, with `e n = 1`, and let two commutative squares give
maps of mapping cones `cone i ⟶ cone j ⟶ cone i'` whose first components compose to the extension of
`a₀ : L_b ⟶ C_b`. Then on `H⁰` the two maps of cones followed by the third map of the triangle of
`i'`, the identification of `H⁰` of a shift with `H¹` and `H¹(C_b.extend e) ≅ H_n(C_b)`, are the
third map of the triangle of `i`, the same identifications for `L_b`, and `H_n(a₀)`. -/
theorem homologyMap_map_comp_map_comp_triangle_mor₃_comp_extendHomologyIso_hom {A' : Type*}
    [Category A'] [Abelian A'] {p : ℤ} {n : ℕ}
    (h1 : (ComplexShape.embeddingUpIntLE p).f n = 1) (Lb Cb : ChainComplex A' ℕ)
    {X₂ W₁ W₂ X₂' : CochainComplex A' ℤ}
    (i : Lb.extend (ComplexShape.embeddingUpIntLE p) ⟶ X₂)
    (j : W₁ ⟶ W₂) (i' : Cb.extend (ComplexShape.embeddingUpIntLE p) ⟶ X₂')
    (a : Lb.extend (ComplexShape.embeddingUpIntLE p) ⟶ W₁) (b : X₂ ⟶ W₂)
    (c : i ≫ b = a ≫ j) (a' : W₁ ⟶ Cb.extend (ComplexShape.embeddingUpIntLE p))
    (b' : W₂ ⟶ X₂')
    (c' : j ≫ b' = a' ≫ i') (a₀ : Lb ⟶ Cb)
    (ha : a ≫ a' = HomologicalComplex.extendMap a₀ (ComplexShape.embeddingUpIntLE p))
    {V : A'} (f : Cb.homology n ⟶ V) :
    HomologicalComplex.homologyMap (CochainComplex.mappingCone.map i j a b c) 0 ≫
        HomologicalComplex.homologyMap (CochainComplex.mappingCone.map j i' a' b' c') 0 ≫
        HomologicalComplex.homologyMap (CochainComplex.mappingCone.triangle i').mor₃ 0 ≫
        ((HomologicalComplex.homologyFunctor A' (ComplexShape.up ℤ) 0).shiftIso 1 0 1
          (add_zero 1)).hom.app (Cb.extend (ComplexShape.embeddingUpIntLE p)) ≫
        (Cb.extendHomologyIso (ComplexShape.embeddingUpIntLE p) h1).hom ≫ f =
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.triangle i).mor₃ 0 ≫
        ((HomologicalComplex.homologyFunctor A' (ComplexShape.up ℤ) 0).shiftIso 1 0 1
          (add_zero 1)).hom.app (Lb.extend (ComplexShape.embeddingUpIntLE p)) ≫
        (Lb.extendHomologyIso (ComplexShape.embeddingUpIntLE p) h1).hom ≫
        HomologicalComplex.homologyMap a₀ n ≫ f := by
  rw [← HomologicalComplex.homologyMap_comp_assoc, ← CochainComplex.mappingCone.map_comp,
    CochainComplex.mappingCone.map_congr rfl rfl ha rfl, eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.comp_id,
    homologyMap_map_comp_triangle_mor₃_assoc _ _ _ _ _ 0 1 (add_zero 1),
    HomologicalComplex.extendHomologyIso_hom_naturality_assoc]

end CochainComplex.mappingCone

namespace SymplecticGeometry

/-- The connecting morphism `relativeConeHomologyZeroδ` of the relative cone of `N ⊆ M` in degree
`p = n + 1`, precomposed with a map `φ` into the cone read in degree `p` and the identification of
the cones in degrees `p` and `n + 1`, is `H⁰(φ)` followed by the third map of the triangle of the
cone, the identification of `H⁰` of a shift with `H¹` and `HomologicalComplex.extendHomologyIso`
in degree `p`. -/
theorem homologyMap_comp_eqToHom_comp_relativeConeHomologyZeroδ_app {A' : Type*} [Category A']
    [HasCoproducts.{w} A'] [Abelian A'] (R : A')
    {M : Type w} [TopologicalSpace M] {Y : TopCat.{w}} (N : Set M) (Z : Compacts Y →o Set M)
    (n : ℕ) {p : ℤ} (hp : p = n + 1) (K : (Compacts Y)ᵒᵖ) {Q : CochainComplex A' ℤ}
    (φ : Q ⟶ CochainComplex.mappingCone ((relativeConeInclusion R N Z p).app K))
    {V : A'} (f : (localChainComplex R (relativeConeSupportOf N Z K.unop)).homology n ⟶ V) :
    HomologicalComplex.homologyMap ((φ : Q ⟶ (relativeConeKPresheafOf R N Z p).obj K) ≫
        eqToHom (congrArg (fun p ↦ (relativeConeKPresheafOf R N Z p).obj K) hp)) 0 ≫
        (relativeConeHomologyZeroδ R N Z n).app K ≫ f =
      HomologicalComplex.homologyMap φ 0 ≫
      HomologicalComplex.homologyMap (CochainComplex.mappingCone.triangle
          ((relativeConeInclusion R N Z p).app K)).mor₃ 0 ≫
        ((HomologicalComplex.homologyFunctor A' (ComplexShape.up ℤ) 0).shiftIso 1 0 1
          (add_zero 1)).hom.app _ ≫
        ((localChainComplex R (relativeConeSupportOf N Z K.unop)).extendHomologyIso
          (ComplexShape.embeddingUpIntLE p)
          (by rw [ComplexShape.embeddingUpIntLE_f]; omega)).hom ≫
        f := by
  subst hp
  erw [Category.comp_id, relativeConeHomologyZeroδ_app]
  exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    (Category.assoc _ _ _)))

end SymplecticGeometry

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
/-- **The sign of the boundary reindexing on `H⁰`.** For the invariant chains `L` of a pair with an
action of `Γ_B` and `n` the dimension in cochain degree `0` for the virtual dimension `d - 1`, the
inverse of Tau Ceti's reindexing `boundaryInvariantChainsShiftIso` on `H⁰`, followed by the
identification of `H⁰` of the extension of `L` in the degrees `d - 1 + m_B - •` with `H_n(L)`, is
`-1` times the identification of `H⁰` of the shift with `H¹` followed by that of `H¹` of the
extension in the degrees `d + m_B - •` with `H_n(L)`. -/
theorem homologyMap_boundaryInvariantChainsShiftIso_inv_app_comp_extendHomologyIso_hom
    {B : Finset A} (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{w}) {n : ℕ}
    (h0 : (ComplexShape.embeddingUpIntLE (d - 1 + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f n = 0)
    (h1 : (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).f n = 1) :
    HomologicalComplex.homologyMap ((boundaryInvariantChainsShiftIso ρ k B d).inv.app P) 0 ≫
        ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          P)).extendHomologyIso _ h0).hom =
      -(((HomologicalComplex.homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0).shiftIso
          (1 : ℤ) 0 1 (add_zero 1)).hom.app
          ((invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj P) ≫
        ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
          P)).extendHomologyIso _ h1).hom) := by
  have L := homologyMap_invariantChainsFunctorReindexIso_hom_app_comp_shiftIso_hom_app ρ k B (-1)
    (by omega) P h0 h1 (by norm_num)
  rw [show ((-1 : ℤ) * 1).negOnePow = -1 by decide, Units.neg_smul, one_smul] at L
  refine (Iso.inv_comp_eq (HomologicalComplex.homologyMapIso
    ((boundaryInvariantChainsShiftIso ρ k B d).app P) 0)).2 ?_
  refine Eq.symm ((congrArg Neg.neg ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
      P)).extendHomologyIso _ h1).hom) L))).trans ?_)
  exact (congrArg Neg.neg (Preadditive.neg_comp _ _)).trans ((neg_neg _).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
      (Category.comp_id _))))

/-- The chain map induced by the inverse of the isomorphism of pairs
`deformationSliceBoundaryPairIso` is the map of local chains induced by the inverse of
`deformationSliceBoundaryHomeomorph`. A step of
`homologyMap_map_comp_relativeConeHomologyZeroδ_app_comp_localHomologyMap`. -/
private theorem singularChainComplexMap_deformationSliceBoundaryPairIso_inv_app_app
    {I J B : Finset A} (hIJ : I ⊆ J) (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    TopPair.singularChainComplexMap
        (((𝒜.deformationSliceBoundaryPairIso hIJ hJB).inv.app K).app (SingleObj.star _))
        ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) =
      localChainMap ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _))
          (𝒜.deformationSliceBoundaryHomeomorph hIJ hJB).symm.toContinuousMap
          (𝒜.preimage_deformationSliceBoundaryHomeomorph_symm_deformationSliceSupportHom hIJ hJB
            K.unop).subset := by
  refine Eq.trans ?_ (localChainMap_def _ _ _).symm
  refine congrArg (TopPair.singularChainComplexMap · _) ?_
  refine TopPair.hom_ext_of_fst _ (ConcreteCategory.ext_apply fun q ↦ ?_)
  refine (𝒜.deformationSliceBoundaryPairIso_inv_app_app_fst_apply hIJ hJB K _ q).trans ?_
  erw [TopPair.ofSubsetMap_fst_apply]
  rfl

omit [DecidableEq A] [∀ α, Finite (Γ α)] in
/-- The inverse of the boundary reindexing followed by the map of invariant chains along
`τ : P ⟶ P'`, then the identification with `H_n` of the invariant chains of `P'` and the inclusion
into the
relative chains of `P'`, is `-1` times the identification of `H⁰` of the shift with `H_n` of the
invariant chains of `P`, followed by the inclusion into the relative chains of `P` and the map
induced by `τ`. A step of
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
  erw [HomologicalComplex.extendHomologyIso_hom_naturality_assoc]
  have hc : lim.map (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B) τ) ≫
      limit.π _ (SingleObj.star _) ≫ eqToHom (TopPair.diagonalChainAction_obj_eq _ _) =
      limit.π _ (SingleObj.star _) ≫ eqToHom (TopPair.diagonalChainAction_obj_eq _ _) ≫
        TopPair.singularChainComplexMap (τ.app (SingleObj.star _))
          ((partialVirtualCoefficients ρ k B).obj (SingleObj.star _)) := by
    rw [← Category.assoc, lim_map, limMap_π, Category.assoc,
      TopPair.diagonalChainActionMap_app_comp_eqToHom]
    rfl
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, hc]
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
  refine (congrArg (_ ≫ ·)
    (homologyMap_comp_eqToHom_comp_relativeConeHomologyZeroδ_app _ _ _ _ hp K _ _)).trans ?_
  rw [absolutePartialSliceConeIso_hom]
  refine (mappingCone.homologyMap_map_comp_map_comp_triangle_mor₃_comp_extendHomologyIso_hom
    h1 _ _ _ _ _ _ _ _ _ _ _ (limit.π _ (SingleObj.star _) ≫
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
      (𝒜.singularChainComplexMap_deformationSliceBoundaryPairIso_inv_app_app k hIJ hJB K).symm)

end TauCeti.ImplicitAtlasWithBoundary

end
