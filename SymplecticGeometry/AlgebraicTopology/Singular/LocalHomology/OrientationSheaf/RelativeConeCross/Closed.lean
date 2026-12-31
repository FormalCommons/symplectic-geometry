/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelativeConeCross.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary
import SymplecticGeometry.CategoryTheory.Monoidal.Closed.Preadditive
import SymplecticGeometry.CategoryTheory.Preadditive.ZSMul
import TauCeti.Topology.Algebra.Module.Equiv.Basic

/-!
# The cross product with the orientation line on `𝓗⁰` of relative cones at closed supports

Let `k` be a commutative ring, `F` a finite-dimensional real normed space of dimension `b`, with
orientation line `L = k ⊗ o_F`, `N` a subset of a space `M`, and `Z` a monotone support map from
the compact sets of a space `W` to the subsets of `M`. This file proves that the component at `K`
of the cross product with the orientation line on `𝓗⁰` of relative cones along `Z`,
`SymplecticGeometry.relativeConeOrientationLineCrossOf k F N p Z`, is an isomorphism in every cone
degree `p` when `Z K` is closed in `M`. No manifold structure is used.

In a cone degree `p = q + 1`, the proof is the five lemma (Mathlib's
`CategoryTheory.Abelian.mono_of_epi_of_mono_of_mono'` and
`CategoryTheory.Abelian.epi_of_epi_of_epi_of_mono'`) on the exact sequences

`H_(q+1)(N, N ∖ Z K) ⟶ H_(q+1)(M, M ∖ Z K) ⟶ H⁰(cone) ⟶ H_q(N, N ∖ Z K) ⟶ H_q(M, M ∖ Z K)`

of the cones of `N ⊆ M` along `Z` and of `univ ×ˢ N ⊆ F × M` along `K ↦ {0} ×ˢ Z K`, the second
read after `Hom_k(L, -)`, which is exact since `L ≅ k`
(`CategoryTheory.ShortComplex.exact_map_ihom_iff_of_iso_unit`). The vertical maps other than the
one in question are the cross products with the orientation line on local homology
(`SymplecticGeometry.orientationLineCrossKPresheafHomOf`), isomorphisms at closed supports
(`SymplecticGeometry.isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed`); on the terms of
`N` they are followed by the map that the homeomorphism `F × N → univ ×ˢ N` induces
(`SymplecticGeometry.isIso_localHomologyMap_prodSubtypeToSubtypeProd`), and on the terms of degree
`q` they carry the sign `(-1)^b` of
`SymplecticGeometry.relativeConeOrientationLineCrossOf_comp_relativeConeHomologyZeroδ_app`.

In cone degree `0`, both rows end in `H⁰(cone) ⟶ 0`. The map `H⁰(inr)` onto `H⁰` of the cone of
`N ⊆ M` is an epimorphism (`SymplecticGeometry.epi_homologyMap_mappingConeInr_zero`), which gives
the injective half by the four lemma. The target cone has degree `b`, and its map `H⁰(inr)` is an
epimorphism because the local homology of `F × N` along `{0} ×ˢ (N ∩ Z K)` vanishes below degree
`b` (`SymplecticGeometry.isZero_localHomology_singleton_prod_of_lt_finrank`,
`SymplecticGeometry.epi_homologyMap_mappingConeInr`); together with the cross product on local
homology of `M` it gives the surjective half.

## Main results

* `SymplecticGeometry.isIso_relativeConeOrientationLineCrossOf_app_of_isClosed`: the component at
  `K` is an isomorphism in every cone degree when `Z K` is closed.
* `SymplecticGeometry.isIso_relativeConeOrientationLineCrossOf`: the morphism of K-presheaves is
  an isomorphism when every `Z K` is closed.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B (the relative cross
  product).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Lemma A.6.4, for the relative
  cone.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Limits Opposite Set Module HomologicalComplex
  TopologicalSpace ComposableArrows
open scoped TensorProduct

universe w

namespace SymplecticGeometry

open TauCeti

variable (k : Type w) [CommRing k] (F : Type w) [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

variable {M : Type w} [TopologicalSpace M] (N : Set M) {W : TopCat.{w}} (Z : Compacts W →o Set M)

/-- The square of the cross products with the orientation line on local homology of `N` along
`K ↦ N ∩ Z K` and of `M` along `Z` with the maps induced by the inclusion of `N`; on the side of
`N` it is followed by the map that `F × N → univ ×ˢ N` induces. -/
private lemma localHomologyMap_comp_orientationLineCrossKPresheafHomOf_app_subtypeVal (j : ℕ)
    (K : Compacts W) :
    localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal N)
        (subtypeVal_preimage_subset_relativeConeSupportOf N Z K) j ≫
        (orientationLineCrossKPresheafHomOf k F M j Z).app (op K) =
      ((orientationLineCrossKPresheafHomOf k F N j (relativeConeSupportOf N Z)).app (op K) ≫
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
          (localHomologyMap (ModuleCat.of k k) (prodSubtypeToSubtypeProd N)
            (preimage_relativeConeSupportOf_prodSupportOf_subset N Z K) (finrank ℝ F + j))) ≫
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
          (localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal (univ ×ˢ N))
            (subtypeVal_preimage_subset_relativeConeSupportOf (univ ×ˢ N)
              (prodSupportOf {(0 : F)} Z) K) (finrank ℝ F + j)) := by
  rw [localHomologyMap_comp_orientationLineCrossKPresheafHomOf_app k F (Y := N) j
    (relativeConeSupportOf N Z) Z (ContinuousLinearEquiv.refl ℝ F) (ContinuousMap.subtypeVal N)
    (subtypeVal_preimage_subset_relativeConeSupportOf N Z) K]
  have hpre : ModuleCat.ofHom (((ContinuousLinearEquiv.refl ℝ F).toLinearEquiv
      |>.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap) =
        𝟙 (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) := by
    rw [ContinuousLinearEquiv.toLinearEquiv_refl, LinearEquiv.orientationModuleEquiv_refl,
      ← LinearEquiv.one_eq_refl, LinearEquiv.baseChange_one, LinearEquiv.one_eq_refl,
      LinearEquiv.refl_symm, LinearEquiv.refl_toLinearMap, ModuleCat.ofHom_id]
  have hg : (ContinuousMap.ofClass ((ContinuousLinearEquiv.refl ℝ F : F →L[ℝ] F))).prodMap
      (ContinuousMap.subtypeVal N) =
      (ContinuousMap.subtypeVal (univ ×ˢ N)).comp (prodSubtypeToSubtypeProd N) := by
    ext <;> simp
  rw [hpre, pre_id, NatTrans.id_app, Category.comp_id, Category.assoc]
  refine congrArg (_ ≫ ·) ((congrArg (ihom _).map ?_).trans ((ihom _).map_comp _ _))
  have hc := localHomologyMap_comp (ModuleCat.of k k) (j := prodSubtypeToSubtypeProd (X := F) N)
    (ContinuousMap.subtypeVal (univ ×ˢ N))
    (preimage_relativeConeSupportOf_prodSupportOf_subset N Z K)
    (subtypeVal_preimage_subset_relativeConeSupportOf (univ ×ˢ N) (prodSupportOf {(0 : F)} Z) K)
    (finrank ℝ F + j)
  refine Eq.trans ?_ hc.symm
  congr 1

/-- The vertical map on the terms of `N`: the cross product with the orientation line on local
homology of `N` along `K ↦ N ∩ Z K`, followed by the map that `F × N → univ ×ˢ N` induces, is an
isomorphism at `K` when `Z K` is closed in `M`. -/
private lemma isIso_orientationLineCrossKPresheafHomOf_app_comp_map_localHomologyMap (j : ℕ)
    (K : Compacts W) (hK : IsClosed (Z K)) :
    IsIso ((orientationLineCrossKPresheafHomOf k F N j (relativeConeSupportOf N Z)).app (op K) ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
        (localHomologyMap (ModuleCat.of k k) (prodSubtypeToSubtypeProd N)
          (preimage_relativeConeSupportOf_prodSupportOf_subset N Z K) (finrank ℝ F + j))) := by
  have hKN : IsClosed (relativeConeSupportOf N Z K) := by
    rw [relativeConeSupportOf_apply]
    exact hK.preimage continuous_subtypeVal
  -- the instance `Functor.map_isIso` would need is found only up to unfolding the objects, so it
  -- is given explicitly
  exact IsIso.comp_isIso'
    (isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed k F N j _ K hKN)
    (@Functor.map_isIso _ _ _ _ _ _ _ _ (isIso_localHomologyMap_prodSubtypeToSubtypeProd (X := F)
      (T := {(0 : F)}) N Z (ModuleCat.of k k) K (finrank ℝ F + j)))

/-- The square of the cross products with the orientation line with the maps `H⁰(inr)` from local
homology of `M` and of `F × M` into `H⁰` of the relative cones. -/
private lemma homologyMap_mappingConeInr_comp_relativeConeOrientationLineCrossOf_app (p : ℕ)
    (K : Compacts W) :
    ((localChainKPresheafHomologyIsoOf (ModuleCat.of k k) Z p p (sub_self _)).inv.app
          (op K) ≫
        (Functor.whiskerRight (NatTrans.mappingConeInr
          (relativeConeInclusion (ModuleCat.of k k) N Z p))
          (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app (op K)) ≫
        (relativeConeOrientationLineCrossOf k F N p Z).app (op K) =
      (orientationLineCrossKPresheafHomOf k F M p Z).app (op K) ≫
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
          ((localChainKPresheafHomologyIsoOf (ModuleCat.of k k) (prodSupportOf {(0 : F)} Z)
            ((finrank ℝ F : ℤ) + (p : ℤ)) (finrank ℝ F + p)
            (by push_cast; ring)).inv.app (op K) ≫
          (Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion
            (ModuleCat.of k k) (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
            ((finrank ℝ F : ℤ) + (p : ℤ))))
            (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app (op K)) := by
  have h := NatTrans.congr_app (mappingConeInr_comp_relativeConeOrientationLineCrossOf k F N
    p Z) (op K)
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  -- the components of the whiskered morphisms are those of the statement by unfolding
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Iso.inv_hom_id_app_assoc _ _ _))

/-- The injective half of `isIso_relativeConeOrientationLineCrossOf_app_of_isClosed`: the four
lemma on the rows `H_(q+1)(N, N ∖ Z K) ⟶ H_(q+1)(M, M ∖ Z K) ⟶ H⁰(cone) ⟶ H_q(N, N ∖ Z K)`. -/
private lemma mono_relativeConeOrientationLineCrossOf_app_of_isClosed (q : ℕ) (K : Compacts W)
    (hK : IsClosed (Z K)) :
    Mono ((relativeConeOrientationLineCrossOf k F N (q + 1) Z).app (op K)) := by
  set G := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))
  set R := ModuleCat.of k k
  -- the rows
  let f₀ := localHomologyMap R (ContinuousMap.subtypeVal N)
    (subtypeVal_preimage_subset_relativeConeSupportOf N Z K) (q + 1)
  let f₁ := (localChainKPresheafHomologyIsoOf R Z (q + 1) (q + 1) (sub_self _)).inv.app (op K) ≫
    (Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion R N Z (q + 1)))
      (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app (op K)
  let f₂ := (relativeConeHomologyZeroδ R N Z q).app (op K)
  let g₀ := G.map (localHomologyMap R (ContinuousMap.subtypeVal (univ ×ˢ N))
    (subtypeVal_preimage_subset_relativeConeSupportOf (univ ×ˢ N) (prodSupportOf {(0 : F)} Z) K)
    (finrank ℝ F + (q + 1)))
  let g₁ := G.map ((localChainKPresheafHomologyIsoOf R (prodSupportOf {(0 : F)} Z)
      ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ)) (finrank ℝ F + (q + 1)) (by push_cast; ring)).inv.app
        (op K) ≫
    (Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion R (univ ×ˢ N)
      (prodSupportOf {(0 : F)} Z) ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ))))
      (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app (op K))
  let g₂ := G.map ((relativeConeHomologyZeroδ R (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
    (finrank ℝ F + q)).app (op K))
  -- the vertical maps, isomorphisms
  let φ₀ := (orientationLineCrossKPresheafHomOf k F N (q + 1) (relativeConeSupportOf N Z)).app
      (op K) ≫ G.map (localHomologyMap R (prodSubtypeToSubtypeProd N)
        (preimage_relativeConeSupportOf_prodSupportOf_subset N Z K) (finrank ℝ F + (q + 1)))
  let φ₁ := (orientationLineCrossKPresheafHomOf k F M (q + 1) Z).app (op K)
  let φ₃ := ((-1 : ℤ) ^ finrank ℝ F) •
    ((orientationLineCrossKPresheafHomOf k F N q (relativeConeSupportOf N Z)).app (op K) ≫
      G.map (localHomologyMap R (prodSubtypeToSubtypeProd N)
        (preimage_relativeConeSupportOf_prodSupportOf_subset N Z K) (finrank ℝ F + q)))
  have : IsIso φ₀ :=
    isIso_orientationLineCrossKPresheafHomOf_app_comp_map_localHomologyMap k F N Z (q + 1) K hK
  have : IsIso φ₁ := isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed k F M (q + 1) Z K hK
  have : IsIso φ₃ := (isIso_zsmul_iff ((isUnit_neg_one (α := ℤ)).pow _) _).2
    (isIso_orientationLineCrossKPresheafHomOf_app_comp_map_localHomologyMap k F N Z q K hK)
  have E := (ShortComplex.exact_map_ihom_iff_of_iso_unit (baseChangeOrientationModuleIsoUnit F k)
    _).2 (localHomologyMap_homologyMap_mappingConeInr_exact R (univ ×ˢ N)
      (prodSupportOf {(0 : F)} Z) (finrank ℝ F + q + 1) (op K))
  exact Abelian.mono_of_epi_of_mono_of_mono' (R₁ := mk₃ f₀ f₁ f₂) (R₂ := mk₃ g₀ g₁ g₂)
    (homMk₃ φ₀ φ₁ _ φ₃
      (localHomologyMap_comp_orientationLineCrossKPresheafHomOf_app_subtypeVal k F N Z (q + 1) K)
      (homologyMap_mappingConeInr_comp_relativeConeOrientationLineCrossOf_app k F N Z (q + 1) K)
      ((Preadditive.comp_zsmul _ _ _).trans
        (relativeConeOrientationLineCrossOf_comp_relativeConeHomologyZeroδ_app k F N Z q
          (op K)).symm))
    (localHomologyMap_comp_homologyMap_mappingConeInr R N Z (q + 1) (op K))
    (homologyMap_mappingConeInr_relativeConeHomologyZeroδ_app_exact R N Z q
      (op K)).exact_toComposableArrows
    E.exact_toComposableArrows
    (inferInstanceAs (Epi φ₀)) (inferInstanceAs (Mono φ₁)) (inferInstanceAs (Mono φ₃))

/-- The surjective half of `isIso_relativeConeOrientationLineCrossOf_app_of_isClosed`: the four
lemma on the rows `H_(q+1)(M, M ∖ Z K) ⟶ H⁰(cone) ⟶ H_q(N, N ∖ Z K) ⟶ H_q(M, M ∖ Z K)`. -/
private lemma epi_relativeConeOrientationLineCrossOf_app_of_isClosed (q : ℕ) (K : Compacts W)
    (hK : IsClosed (Z K)) :
    Epi ((relativeConeOrientationLineCrossOf k F N (q + 1) Z).app (op K)) := by
  set G := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))
  set R := ModuleCat.of k k
  have hs : IsUnit ((-1 : ℤ) ^ finrank ℝ F) := (isUnit_neg_one (α := ℤ)).pow _
  -- the rows
  let f₁ := (localChainKPresheafHomologyIsoOf R Z (q + 1) (q + 1) (sub_self _)).inv.app (op K) ≫
    (Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion R N Z (q + 1)))
      (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app (op K)
  let f₂ := (relativeConeHomologyZeroδ R N Z q).app (op K)
  let f₃ := localHomologyMap R (ContinuousMap.subtypeVal N)
    (subtypeVal_preimage_subset_relativeConeSupportOf N Z K) q
  let g₁ := G.map ((localChainKPresheafHomologyIsoOf R (prodSupportOf {(0 : F)} Z)
      ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ)) (finrank ℝ F + (q + 1)) (by push_cast; ring)).inv.app
        (op K) ≫
    (Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion R (univ ×ˢ N)
      (prodSupportOf {(0 : F)} Z) ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ))))
      (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app (op K))
  let g₂ := G.map ((relativeConeHomologyZeroδ R (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
    (finrank ℝ F + q)).app (op K))
  let g₃ := G.map (localHomologyMap R (ContinuousMap.subtypeVal (univ ×ˢ N))
    (subtypeVal_preimage_subset_relativeConeSupportOf (univ ×ˢ N) (prodSupportOf {(0 : F)} Z) K)
    (finrank ℝ F + q))
  -- the vertical maps, isomorphisms
  let φ₁ := (orientationLineCrossKPresheafHomOf k F M (q + 1) Z).app (op K)
  let φ₃ := ((-1 : ℤ) ^ finrank ℝ F) •
    ((orientationLineCrossKPresheafHomOf k F N q (relativeConeSupportOf N Z)).app (op K) ≫
      G.map (localHomologyMap R (prodSubtypeToSubtypeProd N)
        (preimage_relativeConeSupportOf_prodSupportOf_subset N Z K) (finrank ℝ F + q)))
  let φ₄ := ((-1 : ℤ) ^ finrank ℝ F) • (orientationLineCrossKPresheafHomOf k F M q Z).app (op K)
  have : IsIso φ₁ := isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed k F M (q + 1) Z K hK
  have : IsIso φ₃ := (isIso_zsmul_iff hs _).2
    (isIso_orientationLineCrossKPresheafHomOf_app_comp_map_localHomologyMap k F N Z q K hK)
  have : IsIso φ₄ := (isIso_zsmul_iff hs _).2
    (isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed k F M q Z K hK)
  have E := (ShortComplex.exact_map_ihom_iff_of_iso_unit (baseChangeOrientationModuleIsoUnit F k)
    _).2 (homologyMap_mappingConeInr_relativeConeHomologyZeroδ_app_exact R (univ ×ˢ N)
      (prodSupportOf {(0 : F)} Z) (finrank ℝ F + q) (op K))
  have hz : g₂ ≫ g₃ = 0 := by
    refine (Functor.map_comp _ _ _).symm.trans ((congrArg _ ?_).trans (Functor.map_zero _ _ _))
    simp
  -- the objects of the last square agree only by unfolding the functors, so its steps are
  -- composed by `Eq.trans`
  exact Abelian.epi_of_epi_of_epi_of_mono' (R₁ := mk₃ f₁ f₂ f₃) (R₂ := mk₃ g₁ g₂ g₃)
    (homMk₃ φ₁ _ φ₃ φ₄
      (homologyMap_mappingConeInr_comp_relativeConeOrientationLineCrossOf_app k F N Z (q + 1) K)
      ((Preadditive.comp_zsmul _ _ _).trans
        (relativeConeOrientationLineCrossOf_comp_relativeConeHomologyZeroδ_app k F N Z q
          (op K)).symm)
      ((Preadditive.comp_zsmul _ _ _).trans ((congrArg _
        (localHomologyMap_comp_orientationLineCrossKPresheafHomOf_app_subtypeVal k F N Z q
          K)).trans (Preadditive.zsmul_comp _ _ _).symm)))
    (relativeConeHomologyZeroδ_app_localHomologyMap_exact R N Z q (op K)).exact_toComposableArrows
    E.exact_toComposableArrows hz
    (inferInstanceAs (Epi φ₁)) (inferInstanceAs (Epi φ₃)) (inferInstanceAs (Mono φ₄))

/-- In cone degree `0`, the map `H⁰(inr)` from local homology of `univ ×ˢ N` along
`K ↦ {0} ×ˢ Z K` in degree `dim F` to `H⁰` of the relative cone is an epimorphism when `Z K` is
closed in `M`, since the local homology `H_j` of `F × N` along `{0} ×ˢ (N ∩ Z K)` vanishes for
`j < dim F`. -/
private lemma epi_homologyMap_mappingConeInr_prodSupportOf_zero (K : Compacts W)
    (hK : IsClosed (Z K)) :
    Epi ((localChainKPresheafHomologyIsoOf (ModuleCat.of k k) (prodSupportOf {(0 : F)} Z)
        ((finrank ℝ F : ℤ) + ((0 : ℕ) : ℤ)) (finrank ℝ F + 0) (by push_cast; ring)).inv.app
          (op K) ≫
      (Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion
        (ModuleCat.of k k) (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
        ((finrank ℝ F : ℤ) + ((0 : ℕ) : ℤ))))
        (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app (op K)) := by
  have hKN : IsClosed (relativeConeSupportOf N Z K) := by
    rw [relativeConeSupportOf_apply]
    exact hK.preimage continuous_subtypeVal
  -- the degree `dim F + 0` of the statement is `dim F` by unfolding the casts
  exact epi_homologyMap_mappingConeInr (ModuleCat.of k k) (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
    (finrank ℝ F) fun j hj ↦
      (isZero_localHomology_singleton_prod_of_lt_finrank k (OpenPartialHomeomorph.refl F)
        (x := 0) (by simp) hKN (j := j) (by omega)).of_iso
        (@asIso _ _ _ _ _ (isIso_localHomologyMap_prodSubtypeToSubtypeProd (X := F)
          (T := {(0 : F)}) N Z (ModuleCat.of k k) K j)).symm

/-- The surjective half of `isIso_relativeConeOrientationLineCrossOf_app_of_isClosed` in cone
degree `0`: the map `H⁰(inr)` onto `H⁰` of the target cone is an epimorphism, and so is the cross
product on local homology of `M`. -/
private lemma epi_relativeConeOrientationLineCrossOf_app_zero_of_isClosed (K : Compacts W)
    (hK : IsClosed (Z K)) :
    Epi ((relativeConeOrientationLineCrossOf k F N 0 Z).app (op K)) := by
  have : (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).PreservesEpimorphisms :=
    Functor.PreservesEpimorphisms.of_iso
      (asIso (unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom))
  have hG := @Functor.map_epi _ _ _ _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))) _ _ _ _
    (epi_homologyMap_mappingConeInr_prodSupportOf_zero k F N Z K hK)
  have := isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed k F M 0 Z K hK
  -- the instance `epi_comp` would need is found only up to unfolding the objects, so it is given
  -- explicitly
  exact @epi_of_epi_fac _ _ _ _ _ _ _ _ (epi_comp' inferInstance hG)
    (homologyMap_mappingConeInr_comp_relativeConeOrientationLineCrossOf_app k F N Z 0 K)

open ZeroObject in
/-- The injective half of `isIso_relativeConeOrientationLineCrossOf_app_of_isClosed` in cone
degree `0`: the four lemma on the rows `H_0(N, N ∖ Z K) ⟶ H_0(M, M ∖ Z K) ⟶ H⁰(cone) ⟶ 0`, the
first of them exact at `H⁰(cone)` since its map `H⁰(inr)` is an epimorphism. -/
private lemma mono_relativeConeOrientationLineCrossOf_app_zero_of_isClosed (K : Compacts W)
    (hK : IsClosed (Z K)) :
    Mono ((relativeConeOrientationLineCrossOf k F N 0 Z).app (op K)) := by
  set G := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))
  set R := ModuleCat.of k k
  -- the rows
  let f₀ := localHomologyMap R (ContinuousMap.subtypeVal N)
    (subtypeVal_preimage_subset_relativeConeSupportOf N Z K) 0
  let f₁ := (localChainKPresheafHomologyIsoOf R Z 0 0 (sub_self _)).inv.app (op K) ≫
    (Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion R N Z 0))
      (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app (op K)
  let g₀ := G.map (localHomologyMap R (ContinuousMap.subtypeVal (univ ×ˢ N))
    (subtypeVal_preimage_subset_relativeConeSupportOf (univ ×ˢ N) (prodSupportOf {(0 : F)} Z) K)
    (finrank ℝ F + 0))
  let g₁ := G.map ((localChainKPresheafHomologyIsoOf R (prodSupportOf {(0 : F)} Z)
      ((finrank ℝ F : ℤ) + ((0 : ℕ) : ℤ)) (finrank ℝ F + 0) (by push_cast; ring)).inv.app
        (op K) ≫
    (Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion R (univ ×ˢ N)
      (prodSupportOf {(0 : F)} Z) ((finrank ℝ F : ℤ) + ((0 : ℕ) : ℤ))))
      (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app (op K))
  -- the vertical maps
  let φ₀ := (orientationLineCrossKPresheafHomOf k F N 0 (relativeConeSupportOf N Z)).app
      (op K) ≫ G.map (localHomologyMap R (prodSubtypeToSubtypeProd N)
        (preimage_relativeConeSupportOf_prodSupportOf_subset N Z K) (finrank ℝ F + 0))
  let φ₁ := (orientationLineCrossKPresheafHomOf k F M 0 Z).app (op K)
  have : IsIso φ₀ :=
    isIso_orientationLineCrossKPresheafHomOf_app_comp_map_localHomologyMap k F N Z 0 K hK
  have : IsIso φ₁ := isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed k F M 0 Z K hK
  have E₁ : (ShortComplex.mk f₁ (0 : _ ⟶ (0 : ModuleCat.{w} k)) comp_zero).Exact :=
    (ShortComplex.exact_iff_epi _ rfl).2 (epi_homologyMap_mappingConeInr_zero R N Z (op K))
  have E₂ := (ShortComplex.exact_map_ihom_iff_of_iso_unit (baseChangeOrientationModuleIsoUnit F k)
    _).2 (localHomologyMap_homologyMap_mappingConeInr_exact R (univ ×ˢ N)
      (prodSupportOf {(0 : F)} Z) (finrank ℝ F + 0) (op K))
  exact Abelian.mono_of_epi_of_mono_of_mono' (R₁ := mk₃ f₀ f₁ (0 : _ ⟶ (0 : ModuleCat.{w} k)))
    (R₂ := mk₃ g₀ g₁ (0 : _ ⟶ (0 : ModuleCat.{w} k)))
    (homMk₃ φ₀ φ₁ _ (𝟙 _)
      (localHomologyMap_comp_orientationLineCrossKPresheafHomOf_app_subtypeVal k F N Z 0 K)
      (homologyMap_mappingConeInr_comp_relativeConeOrientationLineCrossOf_app k F N Z 0 K)
      ((Category.comp_id _).trans comp_zero.symm))
    (localHomologyMap_comp_homologyMap_mappingConeInr R N Z 0 (op K))
    E₁.exact_toComposableArrows E₂.exact_toComposableArrows
    (inferInstanceAs (Epi φ₀)) (inferInstanceAs (Mono φ₁)) (inferInstanceAs (Mono (𝟙 _)))

/-- **The cross product with the orientation line on `𝓗⁰` of relative cones along a support map
is an isomorphism at closed supports.** For a subset `N` of a space `M`, a monotone map `Z` from
the compact subsets of a space `W` to the subsets of `M`, a cone degree `p`, and a compact set `K`
with `Z K` closed in `M`, the component at `K` of
`SymplecticGeometry.relativeConeOrientationLineCrossOf k F N p Z`, from `H⁰` of the relative cone
of `N ⊆ M` along `Z` to `Hom_k(k ⊗ o_F, H⁰)` of the relative cone of `univ ×ˢ N ⊆ F × M` along
`K ↦ {0} ×ˢ Z K`, is an isomorphism. -/
theorem isIso_relativeConeOrientationLineCrossOf_app_of_isClosed (p : ℕ) (K : Compacts W)
    (hK : IsClosed (Z K)) :
    IsIso ((relativeConeOrientationLineCrossOf k F N p Z).app (op K)) :=
  match p with
  | 0 =>
    have := mono_relativeConeOrientationLineCrossOf_app_zero_of_isClosed k F N Z K hK
    have := epi_relativeConeOrientationLineCrossOf_app_zero_of_isClosed k F N Z K hK
    isIso_of_mono_of_epi _
  | q + 1 =>
    have := mono_relativeConeOrientationLineCrossOf_app_of_isClosed k F N Z q K hK
    have := epi_relativeConeOrientationLineCrossOf_app_of_isClosed k F N Z q K hK
    isIso_of_mono_of_epi _

/-- **The cross product with the orientation line on `𝓗⁰` of relative cones along a support map
with closed values is an isomorphism.** For a monotone map `Z` from the compact subsets of `W` to
the closed subsets of `M` and a cone degree `p`,
`SymplecticGeometry.relativeConeOrientationLineCrossOf k F N p Z` is an isomorphism of
K-presheaves on `W`. -/
theorem isIso_relativeConeOrientationLineCrossOf (p : ℕ) (hZ : ∀ K, IsClosed (Z K)) :
    IsIso (relativeConeOrientationLineCrossOf k F N p Z) :=
  have := fun K : (Compacts W)ᵒᵖ ↦
    isIso_relativeConeOrientationLineCrossOf_app_of_isClosed k F N Z p K.unop (hZ K.unop)
  NatIso.isIso_of_isIso_app _

end SymplecticGeometry
