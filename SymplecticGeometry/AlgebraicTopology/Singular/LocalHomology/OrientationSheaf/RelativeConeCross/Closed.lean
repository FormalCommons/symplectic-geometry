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
`SymplecticGeometry.relativeConeOrientationLineCrossOf k F N (q + 1) Z`, is an isomorphism when
`Z K` is closed in `M`. No manifold structure is used.

The proof is the five lemma (Mathlib's `CategoryTheory.Abelian.mono_of_epi_of_mono_of_mono'` and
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

## Main results

* `SymplecticGeometry.isIso_relativeConeOrientationLineCrossOf_app_of_isClosed`: the component at
  `K` is an isomorphism when `Z K` is closed.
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
private lemma homologyMap_mappingConeInr_comp_relativeConeOrientationLineCrossOf_app (q : ℕ)
    (K : Compacts W) :
    ((localChainKPresheafHomologyIsoOf (ModuleCat.of k k) Z (q + 1) (q + 1) (sub_self _)).inv.app
          (op K) ≫
        (Functor.whiskerRight (NatTrans.mappingConeInr
          (relativeConeInclusion (ModuleCat.of k k) N Z (q + 1)))
          (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app (op K)) ≫
        (relativeConeOrientationLineCrossOf k F N (q + 1) Z).app (op K) =
      (orientationLineCrossKPresheafHomOf k F M (q + 1) Z).app (op K) ≫
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
          ((localChainKPresheafHomologyIsoOf (ModuleCat.of k k) (prodSupportOf {(0 : F)} Z)
            ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ)) (finrank ℝ F + (q + 1))
            (by push_cast; ring)).inv.app (op K) ≫
          (Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion
            (ModuleCat.of k k) (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
            ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ))))
            (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app (op K)) := by
  have h := NatTrans.congr_app (mappingConeInr_comp_relativeConeOrientationLineCrossOf k F N
    (q + 1) Z) (op K)
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  -- the components of the whiskered morphisms are those of the statement by unfolding
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Iso.inv_hom_id_app_assoc _ _ _))

/-- `SymplecticGeometry.homologyMap_mappingConeInr_relativeConeHomologyZeroδ_app_exact` where the
degree of the cone is `d = a + 1` only up to an equality, read through the transport along it. -/
private lemma exact_homologyMap_mappingConeInr_eqToHom_relativeConeHomologyZeroδ_app (a : ℕ)
    (d : ℤ) (n : ℕ) (hn : (n : ℤ) = d) (hd : d = a + 1) (K : (Compacts W)ᵒᵖ) :
    (ShortComplex.mk
      ((localChainKPresheafHomologyIsoOf (ModuleCat.of k k) Z d n (by omega)).inv.app K ≫
        (Functor.whiskerRight (NatTrans.mappingConeInr
          (relativeConeInclusion (ModuleCat.of k k) N Z d))
          (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app K)
      (homologyMap ((eqToHom (congrArg (relativeConeKPresheafOf (ModuleCat.of k k) N Z) hd)).app
        K) 0 ≫ (relativeConeHomologyZeroδ (ModuleCat.of k k) N Z a).app K)
      (by subst hd; obtain rfl : n = a + 1 := by omega
          rw [eqToHom_refl, NatTrans.id_app, homologyMap_id]
          exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans
            (homologyMap_mappingConeInr_comp_relativeConeHomologyZeroδ_app (ModuleCat.of k k) N Z a
              K))).Exact := by
  subst hd
  obtain rfl : n = a + 1 := by omega
  convert homologyMap_mappingConeInr_relativeConeHomologyZeroδ_app_exact (ModuleCat.of k k) N Z a K
    using 2
  congr 1
  rw [eqToHom_refl, NatTrans.id_app, homologyMap_id]
  exact Category.id_comp _

omit [FiniteDimensional ℝ F] in
/-- The connecting morphism of the relative cone, after the transport along an equality of
degrees `d = a + 1` and followed by the map `H_a(N, N ∖ Z K) ⟶ H_a(M, M ∖ Z K)`, vanishes after
`Hom_k(k ⊗ o_F, -)`. -/
private lemma map_homologyMap_eqToHom_relativeConeHomologyZeroδ_app_comp_map_localHomologyMap
    (a : ℕ) (d : ℤ) (hd : d = a + 1) (K : Compacts W) :
    (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
        (homologyMap ((eqToHom (congrArg (relativeConeKPresheafOf (ModuleCat.of k k) N Z)
          hd)).app (op K)) 0 ≫ (relativeConeHomologyZeroδ (ModuleCat.of k k) N Z a).app (op K)) ≫
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))).map
        (localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal N)
          (subtypeVal_preimage_subset_relativeConeSupportOf N Z K) a) = 0 := by
  subst hd
  refine (Functor.map_comp _ _ _).symm.trans ((congrArg _ ?_).trans (Functor.map_zero _ _ _))
  simp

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
  let g₂ := G.map (homologyMap ((eqToHom (congrArg (relativeConeKPresheafOf R (univ ×ˢ N)
      (prodSupportOf {(0 : F)} Z))
      (by push_cast; ring : ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ)) =
        ((finrank ℝ F + q : ℕ) : ℤ) + 1))).app (op K)) 0 ≫
    (relativeConeHomologyZeroδ R (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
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
      (homologyMap_mappingConeInr_comp_relativeConeOrientationLineCrossOf_app k F N Z q K)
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
  let g₂ := G.map (homologyMap ((eqToHom (congrArg (relativeConeKPresheafOf R (univ ×ˢ N)
      (prodSupportOf {(0 : F)} Z))
      (by push_cast; ring : ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ)) =
        ((finrank ℝ F + q : ℕ) : ℤ) + 1))).app (op K)) 0 ≫
    (relativeConeHomologyZeroδ R (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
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
    _).2 (exact_homologyMap_mappingConeInr_eqToHom_relativeConeHomologyZeroδ_app k (univ ×ˢ N)
      (prodSupportOf {(0 : F)} Z) (finrank ℝ F + q) ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ))
      (finrank ℝ F + (q + 1)) (by push_cast; ring) (by push_cast; ring) (op K))
  -- the objects of the last square agree only by unfolding the functors, so its steps are
  -- composed by `Eq.trans`
  exact Abelian.epi_of_epi_of_epi_of_mono' (R₁ := mk₃ f₁ f₂ f₃) (R₂ := mk₃ g₁ g₂ g₃)
    (homMk₃ φ₁ _ φ₃ φ₄
      (homologyMap_mappingConeInr_comp_relativeConeOrientationLineCrossOf_app k F N Z q K)
      ((Preadditive.comp_zsmul _ _ _).trans
        (relativeConeOrientationLineCrossOf_comp_relativeConeHomologyZeroδ_app k F N Z q
          (op K)).symm)
      ((Preadditive.comp_zsmul _ _ _).trans ((congrArg _
        (localHomologyMap_comp_orientationLineCrossKPresheafHomOf_app_subtypeVal k F N Z q
          K)).trans (Preadditive.zsmul_comp _ _ _).symm)))
    (relativeConeHomologyZeroδ_app_localHomologyMap_exact R N Z q (op K)).exact_toComposableArrows
    E.exact_toComposableArrows
    (map_homologyMap_eqToHom_relativeConeHomologyZeroδ_app_comp_map_localHomologyMap k F
      (univ ×ˢ N) (prodSupportOf {(0 : F)} Z) (finrank ℝ F + q)
      ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ)) (by push_cast; ring) K)
    (inferInstanceAs (Epi φ₁)) (inferInstanceAs (Epi φ₃)) (inferInstanceAs (Mono φ₄))

/-- **The cross product with the orientation line on `𝓗⁰` of relative cones along a support map
is an isomorphism at closed supports.** For a subset `N` of a space `M`, a monotone map `Z` from
the compact subsets of a space `W` to the subsets of `M`, and a compact set `K` with `Z K` closed
in `M`, the component at `K` of `SymplecticGeometry.relativeConeOrientationLineCrossOf k F N
(q + 1) Z`, from `H⁰` of the relative cone of `N ⊆ M` along `Z` to `Hom_k(k ⊗ o_F, H⁰)` of the
relative cone of `univ ×ˢ N ⊆ F × M` along `K ↦ {0} ×ˢ Z K`, is an isomorphism. -/
theorem isIso_relativeConeOrientationLineCrossOf_app_of_isClosed (q : ℕ) (K : Compacts W)
    (hK : IsClosed (Z K)) :
    IsIso ((relativeConeOrientationLineCrossOf k F N (q + 1) Z).app (op K)) :=
  have := mono_relativeConeOrientationLineCrossOf_app_of_isClosed k F N Z q K hK
  have := epi_relativeConeOrientationLineCrossOf_app_of_isClosed k F N Z q K hK
  isIso_of_mono_of_epi _

/-- **The cross product with the orientation line on `𝓗⁰` of relative cones along a support map
with closed values is an isomorphism.** For a monotone map `Z` from the compact subsets of `W` to
the closed subsets of `M`, `SymplecticGeometry.relativeConeOrientationLineCrossOf k F N (q + 1) Z`
is an isomorphism of K-presheaves on `W`. -/
theorem isIso_relativeConeOrientationLineCrossOf (q : ℕ) (hZ : ∀ K, IsClosed (Z K)) :
    IsIso (relativeConeOrientationLineCrossOf k F N (q + 1) Z) :=
  have := fun K : (Compacts W)ᵒᵖ ↦
    isIso_relativeConeOrientationLineCrossOf_app_of_isClosed k F N Z q K.unop (hZ K.unop)
  NatIso.isIso_of_isIso_app _

end SymplecticGeometry
