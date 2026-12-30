/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RelativeConeCross.Basic
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.Four
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.KSheaf
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary
import SymplecticGeometry.CategoryTheory.Preadditive.ZSMul
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
import TauCeti.CategoryTheory.Monoidal.Closed.Basic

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
read after `Hom_k(L, -)`, which is exact since `L ≅ k`. The vertical maps other than the one in
question are the cross products with the orientation line on local homology
(`SymplecticGeometry.orientationLineCrossKPresheafHomOf`), isomorphisms at closed supports
(`SymplecticGeometry.isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed`); on the terms of
`N` they are followed by the map that the homeomorphism `F × N → univ ×ˢ N` induces
(`SymplecticGeometry.isHomeomorph_prodSubtypeToSubtypeProd`), and on the terms of degree `q` they
carry the sign `(-1)^b` of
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

/-- `Hom_k(k ⊗ o_F, -)` preserves exactness, since `k ⊗ o_F ≅ k`. -/
theorem exact_map_ihom_orientationLine {S : ShortComplex (ModuleCat.{w} k)}
    (hS : S.Exact) : (S.map (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F)))).Exact :=
  ShortComplex.exact_of_iso
    (S.mapNatIso (asIso (unitNatIso.hom ≫ pre (baseChangeOrientationModuleIsoUnit F k).hom))) hS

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
  have hρ : (ContinuousLinearEquiv.refl ℝ F).toLinearEquiv = LinearEquiv.refl ℝ F := rfl
  have hpre : ModuleCat.ofHom (((ContinuousLinearEquiv.refl ℝ F).toLinearEquiv
      |>.orientationModuleEquiv.baseChange ℤ k _ _).symm.toLinearMap) =
        𝟙 (ModuleCat.of k (k ⊗[ℤ] orientationModule F)) := by
    rw [hρ, LinearEquiv.orientationModuleEquiv_refl,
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

/-- The map `H⁰(inr)` from `H_p(M, M ∖ Z K)` into `H⁰` of the relative cone at `K`, `p = a + 1`,
followed by the connecting morphism, is exact. This is
`SymplecticGeometry.relativeConeHomologyZeroδ_exact` at `K`, with `H⁰` of the relative chains read
as local homology. -/
private lemma exact_homologyMap_mappingConeInr_relativeConeHomologyZeroδ_app (a : ℕ)
    (K : (Compacts W)ᵒᵖ) :
    (ShortComplex.mk
      ((localChainKPresheafHomologyIsoOf (ModuleCat.of k k) Z (a + 1) (a + 1) (sub_self _)).inv.app
          K ≫
        (Functor.whiskerRight (NatTrans.mappingConeInr
          (relativeConeInclusion (ModuleCat.of k k) N Z (a + 1)))
          (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app K)
      ((relativeConeHomologyZeroδ (ModuleCat.of k k) N Z a).app K)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (NatTrans.congr_app
        ((fun {S : ShortComplex _} (_ : S.Exact) ↦ S.zero)
          (relativeConeHomologyZeroδ_exact (ModuleCat.of k k) N Z a)) K)).trans
          (by rw [NatTrans.app_zero]; exact comp_zero)))).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((ShortComplex.exact_iff_evaluation _).1
      (relativeConeHomologyZeroδ_exact (ModuleCat.of k k) N Z a) K)
  refine ShortComplex.isoMk
    ((localChainKPresheafHomologyIsoOf (ModuleCat.of k k) Z (a + 1) (a + 1) (sub_self _)).app K)
    (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (Iso.hom_inv_id_app_assoc _ _ _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The case of `exact_homologyMap_mappingConeInr_relativeConeHomologyZeroδ_app` where the degree
of the cone is `d = a + 1` only up to an equality, read through the transport along it. -/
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
            ((fun {S : ShortComplex _} (_ : S.Exact) ↦ S.zero)
              (exact_homologyMap_mappingConeInr_relativeConeHomologyZeroδ_app k N Z a
                K)))).Exact := by
  subst hd
  obtain rfl : n = a + 1 := by omega
  convert exact_homologyMap_mappingConeInr_relativeConeHomologyZeroδ_app k N Z a K using 2
  congr 1
  rw [eqToHom_refl, NatTrans.id_app, homologyMap_id]
  exact Category.id_comp _

/-- `SymplecticGeometry.localHomologyMap_homologyMap_mappingConeInr_exact` with the degree `n` of
local homology and the degree `d` of the cone equal to `a + 1` only up to equalities. -/
private lemma localHomologyMap_homologyMap_mappingConeInr_exact' (a n : ℕ) (d : ℤ)
    (hn : n = a + 1) (hd : (n : ℤ) = d) (K : Compacts W) :
    (ShortComplex.mk
      (localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal N)
        (subtypeVal_preimage_subset_relativeConeSupportOf N Z K) n)
      ((localChainKPresheafHomologyIsoOf (ModuleCat.of k k) Z d n (by omega)).inv.app (op K) ≫
        (Functor.whiskerRight (NatTrans.mappingConeInr
          (relativeConeInclusion (ModuleCat.of k k) N Z d))
          (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app (op K))
      (by subst hn hd
          exact localHomologyMap_comp_homologyMap_mappingConeInr _ N Z a (op K))).Exact := by
  subst hn hd
  exact localHomologyMap_homologyMap_mappingConeInr_exact _ N Z a (op K)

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

/-- **The cross product with the orientation line on `𝓗⁰` of relative cones along a support map
is an isomorphism at closed supports.** For a subset `N` of a space `M`, a monotone map `Z` from
the compact subsets of a space `W` to the subsets of `M`, and a compact set `K` with `Z K` closed
in `M`, the component at `K` of `SymplecticGeometry.relativeConeOrientationLineCrossOf k F N
(q + 1) Z`, from `H⁰` of the relative cone of `N ⊆ M` along `Z` to `Hom_k(k ⊗ o_F, H⁰)` of the
relative cone of `univ ×ˢ N ⊆ F × M` along `K ↦ {0} ×ˢ Z K`, is an isomorphism. -/
theorem isIso_relativeConeOrientationLineCrossOf_app_of_isClosed (q : ℕ) (K : Compacts W)
    (hK : IsClosed (Z K)) :
    IsIso ((relativeConeOrientationLineCrossOf k F N (q + 1) Z).app (op K)) := by
  set G := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule F))
  set R := ModuleCat.of k k
  have hKN : IsClosed (relativeConeSupportOf N Z K) := by
    rw [relativeConeSupportOf_apply]
    exact hK.preimage continuous_subtypeVal
  -- the cross products on local homology, isomorphisms at the closed supports
  have hM (j : ℕ) : IsIso ((orientationLineCrossKPresheafHomOf k F M j Z).app (op K)) :=
    isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed k F M j Z K hK
  have hN (j : ℕ) : IsIso ((orientationLineCrossKPresheafHomOf k F N j
      (relativeConeSupportOf N Z)).app (op K) ≫ G.map
        (localHomologyMap R (prodSubtypeToSubtypeProd N)
          (preimage_relativeConeSupportOf_prodSupportOf_subset N Z K) (finrank ℝ F + j))) := by
    have h1 := isIso_orientationLineCrossKPresheafHomOf_app_of_isClosed k F N j
      (relativeConeSupportOf N Z) K hKN
    have hpre := preimage_relativeConeSupportOf_prodSupportOf (X := F) (T := {(0 : F)}) N Z K
    have h2 := isIso_localHomologyMap_of_isHomeomorph R
      (isHomeomorph_prodSubtypeToSubtypeProd N) hpre.subset (hpre ▸ image_preimage_subset _ _)
      (finrank ℝ F + j)
    -- the source of the second map is a value of a functor, which is the local homology of `h2`
    -- only by unfolding
    exact IsIso.comp_isIso' h1 (Functor.map_isIso G (localHomologyMap R _ _ _))
  have hs : IsUnit ((-1 : ℤ) ^ finrank ℝ F) := (isUnit_neg_one (α := ℤ)).pow _
  -- the rows
  let f₀ := localHomologyMap R (ContinuousMap.subtypeVal N)
    (subtypeVal_preimage_subset_relativeConeSupportOf N Z K) (q + 1)
  let f₁ := (localChainKPresheafHomologyIsoOf R Z (q + 1) (q + 1) (sub_self _)).inv.app (op K) ≫
    (Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion R N Z (q + 1)))
      (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)).app (op K)
  let f₂ := (relativeConeHomologyZeroδ R N Z q).app (op K)
  let f₃ := localHomologyMap R (ContinuousMap.subtypeVal N)
    (subtypeVal_preimage_subset_relativeConeSupportOf N Z K) q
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
  let g₃ := G.map (localHomologyMap R (ContinuousMap.subtypeVal (univ ×ˢ N))
    (subtypeVal_preimage_subset_relativeConeSupportOf (univ ×ˢ N) (prodSupportOf {(0 : F)} Z) K)
    (finrank ℝ F + q))
  -- the vertical maps
  let φ₀ := (orientationLineCrossKPresheafHomOf k F N (q + 1) (relativeConeSupportOf N Z)).app
      (op K) ≫ G.map (localHomologyMap R (prodSubtypeToSubtypeProd N)
        (preimage_relativeConeSupportOf_prodSupportOf_subset N Z K) (finrank ℝ F + (q + 1)))
  let φ₁ := (orientationLineCrossKPresheafHomOf k F M (q + 1) Z).app (op K)
  let φ₃ := ((-1 : ℤ) ^ finrank ℝ F) •
    ((orientationLineCrossKPresheafHomOf k F N q (relativeConeSupportOf N Z)).app (op K) ≫
      G.map (localHomologyMap R (prodSubtypeToSubtypeProd N)
        (preimage_relativeConeSupportOf_prodSupportOf_subset N Z K) (finrank ℝ F + q)))
  let φ₄ := ((-1 : ℤ) ^ finrank ℝ F) • (orientationLineCrossKPresheafHomOf k F M q Z).app (op K)
  -- the squares
  have w₀ : f₀ ≫ φ₁ = φ₀ ≫ g₀ :=
    localHomologyMap_comp_orientationLineCrossKPresheafHomOf_app_subtypeVal k F N Z (q + 1) K
  have w₁ : f₁ ≫ (relativeConeOrientationLineCrossOf k F N (q + 1) Z).app (op K) = φ₁ ≫ g₁ := by
    have h := NatTrans.congr_app (mappingConeInr_comp_relativeConeOrientationLineCrossOf k F N
      (q + 1) Z) (op K)
    rw [NatTrans.comp_app, NatTrans.comp_app] at h
    -- the components of the whiskered morphisms are those of `f₁` and `g₁` by unfolding
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Iso.inv_hom_id_app_assoc _ _ _))
  have w₂ : f₂ ≫ φ₃ = (relativeConeOrientationLineCrossOf k F N (q + 1) Z).app (op K) ≫ g₂ := by
    rw [Preadditive.comp_zsmul]
    exact (relativeConeOrientationLineCrossOf_comp_relativeConeHomologyZeroδ_app k F N Z q
      (op K)).symm
  have w₃ : f₃ ≫ φ₄ = φ₃ ≫ g₃ := by
    -- the objects agree only by unfolding the functors, so the steps are composed by `Eq.trans`
    exact (Preadditive.comp_zsmul _ _ _).trans ((congrArg _
      (localHomologyMap_comp_orientationLineCrossKPresheafHomOf_app_subtypeVal k F N Z q K)).trans
        (Preadditive.zsmul_comp _ _ _).symm)
  -- exactness of the rows
  have E₁ := exact_homologyMap_mappingConeInr_relativeConeHomologyZeroδ_app k N Z q (op K)
  have E₂ := exact_map_ihom_orientationLine k F
    (localHomologyMap_homologyMap_mappingConeInr_exact' k (univ ×ˢ N) (prodSupportOf {(0 : F)} Z)
      (finrank ℝ F + q) (finrank ℝ F + (q + 1)) ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ)) rfl
      (by push_cast; ring) K)
  have E₃ := relativeConeHomologyZeroδ_app_localHomologyMap_exact R N Z q (op K)
  have E₄ := exact_map_ihom_orientationLine k F
    (exact_homologyMap_mappingConeInr_eqToHom_relativeConeHomologyZeroδ_app k (univ ×ˢ N)
      (prodSupportOf {(0 : F)} Z) (finrank ℝ F + q) ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ))
      (finrank ℝ F + (q + 1)) (by push_cast; ring) (by push_cast; ring) (op K))
  have z : g₂ ≫ g₃ = 0 := by
    exact map_homologyMap_eqToHom_relativeConeHomologyZeroδ_app_comp_map_localHomologyMap k F
      (univ ×ˢ N) (prodSupportOf {(0 : F)} Z) (finrank ℝ F + q)
      ((finrank ℝ F : ℤ) + ((q + 1 : ℕ) : ℤ)) (by push_cast; ring) K
  have : IsIso φ₀ := hN (q + 1)
  have : IsIso φ₃ := IsIso.zsmul_of_isUnit hs _
  have : IsIso φ₄ := IsIso.zsmul_of_isUnit hs _
  have : Mono ((relativeConeOrientationLineCrossOf k F N (q + 1) Z).app (op K)) :=
    Abelian.mono_of_epi_of_mono_of_mono' (R₁ := mk₃ f₀ f₁ f₂) (R₂ := mk₃ g₀ g₁ g₂)
      (homMk₃ φ₀ φ₁ _ φ₃ w₀ w₁ w₂)
      (localHomologyMap_comp_homologyMap_mappingConeInr R N Z q (op K))
      E₁.exact_toComposableArrows E₂.exact_toComposableArrows
      (inferInstanceAs (Epi φ₀)) (inferInstanceAs (Mono φ₁)) (inferInstanceAs (Mono φ₃))
  have : Epi ((relativeConeOrientationLineCrossOf k F N (q + 1) Z).app (op K)) :=
    Abelian.epi_of_epi_of_epi_of_mono' (R₁ := mk₃ f₁ f₂ f₃) (R₂ := mk₃ g₁ g₂ g₃)
      (homMk₃ φ₁ _ φ₃ φ₄ w₁ w₂ w₃)
      E₃.exact_toComposableArrows E₄.exact_toComposableArrows
      z
      (inferInstanceAs (Epi φ₁)) (inferInstanceAs (Epi φ₃)) (inferInstanceAs (Mono φ₄))
  exact isIso_of_mono_of_epi _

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
