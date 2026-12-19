/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ManifoldWithBoundary
import TauCeti.Algebra.Homology.HomologySequenceLemmas
import TauCeti.Algebra.Homology.ShortComplex.FunctorCategory
import TauCeti.AlgebraicTopology.Singular.LocalHomology.PureKSheaf
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.Triple
import TauCeti.Algebra.Homology.Embedding.ExtendHomology.Sequence
import SymplecticGeometry.Topology.Category.TopTriple
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# The connecting morphism of the relative cone

Let `N` be a subset of a space `M`, `Z` a monotone map from the compact subsets of a space `Y` to
the subsets of `M`, and `p = k + 1`. On a compact set `K`, the relative cone
`relativeConeKPresheafOf R N Z p` is the mapping cone of the map
`C_(p - •)(N, N ∖ Z K) ⟶ C_(p - •)(M, M ∖ Z K)` induced by the inclusion of `N`, and its mapping
cone sequence `C(M, M ∖ Z K) ⟶ cone ⟶ C(N, N ∖ Z K)⟦1⟧` is short exact (Tau Ceti's
`CategoryTheory.NatTrans.mappingConeInrShortComplex` and
`CategoryTheory.NatTrans.shortExact_mappingConeInrShortComplex`). The projection onto the shifted
first term, on cohomology in degree `0`, is a morphism of K-presheaves from the cohomology of the
cone to `K ↦ H_k(N, N ∖ Z K)`, `SymplecticGeometry.relativeConeHomologyZeroδ`. Topologically it is
the boundary map `H_p(M, (M ∖ Z K) ∪ N) ⟶ H_k(N, N ∖ Z K)`, with the sign of the connecting
morphisms of pairs and triples. Nothing here needs a manifold. The identification of the
cohomology of `K ↦ C_(p - •)(M, M ∖ Z K)` with local homology is
`TauCeti.localChainKPresheafHomologyIsoOf`, from the file of the morphisms of local chains.

At a compact set `L` with `Z L` disjoint from `N`, the cone is its second term, and for `L ≤ K`
the restriction from `K` to `L` followed by the connecting morphism of the triple
`(M, M ∖ Z L, M ∖ Z K)` is `relativeConeHomologyZeroδ` at `K` followed by the inclusion
`(N, N ∖ Z K) ⟶ (M ∖ Z L, M ∖ Z K)`. This fixes the sign of `relativeConeHomologyZeroδ` against
`TopTriple.singularHomologyδ`. Its case along the segment of a collar is the one used for the
boundary map of orientation sheaves.

When `M` is a Hausdorff `(n + 1)`-manifold with boundary and `p` a point of `N` in `∂M`, the local
homology of `M` at `p` vanishes in every degree
(`SymplecticGeometry.isZero_localHomology_singleton_of_mem_boundary`), so the component of this
morphism at `{p}`, for the cone on `M`, identifies the cohomology of the cone with
`H_n(N, N ∖ {p})`.

## Main definitions

* `SymplecticGeometry.relativeConeHomologyZeroδ R N Z k`: the connecting morphism of the relative
  cone, from its cohomology in degree `0` to `K ↦ H_k(N, N ∖ Z K)`.
* `SymplecticGeometry.relativeConeHomologyZeroIsoOfDisjoint`: at a compact set `L` with `Z L`
  disjoint from `N`, the cohomology in degree `0` of the cone is `H_(k+1)(M, M ∖ Z L)`.
* `SymplecticGeometry.relativeConeTripleInnerMap`: the inclusion of pairs
  `(N, N ∖ S) ⟶ (M ∖ Z L, M ∖ Z K)` into the inner pair of the triple `(M, M ∖ Z L, M ∖ Z K)`.
* `SymplecticGeometry.relativeConeHomologyZeroBoundaryIso`: for `p ∈ N` a boundary point of `M`,
  the cohomology in degree `0` of the cone at `{p}` is `H_n(N, N ∖ {p}; S)`.
* `SymplecticGeometry.relativeConeHomologyZeroSheafStalkBoundaryIso`: for a tame boundary subset
  `N` and `p ∈ N`, the stalk at `p` of `relativeConeHomologyZeroSheaf S hN` is
  `H_n(N, N ∖ {p}; S)`. The lemma
  `SymplecticGeometry.germ_relativeConeHomologyZeroSheafStalkBoundaryIso_hom` computes it on
  germs.

## Main results

* `SymplecticGeometry.relativeConeHomologyZeroδ_exact`: the inclusion of the second term into the
  cone, on cohomology in degree `0`, followed by `relativeConeHomologyZeroδ`, is exact.
* `SymplecticGeometry.mono_relativeConeHomologyZeroδ_app` and
  `SymplecticGeometry.isIso_relativeConeHomologyZeroδ_app`: the component at `K` is a
  monomorphism when `H_p(M, M ∖ Z K)` vanishes, and an isomorphism when `H_k(M, M ∖ Z K)` vanishes
  too.
* `SymplecticGeometry.relativeConeHomologyZeroIsoOfDisjoint_hom_naturality`: for `L' ≤ L` with
  `Z L` disjoint from `N`, `relativeConeHomologyZeroIsoOfDisjoint` turns the restriction of the
  cone from `L` to `L'` into the restriction `H_(k+1)(M, M ∖ Z L) ⟶ H_(k+1)(M, M ∖ Z L')`; so
  one is an isomorphism exactly when the other is
  (`SymplecticGeometry.isIso_homologyMap_relativeConeKPresheafOf_map_iff`).
* `SymplecticGeometry.relativeConeHomologyZeroδ_comp_singularHomologyMap`: the comparison with the
  connecting morphism of the triple `(M, M ∖ Z L, M ∖ Z K)`.
* `SymplecticGeometry.relativeConeHomologyZeroδ_collarSegment`: its case `K = σ`, `L = {p}` for
  the segment `σ = c ({z} × [0, 1 / 2])` of a collar `c` of `D ⊆ N` and `p = c (z, 1 / 2)`, with
  `N ∩ σ ⊆ {z}`, read in `H_k(N, N ∖ z)` and through `TauCeti.IsCollar.collarSegmentTriple`.
* `SymplecticGeometry.isIso_singularHomologyMap_relativeConeTripleInnerMap_collarSegment`: for `M`
  Hausdorff and `D` a neighbourhood of `z` in `N`, the inclusion `(N, N ∖ z) ⟶ (M ∖ p, M ∖ σ)`
  induces isomorphisms on singular homology, since by excision it agrees with Tau Ceti's
  inclusion `(D, D ∖ z) ⟶ (M ∖ p, M ∖ σ)` (`TauCeti.IsCollar.collarSegmentTripleInnerMap`).
* `SymplecticGeometry.isIso_homologyMap_relativeConeKPresheafOf_map_collarSegment`: under the same
  hypotheses, the restriction of the cohomology in degree `0` of the cone from `σ` to `{p}` is an
  isomorphism, since the other maps of `relativeConeHomologyZeroδ_collarSegment` are.

## Implementation notes

The comparison with the triple compares the cone of `N ⊆ M` with that of the first map of the
chain sequence of the triple, by `CochainComplex.mappingCone.homologyMap_map_comp_triangle_mor₃`,
reads the cone of that map through
`CochainComplex.mappingCone.homologyMap_triangle_mor₃_comp_shiftIso_hom`, and compares the
connecting morphisms of the extended and unextended chain sequences by Tau Ceti's
`CategoryTheory.ShortComplex.ShortExact.extend_δ_comp_extendHomologyIso_hom`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Lemma A.6.4 (Lemma A.6.3 in
  arXiv:1309.2370v4), which uses this boundary map.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1, the long exact sequence of a
  triple.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti Topology

universe w v u

namespace SymplecticGeometry

/-! ### The connecting morphism of the relative cone along a support map -/

section General

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] {Y : TopCat.{w}}
  (N : Set M) (Z : Compacts Y →o Set M) (k : ℕ)

/-- **The connecting morphism of the relative cone.** For `N ⊆ M`, a monotone map `Z` from the
compact subsets of `Y` to the subsets of `M`, and `p = k + 1`, the morphism of K-presheaves on `Y`
from the cohomology in degree `0` of `relativeConeKPresheafOf R N Z p` to `K ↦ H_k(N, N ∖ Z K)`:
the projection of the cone onto its shifted first term `C_(p - •)(N, N ∖ Z K)⟦1⟧` (the second map
of Tau Ceti's `CategoryTheory.NatTrans.mappingConeInrShortComplex`) on cohomology in degree `0`,
followed by the identification of the cohomology of the shift in degree `0` with that of
`C_(p - •)(N, N ∖ Z K)` in degree `1`, which is `H_k(N, N ∖ Z K)`
(`localChainKPresheafHomologyIsoOf`).

A cocycle of the cone in degree `0` is a pair `(x, y)` of a `k`-cycle `x` of `(N, N ∖ Z K)` and a
`(k + 1)`-chain `y` of `(M, M ∖ Z K)` with `∂y = -x`; it is sent to the class of `-x = ∂y`. This is
the sign of the connecting morphisms of pairs and triples (`TopTriple.singularHomologyδ`), applied
to the class of `y`. -/
def relativeConeHomologyZeroδ :
    relativeConeKPresheafOf R N Z (k + 1) ⋙ homologyFunctor A (ComplexShape.up ℤ) 0 ⟶
      (relativeConeSupportOf N Z).monotone.functor.op ⋙ localHomologyFunctor R N k :=
  Functor.whiskerRight (NatTrans.mappingConeInrShortComplex
      (relativeConeInclusion R N Z (k + 1))).g (homologyFunctor A (ComplexShape.up ℤ) 0) ≫
    Functor.whiskerLeft (localChainKPresheaf R (relativeConeSupportOf N Z) (k + 1))
      ((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso 1 0 1 (add_zero 1)).hom ≫
    (localChainKPresheafHomologyIsoOf R (relativeConeSupportOf N Z) (k + 1) k
      (by ring)).hom

lemma relativeConeHomologyZeroδ_def :
    relativeConeHomologyZeroδ R N Z k =
      Functor.whiskerRight (NatTrans.mappingConeInrShortComplex
          (relativeConeInclusion R N Z (k + 1))).g (homologyFunctor A (ComplexShape.up ℤ) 0) ≫
        Functor.whiskerLeft (localChainKPresheaf R (relativeConeSupportOf N Z) (k + 1))
          ((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso 1 0 1 (add_zero 1)).hom ≫
        (localChainKPresheafHomologyIsoOf R (relativeConeSupportOf N Z) (k + 1) k
          (by ring)).hom :=
  (rfl)

/-- The component of `relativeConeHomologyZeroδ` at `K`: the projection of the cone at `K` onto
`C_(p - •)(N, N ∖ Z K)⟦1⟧` on cohomology in degree `0`, followed by the identification of the
cohomology of the shift with `H_k(N, N ∖ Z K)`. -/
lemma relativeConeHomologyZeroδ_app (K : (Compacts Y)ᵒᵖ) :
    (relativeConeHomologyZeroδ R N Z k).app K =
      homologyMap (CochainComplex.mappingCone.triangle
          ((relativeConeInclusion R N Z (k + 1)).app K)).mor₃ 0 ≫
        ((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso 1 0 1 (add_zero 1)).hom.app _ ≫
        ((localChainComplex R (relativeConeSupportOf N Z K.unop)).extendHomologyIso
          (ComplexShape.embeddingUpIntLE (k + 1)) (by simp)).hom := by
  -- `rw` and `simp` with `NatTrans.comp_app` fail here, since the third term of
  -- `mappingConeInrShortComplex` is only definitionally the shifted complex: `rfl` splits the
  -- components of the composite and of the projection `(triangle _).mor₃`
  rw [relativeConeHomologyZeroδ_def, ← localChainKPresheafHomologyIsoOf_hom_app]
  rfl

/-- **Exactness at the cohomology of the relative cone.** The inclusion of
`C_(p - •)(M, M ∖ Z K)` into the cone, on cohomology in degree `0`, followed by
`relativeConeHomologyZeroδ`, is exact at the cohomology in degree `0` of the cone. -/
theorem relativeConeHomologyZeroδ_exact :
    (ShortComplex.mk (Functor.whiskerRight (NatTrans.mappingConeInrShortComplex
        (relativeConeInclusion R N Z (k + 1))).f (homologyFunctor A (ComplexShape.up ℤ) 0))
      (relativeConeHomologyZeroδ R N Z k) (by
        rw [relativeConeHomologyZeroδ_def, ← Category.assoc, ← Functor.whiskerRight_comp,
          ShortComplex.zero, Functor.whiskerRight_zero, zero_comp])).Exact := by
  rw [ShortComplex.exact_iff_evaluation]
  intro K
  have hS := ((NatTrans.shortExact_mappingConeInrShortComplex
    (relativeConeInclusion R N Z (k + 1))).map_of_exact ((evaluation _ _).obj K)).homology_exact₂ 0
  refine ShortComplex.exact_of_iso ?_ hS
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
    (((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso 1 0 1 (add_zero 1)).app
        ((localChainKPresheaf R (relativeConeSupportOf N Z) (k + 1)).obj K) ≪≫
      (localChainComplex R (relativeConeSupportOf N Z K.unop)).extendHomologyIso
        (ComplexShape.embeddingUpIntLE (k + 1)) (by simp)) ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact homologyFunctor_map ..
  · rw [Iso.refl_hom, Category.id_comp]
    -- both sides are those of `relativeConeHomologyZeroδ_app`, up to the components of a short
    -- complex mapped by `evaluation` and of a composite of isomorphisms
    exact relativeConeHomologyZeroδ_app R N Z k K

/-- The component of `relativeConeHomologyZeroδ` at `K` is a monomorphism when
`H_p(M, M ∖ Z K)` vanishes, `p = k + 1`. -/
theorem mono_relativeConeHomologyZeroδ_app {K : (Compacts Y)ᵒᵖ}
    (h : IsZero (localHomology R (Z K.unop) (k + 1))) :
    Mono ((relativeConeHomologyZeroδ R N Z k).app K) := by
  have hL : ((localChainKPresheaf R Z (k + 1)).obj K).ExactAt 0 :=
    (localChainComplex_extend_exactAt_iff R _ _ _).2 fun j hj ↦ by
      obtain rfl : j = k + 1 := by omega
      exact h
  exact ((ShortComplex.exact_iff_evaluation _).1 (relativeConeHomologyZeroδ_exact R N Z k) K).mono_g
    (hL.isZero_homology.eq_of_src _ _)

/-- **The connecting morphism of the relative cone is an isomorphism where `M` has no local
homology.** The component of `relativeConeHomologyZeroδ` at `K` is an isomorphism when
`H_p(M, M ∖ Z K)` and `H_k(M, M ∖ Z K)` both vanish, `p = k + 1`. -/
theorem isIso_relativeConeHomologyZeroδ_app {K : (Compacts Y)ᵒᵖ}
    (h : IsZero (localHomology R (Z K.unop) (k + 1)))
    (h' : IsZero (localHomology R (Z K.unop) k)) :
    IsIso ((relativeConeHomologyZeroδ R N Z k).app K) := by
  have hS := (NatTrans.shortExact_mappingConeInrShortComplex
    (relativeConeInclusion R N Z (k + 1))).map_of_exact ((evaluation _ _).obj K)
  have hL (i : ℤ) (hi : i = 0 ∨ i = 1) : ((localChainKPresheaf R Z (k + 1)).obj K).ExactAt i :=
    (localChainComplex_extend_exactAt_iff R _ _ _).2 fun j hj ↦ by
      obtain rfl | rfl : j = k + 1 ∨ j = k := by omega
      exacts [h, h']
  have := (quasiIsoAt_iff_isIso_homologyMap _ _).1
    (hS.quasiIsoAt_g 0 (hL 0 (.inl rfl)) fun j hj ↦ hL j (.inr (by simp at hj; omega)))
  rw [ShortComplex.map_g, evaluation_obj_map, NatTrans.mappingConeInrShortComplex_g_app] at this
  rw [relativeConeHomologyZeroδ_app]
  exact IsIso.comp_isIso' this (IsIso.comp_isIso' inferInstance (Iso.isIso_hom _))

/-! ### Comparison with the connecting morphism of a triple -/

variable {N Z} in
/-- For a compact set `L` with `Z L` disjoint from `N`, the cohomology in degree `0` of the
relative cone at `L` is `H_p(M, M ∖ Z L)`, `p = k + 1`: the first term of the cone vanishes, so
the inclusion of the second term is an isomorphism. -/
def relativeConeHomologyZeroIsoOfDisjoint {L : Compacts Y} (hL : Disjoint N (Z L)) :
    ((relativeConeKPresheafOf R N Z (k + 1)).obj (op L)).homology 0 ≅
      localHomology R (Z L) (k + 1) :=
  haveI := isIso_inr_relativeConeInclusion_app_of_disjoint R (k + 1) hL
  (homologyFunctor A (ComplexShape.up ℤ) 0).mapIso
      (X := (relativeConeKPresheafOf R N Z (k + 1)).obj (op L))
      (asIso (CochainComplex.mappingCone.inr ((relativeConeInclusion R N Z (k + 1)).app
        (op L)))).symm ≪≫
    (localChainComplex R (Z L)).extendHomologyIso (ComplexShape.embeddingUpIntLE (k + 1))
      (by simp)

variable {N Z} in
lemma relativeConeHomologyZeroIsoOfDisjoint_def {L : Compacts Y} (hL : Disjoint N (Z L)) :
    relativeConeHomologyZeroIsoOfDisjoint R k hL =
      haveI := isIso_inr_relativeConeInclusion_app_of_disjoint R (k + 1) hL
      (homologyFunctor A (ComplexShape.up ℤ) 0).mapIso
          (X := (relativeConeKPresheafOf R N Z (k + 1)).obj (op L))
          (asIso (CochainComplex.mappingCone.inr ((relativeConeInclusion R N Z (k + 1)).app
            (op L)))).symm ≪≫
        (localChainComplex R (Z L)).extendHomologyIso (ComplexShape.embeddingUpIntLE (k + 1))
          (by simp) :=
  (rfl)

variable {N Z} in
/-- After the inclusion `inr` of the second term into the cone, the isomorphism
`relativeConeHomologyZeroIsoOfDisjoint` is the identification of the cohomology in degree `0` of
`C_(p - •)(M, M ∖ Z L)` with `H_p(M, M ∖ Z L)`, `p = k + 1`. -/
lemma homologyMap_inr_comp_relativeConeHomologyZeroIsoOfDisjoint_hom {L : Compacts Y}
    (hL : Disjoint N (Z L)) :
    homologyMap (CochainComplex.mappingCone.inr ((relativeConeInclusion R N Z (k + 1)).app
        (op L))) 0 ≫ (relativeConeHomologyZeroIsoOfDisjoint R k hL).hom =
      ((localChainComplex R (Z L)).extendHomologyIso (ComplexShape.embeddingUpIntLE (k + 1))
        (by simp)).hom := by
  have := isIso_inr_relativeConeInclusion_app_of_disjoint R (k + 1) hL
  rw [relativeConeHomologyZeroIsoOfDisjoint_def]
  -- the values of the cone are mapping cones only once `relativeConeKPresheafOf` is unfolded
  change homologyMap _ 0 ≫ homologyMap (inv _) 0 ≫ _ = _
  rw [← homologyMap_comp_assoc, IsIso.hom_inv_id, homologyMap_id, Category.id_comp]

variable {N Z} in
/-- **Naturality of `relativeConeHomologyZeroIsoOfDisjoint`.** For compact sets `L' ≤ L` with
`Z L` disjoint from `N`, and `p = k + 1`, the restriction of the cohomology in degree `0` of the
relative cone from `L` to `L'`, read in local homology at both ends
(`relativeConeHomologyZeroIsoOfDisjoint`), is the restriction
`H_p(M, M ∖ Z L) ⟶ H_p(M, M ∖ Z L')`. -/
theorem relativeConeHomologyZeroIsoOfDisjoint_hom_naturality {L L' : Compacts Y} (hLL' : L' ≤ L)
    (hL : Disjoint N (Z L)) :
    homologyMap ((relativeConeKPresheafOf R N Z (k + 1)).map (homOfLE hLL').op) 0 ≫
        (relativeConeHomologyZeroIsoOfDisjoint R k (hL.mono_right (Z.monotone hLL'))).hom =
      (relativeConeHomologyZeroIsoOfDisjoint R k hL).hom ≫
        localHomologyRestriction R (Z.monotone hLL') (k + 1) := by
  have := isIso_inr_relativeConeInclusion_app_of_disjoint R (k + 1) hL
  have hL' : Disjoint N (Z L') := hL.mono_right (Z.monotone hLL')
  -- on chains, the restriction of the cone is that of its second term, through `inr`
  have hchain : CochainComplex.mappingCone.inr ((relativeConeInclusion R N Z (k + 1)).app
        (op L)) ≫ (relativeConeKPresheafOf R N Z (k + 1)).map (homOfLE hLL').op =
      (localChainKPresheaf R Z (k + 1)).map (homOfLE hLL').op ≫
        CochainComplex.mappingCone.inr ((relativeConeInclusion R N Z (k + 1)).app (op L')) := by
    rw [relativeConeKPresheafOf_map, CochainComplex.mappingCone.map]
    exact CochainComplex.mappingCone.inr_desc _ _ _ _
  refine (cancel_epi (homologyMap (CochainComplex.mappingCone.inr
    ((relativeConeInclusion R N Z (k + 1)).app (op L))) 0)).1 ?_
  -- the values of the cone appear both as values of `relativeConeKPresheafOf` and as mapping
  -- cones, so the steps are composed by `Eq.trans` rather than rewritten
  calc _ = homologyMap ((localChainKPresheaf R Z (k + 1)).map (homOfLE hLL').op ≫
          CochainComplex.mappingCone.inr ((relativeConeInclusion R N Z (k + 1)).app (op L'))) 0 ≫
          (relativeConeHomologyZeroIsoOfDisjoint R k hL').hom :=
        (homologyMap_comp_assoc _ _ _ _).symm.trans (by rw [hchain]; rfl)
    _ = homologyMap ((localChainKPresheaf R Z (k + 1)).map (homOfLE hLL').op) 0 ≫
          ((localChainComplex R (Z L')).extendHomologyIso (ComplexShape.embeddingUpIntLE (k + 1))
            (by simp)).hom :=
        (homologyMap_comp_assoc _ _ _ _).trans (congrArg (_ ≫ ·)
          (homologyMap_inr_comp_relativeConeHomologyZeroIsoOfDisjoint_hom R k hL'))
    _ = _ := by
      rw [localChainKPresheaf_map]
      exact (extendHomologyIso_hom_naturality _ _ _).trans
        ((congrArg (_ ≫ ·) (homologyMap_localChainRestriction R _ (k + 1))).trans
          ((congrArg (· ≫ _)
            (homologyMap_inr_comp_relativeConeHomologyZeroIsoOfDisjoint_hom R k hL).symm).trans
            (Category.assoc _ _ _)))

variable {N Z} in
/-- For compact sets `L' ≤ L` with `Z L` disjoint from `N`, the restriction of the cohomology in
degree `0` of the relative cone from `L` to `L'` is an isomorphism if and only if the restriction
`H_(k+1)(M, M ∖ Z L) ⟶ H_(k+1)(M, M ∖ Z L')` is. -/
theorem isIso_homologyMap_relativeConeKPresheafOf_map_iff {L L' : Compacts Y} (hLL' : L' ≤ L)
    (hL : Disjoint N (Z L)) :
    IsIso (homologyMap ((relativeConeKPresheafOf R N Z (k + 1)).map (homOfLE hLL').op) 0) ↔
      IsIso (localHomologyRestriction R (Z.monotone hLL') (k + 1)) := by
  rw [← isIso_comp_right_iff _ (relativeConeHomologyZeroIsoOfDisjoint R k
    (hL.mono_right (Z.monotone hLL'))).hom,
    relativeConeHomologyZeroIsoOfDisjoint_hom_naturality R k hLL' hL, isIso_comp_left_iff]

variable {N Z} in
/-- The inclusion of pairs `(N, N ∖ S) ⟶ (M ∖ Z L, M ∖ Z K)`, into the inner pair of the triple
`(M, M ∖ Z L, M ∖ Z K)`, for `L ≤ K` with `Z L` disjoint from `N` and `S ⊆ N` containing
`N ∩ Z K`. -/
def relativeConeTripleInnerMap {K L : Compacts Y} (hLK : L ≤ K) (hL : Disjoint N (Z L))
    {S : Set N} (hS : relativeConeSupportOf N Z K ⊆ S) :
    TopPair.ofSubset (Sᶜ : Set (TopCat.of N)) ⟶
      TopTriple.innerPair.obj
        (TopTriple.ofSubset (X := TopCat.of M) (compl_subset_compl.2 (Z.monotone hLK))) :=
  TopTriple.ofSubsetInnerPairMap _ (TopCat.ofHom (ContinuousMap.subtypeVal N))
    (fun x ↦ hL.notMem_of_mem_left x.property)
    (fun _ hx hxK ↦ hx (hS (by rw [relativeConeSupportOf_apply]; exact hxK)))

variable {N Z} in
/-- The inclusion `relativeConeTripleInnerMap` sends `x ∈ N` to `x`. -/
lemma relativeConeTripleInnerMap_fst_apply {K L : Compacts Y} (hLK : L ≤ K)
    (hL : Disjoint N (Z L)) {S : Set N} (hS : relativeConeSupportOf N Z K ⊆ S) (x : N) :
    (TopPair.Hom.fst (relativeConeTripleInnerMap hLK hL hS) x).val = x := by
  rw [relativeConeTripleInnerMap]
  exact TopTriple.ofSubsetInnerPairMap_fst_apply _ _ _ _ _

variable {N Z} in
/-- Changing the subset `S` of `relativeConeTripleInnerMap` along an equality is the identification
of local homology along that equality. -/
lemma eqToHom_comp_singularHomologyMap_relativeConeTripleInnerMap {K L : Compacts Y} (hLK : L ≤ K)
    (hL : Disjoint N (Z L)) {S T : Set N} (hST : S = T) (hS : relativeConeSupportOf N Z K ⊆ S)
    (hT : relativeConeSupportOf N Z K ⊆ T) :
    eqToHom (congrArg (fun s ↦ localHomology R s k) hST) ≫
        TopPair.singularHomologyMap (relativeConeTripleInnerMap hLK hL hT) R k =
      TopPair.singularHomologyMap (relativeConeTripleInnerMap hLK hL hS) R k := by
  subst hST
  exact Category.id_comp _

variable {N Z} in
/-- **The connecting morphism of the relative cone and that of a triple.** Let `L ≤ K` be compact
sets with `Z L` disjoint from `N`, and `p = k + 1`. Restricting the cohomology in degree `0`
of the relative cone from `K` to `L`, reading it in `H_p(M, M ∖ Z L)`
(`relativeConeHomologyZeroIsoOfDisjoint`) and applying the connecting morphism of the triple
`(M, M ∖ Z L, M ∖ Z K)` is `relativeConeHomologyZeroδ` at `K` followed by the map induced by the
inclusion `(N, N ∖ Z K) ⟶ (M ∖ Z L, M ∖ Z K)` (`relativeConeTripleInnerMap`).

So `relativeConeHomologyZeroδ` has the sign of the connecting morphisms of triples
(`TopTriple.singularHomologyδ`). -/
theorem relativeConeHomologyZeroδ_comp_singularHomologyMap {K L : Compacts Y} (hLK : L ≤ K)
    (hL : Disjoint N (Z L)) :
    homologyMap ((relativeConeKPresheafOf R N Z (k + 1)).map (homOfLE hLK).op) 0 ≫
        (relativeConeHomologyZeroIsoOfDisjoint R k hL).hom ≫
          TopTriple.singularHomologyδOfSubset R
            (X := TopCat.of M) (compl_subset_compl.2 (Z.monotone hLK)) (k + 1) k =
      (relativeConeHomologyZeroδ R N Z k).app (op K) ≫
        TopPair.singularHomologyMap (relativeConeTripleInnerMap hLK hL subset_rfl) R k := by
  set h : (Z K)ᶜ ⊆ (Z L)ᶜ := compl_subset_compl.2 (Z.monotone hLK)
  have hS₀ := TopTriple.shortExact_singularChainComplexShortComplexOfSubset R (X := TopCat.of M) h
  -- the extension of the chain sequence of the triple, with last term written as the value at
  -- `L` of the second term of the cone
  let S : ShortComplex (CochainComplex A ℤ) :=
    ShortComplex.mk (X₃ := (localChainKPresheaf R Z (k + 1)).obj (op L))
      (extendMap (TopTriple.singularChainComplexShortComplexOfSubset R (X := TopCat.of M) h).f
        (ComplexShape.embeddingUpIntLE (k + 1)))
      (extendMap (TopTriple.singularChainComplexShortComplexOfSubset R (X := TopCat.of M) h).g
        (ComplexShape.embeddingUpIntLE (k + 1)))
      ((TopTriple.singularChainComplexShortComplexOfSubset R (X := TopCat.of M) h).map
        ((ComplexShape.embeddingUpIntLE (k + 1)).extendFunctor A)).zero
  have hS : S.ShortExact := hS₀.extend (ComplexShape.embeddingUpIntLE (k + 1))
  set φ := (relativeConeInclusion R N Z (k + 1)).app (op K)
  set φL := (relativeConeInclusion R N Z (k + 1)).app (op L)
  set ψ : (localChainKPresheaf R (relativeConeSupportOf N Z) (k + 1)).obj (op K) ⟶ S.X₁ :=
    extendMap (TopPair.singularChainComplexMap (relativeConeTripleInnerMap hLK hL subset_rfl) R)
      (ComplexShape.embeddingUpIntLE (k + 1))
  set b : (localChainKPresheaf R Z (k + 1)).obj (op K) ⟶ S.X₂ :=
    extendMap (TopPair.singularChainComplexMap (TopTriple.ofSubsetTotalPairIso h).hom R)
      (ComplexShape.embeddingUpIntLE (k + 1))
  have e₁ : localChainMap R (ContinuousMap.subtypeVal N)
        (subtypeVal_preimage_subset_relativeConeSupportOf N Z K) ≫
      TopPair.singularChainComplexMap (TopTriple.ofSubsetTotalPairIso h).hom R =
      TopPair.singularChainComplexMap (relativeConeTripleInnerMap hLK hL subset_rfl) R ≫
        TopPair.singularChainComplexMap (TopTriple.innerToTotal.app (TopTriple.ofSubset h)) R := by
    rw [localChainMap_def, ← TopPair.singularChainComplexMap_comp,
      ← TopPair.singularChainComplexMap_comp, relativeConeTripleInnerMap]
    exact congrArg (TopPair.singularChainComplexMap · R)
      (TopTriple.ofSubsetInnerPairMap_comp_innerToTotal _ _ _ _).symm
  have e₂ : localChainRestriction R (Z.monotone hLK) =
      TopPair.singularChainComplexMap (TopTriple.ofSubsetTotalPairIso h).hom R ≫
        TopPair.singularChainComplexMap (TopTriple.totalToOuter.app (TopTriple.ofSubset h)) R := by
    rw [localChainRestriction_def, ← TopPair.singularChainComplexMap_comp]
    refine congrArg (TopPair.singularChainComplexMap · R) (TopPair.hom_ext_of_fst _ ?_)
    rw [TopPair.Hom.fst_comp, TopTriple.ofSubsetTotalPairIso_hom_fst,
      TopTriple.totalToOuter_app_fst]
    exact (TopPair.ofSubsetMap_fst _ _).trans (Category.comp_id _).symm
  have comm : φ ≫ b = ψ ≫ S.f := by
    simp only [φ, b, ψ, S, relativeConeInclusion_app]
    exact (extendMap_comp _ _ _).symm.trans <| (congrArg (extendMap · _) e₁).trans
      (extendMap_comp _ _ _)
  have hg : (localChainKPresheaf R Z (k + 1)).map (homOfLE hLK).op = b ≫ S.g := by
    simp only [b, S, localChainKPresheaf_map]
    exact (congrArg (extendMap · _) e₂).trans (extendMap_comp _ _ _)
  have hZL := isZero_localChainKPresheaf_relativeConeSupportOf_obj R (k + 1) hL
  let dL : CochainComplex.mappingCone φL ⟶ (localChainKPresheaf R Z (k + 1)).obj (op L) :=
    CochainComplex.mappingCone.desc φL 0 (𝟙 _) (by rw [hZL.eq_of_src φL 0]; simp)
  have hchain : CochainComplex.mappingCone.map φ φL
        ((localChainKPresheaf R (relativeConeSupportOf N Z) (k + 1)).map (homOfLE hLK).op)
        ((localChainKPresheaf R Z (k + 1)).map (homOfLE hLK).op)
        ((relativeConeInclusion R N Z (k + 1)).naturality _).symm ≫ dL =
      CochainComplex.mappingCone.map φ S.f ψ b comm ≫
        CochainComplex.mappingCone.descShortComplex S := by
    ext n
    refine CochainComplex.mappingCone.ext_from φ (n + 1) n rfl ?_ ?_
    · simp [CochainComplex.mappingCone.map, CochainComplex.mappingCone.descShortComplex, dL]
    · simp only [CochainComplex.mappingCone.map, CochainComplex.mappingCone.descShortComplex, dL,
        HomologicalComplex.comp_f, CochainComplex.mappingCone.inr_f_desc_f_assoc]
      rw [← HomologicalComplex.comp_f, ← HomologicalComplex.comp_f, Category.assoc,
        CochainComplex.mappingCone.inr_desc, Category.comp_id, Category.assoc,
        CochainComplex.mappingCone.inr_f_desc_f, ← HomologicalComplex.comp_f, hg]
  have : IsIso (CochainComplex.mappingCone.inr φL) :=
    isIso_inr_relativeConeInclusion_app_of_disjoint R (k + 1) hL
  have hdL : inv (CochainComplex.mappingCone.inr φL) = dL :=
    CochainComplex.mappingCone.inv_inr_of_isZero φL hZL
  have hδS := CochainComplex.mappingCone.homologyMap_triangle_mor₃_comp_shiftIso_hom hS 0 1
    (add_zero 1)
  have key : hS.δ 0 1 (by simp) ≫
      ((TopPair.singularChainComplex
        (TopTriple.innerPair.obj (TopTriple.ofSubset (X := TopCat.of M) h)) R).extendHomologyIso
          (ComplexShape.embeddingUpIntLE (k + 1)) (j := k) (by simp)).hom =
      ((localChainComplex R (Z L)).extendHomologyIso (ComplexShape.embeddingUpIntLE (k + 1))
        (j := k + 1) (by simp)).hom ≫ hS₀.δ (k + 1) k (by simp) :=
    ShortComplex.ShortExact.extend_δ_comp_extendHomologyIso_hom hS₀ _ (by simp) _ _ _
  have hnat := CochainComplex.mappingCone.homologyMap_map_comp_triangle_mor₃ φ S.f ψ b comm 0 1
    (add_zero 1)
  have hchain' : (relativeConeKPresheafOf R N Z (k + 1)).map (homOfLE hLK).op ≫ dL =
      CochainComplex.mappingCone.map φ S.f ψ b comm ≫
        CochainComplex.mappingCone.descShortComplex S :=
    hchain
  -- The values of the cone appear both as values of `relativeConeKPresheafOf` and as mapping
  -- cones, which agree only once its definition is unfolded, so several rewrites need `erw`.
  calc _ = homologyMap ((relativeConeKPresheafOf R N Z (k + 1)).map (homOfLE hLK).op ≫ dL) 0 ≫
        ((localChainComplex R (Z L)).extendHomologyIso (ComplexShape.embeddingUpIntLE (k + 1))
          (j := k + 1) (by simp)).hom ≫ hS₀.δ (k + 1) k (by simp) := by
        erw [homologyMap_comp]
        rw [Category.assoc, ← TopTriple.singularHomologyδOfSubset_def R h (k + 1) k rfl, ← hdL]
        -- the left side is the right side once `relativeConeHomologyZeroIsoOfDisjoint` is unfolded
        exact congrArg (CategoryStruct.comp _) (Category.assoc _ _ _)
    _ = _ := by
      rw [hchain']
      erw [← key]
      erw [homologyMap_comp]
      rw [Category.assoc, reassoc_of% hδS.symm]
      erw [reassoc_of% hnat]
      rw [relativeConeHomologyZeroδ_app]
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (CategoryStruct.comp _) (Category.assoc _ _ _).symm)
      erw [extendHomologyIso_hom_naturality]
      -- `TopPair.singularHomologyMap` is `homologyMap` of `TopPair.singularChainComplexMap`
      rfl

end General

/-! ### The segment of a collar -/

section Collar

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] {N : Set M} (k : ℕ) {D : Set M} {c : D × Ico (0 : ℝ) 1 → M}

/-- If `D ⊆ N` and `N` meets the segment `σ = c ({z} × [0, 1 / 2])` of a collar of `D` at most
in `z`, then the points of `N` on `σ` form the singleton `{z}`. -/
lemma relativeConeSupportOf_coeOrderHom_collarSegment (hc : IsCollar (Subtype.val : D → M) c)
    (z : D) (hDN : D ⊆ N) (hN : N ∩ IsCollar.collarSegment c z ⊆ {(z : M)}) :
    relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M))
        ⟨IsCollar.collarSegment c z, IsCollar.isCompact_collarSegment hc z⟩ =
      {⟨z, hDN z.property⟩} := by
  ext x
  rw [relativeConeSupportOf_apply, mem_preimage, Compacts.coeOrderHom_apply, Compacts.coe_mk,
    mem_singleton_iff, ← Subtype.coe_inj]
  refine ⟨fun hx ↦ hN ⟨x.property, hx⟩, fun hx ↦ ?_⟩
  rw [hx]
  exact hc.coe_mem_collarSegment z

/-- **The connecting morphism of the relative cone along the segment of a collar.** Let `c` be a
collar of `D ⊆ N` in `M`, `z ∈ D`, `p = c (z, 1 / 2)` and `σ = c ({z} × [0, 1 / 2])` with
`N ∩ σ ⊆ {z}`. Restricting the cohomology in degree `0` of the relative cone from `σ` to `{p}`,
reading it in `H_(k+1)(M, M ∖ p)` and applying the connecting morphism of
`TauCeti.IsCollar.collarSegmentTriple c z` is `relativeConeHomologyZeroδ` at `σ`, read in
`H_k(N, N ∖ z)`, followed by the map induced by the inclusion `(N, N ∖ z) ⟶ (M ∖ p, M ∖ σ)`. -/
theorem relativeConeHomologyZeroδ_collarSegment (hc : IsCollar (Subtype.val : D → M) c) (z : D)
    (hDN : D ⊆ N) (hN : N ∩ IsCollar.collarSegment c z ⊆ {(z : M)}) :
    homologyMap ((relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M)) (k + 1)).map
          (homOfLE (Compacts.singleton_le_iff.2 (IsCollar.apply_half_mem_collarSegment c z) :
            {c (z, CollarModel.half)} ≤
              ⟨IsCollar.collarSegment c z, IsCollar.isCompact_collarSegment hc z⟩)).op) 0 ≫
        (relativeConeHomologyZeroIsoOfDisjoint R k (disjoint_singleton_right.2
          (hc.apply_half_notMem_of_inter_collarSegment_subset z hN))).hom ≫
          (IsCollar.collarSegmentTriple c z).singularHomologyδ R (k + 1) k =
      (relativeConeHomologyZeroδ R N (Compacts.coeOrderHom (TopCat.of M)) k).app
          (op ⟨IsCollar.collarSegment c z, IsCollar.isCompact_collarSegment hc z⟩) ≫
        eqToHom (congrArg (fun s ↦ localHomology R s k)
          (relativeConeSupportOf_coeOrderHom_collarSegment hc z hDN hN)) ≫
        TopPair.singularHomologyMap (relativeConeTripleInnerMap
          (Compacts.singleton_le_iff.2 (IsCollar.apply_half_mem_collarSegment c z) :
            {c (z, CollarModel.half)} ≤
              ⟨IsCollar.collarSegment c z, IsCollar.isCompact_collarSegment hc z⟩)
          (disjoint_singleton_right.2 (hc.apply_half_notMem_of_inter_collarSegment_subset z hN))
          (relativeConeSupportOf_coeOrderHom_collarSegment hc z hDN hN).subset) R k := by
  -- the triple of `relativeConeHomologyZeroδ_comp_singularHomologyMap` is `collarSegmentTriple c z`
  -- once the coercions of the compact sets `{c (z, 1 / 2)}` and `σ` are unfolded
  exact (relativeConeHomologyZeroδ_comp_singularHomologyMap R k _ _).trans
    (congrArg (CategoryStruct.comp _)
    (eqToHom_comp_singularHomologyMap_relativeConeTripleInnerMap R k _ _
      (relativeConeSupportOf_coeOrderHom_collarSegment hc z hDN hN) subset_rfl _).symm)

/-- The inclusion `(D, D ∖ z) ⟶ (N, N ∖ z)` followed by the inclusion `(N, N ∖ z) ⟶ (M ∖ p, M ∖ σ)`
of `relativeConeTripleInnerMap` is `TauCeti.IsCollar.collarSegmentTripleInnerMap c z`, on singular
homology. -/
lemma localHomologyMap_inclusion_comp_singularHomologyMap_relativeConeTripleInnerMap_collarSegment
    (hc : IsCollar (Subtype.val : D → M) c) (z : D) (hDN : D ⊆ N)
    (hN : N ∩ IsCollar.collarSegment c z ⊆ {(z : M)}) :
    localHomologyMap R ⟨inclusion hDN, continuous_inclusion hDN⟩ (S := ({z} : Set D))
        (T := {(⟨z, hDN z.property⟩ : N)})
        (fun w (hw : inclusion hDN w = inclusion hDN z) ↦ inclusion_injective hDN hw) k ≫
      TopPair.singularHomologyMap (relativeConeTripleInnerMap
          (Compacts.singleton_le_iff.2 (IsCollar.apply_half_mem_collarSegment c z) :
            {c (z, CollarModel.half)} ≤
              ⟨IsCollar.collarSegment c z, IsCollar.isCompact_collarSegment hc z⟩)
          (disjoint_singleton_right.2 (hc.apply_half_notMem_of_inter_collarSegment_subset z hN))
          (relativeConeSupportOf_coeOrderHom_collarSegment hc z hDN hN).subset) R k =
      TopPair.singularHomologyMap (IsCollar.collarSegmentTripleInnerMap hc z) R k := by
  -- `rw` fails on this goal, which is type-correct only once the monotonicity of
  -- `Compacts.coeOrderHom` is unfolded, so the steps are chained by `Eq.trans`
  refine (eq_whisker (localHomologyMap_def R _ _ k) _).trans
    ((TopPair.singularHomologyMap_comp ..).symm.trans
      (congrArg (TopPair.singularHomologyMap · R k) (TopPair.hom_ext_of_fst _ ?_)))
  ext w
  exact Subtype.ext ((relativeConeTripleInnerMap_fst_apply _ _ _ _).trans
    ((congrArg Subtype.val (TopPair.ofSubsetMap_fst_apply _ _ w)).trans
      (IsCollar.collarSegmentTripleInnerMap_fst_apply hc z w).symm))

variable [T2Space M]

/-- Let `M` be Hausdorff, `c` a collar of `D ⊆ N` in `M`, `z ∈ D` with `D` a neighbourhood of `z`
in `N`, `p = c (z, 1 / 2)` and `σ = c ({z} × [0, 1 / 2])` with `N ∩ σ ⊆ {z}`. Then the inclusion
`(N, N ∖ z) ⟶ (M ∖ p, M ∖ σ)` induces isomorphisms on singular homology: its composite with the
inclusion `(D, D ∖ z) ⟶ (N, N ∖ z)`, an isomorphism by excision, is
`TauCeti.IsCollar.collarSegmentTripleInnerMap c z`. -/
theorem isIso_singularHomologyMap_relativeConeTripleInnerMap_collarSegment
    (hc : IsCollar (Subtype.val : D → M) c) (z : D) (hDN : D ⊆ N)
    (hN : N ∩ IsCollar.collarSegment c z ⊆ {(z : M)})
    (hD : D ∈ 𝓝[N] (z : M)) :
    IsIso (TopPair.singularHomologyMap (relativeConeTripleInnerMap
      (Compacts.singleton_le_iff.2 (IsCollar.apply_half_mem_collarSegment c z) :
        {c (z, CollarModel.half)} ≤
          ⟨IsCollar.collarSegment c z, IsCollar.isCompact_collarSegment hc z⟩)
      (disjoint_singleton_right.2 (hc.apply_half_notMem_of_inter_collarSegment_subset z hN))
      (relativeConeSupportOf_coeOrderHom_collarSegment hc z hDN hN).subset) R k) := by
  have hincl := isIso_localHomologyMap_singleton_of_isEmbedding R
    (g := ⟨inclusion hDN, continuous_inclusion hDN⟩) (IsEmbedding.inclusion hDN) (x := z)
    (by rw [ContinuousMap.coe_mk, range_inclusion]; exact preimage_coe_mem_nhds_subtype.2 hD)
    (fun w (hw : inclusion hDN w = inclusion hDN z) ↦ inclusion_injective hDN hw) k
  have hψ := IsCollar.isIso_singularHomologyMap_collarSegmentTripleInnerMap hc z R k
  exact IsIso.of_isIso_fac_left (hh := hψ)
    (localHomologyMap_inclusion_comp_singularHomologyMap_relativeConeTripleInnerMap_collarSegment
      R k hc z hDN hN)

/-- **The cohomology of the relative cone along the segment of a collar.** Let `M` be Hausdorff,
`c` a collar of `D ⊆ N` in `M`, `z ∈ D` with `D` a neighbourhood of `z` in `N`,
`p = c (z, 1 / 2)` and `σ = c ({z} × [0, 1 / 2])` with `N ∩ σ ⊆ {z}`. Then the restriction of
the cohomology in degree `0` of the relative cone `relativeConeKPresheafOf R N _ (k + 1)` from
`σ` to `{p}` is an isomorphism. -/
theorem isIso_homologyMap_relativeConeKPresheafOf_map_collarSegment
    (hc : IsCollar (Subtype.val : D → M) c) (z : D) (hDN : D ⊆ N)
    (hN : N ∩ IsCollar.collarSegment c z ⊆ {(z : M)})
    (hD : D ∈ 𝓝[N] (z : M)) :
    IsIso (homologyMap ((relativeConeKPresheafOf R N (Compacts.coeOrderHom (TopCat.of M))
      (k + 1)).map (homOfLE (Compacts.singleton_le_iff.2
        (IsCollar.apply_half_mem_collarSegment c z) : {c (z, CollarModel.half)} ≤
          ⟨IsCollar.collarSegment c z, IsCollar.isCompact_collarSegment hc z⟩)).op) 0) := by
  have hδ := isIso_relativeConeHomologyZeroδ_app R N (Compacts.coeOrderHom (TopCat.of M)) k
    (K := op ⟨IsCollar.collarSegment c z, IsCollar.isCompact_collarSegment hc z⟩)
    (IsCollar.isZero_localHomology_collarSegment hc z R _)
    (IsCollar.isZero_localHomology_collarSegment hc z R _)
  have hι := isIso_singularHomologyMap_relativeConeTripleInnerMap_collarSegment R k hc z hDN hN hD
  have hτ := IsCollar.isIso_singularHomologyδ_collarSegmentTriple hc z R k
  -- the other four maps of `relativeConeHomologyZeroδ_collarSegment` are isomorphisms; instance
  -- search does not match them against `hδ`, `hι`, `hτ` and the instance for `eqToHom`, whose
  -- objects agree with theirs only after unfolding, so the instances are given by hand
  refine @IsIso.of_isIso_fac_right _ _ _ _ _ _ _ _ ?_ ?_
    (relativeConeHomologyZeroδ_collarSegment R k hc z hDN hN)
  · exact IsIso.comp_isIso' (Iso.isIso_hom _) hτ
  · exact IsIso.comp_isIso' hδ (IsIso.comp_isIso' (Iso.isIso_hom (eqToIso (congrArg
      (fun s ↦ localHomology R s k) (relativeConeSupportOf_coeOrderHom_collarSegment hc z hDN hN))))
      hι)

end Collar

/-! ### The relative cone at a point of the boundary -/

open scoped Manifold

variable {M : Type w} [TopologicalSpace M] {N : Set M} {Λ : Type w} [Ring Λ]
  (S : ModuleCat.{w} Λ)

/-- The points of `N` that `N → M` sends to a point `p ∈ N` form the singleton `{⟨p, hp⟩}`. -/
lemma relativeConeSupportOf_coeOrderHom_singleton_of_mem {p : M} (hp : p ∈ N) :
    relativeConeSupportOf N (Compacts.coeOrderHom (TopCat.of M)) {p} = {⟨p, hp⟩} := by
  ext x
  rw [relativeConeSupportOf_apply, mem_preimage, Compacts.coeOrderHom_apply, Compacts.coe_singleton,
    mem_singleton_iff, mem_singleton_iff, Subtype.ext_iff]

variable {n : ℕ} [T2Space M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]

variable (N) in
/-- At a boundary point `p` of a Hausdorff `(n + 1)`-manifold with boundary `M`, the component at
`{p}` of the connecting morphism of the relative cone on `M` is an isomorphism: the local homology
of `M` at `p` vanishes. -/
theorem isIso_relativeConeHomologyZeroδ_app_singleton {p : M}
    (hp : p ∈ (𝓡∂ (n + 1)).boundary M) :
    IsIso ((relativeConeHomologyZeroδ S N (Compacts.coeOrderHom (TopCat.of M)) n).app
      (op {p})) := by
  refine isIso_relativeConeHomologyZeroδ_app S N _ n ?_ ?_ <;>
  · rw [unop_op, Compacts.coeOrderHom_apply, Compacts.coe_singleton]
    exact isZero_localHomology_singleton_of_mem_boundary S hp _

/-- **The cohomology of the relative cone at a boundary point.** Let `M` be a Hausdorff
`(n + 1)`-manifold with boundary, `N ⊆ M`, and `p ∈ N` a point of `∂M`. The cohomology in degree
`0` of the mapping cone of `C_(n + 1 - •)(N, N ∖ {p}) ⟶ C_(n + 1 - •)(M, M ∖ {p})` is
`H_n(N, N ∖ {p}; S)`, by the component at `{p}` of `relativeConeHomologyZeroδ`
(`isIso_relativeConeHomologyZeroδ_app_singleton`). -/
def relativeConeHomologyZeroBoundaryIso {p : M} (hpb : p ∈ (𝓡∂ (n + 1)).boundary M)
    (hp : p ∈ N) :
    ((relativeConeKPresheafOf S N (Compacts.coeOrderHom (TopCat.of M)) (n + 1)).obj
        (op {p})).homology 0 ≅ localHomology S {(⟨p, hp⟩ : N)} n :=
  haveI := isIso_relativeConeHomologyZeroδ_app_singleton N S hpb
  asIso ((relativeConeHomologyZeroδ S N (Compacts.coeOrderHom (TopCat.of M)) n).app (op {p})) ≪≫
    eqToIso (congrArg (fun s ↦ localHomology S s n)
      (relativeConeSupportOf_coeOrderHom_singleton_of_mem hp))

lemma relativeConeHomologyZeroBoundaryIso_def {p : M} (hpb : p ∈ (𝓡∂ (n + 1)).boundary M)
    (hp : p ∈ N) :
    relativeConeHomologyZeroBoundaryIso S hpb hp =
      haveI := isIso_relativeConeHomologyZeroδ_app_singleton N S hpb
      asIso ((relativeConeHomologyZeroδ S N (Compacts.coeOrderHom (TopCat.of M)) n).app
          (op {p})) ≪≫
        eqToIso (congrArg (fun s ↦ localHomology S s n)
          (relativeConeSupportOf_coeOrderHom_singleton_of_mem hp)) :=
  (rfl)

/-- **The stalk of the cohomology sheaf of the relative cone at a point of `N`.** For a Hausdorff
`(n + 1)`-manifold with boundary `M`, a tame boundary subset `N`, coefficients in a module `S` and
`p ∈ N`, the stalk at `p` of `relativeConeHomologyZeroSheaf S hN` is `H_n(N, N ∖ {p}; S)`:
`relativeConeHomologyZeroSheafStalkIso` followed by `relativeConeHomologyZeroBoundaryIso`. -/
def relativeConeHomologyZeroSheafStalkBoundaryIso (hN : IsTameBoundarySubset n N) {p : M}
    (hp : p ∈ N) :
    (relativeConeHomologyZeroSheaf S hN).presheaf.stalk p ≅
      localHomology S {(⟨p, hp⟩ : N)} n :=
  relativeConeHomologyZeroSheafStalkIso S hN p ≪≫
    relativeConeHomologyZeroBoundaryIso S (hN.subset_boundary hp) hp

lemma relativeConeHomologyZeroSheafStalkBoundaryIso_def (hN : IsTameBoundarySubset n N) {p : M}
    (hp : p ∈ N) :
    relativeConeHomologyZeroSheafStalkBoundaryIso S hN hp =
      relativeConeHomologyZeroSheafStalkIso S hN p ≪≫
        relativeConeHomologyZeroBoundaryIso S (hN.subset_boundary hp) hp :=
  (rfl)

/-- `relativeConeHomologyZeroSheafStalkBoundaryIso` sends the germ at `p ∈ N` of a section over
`U` to its component on `{p}`, in the cohomology in degree `0` of the cone on `{p}`, followed by
`relativeConeHomologyZeroBoundaryIso`. -/
@[reassoc (attr := simp)]
lemma germ_relativeConeHomologyZeroSheafStalkBoundaryIso_hom (hN : IsTameBoundarySubset n N)
    {p : M} (hp : p ∈ N) (U : Opens M) (hpU : p ∈ U) :
    (relativeConeHomologyZeroSheaf S hN).presheaf.germ U p hpU ≫
        (relativeConeHomologyZeroSheafStalkBoundaryIso S hN hp).hom =
      eqToHom (congrArg (fun P ↦ P.obj (op U)) (relativeConeHomologyZeroSheaf_presheaf S hN)) ≫
        (relativeConeHomologyZeroKSheaf S hN).obj.kRestrict U {p} (singleton_subset_iff.2 hpU) ≫
        eqToHom (congrArg (fun P ↦ P.obj (op {p})) (relativeConeHomologyZeroKSheaf_obj S hN)) ≫
        (relativeConeHomologyZeroBoundaryIso S (hN.subset_boundary hp) hp).hom := by
  rw [relativeConeHomologyZeroSheafStalkBoundaryIso_def, Iso.trans_hom,
    germ_relativeConeHomologyZeroSheafStalkIso_hom_assoc]

end SymplecticGeometry

end
