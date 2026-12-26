/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary

/-!
# The cohomology of the relative cone in degree `0` and the homology of `(M, (M ∖ Z K) ∪ N)`

Let `N` be a subset of a space `M`, `Z` a monotone map from the compact subsets of a space `Y` to
the subsets of `M`, and `p = k + 1`. On a compact set `K`, the relative cone
`relativeConeKPresheafOf R N Z p` is the mapping cone of the map
`C_(p - •)(N, N ∖ Z K) ⟶ C_(p - •)(M, M ∖ Z K)` induced by the inclusion of `N`. Its second term
maps to the relative chains `C_(p - •)(M, (M ∖ Z K) ∪ N)`, and this map kills the image of the
first term, since the chains of `N` lie in `(M ∖ Z K) ∪ N`. So it extends to the cone
(`CochainComplex.mappingCone.desc`), and gives on cohomology in degree `0` the morphism

`SymplecticGeometry.relativeConeHomologyZeroToRelHomology : H⁰(cone at K) ⟶ H_p(M, (M ∖ Z K) ∪ N)`.

Topologically, a cocycle `(x, y)` of the cone, with `x` a `k`-cycle of `(N, N ∖ Z K)` and `y` a
`p`-chain of `(M, M ∖ Z K)` with `∂y = -x`, is sent to the class of `y`, a cycle modulo
`(M ∖ Z K) ∪ N`; on the classes that come from the second term, this is
`SymplecticGeometry.homologyMap_inr_comp_relativeConeHomologyZeroToRelHomology`.

At a compact set `L ≤ K` with `Z L` disjoint from `N`, where the cohomology of the cone is
`H_p(M, M ∖ Z L)` (`relativeConeHomologyZeroIsoOfDisjoint`), the restriction of the cone from `K`
to `L` is this morphism followed by the map `H_p(M, (M ∖ Z K) ∪ N) ⟶ H_p(M, M ∖ Z L)` that the
identity of `M` induces
(`SymplecticGeometry.relativeConeHomologyZeroToRelHomology_comp_singularHomologyMap`, and its
form `_of_eq` for a set given as equal to `Z L`). Nothing here needs a manifold. Like
`SymplecticGeometry.relativeConeHomologyZeroδ_comp_singularHomologyMap`, the proof reads the
restriction of the cone through
`homologyMap_relativeConeKPresheafOf_map_comp_relativeConeHomologyZeroIsoOfDisjoint_hom`.

## Main definitions and results

* `SymplecticGeometry.relativeConeToRelChains`: the chain map from the cone at `K` to the
  extension of `C(M, (M ∖ Z K) ∪ N)`.
* `SymplecticGeometry.relativeConeHomologyZeroToRelHomology`: its map in cohomology in degree `0`,
  with values in `H_p(M, (M ∖ Z K) ∪ N)`.
* `SymplecticGeometry.homologyMap_inr_comp_relativeConeHomologyZeroToRelHomology`: its value on
  the classes of the second term of the cone.
* `SymplecticGeometry.relativeConeHomologyZeroToRelHomology_comp_singularHomologyMap`: its
  compatibility with the restriction to a compact set `L` with `Z L` disjoint from `N`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition A.6.2, which reads the orientation sheaf of a
  manifold with boundary through the pairs `(M, (M ∖ K) ∪ ∂M)`.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite Set TopologicalSpace HomologicalComplex TauCeti

universe w v u

namespace SymplecticGeometry

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M : Type w} [TopologicalSpace M] {Y : TopCat.{w}}
  (N : Set M) (Z : Compacts Y →o Set M) (k : ℕ)

/-- The chain map `C(M, M ∖ Z K) ⟶ C(M, (M ∖ Z K) ∪ N)` induced by the identity of `M`, extended
to cochain complexes in degrees `≤ p`. -/
def relativeConeRelChainsMap (p : ℤ) (K : Compacts Y) :
    (localChainKPresheaf R Z p).obj (op K) ⟶
      ((TopPair.ofSubset ((Z K)ᶜ ∪ N : Set (TopCat.of M))).singularChainComplex R).extend
        (ComplexShape.embeddingUpIntLE p) :=
  extendMap (TopPair.singularChainComplexMap
    (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) subset_union_left) R) _

lemma relativeConeRelChainsMap_def (p : ℤ) (K : Compacts Y) :
    relativeConeRelChainsMap R N Z p K =
      extendMap (TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) subset_union_left) R) _ :=
  (rfl)

/-- The inclusion of `N` followed by `relativeConeRelChainsMap` vanishes: the chains of `N` lie in
`(M ∖ Z K) ∪ N`. -/
lemma relativeConeInclusion_app_comp_relativeConeRelChainsMap (p : ℤ) (K : Compacts Y) :
    (relativeConeInclusion R N Z p).app (op K) ≫ relativeConeRelChainsMap R N Z p K = 0 := by
  have h : localChainMap R (ContinuousMap.subtypeVal N)
        (subtypeVal_preimage_subset_relativeConeSupportOf N Z K) ≫
      TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) (subset_union_left (t := N))) R = 0 := by
    rw [localChainMap_def, ← TopPair.singularChainComplexMap_comp]
    exact TopPair.singularChainComplexMap_eq_zero_of_fac _ R
      (TopCat.ofHom ⟨fun x ↦ ⟨x.val, mem_union_right _ x.property⟩, by fun_prop⟩) (by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        rw [ConcreteCategory.comp_apply, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
        -- both sides are `x.val`: the inclusion of `(M ∖ Z K) ∪ N` sends the lift of `x` there
        refine Eq.trans ?_ ((TopPair.ofSubsetMap_fst_apply _ _ _).trans
          (congrArg _ (TopPair.ofSubsetMap_fst_apply _ _ _))).symm
        rfl)
  rw [relativeConeInclusion_app, relativeConeRelChainsMap_def]
  exact (extendMap_comp _ _ _).symm.trans
    ((congrArg (extendMap · _) h).trans (extendMap_zero ..))

/-- The chain map from the relative cone at `K` to the extension of `C(M, (M ∖ Z K) ∪ N)`: zero on
the first term, and `relativeConeRelChainsMap` on the second. -/
def relativeConeToRelChains (p : ℤ) (K : Compacts Y) :
    CochainComplex.mappingCone ((relativeConeInclusion R N Z p).app (op K)) ⟶
      ((TopPair.ofSubset ((Z K)ᶜ ∪ N : Set (TopCat.of M))).singularChainComplex R).extend
        (ComplexShape.embeddingUpIntLE p) :=
  CochainComplex.mappingCone.desc _ 0 (relativeConeRelChainsMap R N Z p K) (by
    rw [relativeConeInclusion_app_comp_relativeConeRelChainsMap]; simp)

lemma relativeConeToRelChains_def (p : ℤ) (K : Compacts Y) :
    relativeConeToRelChains R N Z p K =
      CochainComplex.mappingCone.desc _ 0 (relativeConeRelChainsMap R N Z p K) (by
        rw [relativeConeInclusion_app_comp_relativeConeRelChainsMap]; simp) :=
  (rfl)

/-- On the second term of the cone, `relativeConeToRelChains` is `relativeConeRelChainsMap`. -/
@[reassoc (attr := simp)]
lemma inr_relativeConeToRelChains (p : ℤ) (K : Compacts Y) :
    CochainComplex.mappingCone.inr _ ≫ relativeConeToRelChains R N Z p K =
      relativeConeRelChainsMap R N Z p K := by
  rw [relativeConeToRelChains_def, CochainComplex.mappingCone.inr_desc]

/-- **The cohomology of the relative cone in degree `0` maps to `H_p(M, (M ∖ Z K) ∪ N)`.** For
`p = k + 1` and a compact set `K`, the map in cohomology in degree `0` of
`relativeConeToRelChains`, followed by the identification of the cohomology in degree `0` of the
extension of `C(M, (M ∖ Z K) ∪ N)` with `H_p(M, (M ∖ Z K) ∪ N)`. It sends the class of a cocycle
`(x, y)` of the cone to the class of `y`. -/
def relativeConeHomologyZeroToRelHomology (K : Compacts Y) :
    ((relativeConeKPresheafOf R N Z (k + 1)).obj (op K)).homology 0 ⟶
      (TopPair.ofSubset ((Z K)ᶜ ∪ N : Set (TopCat.of M))).singularHomology R (k + 1) :=
  homologyMap (relativeConeToRelChains R N Z (k + 1) K) 0 ≫
    (((TopPair.ofSubset ((Z K)ᶜ ∪ N : Set (TopCat.of M))).singularChainComplex
      R).extendHomologyIso
      (ComplexShape.embeddingUpIntLE (k + 1)) (j := k + 1) (j' := 0) (by simp)).hom

lemma relativeConeHomologyZeroToRelHomology_def (K : Compacts Y) :
    relativeConeHomologyZeroToRelHomology R N Z k K =
      homologyMap (relativeConeToRelChains R N Z (k + 1) K) 0 ≫
        (((TopPair.ofSubset ((Z K)ᶜ ∪ N : Set (TopCat.of M))).singularChainComplex
          R).extendHomologyIso (ComplexShape.embeddingUpIntLE (k + 1)) (j := k + 1)
            (j' := 0) (by simp)).hom :=
  (rfl)

/-- After the inclusion `inr` of the second term into the cone,
`relativeConeHomologyZeroToRelHomology` is the identification of the cohomology in degree `0` of
`C_(p - •)(M, M ∖ Z K)` with `H_p(M, M ∖ Z K)`, followed by the map
`H_p(M, M ∖ Z K) ⟶ H_p(M, (M ∖ Z K) ∪ N)` induced by the identity of `M`. -/
lemma homologyMap_inr_comp_relativeConeHomologyZeroToRelHomology (K : Compacts Y) :
    homologyMap (CochainComplex.mappingCone.inr
        ((relativeConeInclusion R N Z (k + 1)).app (op K))) 0 ≫
        relativeConeHomologyZeroToRelHomology R N Z k K =
      ((localChainComplex R (Z K)).extendHomologyIso (ComplexShape.embeddingUpIntLE (k + 1))
          (j := k + 1) (by simp)).hom ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) subset_union_left)
          R (k + 1) := by
  rw [relativeConeHomologyZeroToRelHomology_def]
  -- the second term of the cone is a value of `localChainKPresheaf`, which is the extension of the
  -- local chain complex only once its definition is unfolded
  erw [← homologyMap_comp_assoc, inr_relativeConeToRelChains]
  rw [relativeConeRelChainsMap_def]
  erw [extendHomologyIso_hom_naturality]

variable {N Z} in
/-- **The map to `H_p(M, (M ∖ Z K) ∪ N)` and the restriction away from `N`.** Let `L ≤ K` be
compact sets with `Z L` disjoint from `N`, and `p = k + 1`. Restricting the cohomology in degree
`0` of the relative cone from `K` to `L` and reading it in `H_p(M, M ∖ Z L)`
(`relativeConeHomologyZeroIsoOfDisjoint`) is `relativeConeHomologyZeroToRelHomology` at `K`
followed by the map `H_p(M, (M ∖ Z K) ∪ N) ⟶ H_p(M, M ∖ Z L)` induced by the identity of `M`. -/
theorem relativeConeHomologyZeroToRelHomology_comp_singularHomologyMap {K L : Compacts Y}
    (hLK : L ≤ K) (hL : Disjoint N (Z L)) :
    relativeConeHomologyZeroToRelHomology R N Z k K ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
          (union_subset (compl_subset_compl.2 (Z.monotone hLK)) hL.subset_compl_right))
          R (k + 1) =
      homologyMap ((relativeConeKPresheafOf R N Z (k + 1)).map (homOfLE hLK).op) 0 ≫
        (relativeConeHomologyZeroIsoOfDisjoint R k hL).hom := by
  set g : (TopPair.ofSubset ((Z K)ᶜ ∪ N : Set (TopCat.of M))).singularChainComplex R ⟶
      localChainComplex R (Z L) :=
    TopPair.singularChainComplexMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
    (union_subset (compl_subset_compl.2 (Z.monotone hLK)) hL.subset_compl_right)) R
  have hg : relativeConeRelChainsMap R N Z (k + 1) K ≫ extendMap g _ =
      (localChainKPresheaf R Z (k + 1)).map (homOfLE hLK).op := by
    rw [relativeConeRelChainsMap_def, localChainKPresheaf_map, localChainRestriction_def]
    refine (extendMap_comp _ _ _).symm.trans (congrArg (extendMap · _) ?_)
    rw [← TopPair.singularChainComplexMap_comp]
    exact congrArg (TopPair.singularChainComplexMap · R)
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _))
  -- on chains: zero on the first term, and the restriction on the second
  have hchain : CochainComplex.mappingCone.desc ((relativeConeInclusion R N Z (k + 1)).app (op K)) 0
        ((localChainKPresheaf R Z (k + 1)).map (homOfLE hLK).op) (by
          rw [relativeConeInclusion_app_comp_localChainKPresheaf_map_of_disjoint R (k + 1) hLK hL]
          simp) =
      relativeConeToRelChains R N Z (k + 1) K ≫ extendMap g _ := by
    ext n
    refine CochainComplex.mappingCone.ext_from _ (n + 1) n rfl ?_ ?_
    · erw [CochainComplex.mappingCone.inl_v_desc_f]
      simp only [relativeConeToRelChains_def, HomologicalComplex.comp_f]
      erw [CochainComplex.mappingCone.inl_v_desc_f_assoc, zero_comp]
      simp
    · simp only [relativeConeToRelChains_def, HomologicalComplex.comp_f,
        CochainComplex.mappingCone.inr_f_desc_f]
      erw [CochainComplex.mappingCone.inr_f_desc_f_assoc]
      rw [← hg, HomologicalComplex.comp_f]
      -- the two sides differ only in how the instances of the composition are written
      rfl
  rw [homologyMap_relativeConeKPresheafOf_map_comp_relativeConeHomologyZeroIsoOfDisjoint_hom
    R k hLK hL, hchain, relativeConeHomologyZeroToRelHomology_def]
  erw [homologyMap_comp_assoc, Category.assoc, extendHomologyIso_hom_naturality]
  -- `TopPair.singularHomologyMap` is `homologyMap` of `TopPair.singularChainComplexMap`
  rfl

variable {N Z} in
/-- **`relativeConeHomologyZeroToRelHomology_comp_singularHomologyMap` for a given set.** The
same comparison for a set `s = Z L` given in a form of its own: the map induced by the identity of
`M` goes to `H_p(M, M ∖ s)`, and the equality `Z L = s` is transported by `eqToHom`. -/
theorem relativeConeHomologyZeroToRelHomology_comp_singularHomologyMap_of_eq {K L : Compacts Y}
    (hLK : L ≤ K) (hL : Disjoint N (Z L)) {s : Set M} (hs : Z L = s)
    (h : (Z K)ᶜ ∪ N ⊆ sᶜ) :
    relativeConeHomologyZeroToRelHomology R N Z k K ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M)) h) R (k + 1) =
      homologyMap ((relativeConeKPresheafOf R N Z (k + 1)).map (homOfLE hLK).op) 0 ≫
        (relativeConeHomologyZeroIsoOfDisjoint R k hL).hom ≫
          eqToHom (congrArg (fun s ↦ localHomology R s (k + 1)) hs) := by
  subst hs
  rw [eqToHom_refl, Category.comp_id]
  exact relativeConeHomologyZeroToRelHomology_comp_singularHomologyMap R k hLK hL

end SymplecticGeometry

end
