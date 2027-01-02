/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph
public import SymplecticGeometry.Topology.OpenPartialHomeomorph.SourceRestrict
public import SymplecticGeometry.Data.Set.Function
public import SymplecticGeometry.AlgebraicTopology.Singular.Triple
public import SymplecticGeometry.Topology.ContinuousMap.Basic
public import TauCeti.Topology.ContinuousMap.Basic
import Mathlib.Topology.LocallyConstant.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap
import SymplecticGeometry.Topology.Category.TopTriple

/-!
# Local homology along open embeddings

`TauCeti.localHomologyIsoOfIsOpenEmbeddingOfPreimage` is excision along an open embedding
`j : M → N` as an isomorphism `Hₖ(M, M ∖ S) ≅ Hₖ(N, N ∖ T)`, for a closed set `T` in the image
of `j` with `S = j ⁻¹' T`; Tau Ceti's `TauCeti.localHomologyIsoOfIsOpenEmbedding` is the case
of a point, and the two agree when `S` is a point
(`TauCeti.localHomologyIsoOfIsOpenEmbeddingOfPreimage_singleton`). The closed set `T` need not
lie in the image of `j` if local homology of `N` along `T ∖ j(M)` vanishes in two adjacent degrees:
in the triple `(N, N ∖ (T ∖ j(M)), N ∖ T)` the inner pair then computes `Hₖ(N, N ∖ T)`, and
excision identifies it with `Hₖ(M, M ∖ S)`
(`TauCeti.isIso_localHomologyMap_of_isZero_diff_range`).

The same excision holds with a further piece added to the relative sets: for `B' ⊆ N` with
`B = j ⁻¹' B'`, the map induced by `j` is an isomorphism
`Hₖ(M, (M ∖ S) ∪ B) ≅ Hₖ(N, (N ∖ T) ∪ B')`
(`TauCeti.singularHomologyComplUnionIsoOfIsOpenEmbedding`): `N ∖ T` is an open part of the relative
set of `N`, which itself need not be open, and this is enough for excision. Read in local homology
at a point `x` of `S ∖ B`, it is `TauCeti.localHomologyIsoOfIsOpenEmbedding` at `x`. It also
commutes with the connecting morphisms of the triples `(M, (M ∖ S) ∪ B, M ∖ S)` and
`(N, (N ∖ T) ∪ B', N ∖ T)`, the inner pairs being compared by the map of pairs that `j` induces:
this is the naturality `TauCeti.TopTriple.singularHomologyδOfSubset_naturality` along `j`.
That map of inner pairs `Hₖ((M ∖ S) ∪ B, M ∖ S) ⟶ Hₖ((N ∖ T) ∪ B', N ∖ T)` is an isomorphism
too, by excision along the restriction of `j` (Tau Ceti's
`TopPair.isIso_singularHomologyMap_of_open_cover`), so the inverses of the two isomorphisms also
commute with the connecting morphisms. Its proof is that of Tau Ceti's
`TopPair.isIso_singularHomologyMap_ofSubsetMap_of_isOpenEmbedding`, with the map of inner pairs in
place of `TopPair.ofSubsetMap` and `N ∖ T` as the open member of the cover.

A homeomorphism `f : M → N` also induces an isomorphism `Hₖ(M, M ∖ S) ≅ Hₖ(N, N ∖ T)`, for sets
with `f ⁻¹' T ⊆ S` and `f(S) ⊆ T` (`TauCeti.localHomologyIsoOfIsHomeomorph`): this is the
`IsHomeomorph` form of Tau Ceti's `TauCeti.isIso_localHomologyMap_homeomorph`, which takes `f`
bundled as a `Homeomorph`.

Tau Ceti's `TauCeti.localHomologyIsoOfIsOpenEmbedding` identifies the local homology of `M` at
`x` with that of `N` at `j x`, for an open embedding `j : M → N` into a `T₁` space. This file
shows that it carries the class of the point `x` to the class of `j x`.

Along an open embedding `ι : M → X` of a Hausdorff manifold `M`, modelled on a finite-dimensional
real normed space, into a Hausdorff space, whether a class of `Hₖ(X, X ∖ T)` has zero image in the
local homology at `ι x` is locally constant in `x` on an open `U ⊆ M` with `ι(U) ⊆ T`: near a
point, all these images factor through one class of `Hₖ(M, M ∖ B)` for a compact neighbourhood
`B`, by excision along `ι`. So on a preconnected subset of `U` the image vanishes everywhere once
it vanishes at one point. This adapts the proof of Tau Ceti's
`TauCeti.localHomologyRestriction_eq_zero_of_isPreconnected`, the case `ι = id`, to an open
embedding.

An embedding `g : M → N` into a `T₁` space whose image is a neighbourhood of `g x`, and which
sends only `x` to `g x`, also induces an isomorphism of local homology at `x`: restricted to the
preimage of the interior of its image, it is an open embedding, so this is Tau Ceti's
`TauCeti.isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp`. In particular, for
subsets `s ⊆ t` of a space, with `t` a `T₁` space and `s` a neighbourhood of `x` within `t`, the
inclusion `s → t` induces an isomorphism of local homology at `x`.

For an open partial homeomorphism `c : M → Q` and a point `x` of its source, the local homology
of `M` at `x` can be read in `c`: in the source of `c` first, through the inverse of
`TauCeti.localHomologyIsoOfIsOpenEmbedding` for the inclusion of the source, and then along
`c.sourceRestrict`. With coefficients in a module, this reading is injective. In the same way,
a degree above which local homology along compact subsets of `Q` vanishes bounds the local
homology of `M` along compact subsets of the source of `c`.

## Main definitions

* `TauCeti.localHomologyIsoOfIsOpenEmbeddingOfPreimage`: excision along an open embedding, as an
  isomorphism.
* `TauCeti.localHomologyIsoOfIsHomeomorph`: the map of local homology induced by a homeomorphism,
  as an isomorphism.
* `TauCeti.singularHomologyComplUnionIsoOfIsOpenEmbedding`: excision along an open embedding for
  the pairs `(M, (M ∖ S) ∪ B)` and `(N, (N ∖ T) ∪ B')`, as an isomorphism.
* `TauCeti.singularHomologyInnerPairComplUnionIsoOfIsOpenEmbedding`: the same excision on the
  inner pairs `((M ∖ S) ∪ B, M ∖ S)` and `((N ∖ T) ∪ B', N ∖ T)`, as an isomorphism.

## Main results

* `TauCeti.isIso_localHomologyMap_of_isHomeomorph`: the map of local homology induced by a
  homeomorphism is an isomorphism, for sets that correspond under it. This is the
  `IsHomeomorph` form of Tau Ceti's `TauCeti.isIso_localHomologyMap_homeomorph`.
* `TauCeti.isIso_localHomologyMap_of_isZero_diff_range`: excision along an open embedding for a
  closed set beyond its image, along whose part outside the image local homology vanishes.
* `TauCeti.singularHomologyMap_ofSubsetMap_comp_singularHomologyMap_ofSubsetMap_id`: a map of
  pairs `(M, P) ⟶ (N, P')` along an open embedding, followed by the restriction to the local
  homology at `j x`, is the restriction at `x` followed by
  `TauCeti.localHomologyIsoOfIsOpenEmbedding`.
* `TauCeti.singularHomologyComplUnionIsoOfIsOpenEmbedding_hom_comp_ofSubsetMap_id`: at a point
  `x ∈ S ∖ B`, the isomorphism `TauCeti.singularHomologyComplUnionIsoOfIsOpenEmbedding` followed by
  the restriction to the local homology of `N` at `j x` is the restriction to the local homology
  of `M` at `x` followed by `TauCeti.localHomologyIsoOfIsOpenEmbedding`.
* `TauCeti.singularHomologyComplUnionIsoOfIsOpenEmbedding_hom_comp_singularHomologyδOfSubset`:
  the isomorphism `TauCeti.singularHomologyComplUnionIsoOfIsOpenEmbedding` followed by the
  connecting morphism of the triple `(N, (N ∖ T) ∪ B', N ∖ T)` is the connecting morphism of the
  triple `(M, (M ∖ S) ∪ B, M ∖ S)` followed by the map of inner pairs induced by `j`.
* `TauCeti.isIso_singularHomologyMap_innerPair_map_ofSubsetMap_of_isOpenEmbedding`: the map of
  inner pairs induced by `j` is an isomorphism.
* `TauCeti.singularHomologyComplUnionIsoOfIsOpenEmbedding_inv_comp_singularHomologyδOfSubset`:
  the same square for the inverses of the two isomorphisms.
* `TauCeti.isIso_localHomologyMap_singleton_of_isEmbedding`: excision at a point along an
  embedding whose image is a neighbourhood of the point.
* `TauCeti.isIso_localHomologyMap_subtypeVal_of_mem_nhds`: the same for the inclusion of a
  neighbourhood of the point.
* `TauCeti.isIso_localHomologyMap_inclusion_of_mem_nhdsWithin`: the same for the inclusion
  `s → t` of two subsets, where `s` is a neighbourhood of the point within `t`.
* `TauCeti.isIso_localHomologyMap_codRestrict_inclusion`: the same for the inclusion
  `bF → (F ∖ K) ∪ bF`, the target read as a subset of `F`, at a point of `bF` of which `K` is a
  neighbourhood within `F`.
* `TauCeti.localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal`: for the inclusion of a subset, the
  isomorphism at a point is the map induced by `ContinuousMap.subtypeVal`.
* `TauCeti.localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal_of_subset` and
  `TauCeti.localHomologyIsoOfIsOpenEmbedding_inv_subtypeVal_comp_localHomologyMap_inclusion`:
  for subsets `s ⊆ t`, excision onto `s` is the map of the inclusion `s → t` followed by
  excision onto `t`.
* `TauCeti.localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_of_comp`: excision along
  an open embedding `j`, followed by the map induced by a `g` such that `g ∘ j` is an open
  embedding, is excision along `g ∘ j`.
* `TauCeti.localHomologyIsoOfIsOpenEmbedding_hom_continuousMap` and
  `TauCeti.localHomologyIsoOfIsLocalHomeomorph_hom_continuousMap`: for a bundled continuous map
  that is an open embedding, the isomorphism at a point, of excision or of the map seen as a
  local homeomorphism, is the map induced by the bundled map.
* `TauCeti.localHomologyRestriction_eq_zero_of_isPreconnected_of_isOpenEmbedding`: along an open
  embedding of a manifold, vanishing of the local images of a class propagates over a
  preconnected set.
* `TauCeti.localHomologyPointClass_comp_localHomologyIsoOfIsOpenEmbedding_hom`: the isomorphism
  at a point carries the class of the point to the class of its image.
* `Topology.IsOpenEmbedding.injective_localHomologyMap`: with coefficients in a module, the
  map of excision along an open embedding is injective.
* `OpenPartialHomeomorph.injective_localHomologyMap_sourceRestrict`: reading the local homology
  of `M` at `x` in an open partial homeomorphism, through its source, is injective.
* `OpenPartialHomeomorph.isZero_localHomology_of_isCompact_of_subset_source`: local homology
  along compact subsets of the source of an open partial homeomorphism `M → Q` vanishes above
  any degree above which it vanishes along compact subsets of `Q`.
* `OpenPartialHomeomorph.isZero_localHomology_symm_image_iff`: for a compact set `K` in the
  target of an open partial homeomorphism `c : M → Q`, local homology of `M` along `c.symm '' K`
  vanishes exactly when that of `Q` along `K` does. Its proof is the excision step of Tau Ceti's
  `TauCeti.isZero_localHomology_symm_image_halfSpace`, for any open partial homeomorphism.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3: local homology,
  computed by excision in a neighbourhood.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Theorem 2.20: excision; Section 2.1: the
  long exact sequence of a triple and its naturality.
-/

public section

noncomputable section

open CategoryTheory Limits Set Topology

universe w v u

namespace TauCeti

section Excision

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]

/-- **Excision along an open embedding, as an isomorphism.** If `j : M → N` is an open embedding,
`T` is a closed set of `N` in the image of `j` and `S = j ⁻¹' T`, then the map induced by `j`
is an isomorphism `Hₖ(M, M ∖ S) ≅ Hₖ(N, N ∖ T)`. -/
def localHomologyIsoOfIsOpenEmbeddingOfPreimage {j : M → N} (hj : IsOpenEmbedding j) {S : Set M}
    {T : Set N} (h : j ⁻¹' T = S) (hT : IsClosed T) (hTj : T ⊆ range j) (k : ℕ) :
    localHomology R S k ≅ localHomology R T k :=
  have := isIso_localHomologyMap R ⟨j, hj.continuous⟩ hj h hT hTj k
  asIso (localHomologyMap R ⟨j, hj.continuous⟩ h.subset k)

@[simp]
lemma localHomologyIsoOfIsOpenEmbeddingOfPreimage_hom {j : M → N} (hj : IsOpenEmbedding j)
    {S : Set M} {T : Set N} (h : j ⁻¹' T = S) (hT : IsClosed T) (hTj : T ⊆ range j) (k : ℕ) :
    (localHomologyIsoOfIsOpenEmbeddingOfPreimage R hj h hT hTj k).hom =
      localHomologyMap R ⟨j, hj.continuous⟩ h.subset k :=
  (rfl)

/-- For a homeomorphism `f : M → N` and sets `S ⊆ M`, `T ⊆ N` with `f⁻¹(T) ⊆ S` and
`f(S) ⊆ T`, the map `Hₖ(M, M ∖ S) → Hₖ(N, N ∖ T)` induced by `f` is an isomorphism. -/
theorem isIso_localHomologyMap_of_isHomeomorph {f : C(M, N)} (hf : IsHomeomorph f) {S : Set M}
    {T : Set N} (h : f ⁻¹' T ⊆ S) (h' : f '' S ⊆ T) (k : ℕ) :
    IsIso (localHomologyMap R f h k) := by
  rw [localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl :
    f = (hf.homeomorph f).toContinuousMap)]
  exact isIso_localHomologyMap_homeomorph R _ _
    (by rw [Homeomorph.preimage_symm]; exact h') k

/-- For a homeomorphism `f : M → N` and sets `S ⊆ M`, `T ⊆ N` with `f⁻¹(T) ⊆ S` and
`f(S) ⊆ T`, the isomorphism `Hₖ(M, M ∖ S) ≅ Hₖ(N, N ∖ T)` whose forward map is the map induced
by `f` (`TauCeti.localHomologyIsoOfIsHomeomorph_hom`). -/
def localHomologyIsoOfIsHomeomorph {f : C(M, N)} (hf : IsHomeomorph f) {S : Set M}
    {T : Set N} (h : f ⁻¹' T ⊆ S) (h' : f '' S ⊆ T) (k : ℕ) :
    localHomology R S k ≅ localHomology R T k :=
  have := isIso_localHomologyMap_of_isHomeomorph R hf h h' k
  asIso (localHomologyMap R f h k)

@[simp]
lemma localHomologyIsoOfIsHomeomorph_hom {f : C(M, N)} (hf : IsHomeomorph f) {S : Set M}
    {T : Set N} (h : f ⁻¹' T ⊆ S) (h' : f '' S ⊆ T) (k : ℕ) :
    (localHomologyIsoOfIsHomeomorph R hf h h' k).hom = localHomologyMap R f h k :=
  (rfl)

/-- **Excision along an open embedding, beyond its image.** Let `j : M → N` be an open embedding,
`T` a closed set of `N` and `S = j ⁻¹' T`. If the local homology `Hₖ(N, N ∖ (T ∖ j(M)))` of `N`
along the part of `T` outside the image of `j` vanishes in degrees `k` and `k + 1`, then the map
`Hₖ(M, M ∖ S) ⟶ Hₖ(N, N ∖ T)` induced by `j` is an isomorphism. For `T ⊆ j(M)` this is
`TauCeti.isIso_localHomologyMap`. -/
theorem isIso_localHomologyMap_of_isZero_diff_range (j : C(M, N)) (hj : IsOpenEmbedding j)
    {S : Set M} {T : Set N} (h : j ⁻¹' T = S) (hT : IsClosed T) (k : ℕ)
    (hk : IsZero (localHomology R (T \ range j) k))
    (hk' : IsZero (localHomology R (T \ range j) (k + 1))) :
    IsIso (localHomologyMap R j h.subset k) := by
  -- In the triple `(N, N ∖ (T ∖ j(M)), N ∖ T)` the outer pair is acyclic in degrees `k`, `k + 1`,
  -- and `j` maps `(M, M ∖ S)` into the inner pair by excision.
  have hsub : (Tᶜ : Set (TopCat.of N)) ⊆ (T \ range j)ᶜ := compl_subset_compl.2 sdiff_subset
  have hA : ∀ x, TopCat.ofHom j x ∈ (T \ range j)ᶜ := fun x hx ↦ hx.2 ⟨x, rfl⟩
  have hB : MapsTo (TopCat.ofHom j) (Sᶜ : Set (TopCat.of M)) (Tᶜ : Set (TopCat.of N)) :=
    fun x hx hxT ↦ hx (h ▸ hxT)
  have hinner : IsIso (TopPair.singularHomologyMap
      (TopTriple.ofSubsetInnerPairMap hsub (TopCat.ofHom j) hA hB) R k) := by
    have hU : IsOpen ((T \ range j)ᶜ : Set N) := by
      rw [compl_sdiff]
      exact hj.isOpen_range.union hT.isOpen_compl
    -- `j`, corestricted to the open set `(T ∖ j(M))ᶜ`, is an open embedding whose image contains
    -- the closed set `T` of that subspace, so Tau Ceti's excision applies to it.
    let g : C(M, ((T \ range j)ᶜ : Set N)) := (TopCat.ofHom j).hom.codRestrict _ hA
    have hgj : Subtype.val ∘ g = j := funext fun x ↦ by
      rw [Function.comp_apply, ContinuousMap.coe_codRestrict_apply, TopCat.hom_ofHom]
    have hg : IsOpenEmbedding g := .of_comp _ hU.isOpenEmbedding_subtypeVal (by rw [hgj]; exact hj)
    have hg' := isIso_localHomologyMap R g hg (S := S) (T := Subtype.val ⁻¹' T)
      (by rw [← h, ← preimage_comp, hgj]) (hT.preimage continuous_subtypeVal) (fun x hx ↦ by
        obtain ⟨y, hy⟩ : x.val ∈ range j := by
          by_contra hxj
          exact x.property ⟨hx, hxj⟩
        exact ⟨y, Subtype.ext ((congrFun hgj y).trans hy)⟩) k
    rw [localHomologyMap_def] at hg'
    have he : TopTriple.ofSubsetInnerPairMap hsub (TopCat.ofHom j) hA hB =
        TopPair.ofSubsetMap (TopCat.codRestrict (TopCat.ofHom j) _ hA) (fun y hy ↦ by
          rw [mem_preimage, TopCat.coe_codRestrict_apply]
          exact hB hy) ≫ (TopPair.ofSubsetPreimageValIso hsub).hom := by
      rw [← TopTriple.ofSubsetInnerPairMap_comp_ofSubsetPreimageValIso_inv, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    rw [he, TopPair.singularHomologyMap_comp]
    simp only [TopCat.codRestrict_def]
    exact IsIso.comp_isIso' hg' inferInstance
  have := TopTriple.isIso_singularHomologyMap_innerToTotal_of_isZero
    (TopTriple.ofSubset hsub) R k hk hk'
  have hcomp : localHomologyMap R j h.subset k ≫ TopPair.singularHomologyMap
      (TopTriple.ofSubsetTotalPairIso hsub).hom R k =
      TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap hsub (TopCat.ofHom j) hA hB)
        R k ≫
        TopPair.singularHomologyMap (TopTriple.innerToTotal.app (TopTriple.ofSubset hsub)) R k := by
    rw [localHomologyMap_def, ← TopPair.singularHomologyMap_comp,
      ← TopPair.singularHomologyMap_comp, TopTriple.ofSubsetInnerPairMap_comp_innerToTotal]
  have : IsIso (localHomologyMap R j h.subset k ≫ TopPair.singularHomologyMap
      (TopTriple.ofSubsetTotalPairIso hsub).hom R k) := by
    rw [hcomp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (TopPair.singularHomologyMap
    (TopTriple.ofSubsetTotalPairIso hsub).hom R k)

/-- **Excision at a point is the case `S = {x}` of excision along an open embedding.** For an
open embedding `j : M → N` into a `T₁` space and a point `x` of `M` with `j ⁻¹' {j x} = {x}`,
the isomorphism `Hₖ(M, M ∖ {x}) ≅ Hₖ(N, N ∖ {j x})` of
`TauCeti.localHomologyIsoOfIsOpenEmbeddingOfPreimage` is that of
`TauCeti.localHomologyIsoOfIsOpenEmbedding` at `x`. -/
@[simp]
theorem localHomologyIsoOfIsOpenEmbeddingOfPreimage_singleton [T1Space N] {j : M → N}
    (hj : IsOpenEmbedding j) {x : M} (hS : j ⁻¹' {j x} = {x}) (hT : IsClosed ({j x} : Set N))
    (hTj : {j x} ⊆ range j) (k : ℕ) :
    localHomologyIsoOfIsOpenEmbeddingOfPreimage R hj hS hT hTj k =
      localHomologyIsoOfIsOpenEmbedding R hj x k :=
  Iso.ext ((localHomologyIsoOfIsOpenEmbeddingOfPreimage_hom R hj hS hT hTj k).trans
    (localHomologyIsoOfIsOpenEmbedding_hom R hj x k).symm)

/-- **Excision at a point, followed by a map of local homology.** Let `j : M → N` be an open
embedding into a `T₁` space, `x = x'` points of `M` with `j ⁻¹' {j x'} = {x}`, and `p : M → P` a
continuous map with `p ⁻¹' q ⊆ {x'}`. Then the inverse of the excision isomorphism
`Hₖ(M, M ∖ {x}) ≅ Hₖ(N, N ∖ {j x'})` of `TauCeti.localHomologyIsoOfIsOpenEmbeddingOfPreimage`,
followed by the map `Hₖ(M, M ∖ {x}) → Hₖ(P, P ∖ q)` induced by `p`, is the inverse of
`TauCeti.localHomologyIsoOfIsOpenEmbedding` at `x'` followed by the map induced by `p`. This is
`localHomologyIsoOfIsOpenEmbeddingOfPreimage_singleton` with the point of the preimage
hypothesis and the point of the conclusion given as two equal points. -/
theorem localHomologyIsoOfIsOpenEmbeddingOfPreimage_singleton_inv_comp {P : Type w}
    [TopologicalSpace P] [T1Space N] {j : M → N} (hj : IsOpenEmbedding j) (p : C(M, P))
    {x x' : M} (hxx : x = x') (hS : j ⁻¹' {j x'} = {x}) (hT : IsClosed ({j x'} : Set N))
    (hTj : {j x'} ⊆ range j) {q : Set P} (hp' : p ⁻¹' q ⊆ {x'}) (k : ℕ) :
    (localHomologyIsoOfIsOpenEmbeddingOfPreimage R hj hS hT hTj k).inv ≫
        localHomologyMap R p (hxx ▸ hp') k =
      (localHomologyIsoOfIsOpenEmbedding R hj x' k).inv ≫ localHomologyMap R p hp' k := by
  subst hxx
  rw [localHomologyIsoOfIsOpenEmbeddingOfPreimage_singleton]

/-- **Excision at a point along an embedding onto a neighbourhood.** An embedding `g : M → N`
into a `T₁` space whose image is a neighbourhood of `g x` induces an isomorphism
`Hₖ(M, M ∖ {x}) ≅ Hₖ(N, N ∖ {g x})`. The hypothesis `h : g ⁻¹' {g x} ⊆ {x}` always holds for an
embedding; it is taken only because `TauCeti.localHomologyMap` needs it to define the map. -/
theorem isIso_localHomologyMap_singleton_of_isEmbedding [T1Space N] {g : C(M, N)}
    (hg : IsEmbedding g) {x : M} (hx : range g ∈ 𝓝 (g x)) (h : g ⁻¹' {g x} ⊆ {x}) (k : ℕ) :
    IsIso (localHomologyMap R g h k) := by
  -- restrict `g` to the preimage `U` of the interior of its image, which is open in `M` and which
  -- `g` maps onto that interior
  let U : Set M := g ⁻¹' interior (range g)
  have hU : IsOpen U := isOpen_interior.preimage g.continuous
  have hgU : IsOpenEmbedding (g ∘ ((↑) : U → M)) := by
    refine (isOpenEmbedding_iff _).2 ⟨hg.comp IsEmbedding.subtypeVal, ?_⟩
    rw [range_comp, Subtype.range_coe, image_preimage_eq_inter_range,
      inter_eq_left.2 interior_subset]
    exact isOpen_interior
  have := hg.t1Space
  exact isIso_localHomologyMap_singleton_of_isOpenEmbedding_comp R
    (j := ContinuousMap.subtypeVal U) hU.isOpenEmbedding_subtypeVal g hgU
    ⟨x, mem_interior_iff_mem_nhds.2 hx⟩ h k

/-- **Excision at a point of a neighbourhood.** If `s` is a neighbourhood of a point `x` of a `T₁`
space `N`, the inclusion `s → N` induces an isomorphism `Hₖ(s, s ∖ {x}) ≅ Hₖ(N, N ∖ {x})`. The
hypothesis `h` always holds; it is taken only because `TauCeti.localHomologyMap` needs it to
define the map. -/
theorem isIso_localHomologyMap_subtypeVal_of_mem_nhds [T1Space N] {s : Set N} {x : s}
    (hs : s ∈ 𝓝 (x : N)) (h : ContinuousMap.subtypeVal s ⁻¹' {(x : N)} ⊆ {x}) (k : ℕ) :
    IsIso (localHomologyMap R (ContinuousMap.subtypeVal s) h k) :=
  isIso_localHomologyMap_singleton_of_isEmbedding R IsEmbedding.subtypeVal
    (Subtype.range_coe ▸ hs) h k

/-- **Excision at a point between two subsets.** Let `s ⊆ t` be subsets of a space `N`, with
`t` a `T₁` space, and `x` a point of `s` such that `s` is a neighbourhood of `x` within `t`. Then
the inclusion `s → t` induces an isomorphism `Hₖ(s, s ∖ {x}) ≅ Hₖ(t, t ∖ {x})` in every degree. -/
theorem isIso_localHomologyMap_inclusion_of_mem_nhdsWithin {s t : Set N} [T1Space t]
    (hst : s ⊆ t) (x : s) (hs : s ∈ 𝓝[t] (x : N)) (k : ℕ) :
    IsIso (localHomologyMap R (ContinuousMap.inclusion hst)
      (ContinuousMap.preimage_inclusion_singleton hst x).le k) := by
  refine isIso_localHomologyMap_singleton_of_isEmbedding R
    (IsEmbedding.inclusion hst) ?_ _ k
  exact range_inclusion hst ▸ preimage_coe_mem_nhds_subtype.2 hs

/-- Let `bF ⊆ F` be subsets of a `T₁` space `X`, let `P` be the subset `(F ∖ K) ∪ bF` of `F`,
and let `b ∈ bF` be a point of which `K` is a neighbourhood within `F`. Then the inclusion
`bF → P` induces an isomorphism `Hₖ(bF, bF ∖ {b}) ≅ Hₖ(P, P ∖ {b})`: near `b`, the points of
`P` lie in `bF`. -/
theorem isIso_localHomologyMap_codRestrict_inclusion {X : Type w} [TopologicalSpace X]
    [T1Space X] {F bF K : Set X} {P : Set F} (hbF : bF ⊆ F)
    (hP : ∀ x : F, x ∈ P ↔ (x : X) ∉ K ∨ (x : X) ∈ bF) (b : bF) (hK : K ∈ 𝓝[F] (b : X))
    (k : ℕ) :
    IsIso (localHomologyMap R ((ContinuousMap.inclusion hbF).codRestrict P
        fun b ↦ (hP _).2 (Or.inr b.property)) (S := {b})
      (T := {((ContinuousMap.inclusion hbF).codRestrict P
        (fun b ↦ (hP _).2 (Or.inr b.property)) b)})
      (((ContinuousMap.inclusion hbF).preimage_codRestrict_singleton _ _ _).subset.trans
        (ContinuousMap.preimage_inclusion_singleton hbF _).le) k) := by
  refine isIso_localHomologyMap_singleton_of_isEmbedding R ?_ ?_ _ k
  · rw [ContinuousMap.coe_codRestrict]
    exact (IsEmbedding.inclusion hbF).codRestrict _ _
  · have h1 : (Subtype.val ⁻¹' K : Set F) ∈ 𝓝 (Set.inclusion hbF b) :=
      preimage_coe_mem_nhds_subtype.2 hK
    have h2 : (Subtype.val ⁻¹' (Subtype.val ⁻¹' K : Set F) : Set P) ∈
        𝓝 ((ContinuousMap.inclusion hbF).codRestrict P
          (fun b ↦ (hP _).2 (Or.inr b.property)) b) := by
      refine ContinuousAt.preimage_mem_nhds (f := (Subtype.val : P → F))
        continuous_subtypeVal.continuousAt ?_
      rw [ContinuousMap.coe_codRestrict_apply]
      exact h1
    refine Filter.mem_of_superset h2 fun p hp ↦ ?_
    have hpb : ((p : F) : X) ∈ bF := ((hP _).1 p.property).resolve_left (not_not.2 hp)
    exact ⟨⟨p, hpb⟩, Subtype.ext ((ContinuousMap.coe_codRestrict_apply _ _ _ _).trans rfl)⟩

/-- For the inclusion of a subset `s` of a `T₁` space `N` that is an open embedding, the forward
map of `TauCeti.localHomologyIsoOfIsOpenEmbedding` at `x : s` is the map
`Hₖ(s, s ∖ {x}) ⟶ Hₖ(N, N ∖ {x})` induced by `ContinuousMap.subtypeVal s`. This is Tau Ceti's
`TauCeti.localHomologyIsoOfIsOpenEmbedding_hom` with the inclusion written as
`ContinuousMap.subtypeVal s`. -/
lemma localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal [T1Space N] {s : Set N}
    (hs : IsOpenEmbedding (Subtype.val : s → N)) (x : s) (k : ℕ) :
    (localHomologyIsoOfIsOpenEmbedding R hs x k).hom =
      localHomologyMap R (ContinuousMap.subtypeVal s) (S := {x}) (T := {(x : N)})
        (by rintro y hy; exact Subtype.ext hy) k := by
  rw [localHomologyIsoOfIsOpenEmbedding_hom]
  exact localHomologyMap_congr R (ContinuousMap.mk_val_eq_subtypeVal _) _ k

/-- **Excision onto a smaller subset.** For subsets `s ⊆ t` of a `T₁` space `N` whose inclusions
are open embeddings and a point `x` of `s`, the forward map of
`TauCeti.localHomologyIsoOfIsOpenEmbedding` for `s` at `x` is the map induced by the inclusion
`s → t`, followed by the forward map of `TauCeti.localHomologyIsoOfIsOpenEmbedding` for `t`. -/
lemma localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal_of_subset [T1Space N] {s t : Set N}
    (hs : IsOpenEmbedding (Subtype.val : s → N)) (ht : IsOpenEmbedding (Subtype.val : t → N))
    (hst : s ⊆ t) (x : s) (k : ℕ) :
    (localHomologyIsoOfIsOpenEmbedding R hs x k).hom =
      localHomologyMap R (ContinuousMap.inclusion hst)
          (ContinuousMap.preimage_inclusion_singleton hst x).le k ≫
        (localHomologyIsoOfIsOpenEmbedding R ht ⟨x, hst x.property⟩ k).hom := by
  simp only [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_comp]
  exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ k

/-- **Excision onto a smaller subset, inverse form.** For subsets `s ⊆ t` of a `T₁` space `N`
whose inclusions are open embeddings and a point `x` of `s`, the inverse of
`TauCeti.localHomologyIsoOfIsOpenEmbedding` for `s` at `x`, followed by the map induced by the
inclusion `s → t`, is the inverse of `TauCeti.localHomologyIsoOfIsOpenEmbedding` for `t`. -/
@[reassoc]
lemma localHomologyIsoOfIsOpenEmbedding_inv_subtypeVal_comp_localHomologyMap_inclusion
    [T1Space N] {s t : Set N} (hs : IsOpenEmbedding (Subtype.val : s → N))
    (ht : IsOpenEmbedding (Subtype.val : t → N)) (hst : s ⊆ t) (x : s) (k : ℕ) :
    (localHomologyIsoOfIsOpenEmbedding R hs x k).inv ≫
        localHomologyMap R (ContinuousMap.inclusion hst)
          (ContinuousMap.preimage_inclusion_singleton hst x).le k =
      (localHomologyIsoOfIsOpenEmbedding R ht ⟨x, hst x.property⟩ k).inv := by
  rw [Iso.inv_comp_eq, Iso.eq_comp_inv,
    localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal_of_subset R hs ht hst]

/-- **Excision along an open embedding, followed by a map.** Let `j : M → N` be an open embedding
into a `T₁` space and `g : N → P` a continuous map into a `T₁` space such that `g ∘ j` is an open
embedding. Then the forward map of `TauCeti.localHomologyIsoOfIsOpenEmbedding` for `j` at `x`,
followed by the map `Hₖ(N, N ∖ {j x}) ⟶ Hₖ(P, P ∖ {g (j x)})` induced by `g`, is the forward map
of `TauCeti.localHomologyIsoOfIsOpenEmbedding` for `g ∘ j` at `x`. The hypothesis `h` is taken
only because `TauCeti.localHomologyMap` needs it to define the map induced by `g`. -/
@[reassoc]
theorem localHomologyIsoOfIsOpenEmbedding_hom_comp_localHomologyMap_of_comp {P : Type w}
    [TopologicalSpace P] [T1Space N] [T1Space P] {j : C(M, N)} (hj : IsOpenEmbedding j)
    (g : C(N, P)) (hgj : IsOpenEmbedding (g.comp j)) (x : M) (h : g ⁻¹' {g (j x)} ⊆ {j x})
    (k : ℕ) :
    (localHomologyIsoOfIsOpenEmbedding R hj x k).hom ≫ localHomologyMap R g h k =
      (localHomologyIsoOfIsOpenEmbedding R hgj x k).hom := by
  rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyIsoOfIsOpenEmbedding_hom,
    localHomologyMap_comp]
  exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ k

/-- For a continuous map `f : C(M, N)` into a `T₁` space that is an open embedding, the forward
map of `TauCeti.localHomologyIsoOfIsOpenEmbedding` at `x` is the map
`Hₖ(M, M ∖ {x}) ⟶ Hₖ(N, N ∖ {f x})` induced by `f`. This is Tau Ceti's
`TauCeti.localHomologyIsoOfIsOpenEmbedding_hom` with the map written as `f` itself. -/
lemma localHomologyIsoOfIsOpenEmbedding_hom_continuousMap [T1Space N] (f : C(M, N))
    (hf : IsOpenEmbedding f) (x : M) (k : ℕ) :
    (localHomologyIsoOfIsOpenEmbedding R hf x k).hom =
      localHomologyMap R f (S := {x}) (T := {f x}) (fun _ hy ↦ hf.injective hy) k := by
  rw [localHomologyIsoOfIsOpenEmbedding_hom]
  exact localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl) _ k

/-- For a continuous map `f : C(M, N)` between `T₁` spaces that is an open embedding, the forward
map at `x` of the local homology isomorphism `TauCeti.localHomologyIsoOfIsLocalHomeomorph` of `f`,
seen as a local homeomorphism, is the map `Hₖ(M, M ∖ {x}) ⟶ Hₖ(N, N ∖ {f x})` induced by `f`. -/
lemma localHomologyIsoOfIsLocalHomeomorph_hom_continuousMap [T1Space M] [T1Space N]
    (f : C(M, N)) (hf : IsOpenEmbedding f) (x : M) (k : ℕ) :
    (localHomologyIsoOfIsLocalHomeomorph R hf.isLocalHomeomorph x k).hom =
      localHomologyMap R f (S := {x}) (T := {f x}) (fun _ hy ↦ hf.injective hy) k := by
  rw [localHomologyIsoOfIsLocalHomeomorph_eq_localHomologyIsoOfIsOpenEmbedding R _ hf,
    localHomologyIsoOfIsOpenEmbedding_hom_continuousMap]

/-- **Excision along an open embedding, relative to a closed set together with another piece.**
Let `j : M → N` be an open embedding, `T` a closed set of `N` in the image of `j` with
`S = j ⁻¹' T`, and `B' ⊆ N` with `B = j ⁻¹' B'`. Then the map of pairs induced by `j` is an
isomorphism `Hₖ(M, (M ∖ S) ∪ B) ≅ Hₖ(N, (N ∖ T) ∪ B')`. For a compact set `L ⊆ M` and a
Hausdorff space `N`, the set `T = j '' L` satisfies these hypotheses, with `S = L`. For `B' = ∅`
the map is, up to `Sᶜ ∪ ∅ = Sᶜ`, that of `TauCeti.localHomologyIsoOfIsOpenEmbeddingOfPreimage`. -/
def singularHomologyComplUnionIsoOfIsOpenEmbedding (j : C(M, N)) (hj : IsOpenEmbedding j)
    {S : Set M} {T : Set N} (h : j ⁻¹' T = S) (hT : IsClosed T) (hTj : T ⊆ range j) {B : Set M}
    {B' : Set N} (hB : j ⁻¹' B' = B) (k : ℕ) :
    (TopPair.ofSubset (X := TopCat.of M) (Sᶜ ∪ B)).singularHomology R k ≅
      (TopPair.ofSubset (X := TopCat.of N) (Tᶜ ∪ B')).singularHomology R k :=
  have hmaps := mapsTo_compl_union_of_preimage_eq h hB
  have := TopPair.isIso_singularHomologyMap_ofSubsetMap_of_isOpenEmbedding_of_subset R
    (f := TopCat.ofHom j) hj hmaps (by rw [← h, ← hB]; exact subset_rfl) hT.isOpen_compl
    subset_union_left (by rwa [compl_compl]) k
  asIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom j) hmaps) R k)

@[simp]
lemma singularHomologyComplUnionIsoOfIsOpenEmbedding_hom (j : C(M, N)) (hj : IsOpenEmbedding j)
    {S : Set M} {T : Set N} (h : j ⁻¹' T = S) (hT : IsClosed T) (hTj : T ⊆ range j) {B : Set M}
    {B' : Set N} (hB : j ⁻¹' B' = B) (k : ℕ) :
    (singularHomologyComplUnionIsoOfIsOpenEmbedding R j hj h hT hTj hB k).hom =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom j)
        (mapsTo_compl_union_of_preimage_eq h hB)) R k :=
  (rfl)

/-- **A map of pairs along an open embedding, read in local homology.** Let `j : M → N` be an
open embedding into a `T₁` space, `P ⊆ M` and `P' ⊆ N` with `j(P) ⊆ P'`, and `x` a point of `M`
with `j x ∉ P'`. Then the map `Hₖ(M, P) ⟶ Hₖ(N, P')` induced by `j`, followed by the restriction
to the local homology of `N` at `j x`, is the restriction `Hₖ(M, P) ⟶ Hₖ(M, M ∖ {x})` followed by
`TauCeti.localHomologyIsoOfIsOpenEmbedding` at `x`. -/
@[reassoc]
lemma singularHomologyMap_ofSubsetMap_comp_singularHomologyMap_ofSubsetMap_id [T1Space N]
    (j : C(M, N)) (hj : IsOpenEmbedding j) {P : Set M} {P' : Set N}
    (hP : MapsTo (TopCat.ofHom j) P P') {x : M} (hx : j x ∉ P') (k : ℕ) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.ofHom j) hP) R k ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of N))
          (subset_compl_singleton_iff.2 hx)) R k =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
          (subset_compl_singleton_iff.2 fun hxP ↦ hx (hP hxP))) R k ≫
        (localHomologyIsoOfIsOpenEmbedding R hj x k).hom := by
  -- the restrictions take their `MapsTo` proofs as inclusions of sets, so the composites are
  -- rewritten by `Eq.trans` rather than by `rw`, whose motive would not typecheck
  rw [localHomologyIsoOfIsOpenEmbedding_hom_continuousMap]
  refine (TopPair.singularHomologyMap_comp ..).symm.trans (Eq.trans ?_
    ((congrArg (_ ≫ ·) (localHomologyMap_def R j _ k)).trans
      (TopPair.singularHomologyMap_comp ..).symm).symm)
  exact congrArg (TopPair.singularHomologyMap · R k)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ rfl)

/-- **The excision of `singularHomologyComplUnionIsoOfIsOpenEmbedding`, read in local homology.**
In its setting, with `N` a `T₁` space, let `x` be a point of `S` outside `B`. Then the isomorphism
`Hₖ(M, (M ∖ S) ∪ B) ≅ Hₖ(N, (N ∖ T) ∪ B')`, followed by the restriction to the local homology of
`N` at `j x`, is the restriction to the local homology of `M` at `x` followed by
`TauCeti.localHomologyIsoOfIsOpenEmbedding` at `x`. -/
@[reassoc]
lemma singularHomologyComplUnionIsoOfIsOpenEmbedding_hom_comp_ofSubsetMap_id
    [T1Space N] (j : C(M, N)) (hj : IsOpenEmbedding j) {S : Set M} {T : Set N} (h : j ⁻¹' T = S)
    (hT : IsClosed T) (hTj : T ⊆ range j) {B : Set M} {B' : Set N} (hB : j ⁻¹' B' = B) {x : M}
    (hxS : x ∈ S) (hxB : x ∉ B) (k : ℕ) :
    (singularHomologyComplUnionIsoOfIsOpenEmbedding R j hj h hT hTj hB k).hom ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of N))
          (subset_compl_singleton_iff.2 (apply_notMem_compl_union_of_preimage_eq h hB hxS hxB)))
          R k =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of M))
          (subset_compl_singleton_iff.2 (notMem_compl_union hxS hxB))) R k ≫
        (localHomologyIsoOfIsOpenEmbedding R hj x k).hom := by
  rw [singularHomologyComplUnionIsoOfIsOpenEmbedding_hom]
  exact singularHomologyMap_ofSubsetMap_comp_singularHomologyMap_ofSubsetMap_id R j hj _
    (apply_notMem_compl_union_of_preimage_eq h hB hxS hxB) k

/-- **Excision along an open embedding commutes with the connecting morphisms of triples.** In
the setting of `singularHomologyComplUnionIsoOfIsOpenEmbedding`, the isomorphism
`Hₙ(M, (M ∖ S) ∪ B) ≅ Hₙ(N, (N ∖ T) ∪ B')` followed by the connecting morphism
`Hₙ(N, (N ∖ T) ∪ B') ⟶ Hₘ((N ∖ T) ∪ B', N ∖ T)` of the triple `(N, (N ∖ T) ∪ B', N ∖ T)` is the
connecting morphism `Hₙ(M, (M ∖ S) ∪ B) ⟶ Hₘ((M ∖ S) ∪ B, M ∖ S)` of the triple
`(M, (M ∖ S) ∪ B, M ∖ S)` followed by the map `Hₘ((M ∖ S) ∪ B, M ∖ S) ⟶ Hₘ((N ∖ T) ∪ B', N ∖ T)`
of inner pairs that `j` induces, for `m + 1 = n`. -/
@[reassoc]
theorem singularHomologyComplUnionIsoOfIsOpenEmbedding_hom_comp_singularHomologyδOfSubset
    (j : C(M, N)) (hj : IsOpenEmbedding j) {S : Set M} {T : Set N} (h : j ⁻¹' T = S)
    (hT : IsClosed T) (hTj : T ⊆ range j) {B : Set M} {B' : Set N} (hB : j ⁻¹' B' = B)
    (n m : ℕ) (hm : m + 1 = n) :
    (singularHomologyComplUnionIsoOfIsOpenEmbedding R j hj h hT hTj hB n).hom ≫
        TopTriple.singularHomologyδOfSubset R (X := TopCat.of N) (subset_union_left (t := B'))
          n m hm =
      TopTriple.singularHomologyδOfSubset R (X := TopCat.of M) (subset_union_left (t := B))
          n m hm ≫
        TopPair.singularHomologyMap (TopTriple.innerPair.map (TopTriple.ofSubsetMap _ _
          (TopCat.ofHom j) (mapsTo_compl_union_of_preimage_eq h hB)
          (mapsTo_compl_of_preimage_subset h.subset))) R m := by
  rw [singularHomologyComplUnionIsoOfIsOpenEmbedding_hom]
  exact (TopTriple.singularHomologyδOfSubset_naturality R _ _ (TopCat.ofHom j) _ _ n m hm).symm

/-- **Excision along an open embedding, on the inner pairs.** In the setting of
`singularHomologyComplUnionIsoOfIsOpenEmbedding`, the map
`Hₖ((M ∖ S) ∪ B, M ∖ S) ⟶ Hₖ((N ∖ T) ∪ B', N ∖ T)` of inner pairs of the triples
`(M, (M ∖ S) ∪ B, M ∖ S)` and `(N, (N ∖ T) ∪ B', N ∖ T)` induced by `j` is an isomorphism: in
`(N ∖ T) ∪ B'`, the open set `N ∖ T` and the image of `(M ∖ S) ∪ B` cover, so this is excision
along the restriction of `j`. -/
theorem isIso_singularHomologyMap_innerPair_map_ofSubsetMap_of_isOpenEmbedding
    (j : C(M, N)) (hj : IsOpenEmbedding j) {S : Set M} {T : Set N} (h : j ⁻¹' T = S)
    (hT : IsClosed T) (hTj : T ⊆ range j) {B : Set M} {B' : Set N} (hB : j ⁻¹' B' = B)
    (k : ℕ) :
    IsIso (TopPair.singularHomologyMap (TopTriple.innerPair.map (TopTriple.ofSubsetMap
      (subset_union_left (t := B)) (subset_union_left (t := B')) (TopCat.ofHom j)
      (mapsTo_compl_union_of_preimage_eq h hB) (mapsTo_compl_of_preimage_subset h.subset)))
      R k) := by
  subst h hB
  set φ := TopTriple.innerPair.map (TopTriple.ofSubsetMap
    (subset_union_left (t := j ⁻¹' B')) (subset_union_left (t := B')) (TopCat.ofHom j)
    (mapsTo_compl_union_of_preimage_eq rfl rfl) (mapsTo_compl_of_preimage_subset subset_rfl))
  -- the map of inner pairs is the restriction of `j` to the preimage of `(N ∖ T) ∪ B'`
  have hφ : ⇑(TopPair.Hom.fst φ) = (Tᶜ ∪ B').restrictPreimage j :=
    funext fun x ↦ Subtype.ext (TopTriple.innerPair_map_ofSubsetMap_fst_apply _ _
      (TopCat.ofHom j) _ _ x)
  have hrange : range (TopPair.Hom.fst φ) = Subtype.val ⁻¹' range j :=
    (congrArg range hφ).trans (range_restrictPreimage _ _)
  refine TopPair.isIso_singularHomologyMap_of_open_cover R φ ?_ ?_
    ![{y | Subtype.val (p := (· ∈ Tᶜ ∪ B')) y ∈ Tᶜ}, range (TopPair.Hom.fst φ)] ?_ ?_ ?_ k
  · exact (congrArg (fun g ↦ IsEmbedding g) hφ).mpr (hj.restrictPreimage _).isEmbedding
  · rw [TopTriple.range_innerPair_obj_ofSubset_map, TopTriple.range_innerPair_obj_ofSubset_map]
    intro x hx
    have hjx : TopCat.ofHom j (Subtype.val (p := (· ∈ (j ⁻¹' T)ᶜ ∪ j ⁻¹' B')) x) ∉ T := by
      rw [← TopTriple.innerPair_map_ofSubsetMap_fst_apply _ _ (TopCat.ofHom j) _ _ x]
      exact hx
    exact hjx
  · intro i
    fin_cases i
    · exact hT.isOpen_compl.preimage continuous_subtypeVal
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, hrange]
      exact hj.isOpen_range.preimage continuous_subtypeVal
  · refine eq_univ_of_forall fun y ↦ mem_iUnion.2 ?_
    by_cases hy : Subtype.val (p := (· ∈ Tᶜ ∪ B')) y ∈ T
    · exact ⟨1, by rw [Matrix.cons_val_one, Matrix.cons_val_zero, hrange]; exact hTj hy⟩
    · exact ⟨0, hy⟩
  · intro i
    fin_cases i
    · exact Or.inl (TopTriple.range_innerPair_obj_ofSubset_map _).symm.subset
    · exact Or.inr subset_rfl

/-- **Excision along an open embedding on the inner pairs, as an isomorphism.** In the setting of
`singularHomologyComplUnionIsoOfIsOpenEmbedding`, the map of inner pairs induced by `j` is an
isomorphism `Hₖ((M ∖ S) ∪ B, M ∖ S) ≅ Hₖ((N ∖ T) ∪ B', N ∖ T)`. -/
def singularHomologyInnerPairComplUnionIsoOfIsOpenEmbedding (j : C(M, N))
    (hj : IsOpenEmbedding j) {S : Set M} {T : Set N} (h : j ⁻¹' T = S) (hT : IsClosed T)
    (hTj : T ⊆ range j) {B : Set M} {B' : Set N} (hB : j ⁻¹' B' = B) (k : ℕ) :
    (TopTriple.innerPair.obj (TopTriple.ofSubset (X := TopCat.of M)
        (subset_union_left (s := Sᶜ) (t := B)))).singularHomology R k ≅
      (TopTriple.innerPair.obj (TopTriple.ofSubset (X := TopCat.of N)
        (subset_union_left (s := Tᶜ) (t := B')))).singularHomology R k :=
  have := isIso_singularHomologyMap_innerPair_map_ofSubsetMap_of_isOpenEmbedding R j hj h hT hTj
    hB k
  asIso (TopPair.singularHomologyMap (TopTriple.innerPair.map (TopTriple.ofSubsetMap _ _
    (TopCat.ofHom j) (mapsTo_compl_union_of_preimage_eq h hB)
    (mapsTo_compl_of_preimage_subset h.subset))) R k)

@[simp]
lemma singularHomologyInnerPairComplUnionIsoOfIsOpenEmbedding_hom (j : C(M, N))
    (hj : IsOpenEmbedding j) {S : Set M} {T : Set N} (h : j ⁻¹' T = S) (hT : IsClosed T)
    (hTj : T ⊆ range j) {B : Set M} {B' : Set N} (hB : j ⁻¹' B' = B) (k : ℕ) :
    (singularHomologyInnerPairComplUnionIsoOfIsOpenEmbedding R j hj h hT hTj hB k).hom =
      TopPair.singularHomologyMap (TopTriple.innerPair.map (TopTriple.ofSubsetMap _ _
        (TopCat.ofHom j) (mapsTo_compl_union_of_preimage_eq h hB)
        (mapsTo_compl_of_preimage_subset h.subset))) R k :=
  (rfl)

/-- **The inverse of excision along an open embedding commutes with the connecting morphisms of
triples.** In the setting of `singularHomologyComplUnionIsoOfIsOpenEmbedding`, the inverse
`Hₙ(N, (N ∖ T) ∪ B') ≅ Hₙ(M, (M ∖ S) ∪ B)` of the excision isomorphism followed by the
connecting morphism of the triple `(M, (M ∖ S) ∪ B, M ∖ S)` is the connecting morphism of the
triple `(N, (N ∖ T) ∪ B', N ∖ T)` followed by the inverse
`Hₘ((N ∖ T) ∪ B', N ∖ T) ≅ Hₘ((M ∖ S) ∪ B, M ∖ S)` of
`singularHomologyInnerPairComplUnionIsoOfIsOpenEmbedding`, for `m + 1 = n`. -/
@[reassoc]
theorem singularHomologyComplUnionIsoOfIsOpenEmbedding_inv_comp_singularHomologyδOfSubset
    (j : C(M, N)) (hj : IsOpenEmbedding j) {S : Set M} {T : Set N} (h : j ⁻¹' T = S)
    (hT : IsClosed T) (hTj : T ⊆ range j) {B : Set M} {B' : Set N} (hB : j ⁻¹' B' = B)
    (n m : ℕ) (hm : m + 1 = n) :
    (singularHomologyComplUnionIsoOfIsOpenEmbedding R j hj h hT hTj hB n).inv ≫
        TopTriple.singularHomologyδOfSubset R (X := TopCat.of M) (subset_union_left (t := B))
          n m hm =
      TopTriple.singularHomologyδOfSubset R (X := TopCat.of N) (subset_union_left (t := B'))
          n m hm ≫
        (singularHomologyInnerPairComplUnionIsoOfIsOpenEmbedding R j hj h hT hTj hB m).inv := by
  rw [Iso.inv_comp_eq,
    singularHomologyComplUnionIsoOfIsOpenEmbedding_hom_comp_singularHomologyδOfSubset_assoc,
    ← singularHomologyInnerPairComplUnionIsoOfIsOpenEmbedding_hom R j hj h hT hTj hB m,
    Iso.hom_inv_id, Category.comp_id]

end Excision

section Preconnected

variable {M X E : Type w} [TopologicalSpace M] [TopologicalSpace X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {Λ : Type*} [Ring Λ] (N : ModuleCat.{w} Λ)

/-- **Vanishing of local classes propagates along an open embedding.** Let `ι : M → X` be an open
embedding of a Hausdorff manifold `M` modelled on a finite-dimensional real normed space into a
Hausdorff space `X`, let `U ⊆ M` be open, and let `T ⊆ X` contain `ι(U)`. If the image of a class
`θ ∈ Hₖ(X, X ∖ T; N)` in the local homology at `ι x` vanishes for one point `x` of a preconnected
set `S ⊆ U`, it vanishes at `ι y` for every `y ∈ S`. -/
theorem localHomologyRestriction_eq_zero_of_isPreconnected_of_isOpenEmbedding [T2Space X]
    [T2Space M] [ChartedSpace E M] [FiniteDimensional ℝ E] {ι : M → X} (hι : IsOpenEmbedding ι)
    {U S : Set M} (hU : IsOpen U) (hS : IsPreconnected S) (hSU : S ⊆ U) {T : Set X}
    (hUT : ι '' U ⊆ T) {k : ℕ} {θ : (localHomology N T k : ModuleCat.{w} Λ)} {x y : M}
    (hx : x ∈ S) (hy : y ∈ S)
    (hθ : localHomologyRestriction N
      (singleton_subset_iff.2 (hUT (mem_image_of_mem ι (hSU hx)))) k θ = 0) :
    localHomologyRestriction N (singleton_subset_iff.2 (hUT (mem_image_of_mem ι (hSU hy)))) k
      θ = 0 := by
  -- Near a point `z` of `U`, the local class at `ι w` vanishes exactly when the local class at
  -- `ι z` does.
  have hloc (z : M) (hz : z ∈ U) : ∀ᶠ w in 𝓝 z, ∀ hw : w ∈ U,
      (localHomologyRestriction N (singleton_subset_iff.2 (hUT (mem_image_of_mem ι hw))) k θ = 0 ↔
        localHomologyRestriction N (singleton_subset_iff.2 (hUT (mem_image_of_mem ι hz))) k
          θ = 0) := by
    obtain ⟨B, hB, hBc, hBU, hiso⟩ :=
      exists_isCompact_subset_mem_nhds_isIso_localHomologyRestriction (E := E) N (hU.mem_nhds hz) k
    -- Excision identifies `Hₖ(M, M ∖ B)` with `Hₖ(X, X ∖ ι(B))`.
    have hpre : ι ⁻¹' (ι '' B) = B := hι.injective.preimage_image B
    have hBT : ι '' B ⊆ T := (image_mono hBU).trans hUT
    let e := localHomologyIsoOfIsOpenEmbeddingOfPreimage N hι hpre
      (hBc.image hι.continuous).isClosed (image_subset_range ι B) k
    set θ' := e.inv (localHomologyRestriction N hBT k θ)
    have hzero (w : M) (hwB : w ∈ B) (hw : w ∈ U) :
        localHomologyRestriction N (singleton_subset_iff.2 (hUT (mem_image_of_mem ι hw))) k θ = 0 ↔
          θ' = 0 := by
      have hθ' : localHomologyRestriction N (singleton_subset_iff.2 (hUT (mem_image_of_mem ι hw)))
          k θ = (localHomologyIsoOfIsOpenEmbedding N hι w k).hom
            (localHomologyRestriction N (singleton_subset_iff.2 hwB) k θ') := by
        have ha : localHomologyMap N ⟨ι, hι.continuous⟩ hpre.subset k θ' =
            localHomologyRestriction N hBT k θ := by
          rw [← localHomologyIsoOfIsOpenEmbeddingOfPreimage_hom N hι hpre
            (hBc.image hι.continuous).isClosed (image_subset_range ι B) k, Iso.inv_hom_id_apply]
        rw [← localHomologyMap_comp_localHomologyRestriction_singleton_apply N hι hpre.subset
          (mem_image_of_mem ι hwB), ha, localHomologyRestriction_comp_apply]
      have := hiso w hwB
      rw [hθ', map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1,
        map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso _).1]
    filter_upwards [hB] with w hwB hw
    rw [hzero w hwB hw, hzero z (mem_of_mem_nhds hB) hz]
  -- So vanishing of the local class is a locally constant condition on `S`.
  have := isPreconnected_iff_preconnectedSpace.1 hS
  let f : S → Prop := fun z ↦ localHomologyRestriction N
    (singleton_subset_iff.2 (hUT (mem_image_of_mem ι (hSU z.property)))) k θ = 0
  have hf : IsLocallyConstant f := by
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun z ↦ ?_
    filter_upwards [(continuous_subtypeVal.tendsto z).eventually (hloc z (hSU z.property))]
      with w hw
    exact propext (hw (hSU w.property))
  exact Eq.mp (hf.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩) hθ

end Preconnected

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {X M : Type w} [TopologicalSpace X] [TopologicalSpace M] [T1Space X]

/-- The identification `TauCeti.localHomologyIsoOfIsOpenEmbedding` of the local homology of `M`
at `x` with that of `X` at `ι x` carries the class of the point `x` to the class of `ι x`. -/
@[reassoc, elementwise]
lemma localHomologyPointClass_comp_localHomologyIsoOfIsOpenEmbedding_hom {ι : M → X}
    (hι : IsOpenEmbedding ι) (x : M) :
    localHomologyPointClass R {x} x ≫ (localHomologyIsoOfIsOpenEmbedding R hι x 0).hom =
      localHomologyPointClass R {ι x} (ι x) := by
  rw [localHomologyIsoOfIsOpenEmbedding_hom]
  exact localHomologyPointClass_map _ _ _ _

end TauCeti

namespace Topology.IsOpenEmbedding

open TauCeti

variable {S : Type*} [Ring S] (R : ModuleCat.{w} S) {M Q : Type w} [TopologicalSpace M]
  [TopologicalSpace Q]

/-- **Excision along an open embedding, injectivity.** If `j : M → Q` is an open embedding, `T`
is a closed set of `Q` in the image of `j` and `A = j ⁻¹' T`, then the map
`Hₖ(M, M ∖ A) → Hₖ(Q, Q ∖ T)` induced by `j`, with coefficients in a module `R`, is
injective. -/
theorem injective_localHomologyMap {j : C(M, Q)} (hj : IsOpenEmbedding j) {A : Set M}
    {T : Set Q} (h : j ⁻¹' T = A) (hT : IsClosed T) (hTj : T ⊆ range j) (k : ℕ) :
    Function.Injective (localHomologyMap R j h.subset k) :=
  have := isIso_localHomologyMap R j hj h hT hTj k
  (ModuleCat.mono_iff_injective _).1 inferInstance

end Topology.IsOpenEmbedding

namespace OpenPartialHomeomorph

open TauCeti

variable {S : Type*} [Ring S] (R : ModuleCat.{w} S) {M Q : Type w} [TopologicalSpace M]
  [TopologicalSpace Q] [T1Space M] [T1Space Q]

/-- Let `c : M → Q` be an open partial homeomorphism between `T₁` spaces and `x` a point of its
source, with `c x = y`. Reading the local homology of `M` at `x`, with coefficients in a module
`R`, first in the source of `c` and then in `Q` along `c.sourceRestrict`, is injective. -/
theorem injective_localHomologyMap_sourceRestrict (c : OpenPartialHomeomorph M Q) {x : M}
    (hx : x ∈ c.source) {y : Q} (hy : c x = y) (k : ℕ) :
    Function.Injective fun a ↦ localHomologyMap R c.sourceRestrict
      (hy ▸ (c.sourceRestrict_preimage_singleton hx).subset) k
      ((localHomologyIsoOfIsOpenEmbedding R c.open_source.isOpenEmbedding_subtypeVal
        ⟨x, hx⟩ k).inv a) := by
  subst hy
  exact (c.isOpenEmbedding_sourceRestrict.injective_localHomologyMap R
    (c.sourceRestrict_preimage_singleton hx) isClosed_singleton
    (Set.singleton_subset_iff.2 ⟨_, c.sourceRestrict_apply ⟨x, hx⟩⟩) k).comp
    ((ModuleCat.mono_iff_injective _).1 inferInstance)

end OpenPartialHomeomorph

namespace OpenPartialHomeomorph

open TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M Q : Type w} [TopologicalSpace M] [TopologicalSpace Q] [T2Space M] [T2Space Q]

/-- **Vanishing above a degree along compact sets, read in an open partial homeomorphism.** If
local homology along compact subsets of a Hausdorff space `Q` vanishes above degree `n`, and
`c : M → Q` is an open partial homeomorphism on a Hausdorff space `M`, then `Hₖ(M, M ∖ K)`
vanishes for `k > n` and every compact subset `K` of the source of `c`: by excision it is the
local homology of the source along `K`, which `c.sourceRestrict` embeds openly in `Q`. -/
theorem isZero_localHomology_of_isCompact_of_subset_source (c : OpenPartialHomeomorph M Q)
    {n : ℕ} (h : ∀ K : Set Q, IsCompact K → ∀ k, n < k → IsZero (localHomology R K k))
    {K : Set M} (hK : IsCompact K) (hKc : K ⊆ c.source) {k : ℕ} (hk : n < k) :
    IsZero (localHomology R K k) := by
  have hj : IsOpenEmbedding (ContinuousMap.subtypeVal c.source) :=
    c.open_source.isOpenEmbedding_subtypeVal
  have hKj : K ⊆ range (ContinuousMap.subtypeVal c.source) := fun x hx ↦
    ⟨⟨x, hKc hx⟩, ContinuousMap.subtypeVal_apply _ _⟩
  refine (isZero_localHomology_iff_of_isOpenEmbedding R _ hj rfl hK.isClosed hKj k).1 ?_
  refine isZero_localHomology_of_isOpenEmbedding_of_isCompact R c.sourceRestrict
    c.isOpenEmbedding_sourceRestrict h ?_ hk
  rwa [hj.isInducing.isCompact_iff, image_preimage_eq_of_subset hKj]

/-- **Local homology along a compact set, read in an open partial homeomorphism.** For an open
partial homeomorphism `c : M → Q` between Hausdorff spaces and a compact set `K` in the target
of `c`, `Hₖ(M, M ∖ c.symm '' K)` vanishes exactly when `Hₖ(Q, Q ∖ K)` does: excision along the
inclusion of the source of `c` and along `c.sourceRestrict` identifies both with the local
homology of the source along `c.symm '' K`. This is the excision step of the proof of Tau
Ceti's `TauCeti.isZero_localHomology_symm_image_halfSpace`, for any open partial
homeomorphism. -/
theorem isZero_localHomology_symm_image_iff (c : OpenPartialHomeomorph M Q) {K : Set Q}
    (hK : IsCompact K) (hKc : K ⊆ c.target) (k : ℕ) :
    IsZero (localHomology R (c.symm '' K) k) ↔ IsZero (localHomology R K k) := by
  have hL : c.symm '' K = c.source ∩ c ⁻¹' K := c.symm_image_eq_source_inter_preimage hKc
  have hLc : IsCompact (c.symm '' K) := hK.image_of_continuousOn (c.continuousOn_symm.mono hKc)
  have hKj : ContinuousMap.subtypeVal c.source ⁻¹' (c.symm '' K) = c.sourceRestrict ⁻¹' K := by
    ext z
    simp only [mem_preimage, ContinuousMap.subtypeVal_apply, hL, mem_inter_iff,
      c.sourceRestrict_apply]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨z.property, h⟩⟩
  refine (isZero_localHomology_iff_of_isOpenEmbedding R (ContinuousMap.subtypeVal c.source)
    c.open_source.isOpenEmbedding_subtypeVal rfl hLc.isClosed
    (fun x hx ↦ ⟨⟨x, (hL ▸ hx).1⟩, rfl⟩) k).symm.trans ?_
  exact isZero_localHomology_iff_of_isOpenEmbedding R c.sourceRestrict
    c.isOpenEmbedding_sourceRestrict hKj.symm hK.isClosed
    (fun y hy ↦ ⟨⟨c.symm y, c.map_target (hKc hy)⟩,
      (c.sourceRestrict_apply _).trans (c.right_inv (hKc hy))⟩) k

end OpenPartialHomeomorph

end
