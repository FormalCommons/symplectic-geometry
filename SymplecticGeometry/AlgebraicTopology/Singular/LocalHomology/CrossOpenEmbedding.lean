/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import SymplecticGeometry.Topology.Category.TopPair

/-!
# The cross product of pairs carried along an open embedding

Let `X`, `Y` and `N` be topological spaces, `W ⊆ X × Y` an open set and `j : W → N` an open
embedding. Let `P ⊆ X` and `Q ⊆ Y` be sets with `P × Q` closed and contained in `W`, let
`K' ⊆ N` be a closed set in the image of `j` with `j ⁻¹' K' = P × Q`, and let `B ⊆ Y` and
`B' ⊆ N` be sets with `j ⁻¹' B' = W ∩ (X × B)`. When `X`, `Y` and `N` are Hausdorff and `P × Q`
is compact, `K' = j(P × Q)` is such a set. This file defines the map

`Hₚ(X, X ∖ P; R) ⊗ H_q(Y, (Y ∖ Q) ∪ B; S) ⟶ Hₙ(N, (N ∖ K') ∪ B'; R ⊗ S)`, for `p + q = n`

(`SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding`): the cross product of the
pairs `(X, X ∖ P)` and `(Y, (Y ∖ Q) ∪ B)` (`TopCat.singularHomologyCrossRelPair`), read as a class
of the pair `(X × Y, (X × Y ∖ P × Q) ∪ (X × B))`, then the inverse of the excision along the
inclusion `W ⊆ X × Y`, then the excision along `j`, both instances of
`TauCeti.singularHomologyComplUnionIsoOfIsOpenEmbedding`.

For `T₁` spaces `X`, `Y` and `N`, at points `x ∈ P` and `y ∈ Q ∖ B`, this map followed by
the restriction to the local homology of `N` at `j (x, y)` is the tensor product of the
restrictions to the local homology of `X` at `x` and of `Y` at `y`, then the cross product at
the point `(x, y)` (the cross product of the pairs followed by `TopPair.prodComplSingletonIso`),
then the excision isomorphisms at a point `TauCeti.localHomologyIsoOfIsOpenEmbedding` along the
inclusion of `W`, inverted, and along `j`
(`SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding_comp_ofSubsetMap_id`). Its
proof reads both excisions at points
(`TauCeti.singularHomologyComplUnionIsoOfIsOpenEmbedding_hom_comp_ofSubsetMap_id`) and uses the
naturality of the cross product of pairs (`TopCat.singularHomologyCrossRelPair_naturality`) for
the restrictions.

Restricting the data to a subset `B ⊆ Y` gives an instance of the same map for `Y := B` and
`N := B'`, along the restriction `ContinuousMap.restrictProdSubtype` of `j` to the points of
`X × B` in `W`, with the traces of `Q` and `K'` and empty extra pieces. Followed by the inclusion of
`B'` into the inner pair `((N ∖ K') ∪ B', N ∖ K')` of the triple `(N, (N ∖ K') ∪ B', N ∖ K')`, it
is the cross product of the pairs `(X, X ∖ P)` and `(B, B ∖ Q)` followed by the inclusion of
`X × B` into the inner pair of `(X × Y, (X × Y ∖ P × Q) ∪ (X × B), X × Y ∖ P × Q)`, the inverse
of the excision on inner pairs along `W ⊆ X × Y`, and the map of inner pairs along `j`
(`SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding_restrictProdSubtype_comp`).
The proof compares maps of pairs and uses no property of the cross product.

This is the chart-free part of a product of local classes carried into a chart of a product, as
in [Pardon2016], Definition A.6.2 and Section 4.1.

## Main definitions

* `SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding`: the cross product of
  pairs carried along an open embedding of an open set of `X × Y`.
* `ContinuousMap.restrictProdSubtype`: the restriction of `j` to the points of `X × B` in
  `W`, with values in `B'`; it is an open embedding
  (`ContinuousMap.isOpenEmbedding_restrictProdSubtype`).

## Main results

* `SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding_comp_ofSubsetMap_id`: its
  reading in local homology at the points of `P × (Q ∖ B)`.
* `SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding_restrictProdSubtype_comp`:
  its instance for the data restricted to `B`, compared with the inner pair of the triple of `N`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], Definition A.6.2
  and Section 4.1.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Theorem 2.20: excision;
  Section 3.B: the cross product and its naturality.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits Set Topology

universe w v u

namespace ContinuousMap

variable {X Y N : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N]
  {W : Set (X × Y)} (j : C(W, N)) {B : Set Y} {B' : Set N}
  (hB : j ⁻¹' B' = ((↑) : W → X × Y) ⁻¹' (Prod.snd ⁻¹' B))

/-- The restriction of `j : W → N` to the points `(x, b)` of `X × B` with `(x, b) ∈ W`, with
values in `B'`: it sends `(x, b)` to `j (x, b)`, which lies in `B'` since
`j ⁻¹' B' = W ∩ (X × B)`. It is the corestriction to `B'` of `j` after
`ContinuousMap.restrictPreimage W` of `id × val : X × B → X × Y`. -/
def restrictProdSubtype :
    C((ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B) ⁻¹' W, B') where
  toFun := Set.codRestrict
    (j ∘ ((ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B)).restrictPreimage W) B'
    fun z ↦ (Set.ext_iff.mp hB
      (((ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B)).restrictPreimage W z)).mpr
        z.val.snd.property
  continuous_toFun := (j.continuous.comp (ContinuousMap.continuous _)).codRestrict _

/-- Followed by the inclusion of `B'`, `ContinuousMap.restrictProdSubtype j hB` is `j` after the
restriction of `id × val : X × B → X × Y` to the preimage of `W`. -/
lemma subtypeVal_comp_restrictProdSubtype :
    (ContinuousMap.subtypeVal B').comp (j.restrictProdSubtype hB) =
      j.comp (((ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B)).restrictPreimage W) :=
  (rfl)

/-- The restriction `ContinuousMap.restrictProdSubtype j hB` sends `(x, b)` to `j (x, b)`. -/
@[simp]
lemma coe_restrictProdSubtype_apply
    (z : (ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B) ⁻¹' W) :
    (j.restrictProdSubtype hB z : N) = j ⟨(z.val.fst, z.val.snd), z.property⟩ :=
  (rfl)

/-- The range of `ContinuousMap.restrictProdSubtype j hB` consists of the points of `B'` in the
range of `j`. -/
lemma range_restrictProdSubtype :
    range (j.restrictProdSubtype hB) = ((↑) : B' → N) ⁻¹' range j := by
  refine Subset.antisymm ?_ fun b ⟨w, hw⟩ ↦ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, (j.coe_restrictProdSubtype_apply hB z).symm⟩
  · have hwB : w ∈ j ⁻¹' B' := by rw [mem_preimage, hw]; exact b.property
    rw [hB] at hwB
    exact ⟨⟨(w.val.fst, ⟨w.val.snd, hwB⟩), w.property⟩,
      Subtype.ext ((j.coe_restrictProdSubtype_apply hB _).trans hw)⟩

/-- The restriction `ContinuousMap.restrictProdSubtype j hB` of an open embedding `j` is an open
embedding. -/
lemma isOpenEmbedding_restrictProdSubtype (hj : IsOpenEmbedding j) :
    IsOpenEmbedding (j.restrictProdSubtype hB) :=
  ⟨(hj.isEmbedding.comp ((IsEmbedding.id.prodMap IsEmbedding.subtypeVal).restrictPreimage
    W)).codRestrict _ _, by
    rw [range_restrictProdSubtype]
    exact hj.isOpen_range.preimage continuous_subtypeVal⟩

/-- If `j ⁻¹' K' = W ∩ (P × Q)`, the restriction `ContinuousMap.restrictProdSubtype j hB` pulls
the trace of `K'` on `B'` back to the points of `P × (Q ∩ B)`. -/
lemma restrictProdSubtype_preimage_preimage_subtypeVal {P : Set X} {Q : Set Y} {K' : Set N}
    (hK' : j ⁻¹' K' = ((↑) : W → X × Y) ⁻¹' (P ×ˢ Q)) :
    j.restrictProdSubtype hB ⁻¹' (((↑) : B' → N) ⁻¹' K') =
      ((↑) : (ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B) ⁻¹' W → X × B) ⁻¹'
        (P ×ˢ (((↑) : B → Y) ⁻¹' Q)) :=
  Set.ext fun z ↦ Set.ext_iff.mp hK' ⟨(z.val.fst, z.val.snd), z.property⟩

/-- A set `K'` in the range of `j` has its trace on `B'` in the range of
`ContinuousMap.restrictProdSubtype j hB`. -/
lemma preimage_subtypeVal_subset_range_restrictProdSubtype {K' : Set N} (hK'j : K' ⊆ range j) :
    ((↑) : B' → N) ⁻¹' K' ⊆ range (j.restrictProdSubtype hB) := by
  rw [range_restrictProdSubtype]
  exact fun _ hb ↦ hK'j hb

end ContinuousMap

namespace SymplecticGeometry

open TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]
  (R S : C)
  {X Y N : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace N]
  {W : Set (X × Y)} (hW : IsOpen W) (j : C(W, N)) (hj : IsOpenEmbedding j)
  {P : Set X} {Q : Set Y} (hPQ : IsClosed (P ×ˢ Q)) (hPQW : P ×ˢ Q ⊆ W)
  {K' : Set N} (hK' : j ⁻¹' K' = ((↑) : W → X × Y) ⁻¹' (P ×ˢ Q)) (hK'c : IsClosed K')
  (hK'j : K' ⊆ range j)
  {B : Set Y} {B' : Set N} (hB : j ⁻¹' B' = ((↑) : W → X × Y) ⁻¹' (Prod.snd ⁻¹' B))

/-- **The cross product of pairs carried along an open embedding**
`Hₚ(X, X ∖ P; R) ⊗ H_q(Y, (Y ∖ Q) ∪ B; S) ⟶ Hₙ(N, (N ∖ K') ∪ B'; R ⊗ S)` for `p + q = n`, where
`j : W → N` is an open embedding of an open set `W ⊆ X × Y`, `P × Q` is a closed subset of
`X × Y` inside `W`, `K'` is a closed set of `N` in the image of `j` with `j ⁻¹' K' = P × Q`,
and `j ⁻¹' B' = W ∩ (X × B)`: the cross product of the pairs `(X, X ∖ P)` and
`(Y, (Y ∖ Q) ∪ B)`, read in the pair `(X × Y, (X × Y ∖ P × Q) ∪ (X × B))`, followed by the
inverse of the excision along the inclusion `W ⊆ X × Y` and by the excision along `j`. For
`P × Q` compact and `X`, `Y`, `N` Hausdorff, `K' = j(P × Q)` satisfies these hypotheses. -/
def singularHomologyCrossComplUnionOfIsOpenEmbedding (p q n : ℕ) (h : p + q = n) :
    localHomology R P p ⊗ (TopPair.ofSubset (X := TopCat.of Y) (Qᶜ ∪ B)).singularHomology S q ⟶
      (TopPair.ofSubset (X := TopCat.of N) (K'ᶜ ∪ B')).singularHomology (R ⊗ S) n :=
  TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) Pᶜ (Qᶜ ∪ B) R S p q n h ≫
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X Y).hom
      (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_union_prod P Q B)) (R ⊗ S) n ≫
    (singularHomologyComplUnionIsoOfIsOpenEmbedding (R ⊗ S) (ContinuousMap.subtypeVal W)
      hW.isOpenEmbedding_subtypeVal (S := ((↑) : W → X × Y) ⁻¹' (P ×ˢ Q)) rfl hPQ
      (fun z hz ↦ ⟨⟨z, hPQW hz⟩, ContinuousMap.subtypeVal_apply _ _⟩)
      (B := ((↑) : W → X × Y) ⁻¹' (Prod.snd ⁻¹' B)) rfl n).inv ≫
    (singularHomologyComplUnionIsoOfIsOpenEmbedding (R ⊗ S) j hj hK' hK'c hK'j hB n).hom

theorem singularHomologyCrossComplUnionOfIsOpenEmbedding_def (p q n : ℕ) (h : p + q = n) :
    singularHomologyCrossComplUnionOfIsOpenEmbedding R S hW j hj hPQ hPQW hK' hK'c hK'j hB p q n h =
      TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) Pᶜ (Qᶜ ∪ B) R S p q n h ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X Y).hom
          (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_union_prod P Q B))
          (R ⊗ S) n ≫
        (singularHomologyComplUnionIsoOfIsOpenEmbedding (R ⊗ S) (ContinuousMap.subtypeVal W)
          hW.isOpenEmbedding_subtypeVal (S := ((↑) : W → X × Y) ⁻¹' (P ×ˢ Q)) rfl hPQ
          (fun z hz ↦ ⟨⟨z, hPQW hz⟩, ContinuousMap.subtypeVal_apply _ _⟩)
          (B := ((↑) : W → X × Y) ⁻¹' (Prod.snd ⁻¹' B)) rfl n).inv ≫
        (singularHomologyComplUnionIsoOfIsOpenEmbedding (R ⊗ S) j hj hK' hK'c hK'j hB n).hom :=
  (rfl)

/-- **The cross product of pairs carried along an open embedding, read at points.** In the
setting of `SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding`, with `X`, `Y`
and `N` `T₁` spaces, let `x ∈ P` and `y ∈ Q` with `y ∉ B`, and let `w = (x, y)` as a point of
`W`. Then that map followed by the restriction to the local homology of `N` at `j w` is the
tensor product of the restrictions to the local homology of `X` at `x` and of `Y` at `y`,
followed by the cross product at the point `(x, y)` (the cross product of the pairs
`(X, X ∖ {x})` and `(Y, Y ∖ {y})` and `TopPair.prodComplSingletonIso`), by the inverse of the
excision at `w` along the inclusion `W ⊆ X × Y`, and by the excision at `w` along `j`. -/
@[reassoc]
theorem singularHomologyCrossComplUnionOfIsOpenEmbedding_comp_ofSubsetMap_id [T1Space X]
    [T1Space Y] [T1Space N] {x : X} {y : Y} (hx : x ∈ P) (hy : y ∈ Q) (hyB : y ∉ B)
    (p q n : ℕ) (h : p + q = n) :
    singularHomologyCrossComplUnionOfIsOpenEmbedding R S hW j hj hPQ hPQW hK' hK'c hK'j hB
        p q n h ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of N))
          (subset_compl_singleton_iff.2 (apply_notMem_compl_union_of_preimage_eq hK' hB
            (x := ⟨(x, y), mem_of_subset_of_mem hPQW (mk_mem_prod hx hy)⟩) ⟨hx, hy⟩ hyB)))
          (R ⊗ S) n =
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of X))
          (subset_compl_singleton_iff.2 (show x ∉ Pᶜ from fun hx' ↦ hx' hx))) R p ⊗ₘ
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 (TopCat.of Y))
          (subset_compl_singleton_iff.2
            (show y ∉ Qᶜ ∪ B from fun hy' ↦ hy'.elim (· hy) hyB))) S q) ≫
        TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) {x}ᶜ {y}ᶜ R S p q n h ≫
        TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x y).hom (R ⊗ S) n ≫
        (localHomologyIsoOfIsOpenEmbedding (R ⊗ S) hW.isOpenEmbedding_subtypeVal
          ⟨(x, y), mem_of_subset_of_mem hPQW (mk_mem_prod hx hy)⟩ n).inv ≫
        (localHomologyIsoOfIsOpenEmbedding (R ⊗ S) hj
          ⟨(x, y), mem_of_subset_of_mem hPQW (mk_mem_prod hx hy)⟩ n).hom := by
  set w : W := ⟨(x, y), mem_of_subset_of_mem hPQW (mk_mem_prod hx hy)⟩
  have hwS : w ∈ ((↑) : W → X × Y) ⁻¹' (P ×ˢ Q) := ⟨hx, hy⟩
  have hwB : w ∉ ((↑) : W → X × Y) ⁻¹' (Prod.snd ⁻¹' B) := hyB
  -- The excision along `j`, read at `w`.
  have h₂ := singularHomologyComplUnionIsoOfIsOpenEmbedding_hom_comp_ofSubsetMap_id (R ⊗ S) j hj
    hK' hK'c hK'j hB hwS hwB n
  -- The excision along the inclusion of `W`, read at `w` and inverted.
  have h₁ := singularHomologyComplUnionIsoOfIsOpenEmbedding_hom_comp_ofSubsetMap_id (R ⊗ S)
    (ContinuousMap.subtypeVal W) hW.isOpenEmbedding_subtypeVal
    (S := ((↑) : W → X × Y) ⁻¹' (P ×ˢ Q)) rfl hPQ
    (fun z hz ↦ ⟨⟨z, hPQW hz⟩, ContinuousMap.subtypeVal_apply _ _⟩)
    (B := ((↑) : W → X × Y) ⁻¹' (Prod.snd ⁻¹' B)) rfl hwS hwB n
  rw [← Iso.comp_inv_eq, Category.assoc, eq_comm, ← Iso.inv_comp_eq] at h₁
  -- The restrictions at `x` and `y`, moved past the cross product by its naturality.
  have hn := TopCat.singularHomologyCrossRelPair_naturality (TopCat.of X) (TopCat.of Y) Pᶜ
    (Qᶜ ∪ B) R S p q n h (𝟙 _) (subset_compl_singleton_iff.2 (show x ∉ Pᶜ from fun hx' ↦ hx' hx))
    (𝟙 _) (subset_compl_singleton_iff.2 (show y ∉ Qᶜ ∪ B from fun hy' ↦ hy'.elim (· hy) hyB))
  rw [singularHomologyCrossComplUnionOfIsOpenEmbedding_def, reassoc_of% hn]
  simp only [Category.assoc]
  rw [h₂, reassoc_of% h₁, ← TopPair.singularHomologyMap_comp_assoc,
    ← TopPair.singularHomologyMap_comp_assoc, TopPair.prodComplSingletonIso_hom]
  -- Both maps of pairs are `TopCat.tensorObjIsoProd X Y`. The inverses of the excision at `w`
  -- along the inclusion of `W` agree up to writing the inclusion as `ContinuousMap.subtypeVal W`.
  congr 3
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by
    rw [id_tensorHom_id, Category.id_comp, Category.comp_id])

section Restrict

/-! ### Restriction to a subset `B ⊆ Y`

The data of `SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding` restrict to
`B ⊆ Y`: the open set `W` becomes the set of points of `X × B` whose image in `X × Y` lies in `W`,
the open embedding `j` becomes its restriction `ContinuousMap.restrictProdSubtype` into `B'`,
the sets `Q` and `K'` become their traces on `B` and on `B'`, and the extra pieces are empty. -/

/-- **The carried cross product restricted to `B`, compared with the inner pair of `N`.** In
the setting of `SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding`, its
instance for the data restricted to `B ⊆ Y` (with `Y := B`, `N := B'`, the open embedding
`ContinuousMap.restrictProdSubtype j hB` and empty extra pieces), followed by the map
`Hₙ(B', B' ∖ K') ⟶ Hₙ((N ∖ K') ∪ B', N ∖ K')` induced by the inclusion of `B'`, is the cross
product of the pairs `(X, X ∖ P)` and `(B, B ∖ Q)`, followed by the map into
`Hₙ((X × Y ∖ P × Q) ∪ (X × B), X × Y ∖ P × Q)` induced by the inclusion of `X × B`, by the
inverse of the excision on inner pairs along the inclusion `W ⊆ X × Y`, and by the map of inner
pairs induced by `j`. -/
@[reassoc]
theorem singularHomologyCrossComplUnionOfIsOpenEmbedding_restrictProdSubtype_comp
    (p q n : ℕ) (h : p + q = n) :
    singularHomologyCrossComplUnionOfIsOpenEmbedding R S
        (hW.preimage ((ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B)).continuous)
        (j.restrictProdSubtype hB) (j.isOpenEmbedding_restrictProdSubtype hB hj)
        (hPQ.preimage (continuous_id.prodMap continuous_subtypeVal)) (fun _ hz ↦ hPQW hz)
        (j.restrictProdSubtype_preimage_preimage_subtypeVal hB hK')
        (hK'c.preimage continuous_subtypeVal)
        (j.preimage_subtypeVal_subset_range_restrictProdSubtype hB hK'j)
        (B := ∅) (B' := ∅) (by simp only [preimage_empty]) p q n h ≫
      -- The type ascription elaborates this map before it is composed: elaborated against the
      -- codomain of the carried cross product, it does not check within the default limits.
      (TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap
        (subset_union_left (s := K'ᶜ) (t := B'))
        (TopCat.ofHom (ContinuousMap.subtypeVal B')) (fun b ↦ mem_union_right _ b.property)
        (S := (((↑) : B' → N) ⁻¹' K')ᶜ ∪ ∅) (fun _ hb ↦ hb.elim id False.elim))
        (R ⊗ S) n :) =
    TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of B) Pᶜ
        ((((↑) : B → Y) ⁻¹' Q)ᶜ ∪ ∅) R S p q n h ≫
      TopPair.singularHomologyMap (TopTriple.ofSubsetInnerPairMap
        (subset_union_left (s := (P ×ˢ Q)ᶜ) (t := Prod.snd ⁻¹' B))
        ((TopCat.tensorObjIsoProd X B).hom ≫
          TopCat.ofHom ((ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B)))
        (fun _ ↦ mem_union_right _ (Subtype.prop _))
        ((show MapsTo (Prod.map id ((↑) : B → Y))
            ((P ×ˢ (((↑) : B → Y) ⁻¹' Q))ᶜ ∪ Prod.snd ⁻¹' ∅) (P ×ˢ Q)ᶜ from
            fun _ hz ↦ hz.elim id False.elim).comp
          (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_union_prod P _ ∅)))
        (R ⊗ S) n ≫
      (singularHomologyInnerPairComplUnionIsoOfIsOpenEmbedding (R ⊗ S)
        (ContinuousMap.subtypeVal W) hW.isOpenEmbedding_subtypeVal
        (S := ((↑) : W → X × Y) ⁻¹' (P ×ˢ Q)) rfl hPQ
        (fun z hz ↦ ⟨⟨z, hPQW hz⟩, ContinuousMap.subtypeVal_apply _ _⟩)
        (B := ((↑) : W → X × Y) ⁻¹' (Prod.snd ⁻¹' B)) rfl n).inv ≫
      (singularHomologyInnerPairComplUnionIsoOfIsOpenEmbedding (R ⊗ S) j hj hK' hK'c hK'j hB
        n).hom := by
  -- `ψ`: the inclusion of `X × B` into the inner pair `((X × Y ∖ P × Q) ∪ X × B, X × Y ∖ P × Q)`.
  let ψ := TopTriple.ofSubsetInnerPairMap
    (subset_union_left (s := (P ×ˢ Q)ᶜ) (t := Prod.snd ⁻¹' B))
    (TopCat.ofHom ((ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B)))
    (S := (P ×ˢ (((↑) : B → Y) ⁻¹' Q))ᶜ ∪ Prod.snd ⁻¹' ∅)
    (fun _ ↦ mem_union_right _ (Subtype.prop _)) (fun _ hz ↦ hz.elim id False.elim)
  -- `ρ`: the inclusion of the restricted open set into the inner pair of the triple of `W`.
  let ρ := TopTriple.ofSubsetInnerPairMap
    (subset_union_left (s := (((↑) : W → X × Y) ⁻¹' (P ×ˢ Q))ᶜ)
      (t := ((↑) : W → X × Y) ⁻¹' (Prod.snd ⁻¹' B)))
    (TopCat.ofHom
      (((ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B)).restrictPreimage W))
    (S := (((↑) : (ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B) ⁻¹' W → X × B) ⁻¹'
      (P ×ˢ (((↑) : B → Y) ⁻¹' Q)))ᶜ ∪
        ((↑) : (ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B) ⁻¹' W → X × B) ⁻¹'
          (Prod.snd ⁻¹' ∅))
    (fun z ↦ mem_union_right _ z.val.snd.property) (fun _ hz ↦ hz.elim id False.elim)
  -- Two identities of maps of pairs, from the composition lemmas of maps into inner pairs.
  have h₂ : TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.subtypeVal
        ((ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B) ⁻¹' W)))
      (mapsTo_compl_union_of_preimage_eq
        (S := ((↑) : (ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B) ⁻¹' W → X × B) ⁻¹'
          (P ×ˢ (((↑) : B → Y) ⁻¹' Q))) rfl
        (B := ((↑) : (ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B) ⁻¹' W → X × B) ⁻¹'
          (Prod.snd ⁻¹' ∅))
        rfl) ≫ ψ =
      ρ ≫ TopTriple.innerPair.map (TopTriple.ofSubsetMap _ _
        (TopCat.ofHom (ContinuousMap.subtypeVal W))
        (mapsTo_compl_union_of_preimage_eq (S := ((↑) : W → X × Y) ⁻¹' (P ×ˢ Q)) rfl
          (B := ((↑) : W → X × Y) ⁻¹' (Prod.snd ⁻¹' B)) rfl)
        (mapsTo_compl_of_preimage_subset subset_rfl)) := by
    refine (TopTriple.ofSubsetMap_comp_ofSubsetInnerPairMap ..).trans (Eq.trans ?_
      (TopTriple.ofSubsetInnerPairMap_comp_innerPair_map_ofSubsetMap ..).symm)
    -- Both sides send `z` to `(z.1, z.2)` read in `X × Y`, as `id × val` or as `val` of `W`.
    congr 1
  -- The map of inner pairs along the inclusion of `W` is the excision isomorphism on inner pairs.
  have h₂' := (singularHomologyInnerPairComplUnionIsoOfIsOpenEmbedding_hom (R ⊗ S)
      (ContinuousMap.subtypeVal W) hW.isOpenEmbedding_subtypeVal
      (S := ((↑) : W → X × Y) ⁻¹' (P ×ˢ Q)) rfl hPQ
      (fun z hz ↦ ⟨⟨z, hPQW hz⟩, ContinuousMap.subtypeVal_apply _ _⟩)
      (B := ((↑) : W → X × Y) ⁻¹' (Prod.snd ⁻¹' B)) rfl n) ▸
    ((TopPair.singularHomologyMap_comp ..).symm.trans
      ((congrArg (TopPair.singularHomologyMap · (R ⊗ S) n) h₂).trans
        (TopPair.singularHomologyMap_comp ..)))
  have h₃ : TopPair.ofSubsetMap (TopCat.ofHom (j.restrictProdSubtype hB))
      (mapsTo_compl_union_of_preimage_eq
        (B := (∅ : Set ((ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B) ⁻¹' W)))
        (B' := (∅ : Set B')) (j.restrictProdSubtype_preimage_preimage_subtypeVal hB hK')
        (by simp only [preimage_empty])) ≫
      TopTriple.ofSubsetInnerPairMap
        (subset_union_left (s := K'ᶜ) (t := B'))
        (TopCat.ofHom (ContinuousMap.subtypeVal B')) (fun b ↦ mem_union_right _ b.property)
        (S := (((↑) : B' → N) ⁻¹' K')ᶜ ∪ ∅) (fun _ hb ↦ hb.elim id False.elim) =
      ρ ≫ TopTriple.innerPair.map (TopTriple.ofSubsetMap _ _ (TopCat.ofHom j)
        (mapsTo_compl_union_of_preimage_eq hK' hB)
        (mapsTo_compl_of_preimage_subset hK'.subset)) := by
    refine (TopTriple.ofSubsetMap_comp_ofSubsetInnerPairMap ..).trans (Eq.trans ?_
      (TopTriple.ofSubsetInnerPairMap_comp_innerPair_map_ofSubsetMap ..).symm)
    -- Both sides are `j` after the restriction of `id × val`
    -- (`ContinuousMap.subtypeVal_comp_restrictProdSubtype`).
    congr 1
  -- Unfold the carried cross product and cancel the cross product of the pairs.
  refine (congrArg (· ≫ _) (singularHomologyCrossComplUnionOfIsOpenEmbedding_def ..)).trans ?_
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  have h₁ := (TopTriple.ofSubsetMap_comp_ofSubsetInnerPairMap
    (subset_union_left (s := (P ×ˢ Q)ᶜ) (t := Prod.snd ⁻¹' B))
    (TopCat.tensorObjIsoProd X B).hom
    (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_union_prod P _ ∅)
    (TopCat.ofHom ((ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B)))
    (fun _ ↦ mem_union_right _ (Subtype.prop _))
    (show MapsTo (Prod.map id ((↑) : B → Y))
      ((P ×ˢ (((↑) : B → Y) ⁻¹' Q))ᶜ ∪ Prod.snd ⁻¹' ∅) (P ×ˢ Q)ᶜ from
      fun _ hz ↦ hz.elim id False.elim)).symm
  rw [h₁, TopPair.singularHomologyMap_comp, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  -- Move the inverse excision along the inclusion of the restricted open set to the other side.
  -- The second `_hom` lemma needs `erw`: the arguments of this excision in the goal come from
  -- the definition and match those of the lemma only up to unfolding the preimages.
  rw [Iso.inv_comp_eq, singularHomologyComplUnionIsoOfIsOpenEmbedding_hom]
  erw [singularHomologyComplUnionIsoOfIsOpenEmbedding_hom]
  rw [← TopPair.singularHomologyMap_comp, h₃, reassoc_of% h₂', Iso.hom_inv_id_assoc,
    singularHomologyInnerPairComplUnionIsoOfIsOpenEmbedding_hom]
  exact TopPair.singularHomologyMap_comp ..

end Restrict

end SymplecticGeometry

end
