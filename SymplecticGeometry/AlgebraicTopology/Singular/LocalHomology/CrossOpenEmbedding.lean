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
`N := B'`, along the restriction `SymplecticGeometry.restrictProdSubtype` of `j` to the points of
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
* `SymplecticGeometry.restrictProdSubtype`: the restriction of `j` to the points of `X × B` in
  `W`, with values in `B'`; it is an open embedding
  (`SymplecticGeometry.isOpenEmbedding_restrictProdSubtype`).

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
the open embedding `j` becomes its restriction `SymplecticGeometry.restrictProdSubtype` into `B'`,
the sets `Q` and `K'` become their traces on `B` and on `B'`, and the extra pieces are empty. -/

include hB in
/-- A point `(x, b)` of `W` with `b ∈ B` is sent by `j` into `B'`. -/
lemma apply_mk_mem_of_preimage_eq (z : Prod.map id ((↑) : B → Y) ⁻¹' W) :
    j ⟨(z.val.fst, z.val.snd), z.property⟩ ∈ B' :=
  (Set.ext_iff.mp hB _).mpr z.val.snd.property

/-- The restriction of `j : W → N` to the points `(x, b)` of `X × B` with `(x, b) ∈ W`, with
values in `B'`: it sends `(x, b)` to `j (x, b)`, which lies in `B'` since
`j ⁻¹' B' = W ∩ (X × B)`. -/
def restrictProdSubtype : C(Prod.map id ((↑) : B → Y) ⁻¹' W, B') where
  toFun z := ⟨j ⟨(z.val.fst, z.val.snd), z.property⟩, apply_mk_mem_of_preimage_eq j hB z⟩
  continuous_toFun := (j.continuous.comp (((continuous_id.prodMap continuous_subtypeVal).comp
    continuous_subtypeVal).subtype_mk _)).subtype_mk _

/-- The restriction `SymplecticGeometry.restrictProdSubtype j hB` sends `(x, b)` to
`j (x, b)`. -/
@[simp]
lemma coe_restrictProdSubtype_apply (z : Prod.map id ((↑) : B → Y) ⁻¹' W) :
    (restrictProdSubtype j hB z : N) = j ⟨(z.val.fst, z.val.snd), z.property⟩ :=
  (rfl)

/-- The range of `SymplecticGeometry.restrictProdSubtype j hB` consists of the points of `B'` in
the range of `j`. -/
lemma range_restrictProdSubtype :
    range (restrictProdSubtype j hB) = ((↑) : B' → N) ⁻¹' range j := by
  refine Subset.antisymm ?_ fun b ⟨w, hw⟩ ↦ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, (coe_restrictProdSubtype_apply j hB z).symm⟩
  · have hwB : w ∈ j ⁻¹' B' := by rw [mem_preimage, hw]; exact b.property
    rw [hB] at hwB
    exact ⟨⟨(w.val.fst, ⟨w.val.snd, hwB⟩), w.property⟩,
      Subtype.ext ((coe_restrictProdSubtype_apply j hB _).trans hw)⟩

include hj in
/-- The restriction `SymplecticGeometry.restrictProdSubtype j hB` of the open embedding `j` is an
open embedding. -/
lemma isOpenEmbedding_restrictProdSubtype : IsOpenEmbedding (restrictProdSubtype j hB) := by
  refine ⟨?_, ?_⟩
  · rw [← IsEmbedding.subtypeVal.of_comp_iff]
    have hι : IsEmbedding (fun z : Prod.map id ((↑) : B → Y) ⁻¹' W ↦
        (⟨(z.val.fst, z.val.snd), z.property⟩ : W)) := by
      rw [← IsEmbedding.subtypeVal.of_comp_iff]
      exact (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal
    exact hj.isEmbedding.comp hι
  · rw [range_restrictProdSubtype]
    exact hj.isOpen_range.preimage continuous_subtypeVal

include hK' in
/-- The restriction `SymplecticGeometry.restrictProdSubtype j hB` pulls the trace of `K'` on `B'`
back to the points of `P × (Q ∩ B)`. -/
lemma restrictProdSubtype_preimage_preimage_subtypeVal :
    restrictProdSubtype j hB ⁻¹' (((↑) : B' → N) ⁻¹' K') =
      ((↑) : Prod.map id ((↑) : B → Y) ⁻¹' W → X × B) ⁻¹' (P ×ˢ (((↑) : B → Y) ⁻¹' Q)) :=
  ext fun z ↦ Set.ext_iff.mp hK' ⟨(z.val.fst, z.val.snd), z.property⟩

include hK'j in
/-- The trace of `K'` on `B'` lies in the range of `SymplecticGeometry.restrictProdSubtype j hB`.
-/
lemma preimage_subtypeVal_subset_range_restrictProdSubtype :
    ((↑) : B' → N) ⁻¹' K' ⊆ range (restrictProdSubtype j hB) := by
  rw [range_restrictProdSubtype]
  exact fun _ hb ↦ hK'j hb

/-- **The carried cross product restricted to `B`, compared with the inner pair of `N`.** In
the setting of `SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding`, its
instance for the data restricted to `B ⊆ Y` (with `Y := B`, `N := B'`, the open embedding
`SymplecticGeometry.restrictProdSubtype j hB` and empty extra pieces), followed by the map
`Hₙ(B', B' ∖ K') ⟶ Hₙ((N ∖ K') ∪ B', N ∖ K')` induced by the inclusion of `B'`, is the cross
product of the pairs `(X, X ∖ P)` and `(B, B ∖ Q)`, followed by the map into
`Hₙ((X × Y ∖ P × Q) ∪ (X × B), X × Y ∖ P × Q)` induced by the inclusion of `X × B`, by the
inverse of the excision on inner pairs along the inclusion `W ⊆ X × Y`, and by the map of inner
pairs induced by `j`. -/
theorem singularHomologyCrossComplUnionOfIsOpenEmbedding_restrictProdSubtype_comp
    (p q n : ℕ) (h : p + q = n) :
    singularHomologyCrossComplUnionOfIsOpenEmbedding R S
        (hW.preimage (continuous_id.prodMap continuous_subtypeVal)) (restrictProdSubtype j hB)
        (isOpenEmbedding_restrictProdSubtype j hj hB)
        (hPQ.preimage (continuous_id.prodMap continuous_subtypeVal)) (fun _ hz ↦ hPQW hz)
        (restrictProdSubtype_preimage_preimage_subtypeVal j hK' hB)
        (hK'c.preimage continuous_subtypeVal)
        (preimage_subtypeVal_subset_range_restrictProdSubtype j hK'j hB)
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
    (S := (((↑) : Prod.map id ((↑) : B → Y) ⁻¹' W → X × B) ⁻¹'
      (P ×ˢ (((↑) : B → Y) ⁻¹' Q)))ᶜ ∪
        ((↑) : Prod.map id ((↑) : B → Y) ⁻¹' W → X × B) ⁻¹' (Prod.snd ⁻¹' ∅))
    (fun z ↦ mem_union_right _ z.val.snd.property) (fun _ hz ↦ hz.elim id False.elim)
  -- Three identities of maps of pairs, checked pointwise through the evaluation lemmas of the
  -- maps into inner pairs. The closing `rfl`s compare `(x, b)` with `Prod.map id val (x, b)`.
  have h₁ : TopTriple.ofSubsetInnerPairMap
      (subset_union_left (s := (P ×ˢ Q)ᶜ) (t := Prod.snd ⁻¹' B))
      ((TopCat.tensorObjIsoProd X B).hom ≫
        TopCat.ofHom ((ContinuousMap.id X).prodMap (ContinuousMap.subtypeVal B)))
      (fun _ ↦ mem_union_right _ (Subtype.prop _))
      ((show MapsTo (Prod.map id ((↑) : B → Y))
          ((P ×ˢ (((↑) : B → Y) ⁻¹' Q))ᶜ ∪ Prod.snd ⁻¹' ∅) (P ×ˢ Q)ᶜ from
          fun _ hz ↦ hz.elim id False.elim).comp
        (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_union_prod P _ ∅)) =
      TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X B).hom
        (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_union_prod P _ ∅) ≫ ψ :=
    TopPair.hom_ext_of_fst _ <| by
      ext z
      refine Subtype.ext ((TopTriple.ofSubsetInnerPairMap_fst_apply _ _ _ _ _).trans ?_)
      rw [TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst]
      rw [TopCat.comp_app, TopCat.comp_app]
      exact (TopTriple.ofSubsetInnerPairMap_fst_apply _ _ _ _ _).symm
  have h₂ : TopPair.ofSubsetMap
      (TopCat.ofHom (ContinuousMap.subtypeVal (Prod.map id ((↑) : B → Y) ⁻¹' W)))
      (mapsTo_compl_union_of_preimage_eq
        (S := ((↑) : Prod.map id ((↑) : B → Y) ⁻¹' W → X × B) ⁻¹'
          (P ×ˢ (((↑) : B → Y) ⁻¹' Q))) rfl
        (B := ((↑) : Prod.map id ((↑) : B → Y) ⁻¹' W → X × B) ⁻¹' (Prod.snd ⁻¹' ∅))
        rfl) ≫ ψ =
      ρ ≫ TopTriple.innerPair.map (TopTriple.ofSubsetMap _ _
        (TopCat.ofHom (ContinuousMap.subtypeVal W))
        (mapsTo_compl_union_of_preimage_eq (S := ((↑) : W → X × Y) ⁻¹' (P ×ˢ Q)) rfl
          (B := ((↑) : W → X × Y) ⁻¹' (Prod.snd ⁻¹' B)) rfl)
        (mapsTo_compl_of_preimage_subset subset_rfl)) :=
    TopPair.hom_ext_of_fst _ <| by
      ext z
      apply Subtype.ext
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopCat.comp_app]
      -- `erw`: the domain of `ρ` is written in two ways that agree only up to unfolding.
      erw [TopCat.comp_app]
      refine (TopTriple.ofSubsetInnerPairMap_fst_apply _ _ _ _ _).trans ?_
      refine Eq.trans ?_ (TopTriple.innerPair_map_ofSubsetMap_fst_apply _ _ _ _ _ _).symm
      refine Eq.trans ?_ (congrArg _ (TopTriple.ofSubsetInnerPairMap_fst_apply _ _ _ _ _).symm)
      rfl
  -- The map of inner pairs along the inclusion of `W` is the excision isomorphism on inner pairs.
  have h₂' := (singularHomologyInnerPairComplUnionIsoOfIsOpenEmbedding_hom (R ⊗ S)
      (ContinuousMap.subtypeVal W) hW.isOpenEmbedding_subtypeVal
      (S := ((↑) : W → X × Y) ⁻¹' (P ×ˢ Q)) rfl hPQ
      (fun z hz ↦ ⟨⟨z, hPQW hz⟩, ContinuousMap.subtypeVal_apply _ _⟩)
      (B := ((↑) : W → X × Y) ⁻¹' (Prod.snd ⁻¹' B)) rfl n) ▸
    ((TopPair.singularHomologyMap_comp ..).symm.trans
      ((congrArg (TopPair.singularHomologyMap · (R ⊗ S) n) h₂).trans
        (TopPair.singularHomologyMap_comp ..)))
  have h₃ : TopPair.ofSubsetMap (TopCat.ofHom (restrictProdSubtype j hB))
      (mapsTo_compl_union_of_preimage_eq (B := (∅ : Set (Prod.map id ((↑) : B → Y) ⁻¹' W)))
        (B' := (∅ : Set B')) (restrictProdSubtype_preimage_preimage_subtypeVal j hK' hB)
        (by simp only [preimage_empty])) ≫
      TopTriple.ofSubsetInnerPairMap
        (subset_union_left (s := K'ᶜ) (t := B'))
        (TopCat.ofHom (ContinuousMap.subtypeVal B')) (fun b ↦ mem_union_right _ b.property)
        (S := (((↑) : B' → N) ⁻¹' K')ᶜ ∪ ∅) (fun _ hb ↦ hb.elim id False.elim) =
      ρ ≫ TopTriple.innerPair.map (TopTriple.ofSubsetMap _ _ (TopCat.ofHom j)
        (mapsTo_compl_union_of_preimage_eq hK' hB)
        (mapsTo_compl_of_preimage_subset hK'.subset)) :=
    TopPair.hom_ext_of_fst _ <| by
      ext z
      apply Subtype.ext
      rw [TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst, TopCat.comp_app]
      -- `erw`: the domain of `ρ` is written in two ways that agree only up to unfolding.
      erw [TopCat.comp_app]
      refine (TopTriple.ofSubsetInnerPairMap_fst_apply _ _ _ _ _).trans ?_
      refine Eq.trans ?_ (TopTriple.innerPair_map_ofSubsetMap_fst_apply _ _ _ _ _ _).symm
      refine Eq.trans ?_ (congrArg _ (TopTriple.ofSubsetInnerPairMap_fst_apply _ _ _ _ _).symm)
      rfl
  -- Unfold the carried cross product and cancel the cross product of the pairs.
  refine (congrArg (· ≫ _) (singularHomologyCrossComplUnionOfIsOpenEmbedding_def ..)).trans ?_
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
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
