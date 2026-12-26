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

This is the chart-free part of a product of local classes carried into a chart of a product, as
in [Pardon2016], Definition A.6.2 and Section 4.1.

## Main definitions

* `SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding`: the cross product of
  pairs carried along an open embedding of an open set of `X × Y`.

## Main results

* `SymplecticGeometry.singularHomologyCrossComplUnionOfIsOpenEmbedding_comp_ofSubsetMap_id`: its
  reading in local homology at the points of `P × (Q ∖ B)`.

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

end SymplecticGeometry

end
