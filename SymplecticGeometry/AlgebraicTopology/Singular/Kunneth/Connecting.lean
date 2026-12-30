/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.AlgebraicTopology.Singular.Triple
public import TauCeti.AlgebraicTopology.Singular.IntervalGenerator

/-!
# The connecting morphism on the cross product of two pairs

Let `A ⊆ X` and `B ⊆ Y` be subsets of topological spaces, and write `A × Y` and `X × B` for
their preimages under the projections of `X × Y`. This file shows that the cross product of the
pairs `(X, A)` and `(Y, B)` (`TopCat.singularHomologyCrossRelPair`) meets the connecting morphism
of `(Y, B)` with the Koszul sign: for `a ∈ Hₚ(X, A; R)` and `b ∈ H_q(Y, B; S)`, the connecting
morphism of `(X × Y, A × Y ∪ X × B)`, read in `Hₙ'(A × Y ∪ X × B, A × Y)`, sends `a × b` to
`(-1) ^ p` times the image of the relative cross product `a × δ b ∈ Hₙ'(X × B, A × B)` under the
inclusion of pairs `(X × B, A × B) ⟶ (A × Y ∪ X × B, A × Y)` (`TopPair.prodExcisionFst`). This is
the formula `∂(a × b) = ∂a × b + (-1) ^ p a × ∂b` on chains, whose first term vanishes modulo
`A × Y`.

For `Q ⊆ P ⊆ Y`, the same holds for the connecting morphism of the triple
`(X × Y, A × Y ∪ X × P, A × Y ∪ X × Q)`, with `δ b` the connecting morphism of the triple
`(Y, P, Q)` and the cross product of `(X, A)` and `(P, Q)`. It follows from the case of the pair by
naturality of the connecting morphism of triples along the identity of `X × Y`, and from the
comparison of the two cross products (Tau Ceti's
`TopCat.singularHomologyCrossRel_comp_singularHomologyMap`).

The relative shuffle maps and the shuffle map of the pairs form a morphism from
`C(X, A; R) ⊗ (C(B; S) ⟶ C(Y; S) ⟶ C(Y, B; S))` to the singular chain sequence of the triple
`(X × Y, A × Y ∪ X × B, A × Y)`, so they commute with the connecting morphisms. The connecting
morphism of the tensored sequence is computed by Tau Ceti's
`HomologicalComplex.homologyCross_comp_δ`, and that of the triple is the connecting morphism of
the pair followed by the map to relative homology
(`TauCeti.TopTriple.singularHomologyδOfSubset_eq_comp_singularHomologyπ`).

## Main definitions

* `TopCat.shufflePairShortComplexMap`: the shuffle maps, as a morphism from
  `C(X, A; R) ⊗ (C(B; S) ⟶ C(Y; S) ⟶ C(Y, B; S))` to the singular chain sequence of the triple
  `(X × Y, A × Y ∪ X × B, A × Y)`.
* `TopPair.prodUnionInnerPairMap`: for `Q ⊆ P ⊆ Y`, the inclusion of pairs
  `(X × P, A × P ∪ X × Q) ⟶ (A × Y ∪ X × P, A × Y ∪ X × Q)`.

## Main results

* `TopCat.id_tensorHom_chainComplexMap_shuffleRel`: the relative shuffle maps commute with the
  first maps of these two sequences.
* `TopCat.singularHomologyCrossRelPair_comp_singularHomologyδ_comp_singularHomologyπ`: the
  connecting morphism on the cross product of two pairs, in the second factor.
* `TopCat.singularHomologyCrossRelPair_comp_singularHomologyδOfSubset`: the same for the connecting
  morphism of the triple `(X × Y, A × Y ∪ X × P, A × Y ∪ X × Q)`, for `Q ⊆ P ⊆ Y`.
* `TopCat.singularHomologyδOfSubset_singularHomologyCrossRelPair_pathPairHom`: over a commutative
  ring, the case where the second class is the class of a path `γ` in `H₁(Y, B)`, which gives
  `(-1) ^ p` times the difference of the cross products with the classes of `γ 1` and `γ 0`.

The proof adapts that of `TopCat.singularHomologyCrossRel_comp_singularHomologyδ` (Tau Ceti's main
branch, `TauCeti/AlgebraicTopology/Singular/Kunneth/Relative.lean`, commit `96e3aa29d7`), where the
pair is the first factor, and that of
`TauCeti.homologyCross_comp_homologyMap_cubicalCrossProductRel_comp_cubicalHomologyδ` (Tau Ceti,
`TauCeti/AlgebraicTopology/Singular/Cubical/Kunneth/Relative.lean`), its cubical analogue with the
pair in the second factor.

Two private declarations of Tau Ceti's
`TauCeti/AlgebraicTopology/Singular/Kunneth/Pair.lean` are built again here as public ones,
since private declarations are not visible from this file:
* `TopCat.id_tensorHom_chainComplexMap_shuffleRel` adapts `TopCat.shufflePair_comm₁₂` (section
  `Construction`);
* `TopCat.shufflePairShortComplexMap` adapts `TopCat.shufflePairShortComplexMap` (section
  `QuasiIso`), with the same components.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the relative cross
  product and its boundary formula.
* [C. Weibel, *An Introduction to Homological Algebra*][Weibel1994], Section 3.6.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HomologicalComplex Limits
  AlgebraicTopology

universe w v u

namespace TopPair

variable {X Y : TopCat.{w}} (A : Set X) {P Q : Set Y} (hQP : Q ⊆ P)

/-- The inclusion of pairs `(X × P, A × P ∪ X × Q) ⟶ (A × Y ∪ X × P, A × Y ∪ X × Q)`, for
`Q ⊆ P ⊆ Y`, into the inner pair of the triple `(X × Y, A × Y ∪ X × P, A × Y ∪ X × Q)`; here
`(P, Q)` is the pair of the space `P` and the preimage of `Q`. -/
def prodUnionInnerPairMap :
    ofSubset (CartesianMonoidalCategory.fst X (TopCat.of P) ⁻¹' A ∪
        CartesianMonoidalCategory.snd X (TopCat.of P) ⁻¹' (Subtype.val ⁻¹' Q)) ⟶
      TauCeti.TopTriple.innerPair.obj (TauCeti.TopTriple.ofSubset
        (Set.union_subset_union_right (CartesianMonoidalCategory.fst X Y ⁻¹' A)
          (Set.preimage_mono (f := CartesianMonoidalCategory.snd X Y) hQP))) :=
  TauCeti.TopTriple.ofSubsetInnerPairMap _ (𝟙 X ⊗ₘ ιOfSubset P)
    (fun z ↦ Or.inr (CartesianMonoidalCategory.snd X (TopCat.of P) z).property) (fun _ hz ↦ hz)

lemma prodUnionInnerPairMap_def :
    prodUnionInnerPairMap A hQP =
      TauCeti.TopTriple.ofSubsetInnerPairMap _ (𝟙 X ⊗ₘ ιOfSubset P)
        (fun z ↦ Or.inr (CartesianMonoidalCategory.snd X (TopCat.of P) z).property)
        (fun _ hz ↦ hz) :=
  (rfl)

/-- On ambient spaces, `TopPair.prodUnionInnerPairMap` sends `z ∈ X × P` to its image in
`X × Y`. -/
theorem prodUnionInnerPairMap_fst_apply (z : X ⊗ TopCat.of P) :
    (Hom.fst (prodUnionInnerPairMap A hQP) z).val = (𝟙 X ⊗ₘ ιOfSubset P) z :=
  by
  rw [prodUnionInnerPairMap_def]
  exact TauCeti.TopTriple.ofSubsetInnerPairMap_fst_apply (Y := X ⊗ TopCat.of P) _ _ _ _ z

/-- On subspaces, `TopPair.prodUnionInnerPairMap` sends `z ∈ A × P ∪ X × Q` to its image in
`X × Y`. -/
theorem prodUnionInnerPairMap_snd_apply
    (z : ↥(CartesianMonoidalCategory.fst X (TopCat.of P) ⁻¹' A ∪
      CartesianMonoidalCategory.snd X (TopCat.of P) ⁻¹' (Subtype.val ⁻¹' Q))) :
    ((Hom.snd (prodUnionInnerPairMap A hQP) z).val : X ⊗ Y) = (𝟙 X ⊗ₘ ιOfSubset P) z.val :=
  by
  rw [prodUnionInnerPairMap_def]
  exact TauCeti.TopTriple.ofSubsetInnerPairMap_snd_apply _ _ _ _ z

/-- The inclusion of pairs `(X × P, A × P) ⟶ (A × Y ∪ X × P, A × Y)` (`TopPair.prodExcisionFst`),
followed by the identity of `A × Y ∪ X × P` as a map to `(A × Y ∪ X × P, A × Y ∪ X × Q)`, is the
inclusion `(X × P, A × P) ⟶ (X × P, A × P ∪ X × Q)` followed by
`TopPair.prodUnionInnerPairMap`. -/
@[reassoc]
theorem prodExcisionFst_comp_innerPair_map_ofSubsetMap :
    prodExcisionFst A P ≫ TauCeti.TopTriple.innerPair.map
        (TauCeti.TopTriple.ofSubsetMap Set.subset_union_left
          (Set.union_subset_union_right (CartesianMonoidalCategory.fst X Y ⁻¹' A)
            (Set.preimage_mono (f := CartesianMonoidalCategory.snd X Y) hQP))
          (𝟙 _) (fun _ hz ↦ hz) (fun _ hz ↦ Or.inl hz)) =
      ofSubsetMap (𝟙 _) (fun _ hz ↦ Or.inl hz) ≫ prodUnionInnerPairMap A hQP :=
  ofInclusion_hom_ext fun z ↦ by
    rw [Hom.fst_comp, Hom.fst_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    -- both sides are `(z.1, z.2.val)`: the left one through `TopPair.prodExcisionFst_fst_apply`,
    -- the right one through the tensor product of maps
    exact (TauCeti.TopTriple.innerPair_map_ofSubsetMap_fst_apply _ _ _ _ _ _).trans
      ((congrArg Subtype.val (prodExcisionFst_fst_apply A P z)).trans
        ((congrArg (𝟙 X ⊗ₘ ιOfSubset P)
          (ofSubsetMap_fst_apply (𝟙 _) (fun _ hz ↦ Or.inl hz) z)).symm.trans
          (prodUnionInnerPairMap_fst_apply A hQP _).symm))

end TopPair

namespace TopCat

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  (X Y : TopCat.{w}) (A : Set X) (B : Set Y) (R S : C)

/-- The relative shuffle map of `(X, A)` and `B`, followed by the inclusion of pairs
`(X × B, A × B) ⟶ (A × Y ∪ X × B, A × Y)`, and the relative shuffle map of `(X, A)` and `Y`
commute with the maps `C(X, A; R) ⊗ C(B; S) ⟶ C(X, A; R) ⊗ C(Y; S)` and
`C(A × Y ∪ X × B, A × Y) ⟶ C(X × Y, A × Y)`. -/
theorem id_tensorHom_chainComplexMap_shuffleRel :
    (𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
        SSet.chainComplexMap (toSSet.map (TopPair.ιOfSubset B)) S) ≫
        shuffleRel X Y A R S =
      shuffleRel X (TopPair.ofSubset B).snd A R S ≫
        TopPair.singularChainComplexMap (TopPair.prodExcisionFst A B) (R ⊗ S) ≫
          TopPair.singularChainComplexMap
            (TauCeti.TopTriple.innerToTotal.app (TopPair.prodUnionTripleFst A B)) (R ⊗ S) := by
  have : Epi (TopPair.singularChainComplexπOfSubset R A ⊗ₘ
      𝟙 ((toSSet.obj (TopPair.ofSubset B).snd).chainComplex S)) :=
    (shortExact_tensorRightShortComplex_singularChainComplexShortComplex X
      (TopPair.ofSubset B).snd A R S).epi_g
  refine (cancel_epi (TopPair.singularChainComplexπOfSubset R A ⊗ₘ
      𝟙 ((toSSet.obj (TopPair.ofSubset B).snd).chainComplex S))).1 ?_
  have hfst : TopPair.Hom.fst (TopPair.prodExcisionFst A B ≫
        TauCeti.TopTriple.innerToTotal.app (TopPair.prodUnionTripleFst A B)) =
      𝟙 X ⊗ₘ TopPair.ιOfSubset B := by
    rw [TopPair.Hom.fst_comp, TopPair.prodExcisionFst_fst, TauCeti.TopTriple.innerToTotal_app_fst]
    -- both maps send `(x, y)` to `(x, y)`, read in `X × Y`
    ext; rfl
  have hs := shuffle_naturality (𝟙 X) (TopPair.ιOfSubset B) R S
  simp only [CategoryTheory.Functor.map_id] at hs
  -- the naturality of the quotient maps along the map of pairs, with their sources written as the
  -- chains of `X × B` and `X × Y`
  have hπ : SSet.chainComplexMap (toSSet.map (𝟙 X ⊗ₘ TopPair.ιOfSubset B)) (R ⊗ S) ≫
        TopPair.singularChainComplexπOfSubset (R ⊗ S) (fst X Y ⁻¹' A) =
      TopPair.singularChainComplexπOfSubset (R ⊗ S) (fst X (TopPair.ofSubset B).snd ⁻¹' A) ≫
        TopPair.singularChainComplexMap (TopPair.prodExcisionFst A B) (R ⊗ S) ≫
          TopPair.singularChainComplexMap
            (TauCeti.TopTriple.innerToTotal.app (TopPair.prodUnionTripleFst A B)) (R ⊗ S) := by
    have h := TopPair.singularChainComplexπ_pair_naturality (TopPair.prodExcisionFst A B ≫
      TauCeti.TopTriple.innerToTotal.app (TopPair.prodUnionTripleFst A B)) (R ⊗ S)
    rw [hfst, TopPair.singularChainComplexMap_comp] at h
    exact h
  -- Both sides are the shuffle map of `X` and `B`, followed by the map induced by `X × B ⟶ X × Y`
  -- and the projection to the relative chains of `(X × Y, A × Y)`.
  rw [singularChainComplexπ_tensorHom_id_comp_id_tensorHom_chainComplexMap_assoc,
    singularChainComplexπOfSubset_tensorHom_id_shuffleRel, reassoc_of% hs, hπ]
  -- `exact`, not `rw`: the relative chains of `(X × Y, A × Y)` are written as those of the total
  -- pair of the triple on the right and as those of `TopPair.ofSubset` on the left, which agree
  -- only up to unfolding
  exact (singularChainComplexπOfSubset_tensorHom_id_shuffleRel_assoc X _ A R S _).symm

/-- `id_tensorHom_chainComplexMap_shuffleRel` followed by a further morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
theorem id_tensorHom_chainComplexMap_shuffleRel_assoc {Z : _} (g' : _ ⟶ Z) :
    (𝟙 ((TopPair.ofSubset A).singularChainComplex R) ⊗ₘ
        SSet.chainComplexMap (toSSet.map (TopPair.ιOfSubset B)) S) ≫
        shuffleRel X Y A R S ≫ g' =
      shuffleRel X (TopPair.ofSubset B).snd A R S ≫
        TopPair.singularChainComplexMap (TopPair.prodExcisionFst A B) (R ⊗ S) ≫
          TopPair.singularChainComplexMap
            (TauCeti.TopTriple.innerToTotal.app (TopPair.prodUnionTripleFst A B)) (R ⊗ S) ≫
              g' :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (id_tensorHom_chainComplexMap_shuffleRel ..) g').trans <|
      (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
      Category.assoc _ _ _

/-- The shuffle maps, as a morphism of short complexes of chain complexes. Its source is
`C(X, A; R)` tensored on the left with the sequence `C(B; S) ⟶ C(Y; S) ⟶ C(Y, B; S)` of `(Y, B)`,
and its target is the sequence
`C(A × Y ∪ X × B, A × Y) ⟶ C(X × Y, A × Y) ⟶ C(X × Y, A × Y ∪ X × B)` of the triple
`(X × Y, A × Y ∪ X × B, A × Y)`, with coefficients in `R ⊗ S`. Its first component is the relative
shuffle map of `(X, A)` and `B` composed with `TopPair.prodExcisionFst`, its second the relative
shuffle map of `(X, A)` and `Y`, and its third `TopCat.shufflePair`. -/
def shufflePairShortComplexMap :
    tensorLeftShortComplex ((TopPair.ofSubset A).singularChainComplex R)
        ((TopPair.ofSubset B).singularChainComplexShortComplex S) ⟶
      TauCeti.TopTriple.singularChainComplexShortComplexOfSubset (R ⊗ S)
        (Set.subset_union_left : fst X Y ⁻¹' A ⊆ fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) where
  τ₁ := shuffleRel X (TopPair.ofSubset B).snd A R S ≫
    TopPair.singularChainComplexMap (TopPair.prodExcisionFst A B) (R ⊗ S)
  τ₂ := shuffleRel X Y A R S
  τ₃ := shufflePair X Y A B R S
  comm₁₂ := ((id_tensorHom_chainComplexMap_shuffleRel X Y A B R S).trans
    (Category.assoc _ _ _).symm).symm
  comm₂₃ := ((id_tensorHom_singularChainComplexπ_shufflePair X Y A B R S).trans
    (congrArg (fun f ↦ shuffleRel X Y A R S ≫ TopPair.singularChainComplexMap f (R ⊗ S))
      (TauCeti.TopTriple.totalToOuter_app_ofSubset _).symm)).symm

-- Stated in the type of the right side: the left side's type agrees with it only after
-- unfolding `tensorLeftShortComplex` and the short complex of the triple, and `simp` needs the
-- two to agree reducibly to close the goal. The same holds for `shufflePairShortComplexMap_τ₂`.
@[simp]
theorem shufflePairShortComplexMap_τ₁ :
    Eq (α := (TopPair.ofSubset A).singularChainComplex R ⊗
        (TopCat.toSSet.obj (TopPair.ofSubset B).snd).chainComplex S ⟶
        (TauCeti.TopTriple.innerPair.obj (TopPair.prodUnionTripleFst A B)).singularChainComplex
          (R ⊗ S))
      (shufflePairShortComplexMap X Y A B R S).τ₁
      (shuffleRel X (TopPair.ofSubset B).snd A R S ≫
        TopPair.singularChainComplexMap (TopPair.prodExcisionFst A B) (R ⊗ S)) := (rfl)

@[simp]
theorem shufflePairShortComplexMap_τ₂ :
    Eq (α := (TopPair.ofSubset A).singularChainComplex R ⊗ (TopCat.toSSet.obj Y).chainComplex S ⟶
        (TopPair.ofSubset (fst X Y ⁻¹' A)).singularChainComplex (R ⊗ S))
      (shufflePairShortComplexMap X Y A B R S).τ₂ (shuffleRel X Y A R S) := (rfl)

@[simp]
theorem shufflePairShortComplexMap_τ₃ :
    (shufflePairShortComplexMap X Y A B R S).τ₃ = shufflePair X Y A B R S := (rfl)

variable (p q n : ℕ) (h : p + q = n)
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((TopPair.ofSubset A).singularChainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((TopPair.ofSubset B).singularChainComplex S).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((TopPair.ofSubset B).singularChainComplex S).X ((ComplexShape.down ℕ).prev q)))]

/-- **The connecting morphism on the cross product of two pairs, in the second factor.** For
`a ∈ Hₚ(X, A; R)` and `b ∈ H_q(Y, B; S)` with `q' + 1 = q`, the connecting morphism of the pair
`(X × Y, A × Y ∪ X × B)`, followed by the map `Hₙ'(A × Y ∪ X × B) ⟶ Hₙ'(A × Y ∪ X × B, A × Y)`,
sends the cross product `a × b` of the pairs to `(-1) ^ p` times the image of the relative cross
product `a × δ b ∈ Hₙ'(X × B, A × B)` under the inclusion of pairs
`(X × B, A × B) ⟶ (A × Y ∪ X × B, A × Y)`, where `δ b ∈ H_q'(B; S)` is the connecting morphism
of `(Y, B)`. -/
theorem singularHomologyCrossRelPair_comp_singularHomologyδ_comp_singularHomologyπ {q' n' : ℕ}
    (hq : q' + 1 = q) (h' : p + q' = n')
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj (TopPair.ofSubset B).snd).chainComplex S).cycles q'))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj (TopPair.ofSubset B).snd).chainComplex S).X
        ((ComplexShape.down ℕ).prev q')))]
    [(tensorLeft (((TopPair.ofSubset A).singularChainComplex R).cycles p)).PreservesEpimorphisms] :
    singularHomologyCrossRelPair X Y A B R S p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyδ (R ⊗ S) n n'
          (by omega) ≫
          (TauCeti.TopTriple.innerPair.obj (TopPair.prodUnionTripleFst A B)).singularHomologyπ
            (R ⊗ S) n' =
      ((-1 : ℤ) ^ p) • (((TopPair.ofSubset A).singularHomology R p ◁
          (TopPair.ofSubset B).singularHomologyδ S q q' hq) ≫
        singularHomologyCrossRel X (TopPair.ofSubset B).snd A R S p q' n' h' ≫
          TopPair.singularHomologyMap (TopPair.prodExcisionFst A B) (R ⊗ S) n') := by
  have hS := (TopPair.ofSubset B).shortExact_singularChainComplexShortComplex S
  have hKS := shortExact_tensorLeftShortComplex_singularChainComplexShortComplex X Y A B R S
  have hT := TauCeti.TopTriple.shortExact_singularChainComplexShortComplexOfSubset (R ⊗ S)
    (Set.subset_union_left : fst X Y ⁻¹' A ⊆ fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)
  have hrel : (ComplexShape.down ℕ).Rel q q' := by simp [hq]
  have hδ := HomologySequence.δ_naturality (shufflePairShortComplexMap X Y A B R S) hKS hT n n'
    (by simp; omega)
  -- the instances on the first term of the short exact sequence of `(Y, B)`, which instance
  -- search does not identify with those on the singular chain complex of `B`
  have : PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset B).singularChainComplexShortComplex S).X₁.cycles q')) :=
    ‹PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj (TopPair.ofSubset B).snd).chainComplex S).cycles q'))›
  have : PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset B).singularChainComplexShortComplex S).X₁.X
        ((ComplexShape.down ℕ).prev q'))) :=
    ‹PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj (TopPair.ofSubset B).snd).chainComplex S).X
        ((ComplexShape.down ℕ).prev q')))›
  have hc := homologyCross_comp_δ ((TopPair.ofSubset A).singularChainComplex R) hS hKS hrel h h'
  simp only [shufflePairShortComplexMap_τ₃] at hδ
  have e₀ : (homologyCross ((TopPair.ofSubset A).singularChainComplex R)
        ((toSSet.obj (TopPair.ofSubset B).snd).chainComplex S) p q' n' h' ≫
          homologyMap (shuffleRel X (TopPair.ofSubset B).snd A R S ≫
            TopPair.singularChainComplexMap (TopPair.prodExcisionFst A B) (R ⊗ S)) n') =
      singularHomologyCrossRel X (TopPair.ofSubset B).snd A R S p q' n' h' ≫
        TopPair.singularHomologyMap (TopPair.prodExcisionFst A B) (R ⊗ S) n' := by
    -- `singularHomologyCrossRel` writes the homology of `B` as `singularHomologyFunctor`, which is
    -- that of its singular chains only up to unfolding
    dsimp only [TauCeti.singularHomologyFunctor_obj_obj_eq_toSSet_homology]
    rw [homologyMap_comp, singularHomologyCrossRel_def, Category.assoc]
  -- `e₀`, with the chains of `B` written as the first term of the short complex of `(Y, B)` and the
  -- first component of `shufflePairShortComplexMap` kept, as in the image of `hc`; the two
  -- statements differ only in how these terms are written
  have e : (homologyCross ((TopPair.ofSubset A).singularChainComplex R)
        ((TopPair.ofSubset B).singularChainComplexShortComplex S).X₁ p q' n' h' ≫
          homologyMap (shufflePairShortComplexMap X Y A B R S).τ₁ n') =
      singularHomologyCrossRel X (TopPair.ofSubset B).snd A R S p q' n' h' ≫
        TopPair.singularHomologyMap (TopPair.prodExcisionFst A B) (R ⊗ S) n' :=
    e₀
  rw [← TauCeti.TopTriple.singularHomologyδOfSubset_eq_comp_singularHomologyπ (R ⊗ S)
      (Set.subset_union_left : fst X Y ⁻¹' A ⊆ fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B),
    TauCeti.TopTriple.singularHomologyδOfSubset_def, singularHomologyCrossRelPair_def,
    Category.assoc, ← hδ, ← Category.assoc, hc, Preadditive.zsmul_comp, ComplexShape.ε_down_ℕ,
    Category.assoc, e]
  push_cast
  unfold TopPair.singularHomologyδ
  rw [SSetPair.homologyδ]
  -- the short exact sequence `hS` of `TopPair.ofSubset B` is the one of its underlying `SSetPair`,
  -- `(toSSetPair.obj (TopPair.ofSubset B)).shortExact_chainComplexShortComplex`, only by the
  -- definitions of `TopPair.singularChainComplexShortComplex` and its exactness lemma
  rfl

/-- `singularHomologyCrossRelPair_comp_singularHomologyδ_comp_singularHomologyπ` followed by a
further morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
theorem singularHomologyCrossRelPair_comp_singularHomologyδ_comp_singularHomologyπ_assoc {q' n' : ℕ}
    (hq : q' + 1 = q) (h' : p + q' = n')
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj (TopPair.ofSubset B).snd).chainComplex S).cycles q'))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj (TopPair.ofSubset B).snd).chainComplex S).X
        ((ComplexShape.down ℕ).prev q')))]
    [(tensorLeft (((TopPair.ofSubset A).singularChainComplex R).cycles p)).PreservesEpimorphisms]
    {Z : _} (g' : _ ⟶ Z) :
    singularHomologyCrossRelPair X Y A B R S p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyδ (R ⊗ S) n n'
          (by omega) ≫
          (TauCeti.TopTriple.innerPair.obj (TopPair.prodUnionTripleFst A B)).singularHomologyπ
            (R ⊗ S) n' ≫ g' =
      ((-1 : ℤ) ^ p) • ((TopPair.ofSubset A).singularHomology R p ◁
          (TopPair.ofSubset B).singularHomologyδ S q q' hq) ≫
        singularHomologyCrossRel X (TopPair.ofSubset B).snd A R S p q' n' h' ≫
          TopPair.singularHomologyMap (TopPair.prodExcisionFst A B) (R ⊗ S) n' ≫ g' := by
  refine (((Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <| Category.assoc _ _ _).symm.trans <|
    eq_whisker (singularHomologyCrossRelPair_comp_singularHomologyδ_comp_singularHomologyπ
      (hq := hq) (h' := h') ..) g').trans ?_
  rw [Linear.smul_comp]
  exact congrArg (_ • ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))

section Triple

variable {X Y A} {P Q : Set Y} (hQP : Q ⊆ P)

variable
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((TopPair.ofSubset P).singularChainComplex S).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((TopPair.ofSubset P).singularChainComplex S).X ((ComplexShape.down ℕ).prev q)))]

/-- **The connecting morphism of a triple on the cross product of two pairs, in the second
factor.** Let `A ⊆ X` and `Q ⊆ P ⊆ Y`, and read `(P, Q)` as the pair of the space `P` and the
preimage of `Q`. For `a ∈ Hₚ(X, A; R)` and `b ∈ H_q(Y, P; S)` with `q' + 1 = q`, the connecting
morphism of the triple `(X × Y, A × Y ∪ X × P, A × Y ∪ X × Q)` sends the cross product `a × b` of
the pairs to `(-1) ^ p` times the image of the cross product `a × δ b ∈ Hₙ'(X × P, A × P ∪ X × Q)`
of the pairs `(X, A)` and `(P, Q)` under the inclusion of pairs
`(X × P, A × P ∪ X × Q) ⟶ (A × Y ∪ X × P, A × Y ∪ X × Q)` (`TopPair.prodUnionInnerPairMap`), where
`δ b ∈ H_q'(P, Q; S)` is the connecting morphism of the triple `(Y, P, Q)`. -/
@[reassoc]
theorem singularHomologyCrossRelPair_comp_singularHomologyδOfSubset {q' n' : ℕ}
    (hq : q' + 1 = q) (h' : p + q' = n')
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj (TopPair.ofSubset P).snd).chainComplex S).cycles q'))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj (TopPair.ofSubset P).snd).chainComplex S).X
        ((ComplexShape.down ℕ).prev q')))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset (X := TopCat.of P) (Subtype.val ⁻¹' Q)).singularChainComplex
        S).cycles q'))]
    [PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((TopPair.ofSubset (X := TopCat.of P) (Subtype.val ⁻¹' Q)).singularChainComplex
        S).X ((ComplexShape.down ℕ).prev q')))]
    [(tensorLeft (((TopPair.ofSubset A).singularChainComplex R).cycles p)).PreservesEpimorphisms] :
    singularHomologyCrossRelPair X Y A P R S p q n h ≫
        TauCeti.TopTriple.singularHomologyδOfSubset (R ⊗ S)
          (Set.union_subset_union_right (fst X Y ⁻¹' A) (Set.preimage_mono (f := snd X Y) hQP))
          n n' (by omega) =
      ((-1 : ℤ) ^ p) • (((TopPair.ofSubset A).singularHomology R p ◁
          (TauCeti.TopTriple.singularHomologyδOfSubset S hQP q q' hq ≫
            TopPair.singularHomologyMap (TopPair.ofSubsetPreimageValIso hQP).inv S q')) ≫
        singularHomologyCrossRelPair X (TopCat.of P) A (Subtype.val ⁻¹' Q) R S p q' n' h' ≫
          TopPair.singularHomologyMap (TopPair.prodUnionInnerPairMap A hQP) (R ⊗ S) n') := by
  have hUV : fst X Y ⁻¹' A ∪ snd X Y ⁻¹' Q ⊆ fst X Y ⁻¹' A ∪ snd X Y ⁻¹' P :=
    Set.union_subset_union_right (fst X Y ⁻¹' A) (Set.preimage_mono (f := snd X Y) hQP)
  -- the connecting morphism of the triple `(X × Y, A × Y ∪ X × P, A × Y ∪ X × Q)` is that of
  -- `(X × Y, A × Y ∪ X × P, A × Y)` followed by the identity of `A × Y ∪ X × P`
  have hφ := TauCeti.TopTriple.singularHomologyδOfSubset_naturality (R ⊗ S)
    (Set.subset_union_left : fst X Y ⁻¹' A ⊆ fst X Y ⁻¹' A ∪ snd X Y ⁻¹' P) hUV (𝟙 _)
    (fun _ hz ↦ hz) (fun _ hz ↦ Or.inl hz) n n' (by omega)
  have hid : TopPair.ofSubsetMap (𝟙 (X ⊗ Y)) (fun _ hz ↦ hz : Set.MapsTo (𝟙 (X ⊗ Y))
      (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' P) (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' P)) = 𝟙 _ :=
    TopPair.ofSubsetMap_id _
  rw [hid, TopPair.singularHomologyMap_id, Category.id_comp] at hφ
  -- the case of the pair `(Y, P)`
  have key := singularHomologyCrossRelPair_comp_singularHomologyδ_comp_singularHomologyπ X Y A P
    R S p q n h hq h'
  rw [← TauCeti.TopTriple.singularHomologyδOfSubset_eq_comp_singularHomologyπ] at key
  rw [← hφ, ← Category.assoc, key, Preadditive.zsmul_comp,
    TauCeti.TopTriple.singularHomologyδOfSubset_comp_singularHomologyMap_ofSubsetPreimageValIso_inv]
  congr 1
  -- the instances on the chains of `P`, written as those of `TopCat.of P`
  have : PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj (TopCat.of P)).chainComplex S).cycles q')) :=
    ‹PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj (TopPair.ofSubset P).snd).chainComplex S).cycles q'))›
  have : PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj (TopCat.of P)).chainComplex S).X
        ((ComplexShape.down ℕ).prev q'))) :=
    ‹PreservesColimitsOfShape WalkingParallelPair
      (tensorRight (((toSSet.obj (TopPair.ofSubset P).snd).chainComplex S).X
        ((ComplexShape.down ℕ).prev q')))›
  -- the cross product of pairs after `Hₙ'(P) ⟶ Hₙ'(P, Q)` is the relative cross product followed
  -- by the map of pairs `(X × P, A × P) ⟶ (X × P, A × P ∪ X × Q)`
  have hcross : (((TopPair.ofSubset A).singularHomology R p ◁
      (TopPair.ofSubset (X := TopCat.of P) (Subtype.val ⁻¹' Q)).singularHomologyπ S q') ≫
        singularHomologyCrossRelPair X (TopCat.of P) A (Subtype.val ⁻¹' Q) R S p q' n' h') ≫
          TopPair.singularHomologyMap (TopPair.prodUnionInnerPairMap A hQP) (R ⊗ S) n' =
      singularHomologyCrossRel X (TopCat.of P) A R S p q' n' h' ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _) fun _ hz ↦ Or.inl hz) (R ⊗ S) n' ≫
          TopPair.singularHomologyMap (TopPair.prodUnionInnerPairMap A hQP) (R ⊗ S) n' := by
    rw [← id_tensorHom, singularHomologyCrossRelPair_def,
      ← singularHomologyCrossRel_comp_singularHomologyMap]
    exact Category.assoc _ _ _
  rw [← TopPair.singularHomologyMap_comp, ← TopPair.prodExcisionFst_comp_innerPair_map_ofSubsetMap,
    TopPair.singularHomologyMap_comp] at hcross
  -- Term mode, not `rw`: the space `P` is written as `TopCat.of P` in `hcross` and as the subspace
  -- of the pair `TopPair.ofSubset P` in the goal, which agree only up to unfolding.
  exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (hcross.symm.trans (Category.assoc _ _ _)))).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_comp _ _ _).symm))

end Triple

end TopCat

namespace TopCat

open unitInterval

variable {k : Type w} [CommRing k] (X Y : TopCat.{w}) (A : Set X) (B : Set Y)
  (R S : ModuleCat.{w} k)

/-- **The connecting morphism on the cross product with a path class.** Over a commutative ring
`k`, let `γ` be a path of `Y` with endpoints in `B` and `[γ] ∈ H₁(Y, B; S)` the image of `s ∈ S`
under the class of the interval (`TauCeti.cubeRelClass`) and `TauCeti.pathPairHom γ`. For
`a ∈ Hₚ(X, A; R)`, the connecting morphism of the triple `(X × Y, A × Y ∪ X × B, A × Y)` sends
the cross product `a × [γ]` of the pairs to `(-1) ^ p` times the image of
`a × [γ 1] - a × [γ 0] ∈ Hₚ(X × B, A × B)` under the inclusion of pairs
`(X × B, A × B) ⟶ (A × Y ∪ X × B, A × Y)` (`TopPair.prodExcisionFst`), where `[γ t] ∈ H₀(B; S)`
is the class of the point `γ t` with coefficient `s`. -/
theorem singularHomologyδOfSubset_singularHomologyCrossRelPair_pathPairHom (p : ℕ)
    (γ : C(I, Y)) (h₀ : γ 0 ∈ B) (h₁ : γ 1 ∈ B)
    (a : ((TopPair.ofSubset A).singularHomology R p : ModuleCat.{w} k)) (s : S) :
    TauCeti.TopTriple.singularHomologyδOfSubset (R ⊗ S)
        (Set.subset_union_left : fst X Y ⁻¹' A ⊆ fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B) (p + 1) p rfl
      (singularHomologyCrossRelPair X Y A B R S p 1 (p + 1) rfl
        (a ⊗ₜ TopPair.singularHomologyMap (TauCeti.pathPairHom γ h₀ h₁) S 1
          (TauCeti.cubeRelClass S s))) =
      (-1 : ℤ) ^ p •
        (TopPair.singularHomologyMap (TopPair.prodExcisionFst A B) (R ⊗ S) p
            (singularHomologyCrossRel X (TopPair.ofSubset B).snd A R S p 0 p (add_zero p)
              (a ⊗ₜ TauCeti.singularHomology₀Section S (X := TopCat.of B) ⟨γ 1, h₁⟩ s)) -
          TopPair.singularHomologyMap (TopPair.prodExcisionFst A B) (R ⊗ S) p
            (singularHomologyCrossRel X (TopPair.ofSubset B).snd A R S p 0 p (add_zero p)
              (a ⊗ₜ TauCeti.singularHomology₀Section S (X := TopCat.of B) ⟨γ 0, h₀⟩ s))) := by
  have := Functor.preservesEpimorphisms_of_isLeftAdjoint
    (tensorLeft (((TopPair.ofSubset A).singularChainComplex R).cycles p))
  -- Morphisms of `ModuleCat k` act on elements additively in the morphism. The sum and the
  -- multiple below come from the preadditive structure of a general category, so `simp` does not
  -- rewrite them with these lemmas.
  have hsmul {M M' : ModuleCat.{w} k} (F : M ⟶ M') (n : ℤ) (v : M) : (n • F) v = n • F v :=
    LinearMap.congr_fun (ModuleCat.hom_zsmul n F) v
  have hsub {M M' : ModuleCat.{w} k} (F G : M ⟶ M') (v : M) : (F - G) v = F v - G v :=
    LinearMap.congr_fun (ModuleCat.hom_sub F G) v
  -- `δ [γ] = [γ 1] - [γ 0]`
  have hb := ConcreteCategory.congr_hom
    (TauCeti.cubeRelClass_singularHomologyMap_pathPairHom_singularHomologyδ S γ h₀ h₁) s
  simp only [ConcreteCategory.comp_apply] at hb
  replace hb := hb.trans (hsub _ _ s)
  have hδ := ConcreteCategory.congr_hom
    (singularHomologyCrossRelPair_comp_singularHomologyδ_comp_singularHomologyπ X Y A B R S p 1
      (p + 1) rfl (q' := 0) (n' := p) rfl rfl)
    (a ⊗ₜ TopPair.singularHomologyMap (TauCeti.pathPairHom γ h₀ h₁) S 1
      (TauCeti.cubeRelClass S s))
  rw [← TauCeti.TopTriple.singularHomologyδOfSubset_eq_comp_singularHomologyπ, hsmul] at hδ
  simp only [ConcreteCategory.comp_apply, ModuleCat.MonoidalCategory.whiskerLeft_apply, hb,
    TensorProduct.tmul_sub, map_sub] at hδ
  exact hδ

end TopCat
