/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative

/-!
# The Kronecker pairing of relative cross products

Let `A ⊆ X` and `B ⊆ Y` be open, and write `A × Y` and `X × B` for their preimages under the
projections of `X × Y`. The relative cohomology cross product
`TauCeti.singularRelativeCross : Hᵖ(X, A) × H^q(Y, B) ⟶ Hⁿ(X × Y, A × Y ∪ X × B)` and the homology
cross product of the pairs
`TopCat.singularHomologyCrossRelPair : Hₚ(X, A) ⊗ H_q(Y, B) ⟶ Hₙ(X × Y, A × Y ∪ X × B)` pair as
the absolute ones do, with no sign:

`⟨a × b, x × y⟩ = μ (⟨a, x⟩ ⊗ ⟨b, y⟩)`

(`TopCat.singularHomologyCrossRelPair_comp_singularKronecker_singularRelativeCross`).

The relative cross product is defined through the chains `C(X × Y; A × Y + X × B)` of `X × Y`
relative to its singular simplices lying in `A × Y` or in `X × B`, on which it is represented by
the relative Alexander–Whitney diagonal. The shuffle map of the pairs factors through these small
chains, and the composite of the shuffle and Alexander–Whitney maps on
`C(X, A; R) ⊗ C(Y, B; S)` is chain homotopic to the identity
(`TopCat.shuffleAlexanderWhitneyPairHomotopy`, in
`SymplecticGeometry/AlgebraicTopology/Singular/Kunneth/RelativePair.lean`). Pulled back along the
shuffle map, the relative cross product is therefore the cross product of cochains on
`C(X, A; R) ⊗ C(Y, B; S)` (`TopCat.homologyMap_shufflePair_singularRelativeCross`), and the
algebraic identity `ChainComplex.homologyCross_comp_kronecker_cup` applies.

## Main results

* `TopCat.singularHomologyCrossRelPair_comp_singularKronecker_singularRelativeCross`: the
  Kronecker pairing of the relative cross products.
* `TopCat.homologyMap_shufflePair_singularRelativeCross`: the relative cross product pulled
  back along the shuffle map of the pairs.

The proof of the Kronecker pairing adapts that of
`TopCat.singularHomologyCross_comp_singularKronecker_singularCross` and
`TauCeti.singularEilenbergZilberCohomologyIso_hom_singularCross` (Tau Ceti,
`TauCeti/AlgebraicTopology/Cohomology/Cross/Product.lean`) from absolute to relative chains.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.2, the relative cross
  product and the Kronecker pairing of cross products, and Section 3.B, the cross product in
  homology.
* [S. Eilenberg and J. A. Zilber, *On products of complexes*][EilenbergZilber1953],
  Amer. J. Math. 75 (1953).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HomologicalComplex Limits
  AlgebraicTopology

universe w v u

namespace TopCat

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]

variable [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]

section Kronecker

variable (X Y : TopCat.{w}) {A : Set X} {B : Set Y} {R S : C} {k : Type*} [CommRing k]
  [Linear k C] [MonoidalLinear k C] {M N P : C} (μ : M ⊗ N ⟶ P) (hA : IsOpen A) (hB : IsOpen B)

/-- Pulled back along the shuffle map of the pairs, the relative cross product is the cross product
of the cochain complexes `Hom(C(X, A; R), M)` and `Hom(C(Y, B; S), N)`: the cup product along the
identity of `C(X, A; R) ⊗ C(Y, B; S)`. -/
theorem homologyMap_shufflePair_singularRelativeCross (p q n : ℕ) (h : p + q = n)
    (a : (TopPair.ofSubset A).singularCohomology R k M p)
    (b : (TopPair.ofSubset B).singularCohomology S k N q) :
    homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k P).map
        (shufflePair X Y A B R S).op) n (TauCeti.singularRelativeCross k X Y hA hB μ p q n h a b) =
      TauCeti.ChainComplex.cup k (𝟙 ((TopPair.ofSubset A).singularChainComplex R ⊗
        (TopPair.ofSubset B).singularChainComplex S)) μ p q n h a b := by
  have hid : ∀ x : ((TopPair.ofSubset A).singularChainComplex R ⊗
      (TopPair.ofSubset B).singularChainComplex S).linearYonedaObj k P |>.homology n,
      homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k P).map
        (𝟙 ((TopPair.ofSubset A).singularChainComplex R ⊗
          (TopPair.ofSubset B).singularChainComplex S)).op) n x = x := fun x ↦
    ConcreteCategory.congr_hom (ChainComplex.homologyMap_linearYonedaFunctor_map_id k P _ n) x
  -- The shuffle map of the pairs factors through the small chains, on which the relative cross
  -- product is the cup product along the relative Alexander–Whitney diagonal.
  rw [← shuffleSmallPair_comp_smallSingularSubcomplexPairToUnion]
  refine (TauCeti.ChainComplex.homologyMap_linearYonedaFunctor_map_comp_apply _ _ n _).trans ?_
  rw [TauCeti.singularRelativeCross_apply]
  refine (congrArg (homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor k P).map
      (shuffleSmallPair X Y A B R S).op) n)
    (homologyMap_cochainComplexMap_singularRelativeCup k (𝟙 (R ⊗ S)) μ (fst X Y ⁻¹' A)
      (snd X Y ⁻¹' B) (TopCat.quasiIso_cochainComplexMap_smallSingularSubcomplexPairToUnion _ k _
        _ _ (isOpen_subtypeVal_preimage_preimage_fst_union hA)
        (isOpen_subtypeVal_preimage_preimage_snd_union hB)) p q n h _ _)).trans ?_
  refine (TauCeti.ChainComplex.cup_precomp _ μ _ p q n h _ _).symm.trans ?_
  refine (TauCeti.ChainComplex.cup_naturality (shuffleAlexanderWhitneyPair X Y A B R S) μ _
    (𝟙 _) (TopPair.singularChainComplexMap
      (TopPair.ofSubsetMap (fst X Y) (Set.mapsTo_preimage _ _)) R)
    (TopPair.singularChainComplexMap
      (TopPair.ofSubsetMap (snd X Y) (Set.mapsTo_preimage _ _)) S)
    ((Category.id_comp _).trans <|
      (shuffleAlexanderWhitneyPair_def X Y A B R S).trans (Category.assoc _ _ _).symm)
    p q n h a b).trans ?_
  -- The resulting diagonal of `C(X, A; R) ⊗ C(Y, B; S)` is homotopic to the identity.
  exact (hid _).trans (TauCeti.ChainComplex.cup_eq_of_homotopy _ μ
    (shuffleAlexanderWhitneyPairHomotopy X Y A B R S) p q n h a b)

variable (p q : ℕ)
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((TopPair.ofSubset A).singularChainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((TopPair.ofSubset B).singularChainComplex S).cycles q))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((TopPair.ofSubset B).singularChainComplex S).X ((ComplexShape.down ℕ).prev q)))]

/-- **The Kronecker pairing of relative cross products**, `⟨a × b, x × y⟩ = μ (⟨a, x⟩ ⊗ ⟨b, y⟩)`:
for open `A ⊆ X` and `B ⊆ Y`, the evaluation of the relative cohomology cross product
`a × b ∈ Hⁿ(X × Y, A × Y ∪ X × B; R ⊗ S, P)` on the image of the homology cross product
`Hₚ(X, A; R) ⊗ H_q(Y, B; S) ⟶ Hₙ(X × Y, A × Y ∪ X × B; R ⊗ S)` of the pairs is the tensor product
of the evaluations of `a` and `b`, followed by the coefficient pairing `μ`. -/
@[elementwise]
theorem singularHomologyCrossRelPair_comp_singularKronecker_singularRelativeCross (n : ℕ)
    (h : p + q = n) (a : (TopPair.ofSubset A).singularCohomology R k M p)
    (b : (TopPair.ofSubset B).singularCohomology S k N q) :
    singularHomologyCrossRelPair X Y A B R S p q n h ≫
        (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularKronecker k n
          (TauCeti.singularRelativeCross k X Y hA hB μ p q n h a b) =
      ((TopPair.ofSubset A).singularKronecker k p a ⊗ₘ
        (TopPair.ofSubset B).singularKronecker k q b) ≫ μ := by
  rw [singularHomologyCrossRelPair_def, TopPair.singularKronecker_def,
    TopPair.singularKronecker_def, TopPair.singularKronecker_def, Category.assoc,
    ← TauCeti.ChainComplex.kronecker_naturality]
  refine (congrArg (_ ≫ TauCeti.ChainComplex.kronecker k _ P n ·)
    (homologyMap_shufflePair_singularRelativeCross X Y μ hA hB p q n h a b)).trans ?_
  exact ChainComplex.homologyCross_comp_kronecker_cup _ _ μ p q n h a b

end Kronecker

end TopCat
