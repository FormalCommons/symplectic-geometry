/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.MayerVietoris.Relative
public import TauCeti.AlgebraicTopology.Singular.AlexanderWhitney.RelativeCup

/-!
# The relative Alexander–Whitney diagonal through the small-chain quotient

For subsets `U` and `V` of a space `X`, Tau Ceti's `TopCat.relativeAlexanderWhitneyDiagonal`
is the descent of the Alexander–Whitney diagonal of `X` to its chains relative to the singular
simplices lying in `U` or in `V`. This file restates the equation that characterizes it,
`TopCat.chainComplexπ_relativeAlexanderWhitneyDiagonal`, with the quotient maps written as
`TopCat.smallSingularSubcomplexπ` and `TopPair.singularChainComplexπOfSubset`, whose sources are
the chains of `X`, so that it rewrites in composites with chain maps into the chains of `X`.

It also states the compatibility of the relative diagonal with the map from the relative chains of
`(X, U)` to the chains relative to the small chains, and its compatibility with changes of
the chain coefficients.

## Main results

* `TopCat.smallSingularSubcomplexπ_relativeAlexanderWhitneyDiagonal`: the relative
  Alexander–Whitney diagonal after the quotient map to the chains relative to the small chains is
  the Alexander–Whitney diagonal of `X` followed by the tensor product of the quotient maps to the
  chains of `(X, U)` and of `(X, V)`.
* `TopCat.chainComplexMap_toSmallSingularSubcomplexPair_relativeAlexanderWhitneyDiagonal`:
  the relative Alexander–Whitney diagonal after the map from the chains of `(X, U)` to the chains
  relative to the small chains is the Alexander–Whitney diagonal of `(X, U)` followed by the
  quotient map onto the chains of `(X, V)` on the second factor.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1, Proposition 2.21, the
  chains subordinate to a cover.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits

universe w v u

namespace TopCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts in
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts in
/-- `TopCat.chainComplexπ_relativeAlexanderWhitneyDiagonal`, with the quotient maps written as
`TopCat.smallSingularSubcomplexπ` and `TopPair.singularChainComplexπOfSubset`, whose sources are
the chains of `X`. -/
@[reassoc]
theorem smallSingularSubcomplexπ_relativeAlexanderWhitneyDiagonal [MonoidalCategory C]
    [MonoidalPreadditive C] {X : TopCat.{w}} (U V : Set X) {R S T : C} (u : T ⟶ R ⊗ S) :
    smallSingularSubcomplexπ ![U, V] T ≫ relativeAlexanderWhitneyDiagonal U V u =
      X.alexanderWhitneyDiagonal u ≫
        (TopPair.singularChainComplexπOfSubset R U ⊗ₘ TopPair.singularChainComplexπOfSubset S V) :=
  chainComplexπ_relativeAlexanderWhitneyDiagonal U V u

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts in
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts in
/-- The relative Alexander–Whitney diagonal after the map from the relative chains of `(X, U)` to
the chains relative to the small chains is the Alexander–Whitney diagonal of `(X, U)` followed by
the quotient map onto the chains of `(X, V)` on the second factor. -/
@[reassoc]
theorem chainComplexMap_toSmallSingularSubcomplexPair_relativeAlexanderWhitneyDiagonal
    {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] {X : TopCat.{w}} (U V : Set X) {R S T : C} (u : T ⟶ R ⊗ S) :
    SSetPair.chainComplexMap
        (toSmallSingularSubcomplexPair U V (A := U) (i := 0) subset_rfl) T ≫
        relativeAlexanderWhitneyDiagonal U V u =
      (TopPair.ofSubset U).alexanderWhitneyDiagonal u ≫
        HomologicalComplex.tensorHom (𝟙 _) (TopPair.singularChainComplexπOfSubset S V) := by
  -- Tau Ceti's `TopCat.singularChainComplexπ_toSmallSingularSubcomplexPair`, restated through
  -- the abbreviations `TopPair.singularChainComplexπOfSubset` and
  -- `TopCat.smallSingularSubcomplexπ`: the middle object of its composite is written
  -- differently, so `rw` does not find it as stated.
  have hπ : TopPair.singularChainComplexπOfSubset T U ≫
      SSetPair.chainComplexMap (toSmallSingularSubcomplexPair U V (A := U) (i := 0) subset_rfl) T =
        smallSingularSubcomplexπ ![U, V] T :=
    singularChainComplexπ_toSmallSingularSubcomplexPair U V (R := T) (A := U) (i := 0) subset_rfl
  rw [← cancel_epi (TopPair.singularChainComplexπOfSubset T U), reassoc_of% hπ,
    smallSingularSubcomplexπ_relativeAlexanderWhitneyDiagonal]
  refine Eq.trans ?_ (TopPair.singularChainComplexπ_alexanderWhitneyDiagonal_assoc
    (TopPair.ofSubset U) u _).symm
  have hπ := HomologicalComplex.mapBifunctorMap_comp (curriedTensor C) (ComplexShape.down ℕ)
    (TopPair.singularChainComplexπOfSubset R U) (𝟙 _) (𝟙 _)
    (TopPair.singularChainComplexπOfSubset S V)
  rw [Category.comp_id, Category.id_comp] at hπ
  -- The whiskering on the right is `HomologicalComplex.tensorHom f (𝟙 _)` by definition.
  exact (congrArg (X.alexanderWhitneyDiagonal u ≫ ·) hπ).trans (Category.assoc _ _ _).symm

end TopCat

end
