/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ReducedRelative

/-!
# The reduced connecting morphism of a subspace pair

For a subset `S` of a space `X`, the reduced connecting morphism `Hₖ₊₁(X, S) ⟶ H̃ₖ(S)` of the pair
`TopPair.ofSubset S`, followed by the inclusion of reduced into ordinary homology and by the map
in homology of a continuous map `g : S ⟶ Y`, is the connecting morphism of the pair followed by
the map of `g` (`TopPair.reducedSingularHomologyδ_ofSubset_comp_ι_comp_map`).

This is Tau Ceti's `TopPair.reducedSingularHomologyδ_comp_ι` at the pair `TopPair.ofSubset S`.
There the subspace of the pair is `TopCat.of S` only after unfolding `TopPair.ofSubset`, so
Tau Ceti's lemma does not rewrite a composite in which the subspace is written `TopCat.of S`,
as it is in the source of a map out of `S`. The statement here writes it that way.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (the long exact
  sequence of a pair, in reduced homology).
-/

public section

open CategoryTheory Limits TauCeti

universe w v u

namespace TopPair

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)

/-- For a subset `S` of a space `X` and a continuous map `g : S ⟶ Y`, the reduced connecting
morphism of the pair `(X, S)`, followed by the inclusion of reduced into ordinary homology of `S`
and by the map that `g` induces in homology, is the connecting morphism of the pair followed by
the map that `g` induces. -/
@[reassoc]
lemma reducedSingularHomologyδ_ofSubset_comp_ι_comp_map {X Y : TopCat.{w}} (S : Set X) (k : ℕ)
    (g : TopCat.of S ⟶ Y) :
    (ofSubset S).reducedSingularHomologyδ R k ≫ (reducedSingularHomologyι R k).app (TopCat.of S) ≫
        ((AlgebraicTopology.singularHomologyFunctor A k).obj R).map g =
      (ofSubset S).singularHomologyδ R (k + 1) k ≫ SSet.homologyMap (TopCat.toSSet.map g) R k :=
  reducedSingularHomologyδ_comp_ι_assoc _ _ _ _

end TopPair

end
