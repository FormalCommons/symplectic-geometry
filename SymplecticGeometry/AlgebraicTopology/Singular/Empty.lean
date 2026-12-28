/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Empty

/-!
# The pair of a space and its empty subset

For a space `X`, the relative singular homology `Hₙ(X, ∅)` of the pair `TopPair.ofSubset ∅` is
the singular homology `Hₙ(X)`, through Tau Ceti's quotient map `TopPair.singularHomologyπ`, which
is an isomorphism when the subspace of the pair is empty. This file moves vanishing statements
across that isomorphism.

## Main results

* `TopPair.isZero_singularHomology_ofSubset_empty`: if `Hₙ(X)` vanishes, so does `Hₙ(X, ∅)`.

The instances `TopPair.isEmpty_ofSubset_empty_snd` and `TopPair.isEmpty_ofSubset_empty_snd_of`
say that the subspace of `TopPair.ofSubset ∅` is empty; the second is for a space written as
`TopCat.of α`, which instance search does not match with the first.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (relative
  homology groups).
-/

public section

open CategoryTheory Limits AlgebraicTopology

universe w v u

namespace TopPair

/-- The subspace of the pair `(X, ∅)` given by the empty subset of `X` is empty. -/
instance isEmpty_ofSubset_empty_snd (X : TopCat.{w}) : IsEmpty (ofSubset (∅ : Set X)).snd :=
  inferInstanceAs (IsEmpty (∅ : Set X))

/-- The subspace of the pair `(X, ∅)` given by the empty subset of `X` is empty, for the bundled
space `TopCat.of X` of a topological space `X`. -/
instance isEmpty_ofSubset_empty_snd_of (X : Type w) [TopologicalSpace X] :
    IsEmpty (ofSubset (∅ : Set (TopCat.of X))).snd :=
  isEmpty_ofSubset_empty_snd _

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] (R : C)

/-- If the singular homology `Hₙ(X; R)` of a space vanishes, so does the relative singular
homology `Hₙ(X, ∅; R)` of the pair of `X` and its empty subset. -/
theorem isZero_singularHomology_ofSubset_empty {X : TopCat.{w}} {n : ℕ}
    (h : IsZero (((AlgebraicTopology.singularHomologyFunctor C n).obj R).obj X)) :
    IsZero ((ofSubset (∅ : Set X)).singularHomology R n) :=
  h.of_iso (asIso ((ofSubset (∅ : Set X)).singularHomologyπ R n)).symm

end TopPair

end
