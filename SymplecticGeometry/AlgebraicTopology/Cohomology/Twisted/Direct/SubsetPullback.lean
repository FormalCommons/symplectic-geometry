/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Twisted.Direct.Pullback

/-!
# Restriction of twisted cochains between subsets

Tau Ceti's `TauCeti.LocalCoefficientSystem.subsetCochainComplexPullback` restricts singular
cochains with values in a local system `L` from a subset `B` of a space to a subset `A ⊆ B`. This
file names the cochain complex of a subset with values in the restriction of `L`,
`TauCeti.LocalCoefficientSystem.restrictCochainComplex`, and shows that these restrictions form
a functor of the subset: restriction from a subset to itself is the identity, and two
restrictions compose to one. Both follow from the evaluation lemma
`TauCeti.LocalCoefficientSystem.subsetCochainComplexPullback_eval`.
-/

public section

open CategoryTheory

universe u v w

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v}} (L : LocalCoefficientSystem.{u, v, w} R X)

/-- The singular cochains of a subset `A` of `X`, with values in the restriction of `L` to `A`:
the source and target of `subsetCochainComplexPullback`. -/
noncomputable abbrev restrictCochainComplex (A : Set X) :
    CochainComplex (ModuleCat.{max v w} R) ℕ :=
  ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).obj L).cochainComplex

/-- Restricting cochains from a subset to itself is the identity. -/
@[simp]
lemma subsetCochainComplexPullback_refl (A : Set X) :
    subsetCochainComplexPullback L (subset_refl A) = 𝟙 _ := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [subsetCochainComplexPullback_eval]
  -- The inclusion of `A` into itself sends `σ` to `σ` once `ContinuousMap.inclusion` is unfolded.
  rfl

/-- Restricting cochains from `C` to `B` and then to `A` is restricting them from `C` to `A`. -/
@[reassoc (attr := simp)]
lemma subsetCochainComplexPullback_comp {A B C : Set X} (hAB : A ⊆ B) (hBC : B ⊆ C) :
    subsetCochainComplexPullback L hBC ≫ subsetCochainComplexPullback L hAB =
      subsetCochainComplexPullback L (hAB.trans hBC) := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, subsetCochainComplexPullback_eval,
    subsetCochainComplexPullback_eval, subsetCochainComplexPullback_eval]
  -- The two composed inclusions are the inclusion of `A` into `C` once unfolded.
  rfl

end TauCeti.LocalCoefficientSystem

end
