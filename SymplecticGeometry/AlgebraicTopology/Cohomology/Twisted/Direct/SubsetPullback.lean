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
restrictions compose to one. It also shows that these restrictions commute with the coefficient
maps of a morphism of local systems. All three follow from the evaluation lemma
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

/-- Restricting cochains from `B` to `A ⊆ B` is pulling them back along the inclusion of `A` into
`B`, followed by the coefficient map that identifies the pullback of `L|B` to `A` with `L|A`. -/
lemma subsetCochainComplexPullback_eq {A B : Set X} (h : A ⊆ B) :
    subsetCochainComplexPullback L h =
      cochainComplexPullback (TopCat.ofHom (ContinuousMap.inclusion h)) _ ≫
        cochainComplexCoefficientMap
          ((pullbackCompIso (TopCat.ofHom (ContinuousMap.inclusion h)).hom
            (TopCat.ofHom (ContinuousMap.subtypeVal B)).hom).inv.app L) := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  -- The composite is applied to `c` one map at a time, as `cochainComplexCoefficientMap_eval`
  -- expects; `rw` cannot split it, since the two restrictions of `L` to `A` only agree up to
  -- unfolding.
  refine (subsetCochainComplexPullback_eval L h n c σ).trans (Eq.symm ?_)
  refine (cochainComplexCoefficientMap_eval _ n _ σ).trans ?_
  rw [pullbackCompIso_inv_app_app]
  exact cochainComplexPullback_eval _ _ n c σ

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

variable {L} in
/-- Restriction of cochains from `B` to `A ⊆ B` is natural in the local coefficient system: it
commutes with the coefficient maps of the restrictions of `η` to `B` and to `A`. -/
@[reassoc]
lemma subsetCochainComplexPullback_coefficient_naturality
    {K : LocalCoefficientSystem.{u, v, w} R X} (η : L ⟶ K) {A B : Set X} (h : A ⊆ B) :
    cochainComplexCoefficientMap
          ((pullback (X := TopCat.of ↥B) (ContinuousMap.subtypeVal B)).map η) ≫
        subsetCochainComplexPullback K h =
      subsetCochainComplexPullback L h ≫ cochainComplexCoefficientMap
        ((pullback (X := TopCat.of ↥A) (ContinuousMap.subtypeVal A)).map η) := by
  ext n c : 3
  refine cochainComplex_ext _ fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, subsetCochainComplexPullback_eval,
    HomologicalComplex.comp_f, ModuleCat.comp_apply, cochainComplexCoefficientMap_eval,
    cochainComplexCoefficientMap_eval, subsetCochainComplexPullback_eval, pullback_map_app,
    pullback_map_app]
  -- The initial vertex of the image of `σ` in `B` is the image of the initial vertex of `σ`.
  rfl

end TauCeti.LocalCoefficientSystem

end
