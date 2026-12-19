/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains
import TauCeti.AlgebraicTopology.Singular.Subspace
import TauCeti.Topology.Category.TopCat.Subspace

/-!
# Small singular simplices as images of simplices of the members

For a family `U` of subsets of a space `X`, Tau Ceti's `TopCat.smallSingularSubcomplex` consists
of the singular simplices whose image lies in some `U i`. This file shows that these are exactly
the images of singular simplices of the subspaces `U i` under their inclusions into `X`
(`TopCat.mem_smallSingularSubcomplex_iff_exists_mem_range`), and in particular that the image of a
singular simplex of a subset of some `U i` is small
(`TopCat.toSSet_map_subtypeVal_app_mem_smallSingularSubcomplex`).

It also records two facts about singular simplices of nested subsets `A ⊆ B` of `X`: pushing a
simplex of `A` into `B` and then into `X` is pushing it into `X`
(`TopCat.toSSet_map_subtypeVal_app_toSSet_map_inclusion_app`, from Tau Ceti's
`TopCat.ofHom_inclusion_comp_ofHom_subtypeVal`), and a simplex of `X` that comes from `A` comes
from `B` (`TopCat.exists_toSSet_map_subtypeVal_app_eq_of_subset`, from Tau Ceti's
`TopCat.mem_range_toSSet_subtypeVal_iff`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Proposition 2.21.
-/

public section

open CategoryTheory

universe u

namespace TopCat

variable (X : TopCat.{u}) {ι : Type*}

/-- A singular simplex is small for a family `U` exactly when it is the image of a singular simplex
of some member `U i`. -/
lemma mem_smallSingularSubcomplex_iff_exists_mem_range (U : ι → Set X)
    {n : SimplexCategoryᵒᵖ} (σ : (toSSet.obj X).obj n) :
    σ ∈ (X.smallSingularSubcomplex U).obj n ↔
      ∃ i, σ ∈ Set.range ((toSSet.map (ofHom (ContinuousMap.subtypeVal (U i)))).app n) := by
  rw [mem_smallSingularSubcomplex_iff]
  refine exists_congr fun i ↦ ?_
  rw [← mem_range_toSSet_subtypeVal_iff, Subfunctor.range_obj]

/-- The image in `X` of a singular simplex of a subset `S` of a member `U i` is `U`-small. -/
lemma toSSet_map_subtypeVal_app_mem_smallSingularSubcomplex (U : ι → Set X) {S : Set X} {i : ι}
    (h : S ⊆ U i) {n : SimplexCategoryᵒᵖ} (τ : (toSSet.obj (of S)).obj n) :
    (toSSet.map (ofHom (ContinuousMap.subtypeVal S))).app n τ ∈
      (X.smallSingularSubcomplex U).obj n :=
  toSmallSingularSubcomplex_app_coe U h τ ▸ ((toSmallSingularSubcomplex U h).app n τ).property

section Subset

variable {X} {A B : Set X} {n : SimplexCategoryᵒᵖ}

/-- Pushing a singular simplex of `A` into `B ⊇ A` and then into `X` is pushing it into `X`. -/
lemma toSSet_map_subtypeVal_app_toSSet_map_inclusion_app (h : A ⊆ B)
    (τ : (toSSet.obj (of A)).obj n) :
    (toSSet.map (ofHom (ContinuousMap.subtypeVal B))).app n
        ((toSSet.map (ofHom (ContinuousMap.inclusion h))).app n τ) =
      (toSSet.map (ofHom (ContinuousMap.subtypeVal A))).app n τ := by
  rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← Functor.map_comp,
    ofHom_inclusion_comp_ofHom_subtypeVal]

/-- A singular simplex of `X` that comes from a subset `A` also comes from every `B ⊇ A`. -/
lemma exists_toSSet_map_subtypeVal_app_eq_of_subset (h : A ⊆ B) {σ : (toSSet.obj X).obj n}
    (hA : ∃ τ, (toSSet.map (ofHom (ContinuousMap.subtypeVal A))).app n τ = σ) :
    ∃ τ, (toSSet.map (ofHom (ContinuousMap.subtypeVal B))).app n τ = σ := by
  have hA' := (mem_range_toSSet_subtypeVal_iff A n σ).1 (by rw [Subfunctor.range_obj]; exact hA)
  have hB := (mem_range_toSSet_subtypeVal_iff B n σ).2 (hA'.trans h)
  rwa [Subfunctor.range_obj] at hB

end Subset

end TopCat

end
