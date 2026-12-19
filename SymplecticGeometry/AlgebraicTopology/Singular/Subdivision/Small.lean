/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Subdivision.Small.Chains
import TauCeti.AlgebraicTopology.Singular.Subspace

/-!
# Small singular simplices as images of simplices of the members

For a family `U` of subsets of a space `X`, Tau Ceti's `TopCat.smallSingularSubcomplex` consists
of the singular simplices whose image lies in some `U i`. This file shows that these are exactly
the images of singular simplices of the subspaces `U i` under their inclusions into `X`
(`TopCat.mem_smallSingularSubcomplex_iff_exists_mem_range`), and in particular that the image of a
singular simplex of a subset of some `U i` is small
(`TopCat.toSSet_map_subtypeVal_app_mem_smallSingularSubcomplex`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Proposition 2.21.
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
      (X.smallSingularSubcomplex U).obj n := by
  refine (mem_smallSingularSubcomplex_iff X U _).2 ⟨i, Set.Subset.trans ?_ h⟩
  rw [← mem_range_toSSet_subtypeVal_iff, Subfunctor.range_obj]
  exact ⟨τ, rfl⟩

end TopCat

end
