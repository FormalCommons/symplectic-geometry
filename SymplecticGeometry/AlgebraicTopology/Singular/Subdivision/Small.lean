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
(`TopCat.mem_smallSingularSubcomplex_iff_exists_mem_range`).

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

end TopCat

end
