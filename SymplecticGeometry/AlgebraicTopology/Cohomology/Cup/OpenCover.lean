/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import SymplecticGeometry.AlgebraicTopology.Cohomology.EvenIntegralCohomology

/-!
# Products of classes vanishing on the sets of an open cover

Let `X = U ∪ V` with `U` and `V` open. If a class `a` restricts to zero on `U` and a class `b`
restricts to zero on `V`, then `a * b = 0` in the even integral cohomology ring
(`TopCat.evenIntegralCohomology_mul_eq_zero_of_union_eq_univ`). Each graded piece of the product
is a cup product, which vanishes by Tau Ceti's `TopCat.singularCup_eq_zero_of_union_eq_univ`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), §3.2 (the relative cup product
  `Hᵏ(X, A) × Hˡ(X, B) → Hᵏ⁺ˡ(X, A ∪ B)` for open `A` and `B`).
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace TopCat

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

/-- **The product of classes vanishing on an open cover vanishes**, in the even integral
cohomology ring: if `X = U ∪ V` with `U` and `V` open, `a` restricts to zero on `U` and `b`
restricts to zero on `V`, then `a * b = 0`. -/
theorem evenIntegralCohomology_mul_eq_zero_of_union_eq_univ {X : TopCat.{0}} {U V : Set X}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) {a b : X.EvenIntegralCohomology}
    (ha : evenIntegralCohomologyMap (ofHom (ContinuousMap.subtypeVal U)) a = 0)
    (hb : evenIntegralCohomologyMap (ofHom (ContinuousMap.subtypeVal V)) b = 0) :
    a * b = 0 := by
  classical
  rw [← DirectSum.sum_support_of a, ← DirectSum.sum_support_of b, Finset.sum_mul_sum]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
  have ha' := congrArg (· i) ha
  have hb' := congrArg (· j) hb
  simp only [evenIntegralCohomologyMap_apply, DirectSum.zero_apply] at ha' hb'
  rw [evenIntegralCohomologyOf_mul, integralCup_def,
    singularCup_eq_zero_of_union_eq_univ ℤ _ _ hU hV hUV _ ha' hb', map_zero]

end TopCat

end
