/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree.CrossRatios
import SymplecticGeometry.Data.Set.Function

/-!
# Cross ratios of a tree of spheres where the projections coincide in pairs

`SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_crossRatioExtend` computes the cross
ratio `C.crossRatios q` of a quadruple of labels on any component onto which the projections of
the four marks are injective away from one position. This file allows the projections to coincide
in two pairs: on any component `v` onto which no three of the four projections coincide,
`C.crossRatios q` is still `OnePoint.crossRatioExtend` of the projections
(`SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_crossRatioExtend_of_forall_ne`).

The component on which `C.crossRatios q` is defined has projections that are injective away
from one position, so no three of them coincide, and
`SymplecticGeometry.StableCurve.TreeCurve.crossRatioExtend_pointToward_eq` compares the extended
cross ratios of the projections onto the two components.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_crossRatioExtend_of_forall_ne`: the
  cross ratios of a tree of spheres on a component onto which no three projections of the marks
  coincide.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_zero_of_pointToward_eq`: the cross
  ratio is `0` when, on some component, the marks of `q 1` and `q 2` project to one point and
  those of `q 0` and `q 3` elsewhere.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Set

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} {C : TreeCurve L}

/-- **The cross ratios of a tree of spheres on a component with two coinciding pairs.** On a
component `v` onto which no three of the projections of the marks of `q 0`, …, `q 3` coincide,
`C.crossRatios q` is the extended cross ratio of these projections. Unlike
`crossRatios_eq_crossRatioExtend`, the projections may coincide in two pairs. -/
theorem crossRatios_eq_crossRatioExtend_of_forall_ne {q : Fin 4 ↪ L} {v : C.V}
    (hv : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      C.pointToward v (q a) = C.pointToward v (q b) →
        C.pointToward v (q b) ≠ C.pointToward v (q c)) :
    C.crossRatios q = OnePoint.crossRatioExtend fun m ↦ C.pointToward v (q m) := by
  rw [crossRatios_def]
  exact crossRatioExtend_pointToward_eq (fun _ _ _ ↦
    (injOn_compl_pointToward_median_init q).apply_ne_of_apply_eq_of_compl_singleton) hv

/-- **The cross ratio is `0` where the middle two marks meet and the outer two do not.** If on
some component `v` the marks of `q 1` and `q 2` project to one point, and those of `q 0` and `q 3`
project elsewhere, then `C.crossRatios q = 0`. -/
theorem crossRatios_eq_zero_of_pointToward_eq {q : Fin 4 ↪ L} {v : C.V}
    (h12 : C.pointToward v (q 1) = C.pointToward v (q 2))
    (h02 : C.pointToward v (q 0) ≠ C.pointToward v (q 2))
    (h32 : C.pointToward v (q 3) ≠ C.pointToward v (q 2)) :
    C.crossRatios q = ((0 : ℂ) : OnePoint ℂ) := by
  -- No three of the four projections coincide.
  have h3 : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
      C.pointToward v (q a) = C.pointToward v (q b) →
        C.pointToward v (q b) ≠ C.pointToward v (q c) := by
    intro a b c hab hac hbc hxab
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [eq_comm]
  rw [crossRatios_eq_crossRatioExtend_of_forall_ne h3,
    OnePoint.crossRatioExtend_eq_crossRatioOfPair_of_forall_ne (i := 1) (j := 2) (by decide) h12
      h3, OnePoint.crossRatioOfPair_one_two]

end TreeCurve

end SymplecticGeometry.StableCurve

end
