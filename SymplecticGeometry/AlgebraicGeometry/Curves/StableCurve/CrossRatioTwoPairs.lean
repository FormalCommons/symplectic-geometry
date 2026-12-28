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
    (C.exists_injOn_compl_pointToward q).choose_spec.apply_ne_of_apply_eq_of_compl_singleton) hv

end TreeCurve

end SymplecticGeometry.StableCurve

end
