/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
import SymplecticGeometry.Data.Set.Function
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Coincidence

/-!
# Cross ratios of a tree of spheres where the projections coincide in pairs

`SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_crossRatioExtend` computes the cross
ratio `C.crossRatios q` of a quadruple of labels on any component onto which the projections of
the four marks are injective away from one position. This file allows the projections to coincide
in two pairs: on any component `v` onto which no three of the four projections coincide,
`C.crossRatios q` is still `OnePoint.crossRatioExtend` of the projections
(`SymplecticGeometry.StableCurve.TreeCurve.crossRatios_eq_crossRatioExtend_of_forall_ne`).

The proof is that of `SymplecticGeometry.StableCurve.TreeCurve.crossRatioExtend_pointToward_eq`.
Compare `v` with a component `w` onto which the projections are injective away from one position.
For `v ≠ w`, every mark projects onto `v` at the flag point toward `w`, or onto `w` at the flag
point toward `v` (`SymplecticGeometry.StableCurve.TreeCurve.pointToward_eq_flagPoint_or`), and
`OnePoint.crossRatioExtend_eq_of_forall_or_of_forall_ne` compares the two quadruples where no
three points of either coincide.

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
  have hw := (C.exists_injOn_compl_pointToward q).choose_spec
  generalize (C.exists_injOn_compl_pointToward q).choose = w at hw ⊢
  obtain rfl | hwv := eq_or_ne w v
  · rfl
  -- The branches out of `w` towards `v` and out of `v` towards `w`.
  obtain ⟨e, hes, he⟩ := exists_crosses_of_ne hwv
  obtain ⟨f, hfs, hf⟩ := exists_crosses_of_ne hwv.symm
  exact OnePoint.crossRatioExtend_eq_of_forall_or_of_forall_ne
    (fun m ↦ pointToward_eq_flagPoint_or he hes hf hfs (q m))
    (fun _ _ _ ↦ hw.apply_ne_of_apply_eq_of_compl_singleton) hv

end TreeCurve

end SymplecticGeometry.StableCurve

end
