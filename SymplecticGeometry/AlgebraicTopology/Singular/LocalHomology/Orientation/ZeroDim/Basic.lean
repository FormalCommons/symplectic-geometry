/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Basic

/-!
# Zero-dimensional homological orientations given by signs

Tau Ceti's `TauCeti.HomologicalOrientation.ofUnits hE s` is the homological orientation of a
space modelled on a zero-dimensional space whose local orientation at `x` is the sign
`s x = ±1` times the class of the point. A smooth orientation `o` of a zero-dimensional manifold
gives the homological orientation `o.toHomologicalOrientationOfZeroDim`, which is `ofUnits` of the
sign of the tangent orientation of `o` at each point
(`TauCeti.Manifold.Orientation.toHomologicalOrientationOfZeroDim_eq_ofUnits`). When that tangent
orientation is the positive one at every point, every sign is `+1`
(`TauCeti.Manifold.Orientation.toHomologicalOrientationOfZeroDim_eq_ofUnits_one`).

These need no cohomology. The fundamental classes of these orientations are in
`Orientation/ZeroDim/FundamentalClass.lean`, under `AlgebraicTopology/Singular/LocalHomology/`.

## Main results

* `TauCeti.Manifold.Orientation.toHomologicalOrientationOfZeroDim_eq_ofUnits`: the homological
  orientation of a zero-dimensional smooth orientation is given by its signs.
* `TauCeti.Manifold.Orientation.toHomologicalOrientationOfZeroDim_eq_ofUnits_one`: for a smooth
  orientation that is positive at every point, all these signs are `+1`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3.
-/

public section

universe w

open Module
open scoped Manifold

namespace TauCeti.Manifold.Orientation

variable {M E : Type w} {H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I 1 M] [ChartedSpace E M]

open Classical in
/-- The homological orientation of a zero-dimensional smooth orientation `o` is the one given by
the signs of `o`: `+1` at the points where the tangent orientation is the positive one, `-1`
elsewhere. -/
theorem toHomologicalOrientationOfZeroDim_eq_ofUnits (o : Manifold.Orientation I M (Fin 0)) :
    o.toHomologicalOrientationOfZeroDim = HomologicalOrientation.ofUnits o.finrank_eq_zero
      fun x ↦ if o.orientationAt x = positiveOrientation then 1 else -1 := by
  refine HomologicalOrientation.ext fun x ↦ Subtype.ext ?_
  rw [toHomologicalOrientationOfZeroDim_apply, localOrientationOfZeroDim_coe,
    HomologicalOrientation.coe_ofUnits_apply]
  split_ifs <;> simp

/-- The homological orientation of a zero-dimensional smooth orientation `o` whose tangent
orientation is the positive one at every point gives every point the sign `+1`. -/
theorem toHomologicalOrientationOfZeroDim_eq_ofUnits_one (o : Manifold.Orientation I M (Fin 0))
    (ho : ∀ x, o.orientationAt x = positiveOrientation) :
    o.toHomologicalOrientationOfZeroDim = HomologicalOrientation.ofUnits o.finrank_eq_zero 1 := by
  classical
  rw [toHomologicalOrientationOfZeroDim_eq_ofUnits]
  congr 1
  funext x
  simp [ho x]

end TauCeti.Manifold.Orientation

end
