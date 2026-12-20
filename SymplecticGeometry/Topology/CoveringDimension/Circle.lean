/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Topology.Dimension.Covering
import Mathlib.Geometry.Manifold.Instances.Sphere
import SymplecticGeometry.Geometry.Manifold.CoveringDimension

/-!
# The covering dimension of the circle

The unit circle `Circle` in `ℂ` has covering dimension at most `1`
(`TauCeti.HasCoveringDimensionLE Circle 1`), and so has every space homeomorphic to it.

Mathlib charts `Circle` on `EuclideanSpace ℝ (Fin 1)`, and `Circle` is compact and Hausdorff, so
the bound is the library's compact-manifold bound
`TauCeti.hasCoveringDimensionLE_finrank_of_compactSpace`. Tau Ceti's
`IsHomeomorph.hasCoveringDimensionLE_iff` moves it to spaces homeomorphic to `Circle`.

## Main declarations

* `Circle.hasCoveringDimensionLE_one`: the circle has covering dimension at most `1`.
* `Homeomorph.hasCoveringDimensionLE_one_of_circle`: so has any space homeomorphic to it.

## References

* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, §50
-/

public section

open TauCeti
open scoped Manifold

/-- The unit circle has covering dimension at most `1`. -/
theorem Circle.hasCoveringDimensionLE_one : HasCoveringDimensionLE Circle 1 := by
  simpa using hasCoveringDimensionLE_finrank_of_compactSpace (𝓡 1) (M := Circle)

/-- A space homeomorphic to the unit circle has covering dimension at most `1`. -/
theorem Homeomorph.hasCoveringDimensionLE_one_of_circle {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ Circle) : HasCoveringDimensionLE X 1 :=
  e.isHomeomorph.hasCoveringDimensionLE_iff.2 Circle.hasCoveringDimensionLE_one

end
