/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Basic
public import TauCeti.Geometry.Manifold.Orientation.Euclidean
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.FundamentalClass

/-!
# The standard homological orientation of `ℝᵐ`

Tau Ceti turns a smooth orientation of a manifold of dimension `n + 1` into a homological
orientation (`TauCeti.Manifold.Orientation.toHomologicalOrientation`), and does the same in
dimension zero by a separate construction
(`TauCeti.Manifold.Orientation.toHomologicalOrientationOfZeroDim`). Applied to the standard
orientation `TauCeti.Manifold.Orientation.euclideanSpace m` of `ℝᵐ = EuclideanSpace ℝ (Fin m)`,
the two give one homological orientation of `ℝᵐ` for every `m : ℕ`, defined here by cases on
`m`. It serves as the orientation of the target of local degrees of maps into `ℝᵐ` whose
dimension `m` is a variable that may be zero.

## Main declarations

* `TauCeti.HomologicalOrientation.euclideanSpace`: the homological orientation of `ℝᵐ` from its
  standard orientation, for every `m`.
* `TauCeti.HomologicalOrientation.euclideanSpace_succ`,
  `TauCeti.HomologicalOrientation.euclideanSpace_zero`: what it is in positive dimension and in
  dimension zero.
* `TauCeti.HomologicalOrientation.euclideanSpace_zero_eq_ofUnits`: in dimension zero it is the
  positive point class at the one point of `ℝ⁰`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local
  orientations).
-/

public section

noncomputable section

open Module

namespace TauCeti.HomologicalOrientation

/-- The **standard homological orientation of `ℝᵐ`**: the homological orientation of
`EuclideanSpace ℝ (Fin m)` given by its standard orientation
`TauCeti.Manifold.Orientation.euclideanSpace m`, through
`TauCeti.Manifold.Orientation.toHomologicalOrientation` when `m` is positive and through
`TauCeti.Manifold.Orientation.toHomologicalOrientationOfZeroDim` when `m = 0`. -/
def euclideanSpace :
    (m : ℕ) → HomologicalOrientation (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin m)) m
  | 0 => (Manifold.Orientation.euclideanSpace 0).toHomologicalOrientationOfZeroDim
  | n + 1 =>
    (Manifold.Orientation.euclideanSpace (n + 1)).toHomologicalOrientation
      finrank_euclideanSpace_fin

/-- In positive dimension, the standard homological orientation of `ℝⁿ⁺¹` is the one of the
standard smooth orientation. -/
theorem euclideanSpace_succ (n : ℕ) :
    euclideanSpace (n + 1) =
      (Manifold.Orientation.euclideanSpace (n + 1)).toHomologicalOrientation
        finrank_euclideanSpace_fin :=
  (rfl)

/-- In dimension zero, the standard homological orientation of `ℝ⁰` is the one of the standard
smooth orientation. -/
theorem euclideanSpace_zero :
    euclideanSpace 0 = (Manifold.Orientation.euclideanSpace 0).toHomologicalOrientationOfZeroDim :=
  (rfl)

/-- In dimension zero, the standard homological orientation of `ℝ⁰` is the point class with the
sign `+1`. -/
theorem euclideanSpace_zero_eq_ofUnits :
    euclideanSpace 0 = ofUnits finrank_euclideanSpace_fin 1 := by
  rw [euclideanSpace_zero, Manifold.Orientation.toHomologicalOrientationOfZeroDim_eq_ofUnits]
  congr 1
  funext x
  rw [Pi.one_apply, ite_eq_left]
  rw [Manifold.Orientation.orientationAt_euclideanSpace, Basis.orientation_isEmpty]
  -- The two sides are `positiveOrientation` for the module structures of `ℝ⁰` and of its
  -- tangent space at `x`, a type synonym of `ℝ⁰` whose instances are those of `ℝ⁰`.
  rfl

end TauCeti.HomologicalOrientation

end
