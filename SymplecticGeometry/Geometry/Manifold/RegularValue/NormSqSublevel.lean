/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.RegularValue.NormSq
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic

/-!
# The closed ball as a regular sublevel of the squared norm

In a real inner product space `E` of dimension `n + 1`, every `c > 0` is a regular value of
`x ↦ ‖x‖ ^ 2` (`TauCeti.isRegularValue_norm_sq`), so the closed ball `{x | ‖x‖ ^ 2 ≤ c}` of
radius `√c` carries Tau Ceti's half-space atlas of a regular sublevel.

* `SymplecticGeometry.normSqSublevelChartedSpace`: that atlas,
  `TauCeti.scalarRegularSublevelChartedSpace` for the squared norm;
* `SymplecticGeometry.isManifold_normSqSublevel`: with it, the closed ball is a `C^m` manifold
  with boundary for every `m ≥ 1`.

## Implementation notes

Tau Ceti states both declarations, in its namespace and with the same proofs, in its example
module `TauCeti.Geometry.Manifold.RegularValue.Scalar.Examples.Sphere`, which illustrates its API
and which library files do not import. The definitions here follow those of that module. They sit
in the namespace `SymplecticGeometry`, not `TauCeti`, so that a file may import both modules: the
same full name declared in two imported modules is an error.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 5.47 (regular sublevel sets are regular domains).
-/

public section

open Module
open scoped ContDiff Manifold

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {c : ℝ} (hc : 0 < c) (hn : finrank ℝ E = n + 1)

/-- The half-space atlas `TauCeti.scalarRegularSublevelChartedSpace` of the closed ball
`{x | ‖x‖ ^ 2 ≤ c}` of radius `√c`, the sublevel of the regular value `c` of the squared norm,
modelled on the half-space of dimension `n + 1`. -/
noncomputable abbrev normSqSublevelChartedSpace :
    ChartedSpace (EuclideanHalfSpace (n + 1)) {x : E | ‖x‖ ^ 2 ≤ c} :=
  scalarRegularSublevelChartedSpace (contDiff_norm_sq ℝ).contMDiff
    (isRegularValue_norm_sq hc.ne') hn

/-- The closed ball `{x | ‖x‖ ^ 2 ≤ c}` is a `C^m` manifold with boundary for its atlas
`SymplecticGeometry.normSqSublevelChartedSpace`, for every `m ≥ 1`. -/
theorem isManifold_normSqSublevel {m : ℕ∞ω} (hm : 1 ≤ m) :
    letI := normSqSublevelChartedSpace hc hn
    IsManifold (𝓡∂ (n + 1)) m {x : E | ‖x‖ ^ 2 ≤ c} :=
  isManifold_scalarRegularSublevel (isRegularValue_norm_sq hc.ne') hn hm
    (contDiff_norm_sq ℝ).contMDiff

end SymplecticGeometry

end
