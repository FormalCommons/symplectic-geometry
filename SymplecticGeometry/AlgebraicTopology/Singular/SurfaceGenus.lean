/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.AlgebraicTopology.Singular.BettiNumber
import TauCeti.AlgebraicTopology.Singular.Sphere

/-!
# The genus of surfaces

Facts about Tau Ceti's `TauCeti.surfaceGenus`, half the rank of the first rational singular
homology, rounded down. The file has the name of Tau Ceti's file on the same subject, so that the
two can merge.

## Main results

* `TauCeti.surfaceGenus_sphere_of_finrank_eq_three`: the unit sphere of a real normed space of
  dimension `3` has genus `0`, since its first rational homology vanishes (Tau Ceti's
  `ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ`).
* `TauCeti.surfaceGenus_sphere`: the case of `S²` in `EuclideanSpace ℝ (Fin 3)`.
* `ContinuousMap.HomotopyEquiv.surfaceGenus_eq`: homotopy equivalent spaces have the same genus,
  by Tau Ceti's `ContinuousMap.HomotopyEquiv.bettiNumber_eq`.
* `TauCeti.surfaceGenus_onePoint_complex`: the Riemann sphere `OnePoint ℂ` has genus `0`.

For a closed connected homologically oriented surface, `χ(M) = 2 - 2 · surfaceGenus M` is Tau
Ceti's `TauCeti.HomologicalOrientation.eulerChar_eq_two_sub_two_mul_genus` together with
`TauCeti.HomologicalOrientation.genus_eq_surfaceGenus`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1, Corollary 2.14.
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
-/

public section

namespace TauCeti

/-- **The 2-sphere has genus `0`.** The unit sphere of a real normed space `E` of dimension `3`
has genus `0`, since its first rational homology vanishes. -/
@[simp]
theorem surfaceGenus_sphere_of_finrank_eq_three {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (hE : Module.finrank ℝ E = 3) :
    surfaceGenus (Metric.sphere (0 : E) 1) = 0 := by
  rw [surfaceGenus_def, ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ
    (ModuleCat.of ℚ ℚ) (d := 2) hE 1]
  simp

/-- The unit sphere `S²` of `ℝ³ = EuclideanSpace ℝ (Fin 3)` has genus `0`, since its first
rational homology vanishes. -/
theorem surfaceGenus_sphere :
    surfaceGenus (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 0 :=
  surfaceGenus_sphere_of_finrank_eq_three finrank_euclideanSpace_fin

/-- **The genus is a homotopy invariant**: homotopy equivalent spaces have the same genus, since
their first rational Betti numbers agree (`ContinuousMap.HomotopyEquiv.bettiNumber_eq`). -/
theorem _root_.ContinuousMap.HomotopyEquiv.surfaceGenus_eq {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) :
    surfaceGenus X = surfaceGenus Y := by
  rw [surfaceGenus_def, surfaceGenus_def, ← bettiNumber_def, ← bettiNumber_def, e.bettiNumber_eq]

/-- **The Riemann sphere has genus `0`**: the one-point compactification of `ℂ` is homeomorphic
to the unit sphere of `ℝ³` (`onePointEquivSphereOfFinrankEq`). -/
@[simp]
theorem surfaceGenus_onePoint_complex : surfaceGenus (OnePoint ℂ) = 0 :=
  (onePointEquivSphereOfFinrankEq (ι := Fin 3) (by simp)).toHomotopyEquiv.surfaceGenus_eq.trans
    surfaceGenus_sphere

end TauCeti

end
