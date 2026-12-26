/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Analysis.ODE.DysonSeries
public import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator

/-!
# Time-`t` maps of a linear equation without eigenvalue one

For a path `S : ℝ → F →L[ℝ] F` of operators, the left Dyson series `Ψ = TauCeti.dysonSeriesLeft S`
is the propagator of the linear equation `ζ' = S_t ζ`. For a loop of period `T`, `Ψ(T)` is its
return map, and the loop is *nondegenerate* when `Ψ(T)` has no eigenvalue one, that is when
`1 - Ψ(T)` is invertible: then the equation has no nonzero `T`-periodic solution. This file names
that condition, at any time `t`, so that it need not be written as a determinant.

## Main definitions

* `SymplecticGeometry.IsNondegenerateDysonSeriesLeft S t`: `1 - dysonSeriesLeft S t` is a unit of
  the algebra of continuous linear maps.

## Main results

* `SymplecticGeometry.isNondegenerateDysonSeriesLeft_iff_det_ne_zero` and
  `SymplecticGeometry.isNondegenerateDysonSeriesLeft_iff_det_one_sub_ne_zero`: in finite
  dimension, the condition is `det (1 - Ψ(t)) ≠ 0`, in the two forms in which Tau Ceti states it.
* `SymplecticGeometry.IsNondegenerateDysonSeriesLeft.eventually_sub_smul`: the condition at time
  `1` survives a small shift `S_t - δ J_t` by a continuous family of almost complex structures.
  This is Tau Ceti's `TauCeti.Floer.eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero`,
  read through the first of the two equivalences.

The notion is the standard nondegeneracy of a periodic orbit of a linear equation; the only result
used is Tau Ceti's, cited above.
-/

public section

namespace SymplecticGeometry

open TauCeti Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The time-`t` map `Ψ(t)` of the linear equation `ζ' = S_t ζ`, the left Dyson series of `S`, has
no eigenvalue one: `1 - Ψ(t)` is invertible as a continuous linear map. For a loop of period `T`
and `t = T` this is the nondegeneracy of the loop. -/
def IsNondegenerateDysonSeriesLeft (S : ℝ → F →L[ℝ] F) (t : ℝ) : Prop :=
  IsUnit (1 - dysonSeriesLeft S t)

theorem isNondegenerateDysonSeriesLeft_def (S : ℝ → F →L[ℝ] F) (t : ℝ) :
    IsNondegenerateDysonSeriesLeft S t ↔ IsUnit (1 - dysonSeriesLeft S t) :=
  Iff.rfl

variable [FiniteDimensional ℝ F] {S : ℝ → F →L[ℝ] F} {t : ℝ}

/-- In finite dimension, `Ψ(t)` has no eigenvalue one exactly when `det (1 - Ψ(t)) ≠ 0`, with
`1 - Ψ(t)` taken as a continuous linear map. -/
theorem isNondegenerateDysonSeriesLeft_iff_det_ne_zero :
    IsNondegenerateDysonSeriesLeft S t ↔
      LinearMap.det ((1 - dysonSeriesLeft S t : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 := by
  have := FiniteDimensional.completeSpace ℝ F
  rw [isNondegenerateDysonSeriesLeft_def, ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap,
    LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- In finite dimension, `Ψ(t)` has no eigenvalue one exactly when `det (1 - Ψ(t)) ≠ 0`, with
`1 - Ψ(t)` taken as a linear map. -/
theorem isNondegenerateDysonSeriesLeft_iff_det_one_sub_ne_zero :
    IsNondegenerateDysonSeriesLeft S t ↔
      LinearMap.det (1 - (↑(dysonSeriesLeft S t) : F →ₗ[ℝ] F)) ≠ 0 := by
  rw [isNondegenerateDysonSeriesLeft_iff_det_ne_zero, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_one]

/-- **Nondegeneracy survives a small shift.** If `S` and `J` are continuous and the time-one map
of `ζ' = S_t ζ` has no eigenvalue one, then neither has the time-one map of
`ζ' = (S_t - δ J_t) ζ`, for every `δ` close enough to `0`. -/
theorem IsNondegenerateDysonSeriesLeft.eventually_sub_smul {J : ℝ → AlmostComplexStructure F}
    (hSc : Continuous S) (hJc : Continuous J) (h : IsNondegenerateDysonSeriesLeft S 1) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), IsNondegenerateDysonSeriesLeft
      (fun t ↦ S t - δ • LinearMap.toContinuousLinearMap (J t).toLinearMap) 1 := by
  simpa only [isNondegenerateDysonSeriesLeft_iff_det_ne_zero] using
    Floer.eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero hSc hJc
      (isNondegenerateDysonSeriesLeft_iff_det_ne_zero.1 h)

end SymplecticGeometry

end
