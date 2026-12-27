/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.ODE.ReturnMap
public import TauCeti.Geometry.Symplectic.ConleyZehnder.Parity
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# The Conley–Zehnder index of the propagator of a nondegenerate loop

Let `(V, ω)` be a finite-dimensional symplectic vector space and `S` a loop of operators of `V`
whose propagator `dysonSeriesLeft S` is nondegenerate at time one
(`IsNondegenerateDysonSeriesLeft S 1`). A path of linear symplectic maps that agrees on `[0, 1]`
with the propagator is `1` at time zero, and its value at time one has no eigenvalue one, so
`TauCeti.SymplecticForm.exists_int_conleyZehnderIndex_eq_of_one` says that its Conley–Zehnder
index is an integer (`IsNondegenerateDysonSeriesLeft.exists_int_conleyZehnderIndex_eq`).

For a continuous `S`, the propagator on `[0, 1]` is itself such a path, from the identity to the
time-one map (`dysonSeriesLeftPath`), and for a path `S` of infinitesimally symplectic
operators it preserves `ω` (`apply_dysonSeriesLeftPath_apply`). Tau Ceti keeps the case of a loop
shifted by a multiple of `i` private, as `TauCeti.Floer.shiftPropagator`
(`TauCeti/Geometry/Symplectic/Floer/AsymptoticOperator/ContinuousPath.lean`).
-/

public section

open TauCeti

namespace SymplecticGeometry

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V}

/-- The propagator `t ↦ dysonSeriesLeft S t` of a continuous path `S` of operators, on `[0, 1]`:
a path from the identity to the time-one map. -/
noncomputable def dysonSeriesLeftPath {S : ℝ → V →L[ℝ] V} (hS : Continuous S) :
    Path (1 : V →L[ℝ] V) (dysonSeriesLeft S 1) where
  toFun t := dysonSeriesLeft S t
  continuous_toFun := (continuous_dysonSeriesLeft hS).comp continuous_subtypeVal
  source' := by simp [dysonSeriesLeft_zero]
  target' := by simp

@[simp]
theorem dysonSeriesLeftPath_apply {S : ℝ → V →L[ℝ] V} (hS : Continuous S) (t : unitInterval) :
    dysonSeriesLeftPath hS t = dysonSeriesLeft S t :=
  (rfl)

/-- The propagator of a path `S` of infinitesimally symplectic operators preserves `ω`. -/
theorem apply_dysonSeriesLeftPath_apply {S : ℝ → V →L[ℝ] V} (hS : Continuous S)
    (hskew : ∀ r u w, ω (S r u) w + ω u (S r w) = 0) (t : unitInterval) (u v : V) :
    ω (dysonSeriesLeftPath hS t u) (dysonSeriesLeftPath hS t v) = ω u v := by
  have hB (u w : V) : ω.toBilinForm.toContinuousBilinearMap u w = ω u w :=
    LinearMap.toContinuousBilinearMap_apply _ _ _
  simpa only [hB, dysonSeriesLeftPath_apply] using apply_dysonSeriesLeft_apply_dysonSeriesLeft hS
    ω.toBilinForm.toContinuousBilinearMap (fun r u w ↦ by simpa only [hB] using hskew r u w) t u v

/-- A path of linear symplectic maps that agrees on `[0, 1]` with the propagator of a loop `S`
that is nondegenerate at time one has an integer Conley–Zehnder index. -/
theorem IsNondegenerateDysonSeriesLeft.exists_int_conleyZehnderIndex_eq {S : ℝ → V →L[ℝ] V}
    (hS : IsNondegenerateDysonSeriesLeft S 1) {A B : V →L[ℝ] V} (P : Path A B)
    (hP : ∀ t u v, ω (P t u) (P t v) = ω u v)
    (hPS : ∀ t : unitInterval, P t = dysonSeriesLeft S t) :
    ∃ k : ℤ, ω.conleyZehnderIndex P hP = k := by
  obtain rfl : A = 1 := by rw [← P.source, hPS, Set.Icc.coe_zero, dysonSeriesLeft_zero]
  obtain rfl : B = dysonSeriesLeft S 1 := by rw [← P.target, hPS, Set.Icc.coe_one]
  obtain ⟨k, hk, -⟩ := ω.exists_int_conleyZehnderIndex_eq_of_one P hP hS.eigenspace_one_eq_bot
  exact ⟨k, hk⟩

end SymplecticGeometry

end
