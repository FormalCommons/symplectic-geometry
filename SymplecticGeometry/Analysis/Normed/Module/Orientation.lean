/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Orientation
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Linear equivalences joined by injective maps transport orientations alike

Let `L x : V → W` be a continuous family of injective continuous linear maps between real normed
spaces, `V` finite-dimensional, over a preconnected space. If two of its members are the linear
equivalences `S` and `T`, then `S` and `T` carry each orientation of `V` to the same orientation of
`W` (`Orientation.map_eq_map_of_continuous`): the determinant of `S⁻¹ ∘ L x` never vanishes and is
`1` where `L x = S`, so it is positive where `L x = T`
(`TauCeti.det_pos_of_continuous_of_forall_det_ne_zero`).

Tau Ceti's `Orientation.eventually_map_eq_map_of_continuousAt` is the local form of this, for
families of linear equivalences near a point.

## Main results

* `Orientation.map_eq_map_of_continuous`: two linear equivalences that a continuous family of
  injective linear maps over a preconnected space joins transport orientations alike.
-/

public section

open Module

namespace Orientation

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {ι : Type*} [Fintype ι]

/-- **Linear equivalences joined by injective maps transport orientations alike.** Let `L` be a
continuous family of injective continuous linear maps `V → W`, `V` finite-dimensional, over a
preconnected space. If `L x₀` is the linear equivalence `S` and `L x₁` the linear equivalence
`T`, then `S` and `T` carry each orientation of `V`, indexed by a type of cardinality the
dimension of `V`, to the same orientation of `W`. -/
theorem map_eq_map_of_continuous [FiniteDimensional ℝ V] {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {L : X → V →L[ℝ] W} (hL : Continuous L)
    (hinj : ∀ x, Function.Injective (L x)) {S T : V ≃ₗ[ℝ] W} {x₀ x₁ : X}
    (hS : (L x₀ : V →ₗ[ℝ] W) = S) (hT : (L x₁ : V →ₗ[ℝ] W) = T)
    (hι : Fintype.card ι = finrank ℝ V) (o : Orientation ℝ V ι) :
    map ι S o = map ι T o := by
  -- The determinant of `S⁻¹ ∘ L x` never vanishes, and is `1` at `x₀`.
  let A (x : X) : V →L[ℝ] V := (S.toContinuousLinearEquiv.symm : W →L[ℝ] V).comp (L x)
  have hA (x : X) : (A x : V →ₗ[ℝ] V) = S.symm.toLinearMap ∘ₗ (L x : V →ₗ[ℝ] W) :=
    LinearMap.ext fun v ↦ by simp [A]
  have hne (x : X) : (A x).det ≠ 0 := by
    rw [ContinuousLinearMap.det, hA, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
      LinearMap.ker_eq_bot]
    exact S.symm.injective.comp (hinj x)
  have h₀ : 0 < (A x₀).det := by
    rw [ContinuousLinearMap.det, hA, hS, ← LinearEquiv.coe_trans, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.det_id]
    exact one_pos
  have h₁ := TauCeti.det_pos_of_continuous_of_forall_det_ne_zero
    (continuous_const.clm_comp hL) hne h₀ x₁
  rw [ContinuousLinearMap.det, hA, hT, ← LinearEquiv.coe_trans] at h₁
  exact ((o.map_eq_map_iff_det_pos T S hι).2 h₁).symm

end Orientation

end
