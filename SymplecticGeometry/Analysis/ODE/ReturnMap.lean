/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.ODE.DysonSeries
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Time-`t` maps of a linear equation without eigenvalue one

For a path `S : ℝ → F →L[ℝ] F` of operators, the left Dyson series `Ψ = TauCeti.dysonSeriesLeft S`
is the propagator of the linear equation `ζ' = S_t ζ`. For a loop of period `T`, `Ψ(T)` is its
return map, and the loop is *nondegenerate* when `1 - Ψ(T)` is invertible, which in finite
dimension means that `Ψ(T)` has no eigenvalue one: then the equation has no nonzero `T`-periodic
solution. This file names that condition, at any time `t`, so that it need not be written as a
determinant.

## Main definitions

* `SymplecticGeometry.IsNondegenerateDysonSeriesLeft S t`: `1 - dysonSeriesLeft S t` is a unit of
  the algebra of continuous linear maps.

## Main results

* `SymplecticGeometry.isNondegenerateDysonSeriesLeft_iff_det_ne_zero` and
  `SymplecticGeometry.isNondegenerateDysonSeriesLeft_iff_det_one_sub_ne_zero`: in finite
  dimension, the condition is `det (1 - Ψ(t)) ≠ 0`, in the two forms in which Tau Ceti states it.
* `SymplecticGeometry.isOpen_setOf_isNondegenerateDysonSeriesLeft`: for a continuous family of
  paths, the parameters at which the condition holds form an open set.
* `SymplecticGeometry.IsNondegenerateDysonSeriesLeft.eventually_sub_smul`: the condition survives
  a small shift `S_t - δ A_t` by a continuous path `A`. Tau Ceti's
  `TauCeti.Floer.eventually_det_one_sub_dysonSeriesLeft_sub_smul_ne_zero` is the case of time `1`,
  finite dimension and a continuous family `A = J` of almost complex structures, with the
  condition written as a determinant.

The notion is the standard nondegeneracy of a periodic orbit of a linear equation. The openness
follows from the openness of the units of a complete normed ring and Tau Ceti's
`TauCeti.continuous_parametric_dysonSeriesLeft`.
-/

public section

namespace SymplecticGeometry

open TauCeti Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- For the time-`t` map `Ψ(t)` of the linear equation `ζ' = S_t ζ`, the left Dyson series of `S`,
the map `1 - Ψ(t)` is invertible as a continuous linear map. In finite dimension this means that
`Ψ(t)` has no eigenvalue one. For a loop of period `T` and `t = T` this is the nondegeneracy of
the loop. -/
def IsNondegenerateDysonSeriesLeft (S : ℝ → F →L[ℝ] F) (t : ℝ) : Prop :=
  IsUnit (1 - dysonSeriesLeft S t)

theorem isNondegenerateDysonSeriesLeft_def (S : ℝ → F →L[ℝ] F) (t : ℝ) :
    IsNondegenerateDysonSeriesLeft S t ↔ IsUnit (1 - dysonSeriesLeft S t) :=
  Iff.rfl

/-- If `1 - Ψ(t)` is invertible, then `Ψ(t)` has no eigenvalue one. -/
theorem IsNondegenerateDysonSeriesLeft.eigenspace_one_eq_bot {S : ℝ → F →L[ℝ] F} {t : ℝ}
    (h : IsNondegenerateDysonSeriesLeft S t) :
    Module.End.eigenspace ((dysonSeriesLeft S t : F →L[ℝ] F) : F →ₗ[ℝ] F) 1 = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Module.End.mem_eigenspace_iff, one_smul] at hv
  have hv' : dysonSeriesLeft S t v = v := hv
  obtain ⟨u, hu⟩ := h
  rw [Submodule.mem_bot]
  calc v = ((u⁻¹ : (F →L[ℝ] F)ˣ) * u : F →L[ℝ] F) v := by rw [Units.inv_mul, one_apply_eq_self]
    _ = 0 := by simp [mul_apply_eq_comp, hu, hv']

section Open

variable [CompleteSpace F]

/-- For a family `p` of paths of operators that is jointly continuous in the parameter and the
time, the parameters `x` at which `1 - dysonSeriesLeft (p x) t` is invertible form an open set. -/
theorem isOpen_setOf_isNondegenerateDysonSeriesLeft {X : Type*} [TopologicalSpace X]
    {p : X → ℝ → F →L[ℝ] F} (hp : Continuous (Function.uncurry p)) (t : ℝ) :
    IsOpen {x | IsNondegenerateDysonSeriesLeft (p x) t} :=
  Units.isOpen.preimage <| continuous_const.sub <|
    (continuous_parametric_dysonSeriesLeft hp).comp (continuous_id.prodMk continuous_const)

/-- **Nondegeneracy survives a small shift.** If `S` and `A` are continuous and
`1 - dysonSeriesLeft S t` is invertible, then so is `1 - dysonSeriesLeft (fun s ↦ S s - δ • A s) t`
for every `δ` close enough to `0`. -/
theorem IsNondegenerateDysonSeriesLeft.eventually_sub_smul {S A : ℝ → F →L[ℝ] F} {t : ℝ}
    (hS : Continuous S) (hA : Continuous A) (h : IsNondegenerateDysonSeriesLeft S t) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), IsNondegenerateDysonSeriesLeft (fun s ↦ S s - δ • A s) t := by
  have hp : Continuous (Function.uncurry fun (δ : ℝ) (s : ℝ) ↦ S s - δ • A s) :=
    (hS.comp continuous_snd).sub (continuous_fst.smul (hA.comp continuous_snd))
  exact (isOpen_setOf_isNondegenerateDysonSeriesLeft hp t).mem_nhds (by simpa using h)

end Open

variable [FiniteDimensional ℝ F] {S : ℝ → F →L[ℝ] F} {t : ℝ}

/-- In finite dimension, `1 - Ψ(t)` is invertible exactly when `det (1 - Ψ(t)) ≠ 0`, with
`1 - Ψ(t)` taken as a continuous linear map. -/
theorem isNondegenerateDysonSeriesLeft_iff_det_ne_zero :
    IsNondegenerateDysonSeriesLeft S t ↔
      LinearMap.det ((1 - dysonSeriesLeft S t : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0 := by
  have := FiniteDimensional.completeSpace ℝ F
  rw [isNondegenerateDysonSeriesLeft_def, ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap,
    LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- In finite dimension, `1 - Ψ(t)` is invertible exactly when `det (1 - Ψ(t)) ≠ 0`, with
`1 - Ψ(t)` taken as a linear map. -/
theorem isNondegenerateDysonSeriesLeft_iff_det_one_sub_ne_zero :
    IsNondegenerateDysonSeriesLeft S t ↔
      LinearMap.det (1 - (↑(dysonSeriesLeft S t) : F →ₗ[ℝ] F)) ≠ 0 := by
  rw [isNondegenerateDysonSeriesLeft_iff_det_ne_zero, ContinuousLinearMap.toLinearMap_sub,
    ContinuousLinearMap.toLinearMap_one]

end SymplecticGeometry

end
