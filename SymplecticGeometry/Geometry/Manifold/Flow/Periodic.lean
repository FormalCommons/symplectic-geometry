/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Instances.AddCircle.Lift
public import TauCeti.Geometry.Manifold.Flow.Periodic
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Regularity

/-!
# Periodic solutions are fixed by the flow over one period

For a `C¹` time-dependent vector field `X` on a boundaryless manifold and a `T`-periodic solution
`γ` of `X` (Tau Ceti's `TauCeti.periodicSolutions X T`), the flow of `X` from time `s + T` back to
time `s` fixes `γ s` (`TauCeti.timeDependentFlowOf_add_period_apply_of_mem_periodicSolutions`).
At `s = 0` this says that the return map `φ_{T, 0}` fixes `γ 0`
(`TauCeti.timeDependentFlowOf_period_zero_apply_of_mem_periodicSolutions`). Tau Ceti's
`TauCeti.periodicSolutionsEquivFixedPoints` gives the converse correspondence for the forward
flow of a periodic field; here neither `X` need be periodic nor the flow be complete.

A periodic solution of a `C^n` field is moreover a `C^n` curve
(`TauCeti.contMDiff_of_mem_periodicSolutions`), by Tau Ceti's
`TauCeti.contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent`.

A `T`-periodic solution is also a loop on the circle `AddCircle T`
(`TauCeti.periodicSolutionLoop`), the continuous map that Mathlib's `Function.Periodic.lift`
gives.
-/

public section

open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {X : ℝ → (x : M) → TangentSpace I x} {T : ℝ}

section periodicSolutionLoop

/-- A `T`-periodic solution `γ` of a time-dependent vector field, read as a loop on the circle
`AddCircle T`: the class of `t` goes to `γ t` (`TauCeti.periodicSolutionLoop_coe`). -/
def periodicSolutionLoop {γ : ℝ → M} (hγ : γ ∈ periodicSolutions X T) : C(AddCircle T, M) :=
  (periodic_of_mem_periodicSolutions hγ).liftContinuousMap (continuous_of_mem_periodicSolutions hγ)

theorem periodicSolutionLoop_def {γ : ℝ → M} (hγ : γ ∈ periodicSolutions X T) :
    periodicSolutionLoop hγ =
      (periodic_of_mem_periodicSolutions hγ).liftContinuousMap
        (continuous_of_mem_periodicSolutions hγ) :=
  (rfl)

/-- The loop of a periodic solution `γ` sends the class of `t` to `γ t`. -/
@[simp]
theorem periodicSolutionLoop_coe {γ : ℝ → M} (hγ : γ ∈ periodicSolutions X T) (t : ℝ) :
    periodicSolutionLoop hγ t = γ t := by
  rw [periodicSolutionLoop_def, Function.Periodic.liftContinuousMap_coe]

end periodicSolutionLoop

variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]

/-- **Flowing back over a period fixes a periodic orbit.** For a `C¹` time-dependent vector
field `X` and a `T`-periodic solution `γ`, flowing back over one period, from time `s + T` to time
`s`, fixes `γ s`. -/
theorem timeDependentFlowOf_add_period_apply_of_mem_periodicSolutions
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {γ : ℝ → M} (hγ : γ ∈ periodicSolutions X T) (s : ℝ) :
    timeDependentFlowOf X (s + T) s (γ s) = γ s := by
  have h := timeDependentFlowOf_eq_of_forall_hasMFDerivAt hX (mem_periodicSolutions.1 hγ).1
    (s + T) s
  rwa [periodic_of_mem_periodicSolutions hγ s] at h

/-- **The return map fixes a periodic orbit.** For a `C¹` time-dependent vector field `X` and a
`T`-periodic solution `γ`, the flow from time `T` back to time `0` fixes `γ 0`. -/
theorem timeDependentFlowOf_period_zero_apply_of_mem_periodicSolutions
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {γ : ℝ → M} (hγ : γ ∈ periodicSolutions X T) :
    timeDependentFlowOf X T 0 (γ 0) = γ 0 := by
  simpa only [zero_add] using timeDependentFlowOf_add_period_apply_of_mem_periodicSolutions hX hγ 0

omit [T2Space M] in
/-- **Periodic solutions are as smooth as the field.** On a boundaryless manifold, a `T`-periodic
solution `γ` of a time-dependent vector field `X` of class `C^n` is a `C^n` curve. -/
theorem contMDiff_of_mem_periodicSolutions {n : ℕ∞} [IsManifold I n M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {γ : ℝ → M} (hγ : γ ∈ periodicSolutions X T) : ContMDiff 𝓘(ℝ, ℝ) I n γ :=
  contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX (mem_periodicSolutions.1 hγ).1

end TauCeti
