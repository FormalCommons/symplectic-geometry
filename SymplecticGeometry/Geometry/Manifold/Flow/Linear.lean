/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.ODE.Linear
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import SymplecticGeometry.Geometry.Manifold.Flow.Basic

/-!
# Linear vector fields are complete

A bounded linear operator `A` on a real Banach space `X` is a vector field `x ↦ A x` on `X`, in the
model `𝓘(ℝ, X)`. Its orbits are the curves `t ↦ exp (t • A) x` of Tau Ceti's linear flow
`ContinuousLinearMap.flow`, so the field is complete and its maximal flow `TauCeti.flowOf` is that
linear flow.

The proofs follow Tau Ceti's `TauCeti.isCompleteVectorField_dilation` and
`TauCeti.flowOf_dilation` (`TauCeti/Geometry/Manifold/Flow/NormedSpace.lean`), which treat the
field `x ↦ c • x`, with the derivative `hasDerivAt_exp_smul_const'` of the operator exponential
in place of that of the real one.

## Main results

* `ContinuousLinearMap.contMDiff_tangent`: the field `x ↦ A x` is a smooth section.
* `ContinuousLinearMap.isMIntegralCurve_flow`: `t ↦ A.flow t x` is an integral curve of `A`.
* `ContinuousLinearMap.isCompleteVectorField`: the field `x ↦ A x` is complete.
* `ContinuousLinearMap.flowOf_eq_flow`: its maximal flow is `A.flow`.
* `ContinuousLinearMap.contMDiff_flow_uncurry`: `(t, x) ↦ A.flow t x` is smooth.
* `ContinuousLinearMap.flow_eq_of_isMIntegralCurve`: so `A.flow` agrees with every integral
  curve of `A`, which computes it from an explicit solution.
* `ContinuousLinearMap.globalFlow_apply_eq_apply_flow`: if `j : X → M` sends the field `x ↦ A x`
  to a complete field `v` on an open set that contains the linear orbit of `w` up to time `t`,
  the flow of `v` moves `j w` at time `t` to `j (A.flow t w)`, by
  `IsMIntegralCurveOn.globalFlow_sub_apply_eq_apply` (`Flow/Basic.lean`).

## References

* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Chapter 9 (integral curves
  and flows).
-/

public section

open NormedSpace Set TauCeti
open scoped Manifold

namespace ContinuousLinearMap

/-- The vector field `x ↦ A x` of a bounded linear operator is smooth, as a section of the tangent
bundle. -/
theorem contMDiff_tangent {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (A : X →L[ℝ] X)
    (n : WithTop ℕ∞) :
    ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, X).tangent n (fun y : X ↦ (⟨y, A y⟩ : TangentBundle 𝓘(ℝ, X) X)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr A.contDiff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The orbit `t ↦ exp (t • A) x` of the linear flow of `A` is an integral curve of the vector
field `x ↦ A x`. -/
theorem isMIntegralCurve_flow (A : X →L[ℝ] X) (x : X) :
    IsMIntegralCurve (I := 𝓘(ℝ, X)) (fun t ↦ A.flow t x) (fun y ↦ A y) := by
  intro t
  have h : HasDerivAt (fun s : ℝ ↦ A.flow s x) (A (A.flow t x)) t := by
    simp only [flow_apply]
    simpa using (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)
  exact h.hasFDerivAt.hasMFDerivAt

/-- The vector field `x ↦ A x` of a bounded linear operator on a real Banach space is complete. -/
theorem isCompleteVectorField (A : X →L[ℝ] X) :
    IsCompleteVectorField (I := 𝓘(ℝ, X)) (fun y : X ↦ A y) :=
  isCompleteVectorField_of_forall_exists_isMIntegralCurve fun x ↦
    ⟨_, by simp, A.isMIntegralCurve_flow x⟩

/-- The maximal flow of the vector field `x ↦ A x` is the linear flow `exp (t • A)` of `A`. -/
@[simp]
theorem flowOf_eq_flow (A : X →L[ℝ] X) (t : ℝ) (x : X) :
    flowOf (I := 𝓘(ℝ, X)) (fun y : X ↦ A y) t x = A.flow t x := by
  simpa using
    (A.isMIntegralCurve_flow x).flowOf_eq (fun _ ↦ (A.contMDiff_tangent 1).contMDiffAt) t

/-- The linear flow of `A` takes the value of any integral curve `γ` of `x ↦ A x` at time `0` to
its value at time `t`. -/
theorem flow_eq_of_isMIntegralCurve (A : X →L[ℝ] X) {γ : ℝ → X}
    (hγ : IsMIntegralCurve (I := 𝓘(ℝ, X)) γ (fun y ↦ A y)) (t : ℝ) :
    A.flow t (γ 0) = γ t := by
  rw [← A.flowOf_eq_flow]
  exact hγ.flowOf_eq (fun _ ↦ (A.contMDiff_tangent 1).contMDiffAt) t

/-- **The linear flow is smooth in time and space**: `(t, x) ↦ exp (t • A) x` is `C^n` for every
`n : ℕ∞`, as the flow of the complete smooth field `x ↦ A x`
(`TauCeti.contMDiff_globalFlow_uncurry`). -/
theorem contMDiff_flow_uncurry (A : X →L[ℝ] X) {n : ℕ∞} :
    ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, X)) 𝓘(ℝ, X) n fun p : ℝ × X ↦ A.flow p.1 p.2 := by
  have h := contMDiff_globalFlow_uncurry (n := ⊤) A.isCompleteVectorField le_top
    (A.contMDiff_tangent _)
  refine (h.congr fun p ↦ ?_).of_le (by exact_mod_cast le_top)
  rw [← A.flowOf_eq_flow]
  exact congrFun (congrFun (flowOf_eq_globalFlow ..) _) _

section PushForward

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] {v : (x : M) → TangentSpace I x}

/-- **The flow along the push-forward of a linear flow.** Let `v` be a complete `C¹` vector field
on a Hausdorff boundaryless manifold `M`, let `A` be a bounded linear operator on `X`, and let
`j : X → M` be differentiable on an open set `U` and send the field `w ↦ A w` to `v` there:
`v (j w) = dj_w (A w)` for `w ∈ U`. If the linear orbit `s ↦ exp (s • A) w` stays in `U` for the
times `s` between `0` and `t`, then the flow of `v` moves `j w` at time `t` to
`j (exp (t • A) w)`. -/
theorem globalFlow_apply_eq_apply_flow
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hcomplete : IsCompleteVectorField v) (A : X →L[ℝ] X) {U : Set X} (hU : IsOpen U)
    {j : X → M} (hj : MDifferentiableOn 𝓘(ℝ, X) I j U)
    (hjv : ∀ w ∈ U, v (j w) = mfderiv 𝓘(ℝ, X) I j w (A w)) {w : X} {t : ℝ}
    (hw : ∀ s ∈ uIcc 0 t, A.flow s w ∈ U) :
    globalFlow v hv hcomplete t (j w) = j (A.flow t w) := by
  simpa using ((A.isMIntegralCurve_flow w).isMIntegralCurveOn (uIcc 0 t)
    ).globalFlow_sub_apply_eq_apply
    hv hcomplete (fun s hs ↦ hj.mdifferentiableAt (hU.mem_nhds (hw s hs)))
    (fun s hs ↦ (hjv _ (hw s hs)).symm) isPreconnected_uIcc left_mem_uIcc right_mem_uIcc

end PushForward

end ContinuousLinearMap

end
