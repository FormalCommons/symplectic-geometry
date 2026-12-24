/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Translating the parameter of a covariant derivative along a curve

Tau Ceti's covariant derivative `CovariantDerivative.alongCurve` of a field along a curve commutes
with translations of the parameter, with no regularity asked of the curve or of the field
(`CovariantDerivative.alongCurve_comp_add_const`). The proof is that of Tau Ceti's
`CovariantDerivative.alongCurve_comp_const_sub`, for the reflection `r ↦ d - r`, with the
translation `r ↦ r + d` in its place.
-/

public section

open TauCeti.Manifold

namespace CovariantDerivative

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]
  (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
  (γ : 𝕜 → M) (V : ∀ t, TangentSpace I (γ t))

/-- **Translating the parameter.** The covariant derivative along the translated curve
`r ↦ γ (r + d)` of the translated field, at `t`, is that along `γ` at `t + d`. No regularity of
the curve or of the field is needed. -/
theorem alongCurve_comp_add_const (d t : 𝕜) :
    alongCurve cov (fun r ↦ γ (r + d)) (fun r ↦ V (r + d)) t = alongCurve cov γ V (t + d) := by
  have hcoord : sectionCoord 𝕜 (F := E) (fun r ↦ γ (r + d)) (fun r ↦ V (r + d)) (γ (t + d)) =
      fun r ↦ sectionCoord 𝕜 (F := E) γ V (γ (t + d)) (r + d) := by
    simpa only [Function.comp_def] using sectionCoord_comp (F := E) γ V
      (fun r ↦ r + d) (γ (t + d))
  have hchart : deriv (extChartAt I (γ (t + d)) ∘ fun r ↦ γ (r + d)) t =
      deriv (extChartAt I (γ (t + d)) ∘ γ) (t + d) := by
    simpa only [Function.comp_def] using
      deriv_comp_add_const (f := extChartAt I (γ (t + d)) ∘ γ) (a := d) (x := t)
  rw [alongCurve_apply, alongCurve_apply, alongCurveInChartWithin_apply,
    alongCurveInChartWithin_apply, hcoord]
  simp only [derivWithin_univ, hchart, deriv_comp_add_const]

end CovariantDerivative

end
