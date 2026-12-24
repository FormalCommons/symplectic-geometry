/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# The linearization of a vector field along a curve at a zero

Tau Ceti has two derivatives of a vector field `V` along a curve `γ : 𝕜 → M`: the intrinsic
linearization `TauCeti.sectionLinearization`, which is defined for every section along a map and
is the natural derivative at a zero, and the covariant derivative `CovariantDerivative.alongCurve`
of a connection `cov`. At a zero of `V` both are the ordinary derivative of the reading of `V` in
the trivialization of the tangent bundle at `γ t`, so they agree:

* `CovariantDerivative.sectionLinearization_one_eq_alongCurve`: if `γ` is continuous at `t` and
  `V t = 0`, the linearization of `V` at `t` on the unit vector of `𝕜` is `alongCurve cov γ V t`,
  for every connection `cov`.

The proof reads both sides in the trivialization at `γ t`, by Tau Ceti's
`CovariantDerivative.alongCurveWithin_eq_derivWithin_sectionCoord_of_eq_zero` and the definition
of `TauCeti.sectionLinearization`.
-/

public section

open Bundle Filter TauCeti TauCeti.Manifold
open scoped Manifold Topology

namespace CovariantDerivative

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I]

/-- **At a zero, the linearization of a vector field along a curve is its covariant
derivative.** Let `V` be a vector field along a curve `γ : 𝕜 → M` continuous at `t`, with
`V t = 0`. Then the intrinsic linearization `TauCeti.sectionLinearization` of `V` at `t`, on the
unit vector of `𝕜`, is the covariant derivative `alongCurve cov γ V t`, for every connection
`cov`. -/
theorem sectionLinearization_one_eq_alongCurve
    (cov : _root_.CovariantDerivative I E (fun x : M ↦ TangentSpace I x)) {γ : 𝕜 → M}
    {V : ∀ t, TangentSpace I (γ t)} {t : 𝕜} (hγ : ContinuousAt γ t) (hV : V t = 0) :
    sectionLinearization 𝓘(𝕜) (F := E) (E := fun x : M ↦ TangentSpace I x) γ V t (1 : 𝕜) =
      alongCurve cov γ V t := by
  rw [← alongCurveWithin_univ, alongCurveWithin_eq_derivWithin_sectionCoord_of_eq_zero cov γ V hV,
    derivWithin_univ, sectionLinearization_def]
  refine (symmL_trivializationAt_self (γ t) _).trans ?_
  -- Near `t`, the reading in the trivialization at `γ t` is the coordinate reading of `V`.
  have hc : (fun r ↦ (trivializationAt E (TangentSpace I) (γ t) ⟨γ r, V r⟩).2) =ᶠ[𝓝 t]
      sectionCoord 𝕜 (F := E) γ V (γ t) := by
    filter_upwards [hγ.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) (γ t)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (γ t)))] with r hr
    rw [sectionCoord_apply, Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ hr]
  rw [hc.mvfderiv_eq, mvfderiv_eq_fderiv]
  -- `NormedSpace.fromTangentSpace t` is the identity of `𝕜`, which no lemma of Mathlib states.
  exact fderiv_apply_one_eq_deriv (𝕜 := 𝕜) (f := sectionCoord 𝕜 (F := E) γ V (γ t)) (x := t)

end CovariantDerivative

end
