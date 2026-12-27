/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.TangentCone.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.FDeriv.ConeLowerBound

/-!
# A derivative bounded below on a tangent cone, read in a chart

If the model space `E` is finite-dimensional and the kernel of a continuous linear map
`L : E →L[ℝ] F` meets the span of the tangent cone `TauCeti.mtangentConeAt I s z` only in `0`,
then `L` is bounded below on that cone: `C * ‖u‖ ≤ ‖L u‖` with `C > 0`
(`ContinuousLinearMap.exists_mul_norm_le_of_ker_inf_span_mtangentConeAt_eq_bot`). On the span,
`L` is injective, hence antilipschitz by Mathlib's `LinearMap.exists_antilipschitzWith`, and the
cone lies in its span. For `L` the derivative of `φ` below, this is the bound on the cone that the
next statement asks for.

Let `s` be a set in a manifold `M`, `z ∈ s`, and let `φ` be a map on the model space with a
strict derivative `φ'` at the point of `z` in the extended chart at `z`, such that
`c * ‖u‖ ≤ ‖φ' u‖`, `c > 0`, on the tangent cone `TauCeti.mtangentConeAt I s z` of `s` at `z`.
Let `p` be a map into `M` that tends to `z` at `x₀`. Then there are `δ > 0` and a neighbourhood
`V` of `x₀` such that, for `x, x' ∈ V`, the points `p x` and `p x'` are equal as soon as `φ`
takes the same value at their chart images and the difference of these images lies within `δ`
times its norm of that tangent cone (`HasStrictFDerivAt.exists_eq_of_infDist_mtangentConeAt_le`).

This is `HasStrictFDerivAt.exists_eq_of_infDist_le_of_apply_eq` read in the chart at `z`, applied
to the chart image of `s` intersected with the range of the model, whose tangent cone at the
point of `z` is `TauCeti.mtangentConeAt I s z`. That cone is nonempty since it contains `0`, as
`z ∈ s`.

## Main results

* `ContinuousLinearMap.exists_mul_norm_le_of_ker_inf_span_mtangentConeAt_eq_bot`: the bound on
  the tangent cone from the kernel condition.
* `HasStrictFDerivAt.exists_eq_of_infDist_mtangentConeAt_le`: the statement above.
-/

public section

open Filter Set Topology

variable {E H M F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace X]

namespace ContinuousLinearMap

/-- Let the model space `E` be finite-dimensional, and let `L : E →L[ℝ] F` have a kernel that
meets the span of the tangent cone `TauCeti.mtangentConeAt I s z` only in `0`. Then there is
`C > 0` with `C * ‖u‖ ≤ ‖L u‖` for every `u` in that tangent cone. -/
theorem exists_mul_norm_le_of_ker_inf_span_mtangentConeAt_eq_bot [FiniteDimensional ℝ E]
    {s : Set M} {z : M} {L : E →L[ℝ] F}
    (hL : LinearMap.ker (L : E →ₗ[ℝ] F) ⊓
      Submodule.span ℝ (TauCeti.mtangentConeAt I s z) = ⊥) :
    ∃ C > 0, ∀ u ∈ TauCeti.mtangentConeAt I s z, C * ‖u‖ ≤ ‖L u‖ := by
  set T := Submodule.span ℝ (TauCeti.mtangentConeAt I s z)
  -- `L` restricted to the span `T` is injective, hence antilipschitz.
  obtain ⟨K, hK, hKL⟩ := ((L : E →ₗ[ℝ] F).domRestrict T).exists_antilipschitzWith <|
    LinearMap.ker_eq_bot'.2 fun x hx ↦ by
      have : (x : E) ∈ LinearMap.ker (L : E →ₗ[ℝ] F) ⊓ T := ⟨hx, x.property⟩
      rw [hL, Submodule.mem_bot] at this
      exact Subtype.ext this
  refine ⟨(K : ℝ)⁻¹, inv_pos.2 (NNReal.coe_pos.2 hK), fun u hu ↦ ?_⟩
  have h := ZeroHomClass.bound_of_antilipschitz _ hKL ⟨u, Submodule.subset_span hu⟩
  rw [inv_mul_le_iff₀ (NNReal.coe_pos.2 hK)]
  simpa using h

end ContinuousLinearMap

namespace HasStrictFDerivAt

/-- Let `z` be a point of a set `s` of a manifold, and let `φ` have a strict derivative `φ'` at
the point of `z` in the extended chart at `z`, with `c * ‖u‖ ≤ ‖φ' u‖`, `c > 0`, on the tangent
cone `TauCeti.mtangentConeAt I s z`. If `p x` tends to `z` as `x` tends to `x₀`, there are
`δ > 0` and a neighbourhood `V` of `x₀` such that `p x = p x'` for all `x, x' ∈ V` at which `φ`
takes the same value on the chart images of `p x` and `p x'` and the difference of these images
lies within `δ` times its norm of that tangent cone. -/
theorem exists_eq_of_infDist_mtangentConeAt_le {p : X → M} {x₀ : X} {z : M}
    {s : Set M} {φ : E → F} {φ' : E →L[ℝ] F} {c : ℝ} (hp : Tendsto p (𝓝 x₀) (𝓝 z))
    (hz : z ∈ s) (hφ : HasStrictFDerivAt φ φ' (extChartAt I z z))
    (hφc : ∀ u ∈ TauCeti.mtangentConeAt I s z, c * ‖u‖ ≤ ‖φ' u‖) (hc : 0 < c) :
    ∃ δ > 0, ∃ V ∈ 𝓝 x₀, ∀ x ∈ V, ∀ x' ∈ V,
      Metric.infDist (extChartAt I z (p x) - extChartAt I z (p x'))
          (TauCeti.mtangentConeAt I s z) ≤
        δ * ‖extChartAt I z (p x) - extChartAt I z (p x')‖ →
      φ (extChartAt I z (p x)) = φ (extChartAt I z (p x')) → p x = p x' := by
  rw [TauCeti.mtangentConeAt_def] at hφc ⊢
  have h0 : extChartAt I z z ∈ closure ((extChartAt I z).symm ⁻¹' s ∩ range I) :=
    subset_closure ⟨by rw [mem_preimage, extChartAt_to_inv]; exact hz, mem_range_self _⟩
  obtain ⟨δ, hδ, U, hU, hUδ⟩ :=
    hφ.exists_eq_of_infDist_le_of_apply_eq ⟨0, zero_mem_tangentConeAt h0⟩ hφc hc
  -- Near `x₀`, `p x` lies in the chart source and its chart image in `U`.
  refine ⟨δ, hδ, _, (hp.eventually_mem (extChartAt_source_mem_nhds (I := I) z)).and
    (((continuousAt_extChartAt (I := I) z).tendsto.comp hp).eventually_mem hU),
    fun x hx x' hx' hd hφe ↦ ?_⟩
  rw [← (extChartAt I z).left_inv hx.1, hUδ (extChartAt I z (p x)) hx.2 (extChartAt I z (p x'))
    hx'.2 hd hφe, (extChartAt I z).left_inv hx'.1]

end HasStrictFDerivAt

end
