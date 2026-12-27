/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Analysis.Calculus.TangentCone.Basic
import SymplecticGeometry.Analysis.Calculus.FDeriv.ConeLowerBound

/-!
# A derivative bounded below on a tangent cone, read in a chart

Let `s` be a set in a manifold `M`, `z ∈ s`, and let `φ` be a map on the model space with a
strict derivative `φ'` at the point of `z` in the extended chart at `z`, such that
`c * ‖u‖ ≤ ‖φ' u‖`, `c > 0`, on the tangent cone at that point of the chart image of `s`. Let `p`
be a map into `M` that tends to `z` at `x₀`. Then there are `δ > 0` and a neighbourhood `V` of
`x₀` such that, for `x, x' ∈ V`, the points `p x` and `p x'` are equal as soon as `φ` takes the
same value at their chart images and the difference of these images lies within `δ` times its
norm of the tangent cone
(`HasStrictFDerivAt.exists_eq_of_infDist_tangentConeAt_extChartAt_le`).

This is `HasStrictFDerivAt.exists_eq_of_infDist_le_of_apply_eq` read in the chart at `z`; the
tangent cone is nonempty since it contains `0`, as `z ∈ s`.

## Main results

* `HasStrictFDerivAt.exists_eq_of_infDist_tangentConeAt_extChartAt_le`: the statement above.
-/

public section

open Filter Set Topology

namespace HasStrictFDerivAt

variable {E H M F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace X]

/-- Let `z` be a point of a set `s` of a manifold, and let `φ` have a strict derivative `φ'` at
the point of `z` in the extended chart at `z`, with `c * ‖u‖ ≤ ‖φ' u‖`, `c > 0`, on the tangent
cone at that point of the chart image of `s`. If `p x` tends to `z` as `x` tends to `x₀`, there
are `δ > 0` and a neighbourhood `V` of `x₀` such that `p x = p x'` for all `x, x' ∈ V` at which
`φ` takes the same value on the chart images of `p x` and `p x'` and the difference of these
images lies within `δ` times its norm of that tangent cone. -/
theorem exists_eq_of_infDist_tangentConeAt_extChartAt_le {p : X → M} {x₀ : X} {z : M}
    {s : Set M} {φ : E → F} {φ' : E →L[ℝ] F} {c : ℝ} (hp : Tendsto p (𝓝 x₀) (𝓝 z))
    (hz : z ∈ s) (hφ : HasStrictFDerivAt φ φ' (extChartAt I z z))
    (hφc : ∀ u ∈ tangentConeAt ℝ ((extChartAt I z).symm ⁻¹' s) (extChartAt I z z),
      c * ‖u‖ ≤ ‖φ' u‖) (hc : 0 < c) :
    ∃ δ > 0, ∃ V ∈ 𝓝 x₀, ∀ x ∈ V, ∀ x' ∈ V,
      Metric.infDist (extChartAt I z (p x) - extChartAt I z (p x'))
          (tangentConeAt ℝ ((extChartAt I z).symm ⁻¹' s) (extChartAt I z z)) ≤
        δ * ‖extChartAt I z (p x) - extChartAt I z (p x')‖ →
      φ (extChartAt I z (p x)) = φ (extChartAt I z (p x')) → p x = p x' := by
  have h0 : extChartAt I z z ∈ closure ((extChartAt I z).symm ⁻¹' s) :=
    subset_closure (by rw [mem_preimage, extChartAt_to_inv]; exact hz)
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
