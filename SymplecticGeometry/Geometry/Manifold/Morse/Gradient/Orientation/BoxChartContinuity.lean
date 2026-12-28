/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Unstable
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Regularity
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Continuity of the box-chart isomorphisms of an unstable set

Let `q` be a box chart at `p` for the unstable set `W^u(p)` of the negative gradient flow, as in
`Orientation/Unstable.lean`: a chart of the maximal `C^n` atlas, `n ≥ 1`, with `q p = 0`, a radius
`ρ` and a linear map `P` such that on the closed ball of radius `ρ` the chart sees `W^u(p)` as
`ker P`. At each point `z` of the local unstable disc, where `‖q z‖ < ρ` and `P (q z) = 0`, the
box chart identifies the tangent space of `W^u(p)` at `z` with `unstableTangent g hf p`
(`SymplecticGeometry.unstableSetBoxChartEquiv`). This file shows that these identifications vary
continuously with `z`.

The domain of the inverse isomorphism at `z` is fixed, but its target moves with `z`; read through
the differential at `z` of a chart `e` of the maximal `C¹` atlas, it becomes a map
`unstableTangent g hf p →L[ℝ] E`. By the formula for the inverse, this map is
`dq_z⁻¹ ∘ dq_p` followed by `de_z`, and `de_z ∘ dq_z⁻¹` is the derivative of the transition map
`e ∘ q.symm` at `q z`, which is continuous in `z`.

## Main results

* `SymplecticGeometry.coe_unstableSetBoxChartEquiv_symm_apply`: the inverse of the box-chart
  isomorphism at `z` sends `v` to `dq_z⁻¹ (dq_p v)`;
* `SymplecticGeometry.continuousAt_mfderiv_comp_inverse_mfderiv_comp_unstableTangent`: for a chart
  `e` of the maximal `C¹` atlas at `z₀ ∈ q.source`, the map
  `z ↦ de_z ∘ dq_z⁻¹ ∘ dq_p ∘ ι`, with `ι` the inclusion of `unstableTangent g hf p`, is
  continuous at `z₀`. On the local unstable disc it is the inverse of the box-chart isomorphism at
  `z` read through `de_z`, by the first result.
-/

public section

open Bundle TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
  {p : M} {P : E →L[ℝ] E} {n : ℕ} (hn : 1 ≤ n) {q : OpenPartialHomeomorph M E}
  (hq : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M) {ρ : ℝ}
  (hρq : Metric.closedBall (0 : E) ρ ⊆ q.target)
  (hU : ∀ w ∈ Metric.closedBall (0 : E) ρ,
    (q.symm w ∈ (negGradientFlow g hf).unstableSet p ↔ P w = 0))

/-- **The inverse of the box-chart isomorphism.** At a point `z` of the local unstable disc of the
box chart `q`, the inverse of `SymplecticGeometry.unstableSetBoxChartEquiv` sends a vector `v` of
`unstableTangent g hf p` to the inverse of the differential of `q` at `z`, applied to the image of
`v` by the differential of `q` at `p`. -/
theorem coe_unstableSetBoxChartEquiv_symm_apply (hp : p ∈ q.source) (hp0 : q p = 0)
    {z : M} (hz : z ∈ q.source) (hzρ : ‖q z‖ < ρ) (hPz : P (q z) = 0)
    (v : unstableTangent g hf p) :
    ((unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hz hzρ hPz).symm v : E) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z).inverse
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q p (v : TangentSpace 𝓘(ℝ, E) p)) := by
  have h := mfderiv_unstableSetBoxChartEquiv_apply g hf hn hq hρq hU hp hp0 hz hzρ hPz
    ((unstableSetBoxChartEquiv g hf hn hq hρq hU hp hp0 hz hzρ hPz).symm v)
  rw [LinearEquiv.apply_symm_apply] at h
  exact ((TauCeti.isInvertible_mfderiv_chart (IsManifold.maximalAtlas_subset_of_le
    (by exact_mod_cast hn) hq) hz).inverse_apply_self _).symm.trans (congrArg _ h.symm)

include hn hq in
/-- **The box-chart isomorphisms vary continuously.** Let `q` be a chart of the maximal `C^n`
atlas, `n ≥ 1`, and `e` a chart of the maximal `C¹` atlas, both with `z₀` in their source. Then
the map `z ↦ de_z ∘ dq_z⁻¹ ∘ dq_p`, restricted to `unstableTangent g hf p`, is continuous at `z₀`
as a map into `unstableTangent g hf p →L[ℝ] E`. When `q` is a box chart at `p` and `z` lies on its
local unstable disc, this is the inverse of `SymplecticGeometry.unstableSetBoxChartEquiv` at `z`,
read through the differential of `e` at `z`
(`SymplecticGeometry.coe_unstableSetBoxChartEquiv_symm_apply`). -/
theorem continuousAt_mfderiv_comp_inverse_mfderiv_comp_unstableTangent {z₀ : M}
    (hz₀ : z₀ ∈ q.source) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M) (hz₀e : z₀ ∈ e.source) :
    ContinuousAt (fun z ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z ∘L (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q z).inverse ∘L
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q p ∘L (unstableTangent g hf p).subtypeL :
        unstableTangent g hf p →L[ℝ] E)) z₀ := by
  have hq₁ : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast hn) hq
  have h := (contMDiffAt_of_mem_maximalAtlas he
    hz₀e).continuousAt_mfderiv_comp_inverse_mfderiv_chart hq₁ hz₀
  let L : unstableTangent g hf p →L[ℝ] E :=
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q p ∘L (unstableTangent g hf p).subtypeL
  refine ((ContinuousLinearMap.precomp E L).continuous.continuousAt.comp h).congr
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Function.comp_apply, ContinuousLinearMap.precomp_apply]
  exact ContinuousLinearMap.comp_assoc _ _ _

end SymplecticGeometry

end
