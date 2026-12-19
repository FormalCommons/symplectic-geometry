/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import SymplecticGeometry.Geometry.Manifold.Flow.Linearization

/-!
# The derivative of the negative gradient flow at a critical point

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional space `E`, `g` a smooth
Riemannian metric and `f` a `C²` function on `M`. At a critical point `c` of `f`, the time-`t` map
of the negative gradient flow `SymplecticGeometry.negGradientFlow g hf`, read in the extended chart
at `c`, has derivative `exp (t • A)` at the image of `c`, where `A` is the chart derivative of the
negative gradient `-∇f` at `c`. This is `Flow.hasFDerivAt_extChartAt_comp_comp_symm_of_eq_zero`
for the field `-∇f`, which vanishes at `c`.

## Main results

* `SymplecticGeometry.hasFDerivAt_extChartAt_comp_negGradientFlow_comp_symm`: the derivative of
  the time-`t` map of the negative gradient flow at a critical point, in the chart there, is
  `exp (t • A)`.
-/

public section

open Bundle NormedSpace Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The derivative of the negative gradient flow at a critical point, in a chart.** Let `c` be a
critical point of a `C²` function `f`, and `A` the chart derivative of `-∇f` at `c` for the metric
`g`. Then for every `t`, the time-`t` map of the negative gradient flow, read in the extended chart
at `c`, has derivative `exp (t • A)` at the image of `c`. -/
theorem hasFDerivAt_extChartAt_comp_negGradientFlow_comp_symm (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {c : M} (hc : c ∈ criticalPoints 𝓘(ℝ, E) f) {A : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) c)
    (t : ℝ) :
    HasFDerivAt (extChartAt 𝓘(ℝ, E) c ∘ negGradientFlow g hf t ∘ (extChartAt 𝓘(ℝ, E) c).symm)
      (exp (t • A)) (extChartAt 𝓘(ℝ, E) c c) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.of_le (n := ∞) (by simp)
  exact (negGradientFlow g hf).hasFDerivAt_extChartAt_comp_comp_symm_of_eq_zero
    ((g.contMDiff_neg_mgradient hf) c) (isMIntegralCurve_negGradientFlow g hf)
    (neg_mgradient_eq_zero_of_mem_criticalPoints hc) hA t

end SymplecticGeometry

end
