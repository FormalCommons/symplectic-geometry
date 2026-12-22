/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap

/-!
# Derivatives of the time maps of the negative gradient flow in a box chart

Let `B` be a box chart at a critical point `c` of a `C²` function `f`
(`SymplecticGeometry.NegGradientBoxChart`), with chart `q = B.q`, and `φ` the negative gradient
flow of `f`. A map `F : B.stable × B.unstable → B.stable × B.unstable` that agrees on a box of
radius `δ` with the time-`s` map `q ∘ φ s ∘ q.symm` read through `B.addL`, such as a time map of
the semiflow of `SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`
(`Box/LambdaLemma.lean`), is differentiable at every point `x` of the open box that the chart
reads, and its derivative there is that of the time map at `B.addL x`, conjugated by the linear
equivalence `B.addEquiv`: on the open box, which is a neighbourhood of `x`, `F` is
`B.addEquiv.symm ∘ (q ∘ φ s ∘ q.symm) ∘ B.addL`.

With the chain rule for the time maps through three charts
(`SymplecticGeometry.fderiv_comp_negGradientFlow_add_comp_symm`), this cuts the derivative of a
time-`(v + u)` map into the derivative of `F` at the reading of the image at time `u`, composed
with the derivative of the time-`u` map: the step by which the derivative of a long time map is
written as a composite of derivatives of maps with the box estimates, along the orbit.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.hasFDerivAt_of_addL_eq_comp_negGradientFlow`: the
  derivative of a map that agrees on the box with a time map read through `B.addL`.
* `SymplecticGeometry.NegGradientBoxChart.addEquiv_symm_comp_fderiv_comp_negGradientFlow_add`: the
  derivative of the time-`(v + u)` map, read in `B.stable × B.unstable`, is the derivative of such
  a map for the time `v` at the reading of the image at time `u`, composed with the derivative of
  the time-`u` map read in `B.stable × B.unstable`.
-/

public section

open Bundle Filter Function Metric Set Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

namespace NegGradientBoxChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ} {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {c : M} (B : NegGradientBoxChart g hf c)

/-- **The derivative of the box flow is the derivative of the time map in the box chart.** Let
`F : B.stable × B.unstable → B.stable × B.unstable` agree on the box of radius `δ` with the
time-`s` map of the negative gradient flow `φ` read through `B.addL`:
`B.addL (F y) = q (φ s (B.read y))`. Let `x` lie in the open box, with `B.addL x` in the target of
the chart `q = B.q` and `φ s (B.read x)` in its source. Then `F` is differentiable at `x`, and its
derivative is the derivative of `q ∘ φ s ∘ q.symm` at `B.addL x`, conjugated by `B.addEquiv`. -/
theorem hasFDerivAt_of_addL_eq_comp_negGradientFlow
    {F : B.stable × B.unstable → B.stable × B.unstable} {s δ : ℝ} {x : B.stable × B.unstable}
    (hxq : B.addL x ∈ B.q.target) (hsx : negGradientFlow g hf s (B.read x) ∈ B.q.source) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (∀ y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
      B.addL (F y) = B.q (negGradientFlow g hf s (B.read y))) →
    x ∈ ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ →
    HasFDerivAt F ((B.addEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
      ((fderiv ℝ (B.q ∘ negGradientFlow g hf s ∘ B.q.symm) (B.addL x)).comp B.addL)) x := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hF hx
  have hq : B.q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) B.mem_maximalAtlas
  have hread : B.read x ∈ B.q.source := by
    rw [read_def]
    exact B.q.map_target hxq
  have hdiff := (contDiffAt_comp_negGradientFlow_comp_symm g hf le_rfl hf hq hq s hread
    hsx).differentiableAt one_ne_zero
  rw [read_def, B.q.right_inv hxq] at hdiff
  refine (B.addEquiv.symm.hasFDerivAt.comp x
    (hdiff.hasFDerivAt.comp x B.addL.hasFDerivAt)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hx] with y hy
  simp only [comp_apply]
  rw [← read_def, ← hF y ⟨ball_subset_closedBall hy.1, ball_subset_closedBall hy.2⟩,
    addEquiv_symm_addL_apply]

/-- **A step of the derivative of a time map along the orbit, in the box chart.** Let `φ` be the
negative gradient flow and `q = B.q`, and read the derivative at `B.addL x` of the time-`t` map
`q ∘ φ t ∘ q.symm` in `B.stable × B.unstable`, by composing it with `B.addEquiv.symm`. Let
`F : B.stable × B.unstable → B.stable × B.unstable` agree on the box of radius `δ` with the
time-`v` map read through `B.addL`, as in `hasFDerivAt_of_addL_eq_comp_negGradientFlow`. Let
`B.addL x` lie in the target of `q`, `φ u (B.read x)` and `φ (v + u) (B.read x)` in its source,
and let `y` be a point of the open box that reads as `φ u (B.read x)`:
`B.addL y = q (φ u (B.read x))`. Then the derivative of the time-`(v + u)` map, so read, is the
derivative of `F` at `y` composed with the derivative of the time-`u` map, so read.

For a semiflow `Φ` of the box chart, `F = Φ v` and `y = Φ u x`. -/
theorem addEquiv_symm_comp_fderiv_comp_negGradientFlow_add
    {F : B.stable × B.unstable → B.stable × B.unstable} {u v δ : ℝ}
    {x y : B.stable × B.unstable} (hxq : B.addL x ∈ B.q.target)
    (hux : negGradientFlow g hf u (B.read x) ∈ B.q.source)
    (hvux : negGradientFlow g hf (v + u) (B.read x) ∈ B.q.source)
    (hyx : B.addL y = B.q (negGradientFlow g hf u (B.read x))) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (∀ y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
      B.addL (F y) = B.q (negGradientFlow g hf v (B.read y))) →
    y ∈ ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ →
    (B.addEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf (v + u) ∘ B.q.symm) (B.addL x)) =
      (fderiv ℝ F y).comp ((B.addEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf u ∘ B.q.symm) (B.addL x))) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hF hy
  have hq : B.q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) B.mem_maximalAtlas
  have hread : B.read x ∈ B.q.source := by
    rw [read_def]
    exact B.q.map_target hxq
  have hready : B.read y = negGradientFlow g hf u (B.read x) := by
    rw [read_def, hyx, B.q.left_inv hux]
  have hyq : B.addL y ∈ B.q.target := hyx ▸ B.q.map_source hux
  have hvy : negGradientFlow g hf v (B.read y) ∈ B.q.source := by
    rwa [hready, ← Flow.map_add]
  have hchain := fderiv_comp_negGradientFlow_add_comp_symm g hf hq hq hq v u hread hux hvux
  rw [read_def, B.q.right_inv hxq, ← read_def, ← hyx] at hchain
  rw [(B.hasFDerivAt_of_addL_eq_comp_negGradientFlow hyq hvy hF hy).fderiv, hchain]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp

end NegGradientBoxChart

end SymplecticGeometry

end
