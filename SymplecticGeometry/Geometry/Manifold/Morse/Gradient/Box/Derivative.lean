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
flow of `f`. A map `F : B.stable × B.unstable → B.stable × B.unstable` that agrees near a point
`x` with the time-`s` map `q ∘ φ s ∘ q.symm` read through `B.addL` is differentiable at `x`, if
the chart reads `x` and its image, and its derivative there is that of the time map at
`B.addL x`, conjugated by the linear equivalence `B.addLEquiv`: near `x`, `F` is
`B.addLEquiv.symm ∘ (q ∘ φ s ∘ q.symm) ∘ B.addL`. This applies at each point of the open box to a
time map of the semiflow of
`SymplecticGeometry.exists_flowBoxEstimates_comp_negGradientFlow_comp_symm`
(`Box/LambdaLemma.lean`), which agrees with the time map on the closed box.

With the chain rule for the time maps through three charts
(`SymplecticGeometry.fderiv_comp_negGradientFlow_add_comp_symm`), this cuts the derivative of a
time-`(v + u)` map into the derivative of `F` at the reading of the image at time `u`, composed
with the derivative of the time-`u` map: the step by which the derivative of a long time map is
written as a composite of derivatives of maps with the box estimates, along the orbit.

## Main results

* `SymplecticGeometry.NegGradientBoxChart.hasFDerivAt_of_addL_eq_comp_negGradientFlow`: the
  derivative of a map that agrees near a point with a time map read through `B.addL`.
* `SymplecticGeometry.NegGradientBoxChart.addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add`: the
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
`F : B.stable × B.unstable → B.stable × B.unstable` agree near `x` with the time-`s` map of the
negative gradient flow `φ` read through `B.addL`: `B.addL (F y) = q (φ s (B.read y))` for `y`
near `x`. Let `B.addL x` lie in the target of the chart `q = B.q` and `φ s (B.read x)` in its
source. Then `F` is differentiable at `x`, and its derivative is the derivative of
`q ∘ φ s ∘ q.symm` at `B.addL x`, conjugated by `B.addLEquiv`.

The hypothesis on `F` holds when `F` agrees with the time map on the closed box of radius `δ` and
`x` lies in the open box, which is a neighbourhood of `x`. -/
theorem hasFDerivAt_of_addL_eq_comp_negGradientFlow
    {F : B.stable × B.unstable → B.stable × B.unstable} {s : ℝ} {x : B.stable × B.unstable}
    (hxq : B.addL x ∈ B.q.target) (hsx : negGradientFlow g hf s (B.read x) ∈ B.q.source) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (∀ᶠ y in 𝓝 x, B.addL (F y) = B.q (negGradientFlow g hf s (B.read y))) →
    HasFDerivAt F ((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
      ((fderiv ℝ (B.q ∘ negGradientFlow g hf s ∘ B.q.symm) (B.addL x)).comp B.addL)) x := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hF
  have hq : B.q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) B.mem_maximalAtlas
  have hdiff := (contDiffAt_comp_negGradientFlow_comp_symm g hf le_rfl hf hq hq s
    (B.read_mem_source hxq) hsx).differentiableAt one_ne_zero
  rw [B.apply_read hxq] at hdiff
  refine (B.addLEquiv.symm.hasFDerivAt.comp x
    (hdiff.hasFDerivAt.comp x B.addL.hasFDerivAt)).congr_of_eventuallyEq ?_
  filter_upwards [hF] with y hy
  simp only [comp_apply]
  rw [← read_def, ← hy, addLEquiv_symm_addL]

/-- **A step of the derivative of a time map along the orbit, in the box chart.** Let `φ` be the
negative gradient flow and `q = B.q`, and read the derivative at `B.addL x` of the time-`t` map
`q ∘ φ t ∘ q.symm` in `B.stable × B.unstable`, by composing it with `B.addLEquiv.symm`. Let
`B.addL x` lie in the target of `q`, `φ u (B.read x)` and `φ (v + u) (B.read x)` in its source,
and let `y` read as `φ u (B.read x)`: `B.addL y = q (φ u (B.read x))`. Let
`F : B.stable × B.unstable → B.stable × B.unstable` agree near `y` with the time-`v` map read
through `B.addL`, as in `hasFDerivAt_of_addL_eq_comp_negGradientFlow`. Then the derivative of
the time-`(v + u)` map, so read, is the derivative of `F` at `y` composed with the derivative of
the time-`u` map, so read.

For a semiflow `Φ` of the box chart, `F = Φ v` and `y = Φ u x`, a point of the open box. -/
theorem addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add
    {F : B.stable × B.unstable → B.stable × B.unstable} {u v : ℝ}
    {x y : B.stable × B.unstable} (hxq : B.addL x ∈ B.q.target)
    (hux : negGradientFlow g hf u (B.read x) ∈ B.q.source)
    (hvux : negGradientFlow g hf (v + u) (B.read x) ∈ B.q.source)
    (hyx : B.addL y = B.q (negGradientFlow g hf u (B.read x))) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (∀ᶠ z in 𝓝 y, B.addL (F z) = B.q (negGradientFlow g hf v (B.read z))) →
    (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf (v + u) ∘ B.q.symm) (B.addL x)) =
      (fderiv ℝ F y).comp ((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf u ∘ B.q.symm) (B.addL x))) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hF
  have hq : B.q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by norm_num) B.mem_maximalAtlas
  have hyq : B.addL y ∈ B.q.target := hyx ▸ B.q.map_source hux
  have hready : B.read y = negGradientFlow g hf u (B.read x) :=
    B.read_eq_of_addL_eq_apply hux hyx
  have hvy : negGradientFlow g hf v (B.read y) ∈ B.q.source := by
    rwa [hready, ← Flow.map_add]
  have hchain := fderiv_comp_negGradientFlow_add_comp_symm g hf hq hq hq v u
    (B.read_mem_source hxq) hux hvux
  rw [B.apply_read hxq, ← hyx] at hchain
  rw [(B.hasFDerivAt_of_addL_eq_comp_negGradientFlow hyq hvy hF).fderiv, hchain]
  refine ContinuousLinearMap.ext fun w ↦ ?_
  simp

end NegGradientBoxChart

end SymplecticGeometry

end
