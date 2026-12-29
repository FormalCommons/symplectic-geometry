/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Basic
public import SymplecticGeometry.Dynamics.LambdaLemma.Flow
public import TauCeti.Geometry.Manifold.Morse.Index
public import SymplecticGeometry.Analysis.Normed.Operator.ConeGraph
import SymplecticGeometry.Algebra.Order.Archimedean.Basic
import SymplecticGeometry.Dynamics.Flow.Chart
import SymplecticGeometry.Dynamics.LambdaLemma.Derivative
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.Flow
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.LambdaLemma
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeMap
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.TimeS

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

Chaining these steps over pieces of length at most `1` of `[0, t]`, and applying at each piece
`SymplecticGeometry.BoxEstimates.mapsConeGraphs_of_hasFDerivAt`
(`Dynamics/LambdaLemma/Derivative.lean`) to the time map of the semiflow, shows that the
derivative of the time-`t` map along an orbit segment that stays in the open box maps the graph
of every linear map `B.unstable →L[ℝ] B.stable` of norm at most `L` onto the graph of another:
the step of the λ-lemma that follows tangent spaces, for the negative gradient flow
([PalisdeMelo1982], Chapter 2, §7).

## Main results

* `SymplecticGeometry.NegGradientBoxChart.hasFDerivAt_of_addL_eq_comp_negGradientFlow`: the
  derivative of a map that agrees near a point with a time map read through `B.addL`.
* `NegGradientBoxChart.continuousAt_addLEquiv_symm_comp_fderiv_comp_negGradientFlow_comp_addL`:
  the derivative of the time-`t` map at `B.addL x`, read as a linear map of
  `B.stable × B.unstable`, is continuous in `(t, x)`. It is
  `SymplecticGeometry.continuousAt_fderiv_comp_negGradientFlow_comp_symm` (`Box/TimeMap.lean`),
  conjugated by `B.addLEquiv`.
* `NegGradientBoxChart.addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add_comp_addL`: the
  derivative of the time-`(v + u)` map, read in `B.stable × B.unstable`, is that of the time-`v`
  map at the reading of the image at time `u` composed with that of the time-`u` map, both so read.
* `SymplecticGeometry.NegGradientBoxChart.addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add`: the
  derivative of the time-`(v + u)` map, read in `B.stable × B.unstable`, is the derivative of such
  a map for the time `v` at the reading of the image at time `u`, composed with the derivative of
  the time-`u` map read in `B.stable × B.unstable`.
* `NegGradientBoxChart.differentiableAt_and_addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add`:
  the same split, for a map that agrees with the time-`v` map on a closed box and the reading of
  the image at time `u` in the open box, with the differentiability of that map there.
* `NegGradientBoxChart.exists_list_forall_hasFDerivAt_and_eq_list_prod_comp`: along an orbit
  segment in the open box, the derivative of a long time map is a composite of derivatives of the
  time-one map at the readings of the orbit, after that of a short time map.
* `NegGradientBoxChart.mapsConeGraphs_of_flowBoxEstimates`:
  for a map `Φ` that agrees with the time maps on a closed box and has the box estimates there,
  the derivative of the time-`t` map, `t ≥ 0`, along an orbit segment in the open box keeps
  graphs of linear maps of norm at most `L`. Both it and the next result for the stable axis
  apply `NegGradientBoxChart.mapsConeGraphs_of_forall_hasFDerivAt`, which chains the steps.
* `NegGradientBoxChart.mapsConeGraphs_of_flowBoxEstimates_of_readUnstable_eq_zero`: when
  the readings of the orbit segment also lie on the stable axis `y = 0`, the derivative keeps graphs
  of linear maps of norm at most `R`, for every `R ≥ L`, by
  `SymplecticGeometry.BoxEstimates.mapsConeGraphs_of_hasFDerivAt_of_snd_eq_zero`.
* `NegGradientBoxChart.fst_addLEquiv_symm_q_negGradientFlow_eq_zero`: when the time maps of `Φ`
  keep the unstable axis, the readings of an orbit segment in the open box that starts on that
  axis stay on it.
* `NegGradientBoxChart.mapsConeGraphs_zero_of_flowBoxEstimates_of_fst_eq_zero`: when the orbit
  segment starts on the unstable axis `x = 0`, its readings stay there, and the derivative maps
  the unstable factor onto itself, by
  `SymplecticGeometry.BoxEstimates.mapsConeGraphs_zero_of_hasFDerivAt_of_fst_eq_zero`.
* `SymplecticGeometry.NegGradientBoxChart.exists_forall_mapsConeGraphs_of_readUnstable_eq_zero`:
  for every `σ > 0` there is a slope bound `L ≥ σ` such that, on every small box, the derivative
  along orbit segments on the stable axis keeps graphs of linear maps of norm at most `R`, for
  every `R ≥ L`.
* `SymplecticGeometry.NegGradientBoxChart.eventually_forall_mapsConeGraphs`: for every slope
  `S > 0`, however small, the derivative keeps graphs of linear maps of norm at most `S` on every
  small enough box, since the time-`s` maps have the box estimates with slope bound `S` there
  (`SymplecticGeometry.exists_boxEstimates_comp_negGradientFlow_comp_symm`, `Box/TimeS.lean`).
* `NegGradientBoxChart.exists_forall_ge_mapsConeGraphs_of_readUnstable_eq_zero`: along the stable
  axis, for every `η > 0` and every slope `S₀`, once `t` is large the derivative of the time-`t`
  map maps graphs of slope at most `S₀` onto graphs of slope at most `η`, on every small box, the
  boxes not depending on `S₀`. The first piece, of length less than `1`, keeps slope
  `max S₀ L`; each unit step after it applies the slope
  recursion `R ↦ (k R + ε) / m` of the time-one map, which
  `ContinuousLinearMap.exists_forall_mapsConeGraphs_list_prod` iterates below `η`, since the
  time-one estimates hold with `ε / (m - k) < η`.
* `NegGradientBoxChart.eventually_map_range_zero_prod_eq_of_fst_eq_zero`: along the unstable
  axis, on every small box, the derivative of the time-`t` map maps the unstable factor onto
  itself.

## References

* [J. Palis and W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7 (the λ-lemma).
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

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
  have hq := B.mem_maximalAtlas_one
  have hdiff := (contDiffAt_comp_negGradientFlow_comp_symm g hf le_rfl hf hq hq s
    (B.read_mem_source hxq) hsx).differentiableAt one_ne_zero
  rw [B.apply_read hxq] at hdiff
  refine (B.addLEquiv.symm.hasFDerivAt.comp x
    (hdiff.hasFDerivAt.comp x B.addL.hasFDerivAt)).congr_of_eventuallyEq ?_
  filter_upwards [hF] with y hy
  simp only [comp_apply]
  rw [← read_def, ← hy, addLEquiv_symm_addL]

/-- **The derivative of the time maps in a box chart is continuous in the time and the point.**
Let `φ` be the negative gradient flow and `q = B.q`, and read the derivative at `B.addL x` of the
time-`t` map `q ∘ φ t ∘ q.symm` as a linear map of `B.stable × B.unstable`, by conjugating it by
`B.addLEquiv`. If `B.addL x₀` lies in the target of `q` and `φ t₀ (B.read x₀)` in its source, then
this linear map depends continuously on `(t, x)` at `(t₀, x₀)`. -/
theorem continuousAt_addLEquiv_symm_comp_fderiv_comp_negGradientFlow_comp_addL {t₀ : ℝ}
    {x₀ : B.stable × B.unstable} (hx₀ : B.addL x₀ ∈ B.q.target)
    (ht₀ : negGradientFlow g hf t₀ (B.read x₀) ∈ B.q.source) :
    ContinuousAt (fun p : ℝ × (B.stable × B.unstable) ↦
      ((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf p.1 ∘ B.q.symm) (B.addL p.2))).comp B.addL)
      (t₀, x₀) := by
  have h := continuousAt_fderiv_comp_negGradientFlow_comp_symm g hf B.mem_maximalAtlas_one
    B.mem_maximalAtlas_one hx₀ (by rwa [← read_def])
  have hL : ContinuousAt (fun p : ℝ × (B.stable × B.unstable) ↦ (p.1, B.addL p.2)) (t₀, x₀) := by
    fun_prop
  have hD : ContinuousAt (fun p : ℝ × (B.stable × B.unstable) ↦
      fderiv ℝ (B.q ∘ negGradientFlow g hf p.1 ∘ B.q.symm) (B.addL p.2)) (t₀, x₀) :=
    ContinuousAt.comp (f := fun p : ℝ × (B.stable × B.unstable) ↦ (p.1, B.addL p.2))
      (x := (t₀, x₀)) h hL
  -- The conjugation by `B.addLEquiv` is a continuous linear equivalence of the spaces of operators.
  refine ((B.addLEquiv.symm.arrowCongr B.addLEquiv.symm).continuous.continuousAt.comp hD).congr
    (Eventually.of_forall fun p ↦ ContinuousLinearMap.ext fun v ↦ ?_)
  simp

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
  have hq := B.mem_maximalAtlas_one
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

/-- **A step of the derivative along an orbit in the open box.** Let `B.addL x` lie in the target
of the chart `q = B.q`, `φ u (B.read x)` and `φ (v + u) (B.read x)` in its source, and let the
reading `y = B.addLEquiv.symm (q (φ u (B.read x)))` lie in the open box of radius `δ`. Let
`F : B.stable × B.unstable → B.stable × B.unstable` agree on the closed box of radius `δ` with the
time-`v` map read through `B.addL`. Then `F` is differentiable at `y`, and the derivative of the
time-`(v + u)` map, read in `B.stable × B.unstable`, is the derivative of `F` at `y` composed with
the derivative of the time-`u` map, so read. -/
theorem differentiableAt_and_addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add
    {F : B.stable × B.unstable → B.stable × B.unstable} {δ u v : ℝ}
    {x : B.stable × B.unstable} (hxq : B.addL x ∈ B.q.target)
    (hux : negGradientFlow g hf u (B.read x) ∈ B.q.source)
    (hvux : negGradientFlow g hf (v + u) (B.read x) ∈ B.q.source) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
      ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ →
    (∀ z ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
      B.addL (F z) = B.q (negGradientFlow g hf v (B.read z))) →
    DifferentiableAt ℝ F (B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x)))) ∧
      (B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
          (fderiv ℝ (B.q ∘ negGradientFlow g hf (v + u) ∘ B.q.symm) (B.addL x)) =
        (fderiv ℝ F (B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))))).comp
          ((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
            (fderiv ℝ (B.q ∘ negGradientFlow g hf u ∘ B.q.symm) (B.addL x))) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hy hΦ
  set y := B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x)))
  have hyx : B.addL y = B.q (negGradientFlow g hf u (B.read x)) := B.addL_addLEquiv_symm _
  have hyq : B.addL y ∈ B.q.target := hyx ▸ B.q.map_source hux
  have hvy : negGradientFlow g hf v (B.read y) ∈ B.q.source := by
    rwa [read_def, hyx, B.q.left_inv hux, ← Flow.map_add]
  have hF : ∀ᶠ z in 𝓝 y, B.addL (F z) = B.q (negGradientFlow g hf v (B.read z)) := by
    filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hy] with z hz
    exact hΦ z ⟨ball_subset_closedBall hz.1, ball_subset_closedBall hz.2⟩
  exact ⟨(B.hasFDerivAt_of_addL_eq_comp_negGradientFlow hyq hvy hF).differentiableAt,
    B.addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add hxq hux hvux hyx hF⟩

/-- **The derivative of the time maps along an orbit, read in the box chart.** Let `φ` be the
negative gradient flow and `q = B.q`, and read the derivative at `B.addL x` of the time-`t` map
`q ∘ φ t ∘ q.symm` as a linear map of `B.stable × B.unstable`, by conjugating it by
`B.addLEquiv`. Let `B.addL x` lie in the target of `q`, and `φ u (B.read x)` and
`φ (v + u) (B.read x)` in its source. Then the derivative of the time-`(v + u)` map at `x`, so
read, is the derivative of the time-`v` map at the reading
`B.addLEquiv.symm (q (φ u (B.read x)))` of `φ u (B.read x)`, so read, composed with that of the
time-`u` map at `x`. -/
theorem addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add_comp_addL {u v : ℝ}
    {x : B.stable × B.unstable} (hxq : B.addL x ∈ B.q.target)
    (hux : negGradientFlow g hf u (B.read x) ∈ B.q.source)
    (hvux : negGradientFlow g hf (v + u) (B.read x) ∈ B.q.source) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf (v + u) ∘ B.q.symm) (B.addL x))).comp B.addL =
      (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf v ∘ B.q.symm)
          (B.addL (B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))))))).comp
            B.addL).comp
        (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
          (fderiv ℝ (B.q ∘ negGradientFlow g hf u ∘ B.q.symm) (B.addL x))).comp B.addL) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hq := B.mem_maximalAtlas_one
  have hchain := fderiv_comp_negGradientFlow_add_comp_symm g hf hq hq hq v u
    (B.read_mem_source hxq) hux hvux
  rw [B.apply_read hxq] at hchain
  rw [hchain, addL_addLEquiv_symm]
  ext w <;> simp

/-- **The derivative of a long time map keeps graphs of slope at most `S`, step by step.** Let
`Φ` agree on the closed box of radius `δ` with the time-`s` maps of the negative gradient flow `φ`
read through `B.addL`, for `0 < s ≤ 1`, and let `U` be a subset of the open box of radius `δ` at
each point of which the derivative of each such `Φ s` keeps graphs of linear maps of norm at most
`S`. Let `t ≥ 0`, let `B.addL x` lie in the target of the chart `q = B.q`, and let the orbit
`φ u (B.read x)`, `u ∈ [0, t]`, stay in the source of `q` with readings
`B.addLEquiv.symm (q (φ u (B.read x)))` in `U`. Then the derivative at `B.addL x` of the time map
`q ∘ φ t ∘ q.symm`, read in `B.stable × B.unstable`, maps the graph of every linear map
`τ : B.unstable →L[ℝ] B.stable` with `‖τ‖₊ ≤ S` onto the graph of a linear map `τ'` with
`‖τ'‖₊ ≤ S`. -/
theorem mapsConeGraphs_of_forall_hasFDerivAt
    {Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable} {δ : ℝ} {S : ℝ≥0}
    {U : Set (B.stable × B.unstable)}
    {t : ℝ} (ht : 0 ≤ t) {x : B.stable × B.unstable} (hxq : B.addL x ∈ B.q.target) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    U ⊆ ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ →
    (∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        B.addL (Φ s y) = B.q (negGradientFlow g hf s (B.read y))) →
    (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ U, ∀ D, HasFDerivAt (Φ s) D y → D.MapsConeGraphs S S) →
    (∀ u ∈ Icc 0 t, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
      B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈ U) →
    ContinuousLinearMap.MapsConeGraphs (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
      (fderiv ℝ (B.q ∘ negGradientFlow g hf t ∘ B.q.symm) (B.addL x))).comp B.addL) S S := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hU hΦ hΦU hxt
  refine forall_mem_Icc_of_step (P := fun u ↦ ContinuousLinearMap.MapsConeGraphs
      (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf u ∘ B.q.symm) (B.addL x))).comp B.addL) S S)
    one_pos ?_ (fun u hu v hv huv hP ↦ ?_) t ⟨ht, le_rfl⟩
  · -- At time zero the derivative, read in `B.stable × B.unstable`, is the identity.
    have hid : (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf 0 ∘ B.q.symm) (B.addL x))).comp B.addL) =
        ContinuousLinearMap.id ℝ (B.stable × B.unstable) := by
      rw [(negGradientFlow g hf).fderiv_comp_zero_comp_symm hxq]
      ext w <;> simp
    rw [hid]
    exact ContinuousLinearMap.mapsConeGraphs_id S
  · -- The reading `y` of the orbit at time `u` lies in the open box, where `Φ v` agrees with the
    -- time-`v` map; split the derivative at time `v + u` there.
    have hu' : u ∈ Icc 0 t := ⟨hu, by linarith [hv.1]⟩
    obtain ⟨hux, hyU⟩ := hxt u hu'
    have hy := hU hyU
    obtain ⟨hvux, -⟩ := hxt (v + u) ⟨by linarith [hv.1], by linarith⟩
    obtain ⟨hD, hsplit⟩ :=
      B.differentiableAt_and_addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add hxq hux hvux hy
        (hΦ v hv)
    rw [hsplit, ContinuousLinearMap.comp_assoc]
    exact (hΦU v hv _ hyU _ hD.hasFDerivAt).comp hP

/-- **The derivative of a long time map keeps graphs of slope at most `L`, for one radius.** Let
`Φ` agree on the closed box of radius `δ` with the time-`s` maps of the negative gradient flow `φ`
read through `B.addL`, for `0 < s ≤ 1`, and let its time-`s` maps satisfy
`SymplecticGeometry.FlowBoxEstimates Φ δ L`. Let `t ≥ 0`, let `B.addL x` lie in the target of the
chart `q = B.q`, and let the orbit `φ u (B.read x)`, `u ∈ [0, t]`, stay in the source of `q`
with readings `B.addLEquiv.symm (q (φ u (B.read x)))` in the open box of radius `δ`. Then the
derivative at `B.addL x` of the time map `q ∘ φ t ∘ q.symm`, read in `B.stable × B.unstable`,
maps the graph of every linear map `τ : B.unstable →L[ℝ] B.stable` with `‖τ‖₊ ≤ L` onto the graph
of a linear map `τ'` with `‖τ'‖₊ ≤ L`. -/
theorem mapsConeGraphs_of_flowBoxEstimates
    {Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable} {δ : ℝ} {L : ℝ≥0} {t : ℝ}
    (ht : 0 ≤ t) {x : B.stable × B.unstable} (hxq : B.addL x ∈ B.q.target) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        B.addL (Φ s y) = B.q (negGradientFlow g hf s (B.read y))) →
    FlowBoxEstimates Φ δ L →
    (∀ u ∈ Icc 0 t, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
      B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
        ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
    ContinuousLinearMap.MapsConeGraphs (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
      (fderiv ℝ (B.q ∘ negGradientFlow g hf t ∘ B.q.symm) (B.addL x))).comp B.addL) L L := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hΦ hΦs hxt
  refine B.mapsConeGraphs_of_forall_hasFDerivAt ht hxq subset_rfl hΦ (fun s hs y hy D hD ↦ ?_) hxt
  obtain ⟨_, _, _, _, -, hm, hmS, hS, hest⟩ := hΦs.exists_boxEstimates s hs
  exact hest.mapsConeGraphs_of_hasFDerivAt hy hD (zero_lt_one.trans hm) hmS hS

/-- **Along the stable axis, the derivative of a long time map keeps graphs of every slope
`R ≥ L`, for one radius.** Let `Φ` agree on the closed box of radius `δ` with the time-`s` maps of
the negative gradient flow `φ` read through `B.addL`, for `0 < s ≤ 1`, and let its time-`s` maps
satisfy `SymplecticGeometry.FlowBoxEstimates Φ δ L`. Let `L ≤ R`, `t ≥ 0`, let `B.addL x` lie in
the target of the chart `q = B.q`, and let the orbit `φ u (B.read x)`, `u ∈ [0, t]`, stay in the
source of `q` with readings `B.addLEquiv.symm (q (φ u (B.read x)))` in the open box of radius `δ`
and on its stable axis: their unstable coordinate `B.readUnstable (φ u (B.read x))` is `0`. Then
the derivative at `B.addL x` of the time map `q ∘ φ t ∘ q.symm`, read in `B.stable × B.unstable`,
maps the graph of every linear map `τ : B.unstable →L[ℝ] B.stable` with `‖τ‖₊ ≤ R` onto the graph
of a linear map `τ'` with `‖τ'‖₊ ≤ R`. -/
theorem mapsConeGraphs_of_flowBoxEstimates_of_readUnstable_eq_zero
    {Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable} {δ : ℝ} {L R : ℝ≥0} (hLR : L ≤ R)
    {t : ℝ} (ht : 0 ≤ t) {x : B.stable × B.unstable} (hxq : B.addL x ∈ B.q.target) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        B.addL (Φ s y) = B.q (negGradientFlow g hf s (B.read y))) →
    FlowBoxEstimates Φ δ L →
    (∀ u ∈ Icc 0 t, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
      B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
        ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ ∧
      B.readUnstable (negGradientFlow g hf u (B.read x)) = 0) →
    ContinuousLinearMap.MapsConeGraphs (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
      (fderiv ℝ (B.q ∘ negGradientFlow g hf t ∘ B.q.symm) (B.addL x))).comp B.addL) R R := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hΦ hΦs hxt
  refine B.mapsConeGraphs_of_forall_hasFDerivAt (U := ball (0 : B.stable) δ ×ˢ
      ball (0 : B.unstable) δ ∩ {y | y.2 = 0}) ht hxq inter_subset_left hΦ
    (fun s hs y hy D hD ↦ ?_) fun u hu ↦ ⟨(hxt u hu).1, (hxt u hu).2.1,
      (congrArg Prod.snd (B.addLEquiv_symm_q _)).trans (hxt u hu).2.2⟩
  obtain ⟨k, m, ε, _, hk, hm, hmS, hS, hest⟩ := hΦs.exists_boxEstimates s hs
  -- From `k ≤ m`, `m + ε (1 + L) ≤ ‖B⁻¹‖⁻¹` and `k L + ε ≤ m L` follow `m + ε ≤ ‖B⁻¹‖⁻¹` and
  -- `k R + ε ≤ m R`.
  have hmε : m + ε ≤ _ := le_trans (add_le_add_right
    (le_mul_of_one_le_right (zero_le) (le_add_of_nonneg_right (zero_le))) m) hmS
  have hR : k * R + ε ≤ m * R := by
    obtain ⟨d, rfl⟩ := exists_add_of_le hLR
    calc k * (L + d) + ε = k * L + ε + k * d := by ring
      _ ≤ m * L + m * d := by gcongr; exact hk.trans hm.le
      _ = m * (L + d) := by ring
  exact hest.mapsConeGraphs_of_hasFDerivAt_of_snd_eq_zero hy.1 hy.2 hD (zero_lt_one.trans hm) hmε
    hR

/-- **The readings of an orbit that starts on the unstable axis stay on it.** Let `Φ` agree on the
closed box of radius `δ` with the time-`s` maps of the negative gradient flow `φ` read through
`B.addL`, for `0 < s ≤ 1`, and let each such `Φ s` map every point `(0, y)` with `‖y‖ ≤ δ` to a
point with first coordinate `0`. Let `x.1 = 0`, with `B.addL x` in the target of the chart
`q = B.q`, and let the orbit `φ u (B.read x)`, `u ∈ [0, t]`, stay in the source of `q` with
readings `B.addLEquiv.symm (q (φ u (B.read x)))` in the open box of radius `δ`. Then each of these
readings has first coordinate `0`. -/
theorem fst_addLEquiv_symm_q_negGradientFlow_eq_zero
    {Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable} {δ : ℝ} {t : ℝ}
    {x : B.stable × B.unstable} (hxq : B.addL x ∈ B.q.target) (hx : x.1 = 0) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        B.addL (Φ s y) = B.q (negGradientFlow g hf s (B.read y))) →
    (∀ s ∈ Ioc (0 : ℝ) 1, ∀ y ∈ closedBall (0 : B.unstable) δ, (Φ s (0, y)).1 = 0) →
    (∀ u ∈ Icc 0 t, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
      B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
        ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
    ∀ u ∈ Icc 0 t, (B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x)))).1 = 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hΦ hΦa hxt
  -- The reading at time `v + u` is the image under `Φ v` of the reading at time `u`, and `Φ v`
  -- keeps the unstable axis.
  refine forall_mem_Icc_of_step one_pos ?_ fun u hu v hv huv hP ↦ ?_
  · rw [Flow.map_zero_apply, B.addLEquiv_symm_q_read hxq, hx]
  · obtain ⟨hux, hyU⟩ := hxt u ⟨hu, by linarith [hv.1]⟩
    set y := B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x)))
    have hready : B.read y = negGradientFlow g hf u (B.read x) :=
      B.read_eq_of_addL_eq_apply hux (B.addL_addLEquiv_symm _)
    have hyc : y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ :=
      ⟨ball_subset_closedBall hyU.1, ball_subset_closedBall hyU.2⟩
    have hstep := hΦ v hv y hyc
    rw [hready, ← Flow.map_add] at hstep
    rw [← hstep, addLEquiv_symm_addL]
    have hy : ((0 : B.stable), y.2) = y := Prod.ext hP.symm rfl
    simpa only [hy] using hΦa v hv y.2 hyc.2

/-- **Along the unstable axis, the derivative of a long time map keeps the unstable factor, for
one radius.** Let `Φ` agree on the closed box of radius `δ` with the time-`s` maps of the negative
gradient flow `φ` read through `B.addL`, for `0 < s ≤ 1`, and let its time-`s` maps satisfy
`SymplecticGeometry.FlowBoxEstimates Φ δ L`. Let `t ≥ 0`, let `x` lie on the unstable axis,
`x.1 = 0`, with `B.addL x` in the target of the chart `q = B.q`, and let the orbit
`φ u (B.read x)`, `u ∈ [0, t]`, stay in the source of `q` with readings
`B.addLEquiv.symm (q (φ u (B.read x)))` in the open box of radius `δ`. Then the derivative at
`B.addL x` of the time map `q ∘ φ t ∘ q.symm`, read in `B.stable × B.unstable`, maps the unstable
factor, the graph of the zero map `B.unstable →L[ℝ] B.stable`, onto itself. -/
theorem mapsConeGraphs_zero_of_flowBoxEstimates_of_fst_eq_zero
    {Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable} {δ : ℝ} {L : ℝ≥0} {t : ℝ}
    (ht : 0 ≤ t) {x : B.stable × B.unstable} (hxq : B.addL x ∈ B.q.target) (hx : x.1 = 0) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (∀ s ∈ Ioc (0 : ℝ) 1,
      ∀ y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        B.addL (Φ s y) = B.q (negGradientFlow g hf s (B.read y))) →
    FlowBoxEstimates Φ δ L →
    (∀ u ∈ Icc 0 t, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
      B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
        ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
    ContinuousLinearMap.MapsConeGraphs (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
      (fderiv ℝ (B.q ∘ negGradientFlow g hf t ∘ B.q.symm) (B.addL x))).comp B.addL) 0 0 := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hΦ hΦs hxt
  have hax := B.fst_addLEquiv_symm_q_negGradientFlow_eq_zero hxq hx hΦ (fun s hs ↦ by
    obtain ⟨_, _, _, _, -, -, -, -, hest⟩ := hΦs.exists_boxEstimates s hs
    exact hest.fst_apply_zero_left) hxt
  refine B.mapsConeGraphs_of_forall_hasFDerivAt (U := ball (0 : B.stable) δ ×ˢ
      ball (0 : B.unstable) δ ∩ {y | y.1 = 0}) ht hxq inter_subset_left hΦ
    (fun s hs y hy D hD ↦ ?_) fun u hu ↦ ⟨(hxt u hu).1, (hxt u hu).2, hax u hu⟩
  obtain ⟨k, m, ε, _, -, hm, hmS, -, hest⟩ := hΦs.exists_boxEstimates s hs
  -- From `m + ε (1 + L) ≤ ‖B⁻¹‖⁻¹` follows `m + ε ≤ ‖B⁻¹‖⁻¹`.
  have hmε : m + ε ≤ _ := le_trans (add_le_add_right
    (le_mul_of_one_le_right (zero_le) (le_add_of_nonneg_right (zero_le))) m) hmS
  exact hest.mapsConeGraphs_zero_of_hasFDerivAt_of_fst_eq_zero hy.1 hy.2 hD
    (zero_lt_one.trans hm) hmε

/-- **Along the stable axis, the derivative of a long time map keeps graphs of every slope
`R ≥ L`.** Let `c` be a nondegenerate critical point of a `C²` function `f` whose Morse index is
neither `0` nor `finrank ℝ E`, `B` a box chart at `c` with chart `q = B.q`, and `φ` the negative
gradient flow. For every `σ > 0` there is a slope bound `L ≥ σ` such that for every small
`δ > 0`, every `R ≥ L`, every `t ≥ 0` and every `x` with `B.addL x` in the target of `q` whose
orbit `φ u (B.read x)`, `u ∈ [0, t]`, stays in the source of `q` with readings
`B.addLEquiv.symm (q (φ u (B.read x)))` in the open box of radius `δ` and with unstable
coordinate `B.readUnstable (φ u (B.read x)) = 0`, the derivative at `B.addL x` of the time map
`q ∘ φ t ∘ q.symm`, read in `B.stable × B.unstable`, maps the graph of every linear map
`τ : B.unstable →L[ℝ] B.stable` with `‖τ‖₊ ≤ R` onto the graph of a linear map `τ'` with
`‖τ'‖₊ ≤ R`. -/
theorem exists_forall_mapsConeGraphs_of_readUnstable_eq_zero
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ σ : ℝ≥0, 0 < σ → ∃ L ≥ σ, ∀ᶠ δ in 𝓝[>] 0, ∀ R ≥ L, ∀ t ≥ (0 : ℝ),
      ∀ x : B.stable × B.unstable, B.addL x ∈ B.q.target →
      (∀ u ∈ Icc 0 t, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ ∧
        B.readUnstable (negGradientFlow g hf u (B.read x)) = 0) →
      ContinuousLinearMap.MapsConeGraphs (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf t ∘ B.q.symm) (B.addL x))).comp B.addL) R R := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro σ hσ
  obtain ⟨Φ, hsum, -, -, hfwd, -⟩ := exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g hf hc
    hind hind' B
  obtain ⟨_, _, _, L, _, _, hσL, _, _, hev⟩ := hfwd σ 1 hσ one_pos
  refine ⟨L, hσL, ?_⟩
  filter_upwards [hsum, hev] with δ hδ hδ' R hLR t ht x hxq hxt
  exact B.mapsConeGraphs_of_flowBoxEstimates_of_readUnstable_eq_zero hLR ht hxq
    (fun s hs ↦ hδ s ⟨by linarith [hs.1], hs.2⟩) hδ'.flowBoxEstimates hxt

/-- **Along the unstable axis, the derivative of a long time map keeps the unstable factor.** Let
`c` be a nondegenerate critical point of a `C²` function `f` whose Morse index is neither `0` nor
`finrank ℝ E`, `B` a box chart at `c` with chart `q = B.q`, and `φ` the negative gradient flow.
For every small `δ > 0`, every `t ≥ 0` and every `x` on the unstable axis, `x.1 = 0`, with
`B.addL x` in the target of `q`, whose orbit `φ u (B.read x)`, `u ∈ [0, t]`, stays in the source
of `q` with readings `B.addLEquiv.symm (q (φ u (B.read x)))` in the open box of radius `δ`, the
derivative at `B.addL x` of the time map `q ∘ φ t ∘ q.symm`, read in `B.stable × B.unstable`,
maps the unstable factor, the graph `{(0, u)}` of the zero map `B.unstable →L[ℝ] B.stable`, onto
itself. -/
theorem eventually_map_range_zero_prod_eq_of_fst_eq_zero
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] 0, ∀ t ≥ (0 : ℝ), ∀ x : B.stable × B.unstable, B.addL x ∈ B.q.target →
      x.1 = 0 →
      (∀ u ∈ Icc 0 t, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
      Submodule.map ((((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
          (fderiv ℝ (B.q ∘ negGradientFlow g hf t ∘ B.q.symm) (B.addL x))).comp B.addL :
            B.stable × B.unstable →L[ℝ] B.stable × B.unstable) :
              B.stable × B.unstable →ₗ[ℝ] B.stable × B.unstable)
          (LinearMap.range ((0 : B.unstable →L[ℝ] B.stable).prod (.id ℝ B.unstable) :
            B.unstable →ₗ[ℝ] B.stable × B.unstable)) =
        LinearMap.range ((0 : B.unstable →L[ℝ] B.stable).prod (.id ℝ B.unstable) :
          B.unstable →ₗ[ℝ] B.stable × B.unstable) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  obtain ⟨Φ, hsum, -, -, hfwd, -⟩ := exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g hf hc
    hind hind' B
  obtain ⟨_, _, _, L, _, _, -, _, _, hev⟩ := hfwd 1 1 one_pos one_pos
  filter_upwards [hsum, hev] with δ hδ hδ' t ht x hxq hx hxt
  exact ContinuousLinearMap.mapsConeGraphs_zero_zero_iff.1
    (B.mapsConeGraphs_zero_of_flowBoxEstimates_of_fst_eq_zero ht hxq hx
      (fun s hs ↦ hδ s ⟨by linarith [hs.1], hs.2⟩) hδ'.flowBoxEstimates hxt)

/-- **On small boxes, the derivative of a long time map keeps graphs of any given slope.** Let `c`
be a nondegenerate critical point of positive Morse index of a `C²` function `f`, `B` a box chart
at `c` with chart `q = B.q`, and `φ` the negative gradient flow. Let `S > 0`, however small. Then
for every small `δ > 0`, every `t ≥ 0` and every `x` with `B.addL x` in the target of `q` whose
orbit `φ u (B.read x)`, `u ∈ [0, t]`, stays in the source of `q` with readings
`B.addLEquiv.symm (q (φ u (B.read x)))` in the open box of radius `δ`, the derivative at
`B.addL x` of the time map `q ∘ φ t ∘ q.symm`, read in `B.stable × B.unstable`, maps the graph of
every linear map `τ : B.unstable →L[ℝ] B.stable` with `‖τ‖₊ ≤ S` onto the graph of a linear map
`τ'` with `‖τ'‖₊ ≤ S`. The radius of the box depends on `S`. -/
theorem eventually_forall_mapsConeGraphs
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c) {S : ℝ≥0} (hS : 0 < S) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ᶠ δ in 𝓝[>] 0, ∀ t ≥ (0 : ℝ), ∀ x : B.stable × B.unstable, B.addL x ∈ B.q.target →
      (∀ u ∈ Icc 0 t, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
      ContinuousLinearMap.MapsConeGraphs (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf t ∘ B.q.symm) (B.addL x))).comp B.addL) S S := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The flow read in the box, and the box estimates of its time-`s` maps with slope bound `S`.
  obtain ⟨Φ, hΦ⟩ := B.exists_isBoxRead hc.mem_criticalPoints
  obtain ⟨r₁, hr₁, hflow⟩ := exists_boxEstimates_comp_negGradientFlow_comp_symm g hf hc hind B S hS
  have hpos : ∀ s ∈ Ioc (0 : ℝ) 1, s ∈ Icc (-1 : ℝ) 1 := fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
  filter_upwards [hΦ, Ioo_mem_nhdsGT hr₁] with δ h hδ₁ t ht x hxq hxt
  have hread := B.addL_apply_of_isBoxRead h
  exact B.mapsConeGraphs_of_flowBoxEstimates ht hxq (fun s hs ↦ hread s (hpos s hs))
    (hflow δ hδ₁.2.le Φ (fun s hs ↦ hread s (hpos s hs))
      (fun s hs ↦ h.fst_apply_zero_left s (hpos s hs))
      (fun s hs ↦ h.snd_apply_zero_right s (hpos s hs))) hxt

/-- **The derivative of a long time map as a composite of unit steps.** Let `Φ 1` agree on the
closed box of radius `δ` with the time-one map read through `B.addL`, and let the orbit
`φ u (B.read x)`, `u ∈ [0, t]`, stay in the source of `q = B.q` with readings in the open box of
radius `δ`. Then for `s ≥ 0` and `n` with `s + n ≤ t`, the derivative of the time-`(s + n)` map,
read in `B.stable × B.unstable`, is a composite of `n` derivatives of `Φ 1`, each at the reading
of the orbit at a time `u ∈ [s, s + n]`, after the derivative of the time-`s` map. -/
theorem exists_list_forall_hasFDerivAt_and_eq_list_prod_comp
    {Φ : ℝ → B.stable × B.unstable → B.stable × B.unstable} {δ : ℝ} {t : ℝ}
    {x : B.stable × B.unstable} (hxq : B.addL x ∈ B.q.target) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    (∀ y ∈ closedBall (0 : B.stable) δ ×ˢ closedBall (0 : B.unstable) δ,
        B.addL (Φ 1 y) = B.q (negGradientFlow g hf 1 (B.read y))) →
    (∀ u ∈ Icc 0 t, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
      B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
        ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
    ∀ (n : ℕ) (s : ℝ), 0 ≤ s → s + n ≤ t →
      ∃ l : List (B.stable × B.unstable →L[ℝ] B.stable × B.unstable), l.length = n ∧
        (∀ D ∈ l, ∃ u ∈ Icc s (s + n),
          HasFDerivAt (Φ 1) D (B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))))) ∧
        ((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
          (fderiv ℝ (B.q ∘ negGradientFlow g hf (s + n) ∘ B.q.symm) (B.addL x))).comp B.addL =
        l.prod ∘L ((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
          (fderiv ℝ (B.q ∘ negGradientFlow g hf s ∘ B.q.symm) (B.addL x))).comp B.addL := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro hΦ hxt n
  induction n with
  | zero => exact fun s _ _ ↦ ⟨[], rfl, by simp, by simp [ContinuousLinearMap.one_def]⟩
  | succ n ih =>
    intro s hs hst
    push_cast at hst
    obtain ⟨l, hl, hlD, hD⟩ := ih s hs (by linarith)
    -- The reading `y` of the orbit at time `u = s + n` lies in the open box, where `Φ 1` agrees
    -- with the time-one map; split the derivative at time `1 + u` there.
    obtain ⟨hux, hyU⟩ := hxt (s + n) ⟨by positivity, by linarith⟩
    obtain ⟨hvux, -⟩ := hxt (1 + (s + n)) ⟨by positivity, by linarith⟩
    obtain ⟨hDy, hsplit⟩ :=
      B.differentiableAt_and_addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add hxq hux hvux hyU hΦ
    refine ⟨fderiv ℝ (Φ 1) (B.addLEquiv.symm (B.q (negGradientFlow g hf (s + n) (B.read x)))) :: l,
      by simp [hl], fun D hD' ↦ ?_, ?_⟩
    · obtain rfl | hD' := List.mem_cons.1 hD'
      · exact ⟨s + n, ⟨by linarith, by push_cast; linarith⟩, hDy.hasFDerivAt⟩
      · obtain ⟨u, hu, h⟩ := hlD D hD'
        exact ⟨u, ⟨hu.1, by push_cast; linarith [hu.2]⟩, h⟩
    · rw [show s + ((n + 1 : ℕ) : ℝ) = 1 + (s + n) by push_cast; ring, hsplit,
        ContinuousLinearMap.comp_assoc, hD, List.prod_cons, ContinuousLinearMap.mul_def]
      exact (ContinuousLinearMap.comp_assoc _ _ _).symm

/-- **Along the stable axis, the derivative of a long time map drives slopes below any bound.**
Let `c` be a nondegenerate critical point of a `C²` function `f` whose Morse index is neither `0`
nor `finrank ℝ E`, `B` a box chart at `c` with chart `q = B.q`, and `φ` the negative gradient
flow. For every `η > 0` there is a time `N S₀` for each slope `S₀` such that for every small
`δ > 0`, chosen independently of `S₀`, every `S₀`, every `t ≥ N S₀` and every `x` with `B.addL x`
in the target of `q` whose orbit `φ u (B.read x)`, `u ∈ [0, t]`, stays in the source of `q` with
readings `B.addLEquiv.symm (q (φ u (B.read x)))` in the open box of radius `δ` and with unstable
coordinate `B.readUnstable (φ u (B.read x)) = 0`, the derivative at `B.addL x` of the time map
`q ∘ φ t ∘ q.symm`, read in `B.stable × B.unstable`, maps the graph of every linear map
`τ : B.unstable →L[ℝ] B.stable` with `‖τ‖₊ ≤ S₀` onto the graph of a linear map `τ'` with
`‖τ'‖₊ ≤ η`. -/
theorem exists_forall_ge_mapsConeGraphs_of_readUnstable_eq_zero
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ η : ℝ≥0, 0 < η → ∃ N : ℝ≥0 → ℕ, ∀ᶠ δ in 𝓝[>] 0, ∀ S₀ : ℝ≥0, ∀ t ≥ (N S₀ : ℝ),
      ∀ x : B.stable × B.unstable, B.addL x ∈ B.q.target →
      (∀ u ∈ Icc 0 t, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ ∧
        B.readUnstable (negGradientFlow g hf u (B.read x)) = 0) →
      ContinuousLinearMap.MapsConeGraphs (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf t ∘ B.q.symm) (B.addL x))).comp B.addL) S₀ η := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro η hη
  obtain ⟨Φ, hsum, -, -, hfwd, -⟩ := exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g hf hc
    hind hind' B
  obtain ⟨k, m, ε, L, T, -, -, -, hεm, hev⟩ := hfwd 1 (η / 2) one_pos (half_pos hη)
  -- The constants do not depend on the radius, and `k < 1 < m` holds at any one radius.
  obtain ⟨δ₀, hδ₀⟩ := hev.exists
  have hkm : k < m := hδ₀.κ_lt_one.trans hδ₀.one_lt_θ
  have hεη : ε / (m - k) < η :=
    ((div_le_iff₀ (tsub_pos_of_lt hkm)).2 hεm).trans_lt (half_lt_self hη)
  choose N hN using fun S₀ : ℝ≥0 ↦ ContinuousLinearMap.exists_forall_mapsConeGraphs_list_prod
    (Eₛ := B.stable) (Eᵤ := B.unstable) hkm hεη (max S₀ L)
  refine ⟨N, ?_⟩
  filter_upwards [hsum, hev] with δ hδ hslab S₀ t ht x hxq hxt
  -- Write `t = s + n` with `n = ⌊t⌋₊ ≥ N S₀` unit steps after a first piece of length `s ∈ [0, 1)`.
  have hs0 : 0 ≤ t - ⌊t⌋₊ := sub_nonneg.2 (Nat.floor_le ((Nat.cast_nonneg (N S₀)).trans ht))
  obtain ⟨l, hl, hlD, hD⟩ := B.exists_list_forall_hasFDerivAt_and_eq_list_prod_comp hxq
    (hδ 1 ⟨by norm_num, le_rfl⟩) (fun u hu ↦ ⟨(hxt u hu).1, (hxt u hu).2.1⟩) ⌊t⌋₊ (t - ⌊t⌋₊) hs0
    (by simp)
  rw [sub_add_cancel] at hD
  rw [hD]
  -- Each unit step is at a reading on the stable axis, so it is a step of the slope recursion.
  have hlD' : ∀ D ∈ l, ∀ R, D.MapsConeGraphs R ((k * R + ε) / m) := fun D hD' R ↦ by
    obtain ⟨u, hu, h⟩ := hlD D hD'
    rw [sub_add_cancel] at hu
    obtain ⟨-, hyU, hy0⟩ := hxt u ⟨hs0.trans hu.1, hu.2⟩
    exact hslab.boxEstimates.mapsConeGraphs_mul_add_div_of_hasFDerivAt_of_snd_eq_zero hyU
      ((congrArg Prod.snd (B.addLEquiv_symm_q _)).trans hy0) h
      (zero_lt_one.trans hslab.one_lt_θ) hslab.add_le R
  -- The first piece keeps slope `max S₀ L`, and the unit steps bring it below `η`.
  refine (hN S₀ l (hl ▸ Nat.le_floor ht) hlD').comp
    ((B.mapsConeGraphs_of_flowBoxEstimates_of_readUnstable_eq_zero (le_max_right S₀ L) hs0 hxq
      (fun r hr ↦ hδ r ⟨by linarith [hr.1], hr.2⟩) hslab.flowBoxEstimates fun u hu ↦
        hxt u ⟨hu.1, hu.2.trans (by linarith)⟩).mono (le_max_left _ _) le_rfl)

end NegGradientBoxChart

end SymplecticGeometry

end
