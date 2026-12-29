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
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Box.LambdaLemma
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
* `SymplecticGeometry.NegGradientBoxChart.addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add`: the
  derivative of the time-`(v + u)` map, read in `B.stable × B.unstable`, is the derivative of such
  a map for the time `v` at the reading of the image at time `u`, composed with the derivative of
  the time-`u` map read in `B.stable × B.unstable`.
* `NegGradientBoxChart.mapsConeGraphs_of_flowBoxEstimates`:
  for a map `Φ` that agrees with the time maps on a closed box and has the box estimates there,
  the derivative of the time-`t` map, `t ≥ 0`, along an orbit segment in the open box keeps
  graphs of linear maps of norm at most `L`. Both it and the next result for the stable axis
  apply `NegGradientBoxChart.mapsConeGraphs_of_forall_hasFDerivAt`, which chains the steps.
* `NegGradientBoxChart.mapsConeGraphs_of_flowBoxEstimates_of_readUnstable_eq_zero`: when
  the readings of the orbit segment also lie on the stable axis `y = 0`, the derivative keeps graphs
  of linear maps of norm at most `R`, for every `R ≥ L`, by
  `SymplecticGeometry.BoxEstimates.mapsConeGraphs_of_hasFDerivAt_of_snd_eq_zero`.
* `SymplecticGeometry.NegGradientBoxChart.exists_forall_mapsConeGraphs`:
  for every `σ > 0` there is such a slope bound `L ≥ σ` that works on every small box.
* `SymplecticGeometry.NegGradientBoxChart.exists_forall_mapsConeGraphs_of_readUnstable_eq_zero`:
  the same for orbit segments on the stable axis, with every slope bound `R ≥ L`.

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
    set y := B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x)))
    have hyx : B.addL y = B.q (negGradientFlow g hf u (B.read x)) :=
      B.addL_addLEquiv_symm _
    have hyq : B.addL y ∈ B.q.target := hyx ▸ B.q.map_source hux
    have hvy : negGradientFlow g hf v (B.read y) ∈ B.q.source := by
      rwa [read_def, hyx, B.q.left_inv hux, ← Flow.map_add]
    have hF : ∀ᶠ z in 𝓝 y, B.addL (Φ v z) = B.q (negGradientFlow g hf v (B.read z)) := by
      filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hy] with z hz
      exact hΦ v hv z ⟨ball_subset_closedBall hz.1, ball_subset_closedBall hz.2⟩
    have hD := B.hasFDerivAt_of_addL_eq_comp_negGradientFlow hyq hvy hF
    have hsplit := B.addLEquiv_symm_comp_fderiv_comp_negGradientFlow_add hxq hux hvux hyx hF
    rw [hsplit, ContinuousLinearMap.comp_assoc]
    exact (hΦU v hv y hyU _ hD.differentiableAt.hasFDerivAt).comp hP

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

/-- **The derivative of a long time map keeps graphs of slope at most `L`.** Let `c` be a
nondegenerate critical point of a `C²` function `f` whose Morse index is neither `0` nor
`finrank ℝ E`, `B` a box chart at `c` with chart `q = B.q`, and `φ` the negative gradient flow.
For every `σ > 0` there is a slope bound `L ≥ σ` such that for every small `δ > 0`, every
`t ≥ 0` and every `x` with `B.addL x` in the target of `q` whose orbit `φ u (B.read x)`,
`u ∈ [0, t]`, stays in the source of `q` with readings `B.addLEquiv.symm (q (φ u (B.read x)))` in
the open box of radius `δ`, the derivative at `B.addL x` of the time map `q ∘ φ t ∘ q.symm`, read
in `B.stable × B.unstable`, maps the graph of every linear map `τ : B.unstable →L[ℝ] B.stable`
with `‖τ‖₊ ≤ L` onto the graph of a linear map `τ'` with `‖τ'‖₊ ≤ L`. -/
theorem exists_forall_mapsConeGraphs
    (hc : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f c)
    (hind : 0 < manifoldMorseIndex 𝓘(ℝ, E) f c)
    (hind' : manifoldMorseIndex 𝓘(ℝ, E) f c < Module.finrank ℝ E) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ σ : ℝ≥0, 0 < σ → ∃ L ≥ σ, ∀ᶠ δ in 𝓝[>] 0, ∀ t ≥ (0 : ℝ), ∀ x : B.stable × B.unstable,
      B.addL x ∈ B.q.target →
      (∀ u ∈ Icc 0 t, negGradientFlow g hf u (B.read x) ∈ B.q.source ∧
        B.addLEquiv.symm (B.q (negGradientFlow g hf u (B.read x))) ∈
          ball (0 : B.stable) δ ×ˢ ball (0 : B.unstable) δ) →
      ContinuousLinearMap.MapsConeGraphs (((B.addLEquiv.symm : E →L[ℝ] B.stable × B.unstable).comp
        (fderiv ℝ (B.q ∘ negGradientFlow g hf t ∘ B.q.symm) (B.addL x))).comp B.addL) L L := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  intro σ hσ
  obtain ⟨Φ, hsum, -, -, hfwd, -⟩ := exists_flowBoxEstimates_comp_negGradientFlow_comp_symm g hf hc
    hind hind' B
  obtain ⟨_, _, _, L, _, _, hσL, _, _, hev⟩ := hfwd σ 1 hσ one_pos
  refine ⟨L, hσL, ?_⟩
  filter_upwards [hsum, hev] with δ hδ hδ' t ht x hxq hxt
  exact B.mapsConeGraphs_of_flowBoxEstimates ht hxq
    (fun s hs ↦ hδ s ⟨by linarith [hs.1], hs.2⟩) hδ'.flowBoxEstimates hxt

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

end NegGradientBoxChart

end SymplecticGeometry

end
