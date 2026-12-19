/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import SymplecticGeometry.Geometry.Manifold.CenteredExtChartAt
import SymplecticGeometry.Geometry.Manifold.Morse.EnergyBarrier
import TauCeti.Analysis.Calculus.ProjectionGraph
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.VectorField.HyperbolicZero

/-!
# Stable and unstable sets of a negative gradient flow near a critical point

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, `f` a `C^(n+1)` function with `n ≥ 1`, and `a` a nondegenerate
critical point of `f`. Let `A` be the chart derivative at `a` of `-∇f`, and `P` a projection
giving an exponential dichotomy of `A`, as
`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_projection_exponential_bounds_neg_mgradient`
provides. No assumption is made on `g` near `a`.

This file shows that the stable set of `a` for the flow `SymplecticGeometry.negGradientFlow g hf`
is, near `a`, a slice of a chart of the maximal `C^n` atlas of `M`: there is such a chart `q` at
`a` such that a point `y` of its source lies in the stable set exactly when `q y` lies in the
range of `P`. The unstable set is the slice over the range of `1 - P`.

The chart is built in three steps.

* Read in the extended chart at `a`, the local stable manifold of the hyperbolic zero `a` of `-∇f`
  is a `C^n` graph over the range of `P`, made of the points whose forward trajectory stays in a
  small ball (Tau Ceti's `ContinuousLinearMap.exists_localStableGraph_of_contMDiffAt`).
* Near `a`, a point of the stable set never leaves that ball: `-∇f` is gradient-like for `-f`, so
  the energy barrier
  `SymplecticGeometry.IsGradientLike.exists_forall_mem_source_and_norm_centeredExtChartAt_le`
  applies to its trajectories.
* The graph chart `ContinuousLinearMap.exists_projectionGraphChart_ball` straightens the graph onto
  the range of `P`; composed with the centred chart at `a`, it is a chart of the `C^n` maximal
  atlas.

The unstable side is the same in backward time, with `∇f` gradient-like for `f` and the local
unstable graph `ContinuousLinearMap.exists_localUnstableGraph_of_contMDiffAt`.

Tau Ceti's local graphs are `C^n` for each finite `n`, on a ball whose radius depends on `n`, so
the charts are in the `C^n` atlas for each `n`, not in the smooth one.

## Main declarations

* `SymplecticGeometry.exists_mem_maximalAtlas_stableSet_negGradientFlow_iff`: a `C^n` chart at
  `a` carrying the stable set onto the range of `P`.
* `SymplecticGeometry.exists_mem_maximalAtlas_unstableSet_negGradientFlow_iff`: a `C^n` chart at
  `a` carrying the unstable set onto the range of `1 - P`.

## Implementation notes

The argument follows Tau Ceti's
`TauCeti.IsNondegenerateCriticalPoint.exists_stableSet_chart_neg_metricGradient_hasFDerivAt_id`
and
`TauCeti.IsNondegenerateCriticalPoint.exists_unstableSet_chart_neg_metricGradient_hasFDerivAt_id`
(`TauCeti.Analysis.Calculus.Morse.MetricGradient.GlobalChart`), which do this for a metric
gradient flow on a vector space, on a manifold through the extended chart at `a`. The passage from
confined integral curves to the stable set follows Tau Ceti's private
`TauCeti.mem_stableSet_globalFlow_of_isMIntegralCurveOn`
(`TauCeti.Geometry.Manifold.VectorField.HyperbolicZero.Global`).

## References

* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004], Chapter 4
  (the stable manifold theorem for the gradient flow of a Morse function).
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **Straightening a graph in the extended chart.** Let `a` be a point of a `C^n` manifold
modelled on `E`, `Q` a continuous projection of `E`, and `G : E → E` a continuous map with
values in the kernel of `Q`, with derivative zero at `0` and `C^n` on the closed ball of radius
`ρ > 0`, such that `e a + (z + G z)` lies in the target of the extended chart `e` at `a` for
every `z` in the range of `Q` with `‖z‖ ≤ ρ`. Then there is a chart `q` of the maximal `C^n`
atlas with `a` in its source such that every point `y` of its source lies in the source of `e`,
with `‖Q (e y - e a)‖ ≤ ρ`, and `q y` lies in the range of `Q` if and only if `y` is
`e.symm (e a + (z + G z))` for such a `z`. The chart is the centred chart at `a` followed by the
graph chart `ContinuousLinearMap.exists_projectionGraphChart_ball`. -/
theorem exists_mem_maximalAtlas_mem_range_iff_mem_image {n : ℕ} [IsManifold 𝓘(ℝ, E) n M] (a : M)
    {Q : E →L[ℝ] E} (hQ : IsIdempotentElem Q) {G : E → E} (hGc : Continuous G)
    (hQG : ∀ v, Q (G v) = 0) (hGd : HasFDerivAt G (0 : E →L[ℝ] E) 0) {r ρ : ℝ} (hρ : 0 < ρ)
    (hGn : ∀ v ∈ closedBall (0 : E) ρ, ContDiffAt ℝ n G v)
    (hrt : closedBall (extChartAt 𝓘(ℝ, E) a a) r ⊆ (extChartAt 𝓘(ℝ, E) a).target)
    (hnorm : ∀ z ∈ range Q ∩ closedBall 0 ρ, ‖z + G z‖ ≤ r) :
    ∃ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M, a ∈ q.source ∧ ∀ y ∈ q.source,
      y ∈ (extChartAt 𝓘(ℝ, E) a).source ∧
      ‖Q (extChartAt 𝓘(ℝ, E) a y - extChartAt 𝓘(ℝ, E) a a)‖ ≤ ρ ∧
      (q y ∈ range Q ↔ y ∈ (fun z ↦ (extChartAt 𝓘(ℝ, E) a).symm
        (extChartAt 𝓘(ℝ, E) a a + (z + G z))) '' (range Q ∩ closedBall 0 ρ)) := by
  set e := extChartAt 𝓘(ℝ, E) a with he
  set κ := centeredExtChartAt 𝓘(ℝ, E) a with hκ
  obtain ⟨qE, hqs, -, -, -, hqC, hqCs, hqP⟩ :=
    Q.exists_projectionGraphChart_ball G hQ hGc hQG hGd hGn
  have hκs : κ.source = e.source := centeredExtChartAt_source_eq_extChartAt_source _ a
  -- The centred chart is a chart of the maximal `C^n` atlas.
  have hκa : κ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M := by
    refine (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).2
      ⟨contMDiffOn_centeredExtChartAt _ a, ?_⟩
    rw [hκ, centeredExtChartAt_def]
    exact (chartAt E a).contMDiffOn_extendTrans_symm (IsManifold.chart_mem_maximalAtlas a)
      ((contDiff_id.add (contDiff_const (c := e a))).contDiffOn.congr fun v _ ↦ by simp [he])
  refine ⟨κ ≫ₕ qE, trans_mem_maximalAtlas_of_contDiffAt hκa hqC hqCs, ?_, fun y hy ↦ ?_⟩
  · rw [OpenPartialHomeomorph.trans_source, hqs]
    exact ⟨mem_centeredExtChartAt_source _ a, by simpa [hκ] using hρ⟩
  rw [OpenPartialHomeomorph.trans_source, hqs] at hy
  obtain ⟨hyκ, hyP⟩ := hy
  have hye : y ∈ e.source := hκs ▸ hyκ
  have hκy : κ y = e y - e a := centeredExtChartAt_apply _ a y
  refine ⟨hye, ?_, ?_⟩
  · rw [← hκy]
    exact (mem_ball_zero_iff.1 hyP).le
  have hR : range Q = ((Q : E →ₗ[ℝ] E).range : Set E) := by
    rw [LinearMap.coe_range, ContinuousLinearMap.coe_coe]
  have hqP' : qE (κ y) ∈ range Q ↔ κ y ∈ (fun v ↦ v + G v) '' (range Q ∩ closedBall 0 ρ) := by
    rw [hR]
    exact hqP _ (hqs ▸ hyP)
  rw [OpenPartialHomeomorph.coe_trans, comp_apply, hqP']
  constructor
  · rintro ⟨z, hz, hzy⟩
    refine ⟨z, hz, ?_⟩
    beta_reduce
    rw [show z + G z = κ y from hzy, hκy, add_sub_cancel, e.left_inv hye]
  · rintro ⟨z, hz, rfl⟩
    have hmem : e a + (z + G z) ∈ e.target :=
      hrt (by simpa [dist_eq_norm] using hnorm z hz)
    refine ⟨z, hz, ?_⟩
    rw [hκy, e.right_inv hmem, add_sub_cancel_left]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **The stable set of a negative gradient flow is a slice near the critical point.** Let `g` be
a smooth Riemannian metric on a compact boundaryless manifold, `f` a `C^(n+1)` function with
`n ≥ 1`, and `a` a nondegenerate critical point of `f`. Let `A` be the chart derivative at `a` of
`-∇f`, and `P` a projection commuting with `A` such that `exp (t • A)` contracts the range of `P`
forward in time and the kernel of `P` backward in time. Then there is a chart `q` of the maximal
`C^n` atlas with `a` in its source such that a point `y` of the source lies in the stable set of
`a` for the flow of `-∇f` if and only if `q y` lies in the range of `P`. -/
theorem exists_mem_maximalAtlas_stableSet_negGradientFlow_iff (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {n : ℕ} (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    ∃ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M, a ∈ q.source ∧ ∀ y ∈ q.source,
      y ∈ Flow.stableSet (negGradientFlow g hf) a ↔ q y ∈ range P := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) n E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, E) (n + 1) M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hneg : mgradient 𝓘(ℝ, E) (-f) = -mgradient 𝓘(ℝ, E) f := funext fun _ ↦ mgradient_neg
  -- The negative gradient is a `C^n` vector field vanishing at `a`.
  have hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
      (fun y ↦ (⟨y, (-mgradient 𝓘(ℝ, E) f) y⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
    simpa only [hneg] using contMDiff_mgradient (f := -f) (n := n) hfn.neg
  have hVa : (-mgradient 𝓘(ℝ, E) f) a = 0 :=
    neg_mgradient_eq_zero_of_mem_criticalPoints ha.mem_criticalPoints
  obtain ⟨r, hr, ρ, hρ, G, C, hGL, -, hGd, hGn, hPG, -, hrt, hnorm, hset, -, -, htend⟩ :=
    A.exists_localStableGraph_of_contMDiffAt P hs hu hα hP hAP hn (hV a) hVa hA
  -- The energy barrier for `-∇f`, gradient-like for `-f`.
  have hX : IsGradientLike (-f) (-mgradient 𝓘(ℝ, E) f) := hneg ▸ isGradientLike_mgradient g (-f)
  have hf1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 f := hf.of_le (by norm_num)
  obtain ⟨r₀, hr₀, -, hconf⟩ := hX.exists_forall_mem_source_and_norm_centeredExtChartAt_le
    hf1.neg (g.contMDiff_neg_mgradient hf).continuous ha.neg.eventually_notMem_criticalPoints
  obtain ⟨ε, hε, hconf⟩ := hconf (min r r₀) ⟨lt_min hr hr₀, min_le_right _ _⟩
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨q, hq, haq, hqy⟩ := exists_mem_maximalAtlas_mem_range_iff_mem_image (n := n) a hP
    hGL.continuous hPG hGd hρ hGn hrt hnorm
  -- The open set of points near `a`, in the chart, at which `f` is close to `f a`.
  set D : Set M := chartBall 𝓘(ℝ, E) a (min r r₀ / 2) ∩ {y | f y < f a + ε}
  have hD : IsOpen D := (chartBall 𝓘(ℝ, E) a _).isOpen.inter
    (isOpen_lt hf1.continuous continuous_const)
  have haD : a ∈ D := ⟨(mem_chartBall_iff_norm_centeredExtChartAt_lt _ _).2
    ⟨mem_centeredExtChartAt_source _ a, by simp [hr, hr₀]⟩, by simpa using hε⟩
  refine ⟨q.restr D, restr_mem_maximalAtlas _ hq hD, ?_, fun y hy ↦ ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hD]
    exact ⟨haq, haD⟩
  rw [OpenPartialHomeomorph.restr_source' _ _ hD] at hy
  obtain ⟨hyq, hyb, hyf⟩ := hy
  obtain ⟨hyκ, hyr⟩ := (mem_chartBall_iff_norm_centeredExtChartAt_lt _ _).1 hyb
  obtain ⟨hye, hyP, hiff⟩ := hqy y hyq
  rw [OpenPartialHomeomorph.restr_apply, hiff, ← hset]
  simp only [mem_ofPred_eq, hyP, and_true]
  constructor
  · -- A point of the stable set near `a` never leaves the ball of radius `r`.
    intro hy
    have h0 : negGradientFlow g hf 0 y = y := Flow.map_zero_apply _ _
    refine ⟨fun t ↦ negGradientFlow g hf t y,
      (isMIntegralCurve_negGradientFlow g hf y).isMIntegralCurveOn _, h0, fun t ht ↦ ?_⟩
    obtain ⟨hts, htr⟩ := hconf (fun t ↦ negGradientFlow g hf t y)
      (isMIntegralCurve_negGradientFlow g hf y) (Flow.mem_stableSet.1 hy) (by rwa [h0])
      (by rw [h0]; exact hyr.le)
      (by rw [h0]; simp only [Pi.neg_apply]; linarith [show f y < f a + ε from hyf]) t ht
    rw [centeredExtChartAt_source_eq_extChartAt_source] at hts
    refine ⟨extChartAt 𝓘(ℝ, E) a (negGradientFlow g hf t y), ?_,
      (extChartAt 𝓘(ℝ, E) a).left_inv hts⟩
    rw [mem_closedBall, dist_eq_norm, ← centeredExtChartAt_apply]
    exact htr.trans (min_le_left _ _)
  · -- A forward integral curve confined to the ball is the trajectory, and tends to `a`.
    rintro ⟨γ, hγ, rfl, hγB⟩
    have heq := eqOn_globalFlow_of_isMIntegralCurveOn (g.contMDiff_neg_mgradient hf)
      (isCompleteVectorField_of_compactSpace (g.contMDiff_neg_mgradient hf)) hγ
      isPreconnected_Ici self_mem_Ici
    exact (Flow.tendsto_atTop_iff_mem_stableSet_of_eqOn (b := 0) fun s hs ↦ by
      simpa only [sub_zero, negGradientFlow_apply, globalFlow_apply] using heq hs).1
      (htend γ hγ hγB)

/-- **The unstable set of a negative gradient flow is a slice near the critical point.** Under the
hypotheses of `SymplecticGeometry.exists_mem_maximalAtlas_stableSet_negGradientFlow_iff`, there is
a chart `q` of the maximal `C^n` atlas with `a` in its source such that a point `y` of the source
lies in the unstable set of `a` for the flow of `-∇f` if and only if `q y` lies in the range of
`1 - P`. -/
theorem exists_mem_maximalAtlas_unstableSet_negGradientFlow_iff
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {n : ℕ} (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    ∃ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M, a ∈ q.source ∧ ∀ y ∈ q.source,
      y ∈ Flow.unstableSet (negGradientFlow g hf) a ↔ q y ∈ range ⇑(1 - P) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) n E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, E) (n + 1) M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hneg : mgradient 𝓘(ℝ, E) (-f) = -mgradient 𝓘(ℝ, E) f := funext fun _ ↦ mgradient_neg
  -- The negative gradient is a `C^n` vector field vanishing at `a`.
  have hV : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent n
      (fun y ↦ (⟨y, (-mgradient 𝓘(ℝ, E) f) y⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
    simpa only [hneg] using contMDiff_mgradient (f := -f) (n := n) hfn.neg
  have hVa : (-mgradient 𝓘(ℝ, E) f) a = 0 :=
    neg_mgradient_eq_zero_of_mem_criticalPoints ha.mem_criticalPoints
  obtain ⟨r, hr, ρ, hρ, G, C, hGL, -, hGd, hGn, hPG, -, hrt, hnorm, hset, -, -, htend⟩ :=
    A.exists_localUnstableGraph_of_contMDiffAt P hs hu hα hP hAP hn (hV a) hVa hA
  rw [← ContinuousLinearMap.one_def] at hPG hnorm hset
  -- The energy barrier for `∇f`, gradient-like for `f`, in backward time for `-∇f`.
  have hf1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 f := hf.of_le (by norm_num)
  obtain ⟨r₀, hr₀, -, hconf⟩ :=
    (isGradientLike_mgradient g f).exists_forall_mem_source_and_norm_centeredExtChartAt_le hf1
      (contMDiff_mgradient (f := f) (n := n) hfn).continuous
      ha.eventually_notMem_criticalPoints
  obtain ⟨ε, hε, hconf⟩ := hconf (min r r₀) ⟨lt_min hr hr₀, min_le_right _ _⟩
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨q, hq, haq, hqy⟩ := exists_mem_maximalAtlas_mem_range_iff_mem_image (n := n) a
    hP.one_sub hGL.continuous hPG hGd hρ hGn hrt hnorm
  -- The open set of points near `a`, in the chart, at which `f` is close to `f a`.
  set D : Set M := chartBall 𝓘(ℝ, E) a (min r r₀ / 2) ∩ {y | f a - ε < f y}
  have hD : IsOpen D := (chartBall 𝓘(ℝ, E) a _).isOpen.inter
    (isOpen_lt continuous_const hf1.continuous)
  have haD : a ∈ D := ⟨(mem_chartBall_iff_norm_centeredExtChartAt_lt _ _).2
    ⟨mem_centeredExtChartAt_source _ a, by simp [hr, hr₀]⟩, by simpa using hε⟩
  refine ⟨q.restr D, restr_mem_maximalAtlas _ hq hD, ?_, fun y hy ↦ ?_⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ hD]
    exact ⟨haq, haD⟩
  rw [OpenPartialHomeomorph.restr_source' _ _ hD] at hy
  obtain ⟨hyq, hyb, hyf⟩ := hy
  obtain ⟨hyκ, hyr⟩ := (mem_chartBall_iff_norm_centeredExtChartAt_lt _ _).1 hyb
  obtain ⟨hye, hyP, hiff⟩ := hqy y hyq
  rw [OpenPartialHomeomorph.restr_apply, hiff, ← hset]
  simp only [mem_ofPred_eq, hyP, and_true]
  constructor
  · -- A point of the unstable set near `a` never leaves the ball of radius `r` in backward time.
    intro hy
    have h0 : negGradientFlow g hf (-0) y = y := by rw [neg_zero]; exact Flow.map_zero_apply _ _
    have hγ : IsMIntegralCurve (fun t ↦ negGradientFlow g hf (-t) y) (mgradient 𝓘(ℝ, E) f) := by
      simpa only [neg_neg] using (isMIntegralCurve_negGradientFlow g hf y).comp_neg
    refine ⟨fun t ↦ negGradientFlow g hf t y,
      (isMIntegralCurve_negGradientFlow g hf y).isMIntegralCurveOn _,
      Flow.map_zero_apply _ _, fun t ht ↦ ?_⟩
    obtain ⟨hts, htr⟩ := hconf _ hγ ((Flow.mem_unstableSet.1 hy).comp tendsto_neg_atTop_atBot)
      (by rwa [h0]) (by rw [h0]; exact hyr.le) (by rw [h0]; exact hyf) (-t)
      (neg_nonneg.2 ht)
    rw [neg_neg, centeredExtChartAt_source_eq_extChartAt_source] at hts
    rw [neg_neg] at htr
    refine ⟨extChartAt 𝓘(ℝ, E) a (negGradientFlow g hf t y), ?_,
      (extChartAt 𝓘(ℝ, E) a).left_inv hts⟩
    rw [mem_closedBall, dist_eq_norm, ← centeredExtChartAt_apply]
    exact htr.trans (min_le_left _ _)
  · -- A backward integral curve confined to the ball is the trajectory, and tends to `a`.
    rintro ⟨γ, hγ, rfl, hγB⟩
    have heq := eqOn_globalFlow_of_isMIntegralCurveOn (g.contMDiff_neg_mgradient hf)
      (isCompleteVectorField_of_compactSpace (g.contMDiff_neg_mgradient hf)) hγ
      isPreconnected_Iic self_mem_Iic
    exact (Flow.tendsto_atBot_iff_mem_unstableSet_of_eqOn (a := 0) fun s hs ↦ by
      simpa only [sub_zero, negGradientFlow_apply, globalFlow_apply] using heq hs).1
      (htend γ hγ hγB)

end SymplecticGeometry

end
