/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
import SymplecticGeometry.Analysis.Calculus.ProjectionGraph
import SymplecticGeometry.Analysis.ODE.ExponentialDichotomy
import SymplecticGeometry.Geometry.Manifold.CenteredExtChartAt
import SymplecticGeometry.Geometry.Manifold.Flow.SliceChart
import SymplecticGeometry.Geometry.Manifold.Morse.EnergyBarrier
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Geometry.Manifold.ProjectionGraphChart
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.VectorField.HyperbolicZero

/-!
# Stable and unstable sets of a negative gradient flow: embedded submanifolds and dimensions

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

Both sets are invariant under the flow, and every orbit in them enters the source of that chart
after a finite time, forward for the stable set and backward for the unstable one. Moving the chart
along the flow (`Flow.exists_isSliceChart_of_mem`) then gives a slice chart of the maximal `C^n`
atlas around every point of each set, with the same slice: the two sets are embedded
submanifolds of `M`.

The chart at `a` is built in three steps.

* Read in the extended chart at `a`, the local stable manifold of the hyperbolic zero `a` of `-∇f`
  is a `C^n` graph over the range of `P`, made of the points whose forward trajectory stays in a
  small ball (Tau Ceti's `ContinuousLinearMap.exists_localStableGraph_of_contMDiffAt`).
* Near `a`, a point of the stable set never leaves that ball: `-∇f` is gradient-like for `-f`, so
  the energy barrier
  `SymplecticGeometry.IsGradientLike.exists_forall_mem_source_and_norm_centeredExtChartAt_le`
  applies to its trajectories.
* The graph chart `ContinuousLinearMap.exists_projectionGraphChart_ball` straightens the graph onto
  the range of `P`; composed with the centred chart at `a`, it is a chart of the `C^n` maximal
  atlas (`SymplecticGeometry.exists_mem_maximalAtlas_mem_iff_mem_range`).

The unstable set is derived from the stable one. The flow for `-f` is the flow for `f` run
backwards (`SymplecticGeometry.negGradientFlow_neg`), so the unstable set of `a` for `f` is its
stable set for `-f` (Tau Ceti's `Flow.stableSet_reverse`). The chart derivative at `a` of the
negative gradient of `-f` is `-A` (`TauCeti.vectorFieldChartDerivative_neg`), and `1 - P` gives
an exponential dichotomy of `-A` (`ContinuousLinearMap.exponential_bounds_neg_one_sub`). This is
how Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.unstableSet_eq_stableSet_neg` treats adapted
pseudo-gradients.

Tau Ceti's local graphs are `C^n` for each finite `n`, on a ball whose radius depends on `n`, so
these charts are in the `C^n` atlas for each `n`. For a smooth `f`, the graph `G` given for
`n = 1` is smooth on a smaller ball. Near a point `v` of the range of `P` close to `0`, the point
of the graph over `v` lies in the stable set, so it has a slice chart `q` of the `C^n` atlas with
slice the range of `P`; the change of charts from the extended chart at `a` to `q` is `C^n`
with invertible derivative and sends the graph into the range of `P`, so `G` is `C^n` at `v`
(`ContDiffAt.of_comp_graph_mem_range`). Since `G` factors through `P`, it is `C^n` on a ball
for every finite `n`, hence smooth there, and the chart at `a` is in the smooth atlas.

The slice of the stable set is the range of `P`, whose dimension is the Morse coindex, and that of
the unstable set is the range of `1 - P`, the kernel of `P`, whose dimension is the Morse index:
see `finrank_range_eq_finrank_sub_manifoldMorseIndex_of_neg_mgradient` and
`finrank_ker_eq_manifoldMorseIndex_of_neg_mgradient`, in the namespace
`TauCeti.IsManifoldNondegenerateCriticalPoint` of the library's
`SymplecticGeometry.Geometry.Manifold.Morse.Linearization`. Tau Ceti's
`TauCeti.IsSliceChart.span_mtangentConeAt_eq_comap` and
`TauCeti.IsSliceChart.finrank_span_mtangentConeAt` then identify the span of the tangent cone of
either set at each of its points, which is the tangent space that
`SymplecticGeometry.IsMorseSmaleGradient` asks to be transverse, with the tangent space of the
submanifold given by a slice chart.

## Main declarations

* `SymplecticGeometry.exists_mem_maximalAtlas_stableSet_negGradientFlow_iff`: a `C^n` chart at
  `a` carrying the stable set onto the range of `P`.
* `SymplecticGeometry.exists_mem_maximalAtlas_unstableSet_negGradientFlow_iff`: a `C^n` chart at
  `a` carrying the unstable set onto the range of `1 - P`.
* `SymplecticGeometry.exists_isSliceChart_stableSet_negGradientFlow` and
  `SymplecticGeometry.exists_isSliceChart_unstableSet_negGradientFlow`: a slice chart of the
  maximal `C^n` atlas, with slice the range of `P` or of `1 - P`, around every point of the
  stable or of the unstable set.
* `SymplecticGeometry.exists_submodule_forall_isSliceChart_stableSet_negGradientFlow` and
  `SymplecticGeometry.exists_submodule_forall_isSliceChart_unstableSet_negGradientFlow`: one
  linear subspace that is the slice of such charts around every point of the set, for every
  finite `n` such that `f` is `C^(n+1)`; it has dimension the Morse coindex
  `finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f a` for the stable set and the Morse index
  `manifoldMorseIndex 𝓘(ℝ, E) f a` for the unstable set.
* `SymplecticGeometry.exists_mem_maximalAtlas_infty_stableSet_negGradientFlow_iff`,
  `SymplecticGeometry.exists_isSliceChart_infty_stableSet_negGradientFlow` and
  `SymplecticGeometry.exists_submodule_forall_isSliceChart_infty_stableSet_negGradientFlow`, with
  their unstable analogues: for a smooth `f`, the same charts in the maximal smooth atlas.
* `exists_submodule_forall_span_mtangentConeAt_stableSet_negGradientFlow_eq_comap`
  and its unstable analogue: at every point `y` of the set, the span of its tangent cone, the
  tangent space used by `SymplecticGeometry.IsMorseSmaleGradient`, is the preimage of that
  subspace under the differential at `y` of a slice chart.
* `SymplecticGeometry.finrank_span_mtangentConeAt_stableSet_negGradientFlow` and
  `SymplecticGeometry.finrank_span_mtangentConeAt_unstableSet_negGradientFlow`: these tangent
  spaces have dimension the Morse coindex and the Morse index.

## Implementation notes

The argument for the stable set follows Tau Ceti's
`TauCeti.IsNondegenerateCriticalPoint.exists_stableSet_chart_neg_metricGradient_hasFDerivAt_id`
(`TauCeti.Analysis.Calculus.Morse.MetricGradient.GlobalChart`), which does this for a metric
gradient flow on a vector space, on a manifold through the extended chart at `a`. The passage from
confined integral curves to the stable set follows Tau Ceti's private
`TauCeti.mem_stableSet_globalFlow_of_isMIntegralCurveOn`
(`TauCeti.Geometry.Manifold.VectorField.HyperbolicZero.Global`). The transport of the chart at `a`
to every point of the set follows Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.exists_stableSet_chart`
(`TauCeti.Geometry.Manifold.Morse.Stable.Manifold`), for the negative gradient of any metric in
place of an adapted pseudo-gradient.

## References

* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004], Chapter 4
  (the stable manifold theorem for the gradient flow of a Morse function).
-/

public section

open Bundle Filter Function Metric Module Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **Near the critical point, the stable set is a graph over the range of `P`.** Under the
hypotheses of `SymplecticGeometry.exists_mem_maximalAtlas_stableSet_negGradientFlow_iff`, write `e`
for the extended chart at `a`. There are an open neighbourhood `U` of `a`, a radius `ρ > 0` and
a continuous map `G : E → E`, vanishing with derivative zero at `0`, with values in the kernel
of `P`, factoring through `P` and `C^n` on the closed ball of radius `ρ`, such that
`e a + (z + G z)` lies in the target of `e` for every `z` in the range of `P` with `‖z‖ ≤ ρ`, and
a point `y` of `U` in the source of `e` with `‖P (e y - e a)‖ ≤ ρ` lies in the stable set of `a`
exactly when it is `e.symm (e a + (z + G z))` for such a `z`. -/
theorem exists_isOpen_stableSet_negGradientFlow_eq_graph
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
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ ∃ ρ > 0, ∃ G : E → E, Continuous G ∧ G 0 = 0 ∧
      (∀ v, P (G v) = 0) ∧ (∀ v, G (P v) = G v) ∧ HasFDerivAt G (0 : E →L[ℝ] E) 0 ∧
      (∀ v ∈ closedBall (0 : E) ρ, ContDiffAt ℝ n G v) ∧
      (∀ z ∈ range P ∩ closedBall 0 ρ,
        extChartAt 𝓘(ℝ, E) a a + (z + G z) ∈ (extChartAt 𝓘(ℝ, E) a).target) ∧
      ∀ y ∈ U, y ∈ (extChartAt 𝓘(ℝ, E) a).source →
        ‖P (extChartAt 𝓘(ℝ, E) a y - extChartAt 𝓘(ℝ, E) a a)‖ ≤ ρ →
        (y ∈ Flow.stableSet (negGradientFlow g hf) a ↔ y ∈ (fun z ↦ (extChartAt 𝓘(ℝ, E) a).symm
          (extChartAt 𝓘(ℝ, E) a a + (z + G z))) '' (range P ∩ closedBall 0 ρ)) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) n E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, E) (n + 1) M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  -- The local stable graph of the zero `a` of the `C^n` vector field `-∇f`.
  obtain ⟨r, hr, ρ, hρ, G, C, hGL, hG0, hGd, hGn, hPG, hGP, hrt, hnorm, hset, -, -, htend⟩ :=
    A.exists_localStableGraph_of_contMDiffAt P hs hu hα hP hAP hn
      (contMDiff_neg_mgradient (n := n) hfn a)
      (neg_mgradient_eq_zero_of_mem_criticalPoints ha.mem_criticalPoints) hA
  -- The energy barrier for `-∇f`, gradient-like for `-f`.
  have hX : IsGradientLike (-f) (-mgradient 𝓘(ℝ, E) f) :=
    (funext fun _ ↦ mgradient_neg : mgradient 𝓘(ℝ, E) (-f) = -mgradient 𝓘(ℝ, E) f) ▸
      isGradientLike_mgradient g (-f)
  have hf1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 f := hf.of_le (by norm_num)
  obtain ⟨r₀, hr₀, -, hconf⟩ := hX.exists_forall_mem_source_and_norm_centeredExtChartAt_le
    hf1.neg (g.contMDiff_neg_mgradient hf).continuous ha.neg.eventually_notMem_criticalPoints
  obtain ⟨ε, hε, hconf⟩ := hconf (min r r₀) ⟨lt_min hr hr₀, min_le_right _ _⟩
  -- On the open set of points near `a`, in the chart, at which `f` is below `f a + ε`, the
  -- stable set is the local stable graph.
  refine ⟨chartBall 𝓘(ℝ, E) a (min r r₀ / 2) ∩ {y | f y < f a + ε},
    (chartBall 𝓘(ℝ, E) a (min r r₀ / 2)).isOpen.inter (isOpen_lt hf1.continuous continuous_const),
    ⟨(mem_chartBall_iff_norm_centeredExtChartAt_lt _ _).2
      ⟨mem_centeredExtChartAt_source _ a, by simp [hr, hr₀]⟩, by simpa using hε⟩,
    ρ, hρ, G, hGL.continuous, hG0, hPG, hGP, hGd, hGn,
    fun z hz ↦ hrt (by simpa [dist_eq_norm] using hnorm z hz),
    fun y ⟨hyb, hyf⟩ _ hyP ↦ ?_⟩
  obtain ⟨hyκ, hyr⟩ := (mem_chartBall_iff_norm_centeredExtChartAt_lt _ _).1 hyb
  rw [← hset]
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

/-- **The stable set of a negative gradient flow is a slice near the critical point.** Let `g` be
a smooth Riemannian metric on a compact boundaryless manifold, `f` a `C^(n+1)` function with
`n ≥ 1`, and `a` a nondegenerate critical point of `f`. Let `A` be the chart derivative at `a` of
`-∇f`, and `P` a projection commuting with `A` such that `exp (t • A)` contracts the range of `P`
exponentially forward in time and the kernel of `P` exponentially backward in time. Then some
chart `q` of the maximal `C^n` atlas has `a` in its source, and a point `y` of that source belongs
to the stable set of `a` under the flow of `-∇f` exactly when `q y` is in the range of `P`. -/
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
  obtain ⟨U, hU, haU, ρ, hρ, G, hGc, -, hPG, -, hGd, hGn, htgt, hS⟩ :=
    exists_isOpen_stableSet_negGradientFlow_eq_graph g hf hn hfn ha hA hP hAP hα hs hu
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  exact exists_mem_maximalAtlas_mem_iff_mem_range a hU haU hP hGc hPG hGd hρ hGn htgt hS

/-- **The unstable set of a negative gradient flow is a slice near the critical point.** Under the
hypotheses of `SymplecticGeometry.exists_mem_maximalAtlas_stableSet_negGradientFlow_iff`, there is
a chart `q` of the maximal `C^n` atlas with `a` in its source, and a point `y` of that source
belongs to the unstable set of `a` under the flow of `-∇f` exactly when `q y` is in the range of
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
  -- The unstable set for `f` is the stable set for `-f`, whose negative gradient has chart
  -- derivative `-A`, with the dichotomy `1 - P`.
  have hA' : ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) (-f)) a := by
    have hneg : -mgradient 𝓘(ℝ, E) (-f) = -(-mgradient 𝓘(ℝ, E) f) :=
      congrArg Neg.neg (funext fun _ ↦ mgradient_neg)
    rw [hneg, vectorFieldChartDerivative_neg, ← hA, ContinuousLinearMap.toLinearMap_neg]
  obtain ⟨hs', hu'⟩ := ContinuousLinearMap.exponential_bounds_neg_one_sub hs hu
  obtain ⟨q, hq, haq, hqy⟩ := exists_mem_maximalAtlas_stableSet_negGradientFlow_iff g hf.neg hn
    hfn.neg ha.neg hA' hP.one_sub ((Commute.one_right _).sub_right hAP).neg_left hα hs' hu'
  refine ⟨q, hq, haq, fun y hy ↦ ?_⟩
  rw [← hqy y hy, negGradientFlow_neg hf hf.neg, Flow.stableSet_reverse]

/-- **Slice charts of the stable set of a negative gradient flow.** Under the hypotheses of
`SymplecticGeometry.exists_mem_maximalAtlas_stableSet_negGradientFlow_iff`, every point `p` of the
stable set of `a` under the flow of `-∇f` lies in the source of a chart of the maximal `C^n` atlas
that is a slice chart for that stable set, with slice the range of `P`. -/
theorem exists_isSliceChart_stableSet_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {n : ℕ} (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {p : M} (hp : p ∈ Flow.stableSet (negGradientFlow g hf) a) :
    ∃ q : OpenPartialHomeomorph M E, p ∈ q.source ∧ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M ∧
      IsSliceChart q (range P) (Flow.stableSet (negGradientFlow g hf) a) := by
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  -- The chart at `a`, moved along the flow to a time at which the orbit of `p` is in its source.
  obtain ⟨e, he, hae, hDW⟩ :=
    exists_mem_maximalAtlas_stableSet_negGradientFlow_iff g hf hn hfn ha hA hP hAP hα hs hu
  obtain ⟨T, hT⟩ := ((Flow.mem_stableSet.1 hp).eventually (e.open_source.mem_nhds hae)).exists
  exact Flow.exists_isSliceChart_of_mem
    (contMDiff_negGradientFlow_apply g hf (by exact_mod_cast hn) (by exact_mod_cast hfn)) he
    (Flow.isInvariant_stableSet _ a) e.open_source subset_rfl hDW hT

/-- **Slice charts of the unstable set of a negative gradient flow.** Under the hypotheses of
`SymplecticGeometry.exists_mem_maximalAtlas_stableSet_negGradientFlow_iff`, every point `p` of the
unstable set of `a` under the flow of `-∇f` lies in the source of a chart of the maximal `C^n`
atlas that is a slice chart for that unstable set, with slice the range of `1 - P`. -/
theorem exists_isSliceChart_unstableSet_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {n : ℕ} (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {p : M} (hp : p ∈ Flow.unstableSet (negGradientFlow g hf) a) :
    ∃ q : OpenPartialHomeomorph M E, p ∈ q.source ∧ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M ∧
      IsSliceChart q (range ⇑(1 - P)) (Flow.unstableSet (negGradientFlow g hf) a) := by
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  -- The chart at `a`, moved along the flow to a time at which the orbit of `p` is in its source.
  obtain ⟨e, he, hae, hDW⟩ :=
    exists_mem_maximalAtlas_unstableSet_negGradientFlow_iff g hf hn hfn ha hA hP hAP hα hs hu
  obtain ⟨T, hT⟩ := ((Flow.mem_unstableSet.1 hp).eventually (e.open_source.mem_nhds hae)).exists
  exact Flow.exists_isSliceChart_of_mem
    (contMDiff_negGradientFlow_apply g hf (by exact_mod_cast hn) (by exact_mod_cast hfn)) he
    (Flow.isInvariant_unstableSet _ a) e.open_source subset_rfl hDW hT

/-- **The stable set of a smooth negative gradient flow is a slice of a smooth chart near the
critical point.** Under the hypotheses of
`SymplecticGeometry.exists_mem_maximalAtlas_stableSet_negGradientFlow_iff`, with `f` smooth in
place of `C^(n+1)`, some chart `q` of the maximal smooth atlas has `a` in its source, and a point
`y` of that source belongs to the stable set of `a` under the flow of `-∇f` exactly when `q y` is
in the range of `P`. -/
theorem exists_mem_maximalAtlas_infty_stableSet_negGradientFlow_iff
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    ∃ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, a ∈ q.source ∧ ∀ y ∈ q.source,
      y ∈ Flow.stableSet (negGradientFlow g hf) a ↔ q y ∈ range P := by
  -- The local stable graph `G`, `C^1` on the ball of radius `ρ`.
  obtain ⟨U, hU, haU, ρ, hρ, G, hGc, hG0, hPG, hGP, hGd, hG1, htgt, hS⟩ :=
    exists_isOpen_stableSet_negGradientFlow_eq_graph g hf le_rfl (hf.of_le (by norm_num)) ha hA hP
      hAP hα hs hu
  set e := extChartAt 𝓘(ℝ, E) a with he
  set Γ : E → M := fun z ↦ e.symm (e a + (z + G z)) with hΓ
  have hPz {z : E} (hz : z ∈ range P) : P z = z :=
    (LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hP)).1 (LinearMap.mem_range.2 hz)
  have heΓ {z : E} (hz : z ∈ range P ∩ closedBall 0 ρ) : e (Γ z) - e a = z + G z := by
    rw [hΓ, e.right_inv (htgt z hz), add_sub_cancel_left]
  have hPΓ {z : E} (hz : z ∈ range P ∩ closedBall 0 ρ) : P (e (Γ z) - e a) = z := by
    rw [heΓ hz, map_add, hPG, add_zero, hPz hz.1]
  have hΓc {z : E} (hz : z ∈ range P ∩ closedBall 0 ρ) : ContinuousAt Γ z :=
    (continuousAt_extChartAt_symm'' (htgt z hz)).comp (f := fun z ↦ e a + (z + G z))
      (by fun_prop)
  have hz0 : (0 : E) ∈ range P ∩ closedBall 0 ρ := ⟨⟨0, map_zero P⟩, by simp [hρ.le]⟩
  have hΓ0 : Γ 0 = a := by simp [hΓ, hG0, he]
  -- Near `0`, the graph lies in `U`, hence in the stable set.
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 ((hΓc hz0).preimage_mem_nhds (hΓ0 ▸ hU.mem_nhds haU))
  set ρ₁ := min δ ρ
  have hρ₁ : 0 < ρ₁ := lt_min hδ hρ
  have hsub {z : E} (hz : z ∈ range P ∩ ball 0 ρ₁) : z ∈ range P ∩ closedBall 0 ρ :=
    ⟨hz.1, mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hz.2).le.trans (min_le_right _ _))⟩
  have hmemS {z : E} (hz : z ∈ range P ∩ ball 0 ρ₁) :
      Γ z ∈ Flow.stableSet (negGradientFlow g hf) a := by
    have hzρ := hsub hz
    refine (hS (Γ z) (hδU (ball_subset_ball (min_le_left _ _) hz.2)) (e.map_target (htgt z hzρ))
      ?_).2 ⟨z, hzρ, rfl⟩
    rw [hPΓ hzρ]
    exact mem_closedBall_zero_iff.1 hzρ.2
  -- At every point of the graph over that ball, `G` is `C^n` for every finite `n`.
  have hGn (n : ℕ) {v : E} (hv : v ∈ range P ∩ ball 0 ρ₁) : ContDiffAt ℝ n G v := by
    have hvρ := hsub hv
    suffices h : ContDiffAt ℝ (max n 1 : ℕ) G v from h.of_le (by exact_mod_cast le_max_left n 1)
    set m := max n 1
    have hm : 1 ≤ m := le_max_right n 1
    have hm0 : (m : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hm).ne'
    have : IsManifold 𝓘(ℝ, E) m M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
    obtain ⟨q, hvq, hq, hsl⟩ := exists_isSliceChart_stableSet_negGradientFlow g hf hm
      (hf'.of_le (by exact_mod_cast le_top)) ha hA hP hAP hα hs hu (hmemS hv)
    -- The change of charts from the extended chart at `a` to `q`.
    set Φ := q.extend 𝓘(ℝ, E) ∘ ((chartAt E a).extend 𝓘(ℝ, E)).symm with hΦ
    set D := e.target ∩ e.symm ⁻¹' q.source
    have hD : IsOpen D := (continuousOn_extChartAt_symm a).isOpen_inter_preimage
      (isOpen_extChartAt_target a) q.open_source
    have hx₀ : e a + (v + G v) ∈ D := ⟨htgt v hvρ, hvq⟩
    have hΦn : ContDiffAt ℝ m Φ (e a + (v + G v)) :=
      ((modelWithCornersSelf ℝ E).contDiffOn_extend_comp_extend_symm
        (IsManifold.chart_mem_maximalAtlas a) hq).contDiffAt (hD.mem_nhds hx₀)
    obtain ⟨Φ', hΦ'⟩ := (modelWithCornersSelf ℝ E).isInvertible_fderiv_extend_comp_extend_symm hm0
      (IsManifold.chart_mem_maximalAtlas a) hq (hD.interior_eq.symm ▸ hx₀)
    have hΦd : HasFDerivAt Φ (Φ' : E →L[ℝ] E) (e a + (v + G v)) :=
      hΦ' ▸ (hΦn.differentiableAt hm0).hasFDerivAt
    refine ContDiffAt.of_comp_graph_mem_range hP hPG hGP (LinearMap.mem_range.2 hv.1)
      ((hG1 v hvρ.2).differentiableAt one_ne_zero) (φ := fun x ↦ Φ (e a + x)) (φ' := Φ')
      (hΦn.comp _ (contDiffAt_const.add contDiffAt_id))
      (by simpa [Function.comp_def] using hΦd.comp _ ((hasFDerivAt_id _).const_add (e a))) hm0 ?_
    have hball : ball (0 : E) ρ₁ ∈ 𝓝 v := isOpen_ball.mem_nhds hv.2
    filter_upwards [hball, (hΓc hvρ).preimage_mem_nhds (q.open_source.mem_nhds hvq)]
      with w hwb hwq hwP
    have hwP' : w ∈ range P := LinearMap.mem_range.1 hwP
    have := (isSliceChart_iff.1 hsl (Γ w) hwq).1 (hmemS ⟨hwP', hwb⟩)
    exact LinearMap.mem_range.2 (by simpa [hΦ, hΓ, he] using this)
  -- Since `G = G ∘ P`, `G` is smooth on a closed ball around `0`.
  set ρ₂ := ρ₁ / (2 * (‖P‖ + 1))
  have hc : 0 < 2 * (‖P‖ + 1) := by positivity
  have hρ₂ : 0 < ρ₂ := div_pos hρ₁ hc
  have hρ₂ρ : ρ₂ ≤ ρ := (div_le_self hρ₁.le (by linarith [norm_nonneg P])).trans (min_le_right _ _)
  have hGinf (z : E) (hz : z ∈ closedBall (0 : E) ρ₂) : ContDiffAt ℝ ∞ G z := by
    have hPzb : P z ∈ range P ∩ ball 0 ρ₁ := by
      refine ⟨⟨z, rfl⟩, mem_ball_zero_iff.2 ?_⟩
      calc ‖P z‖ ≤ ‖P‖ * ‖z‖ := P.le_opNorm z
        _ ≤ ‖P‖ * ρ₂ := by gcongr; exact mem_closedBall_zero_iff.1 hz
        _ < ρ₁ := by
          rw [mul_div_assoc', div_lt_iff₀ hc]
          nlinarith [norm_nonneg P]
    refine contDiffAt_infty.2 fun n ↦ ?_
    have h := (hGn n hPzb).comp z P.contDiff.contDiffAt
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (hGP x).symm)
  refine exists_mem_maximalAtlas_mem_iff_mem_range a hU haU hP hGc hPG hGd hρ₂ hGinf
    (fun z hz ↦ htgt z ⟨hz.1, closedBall_subset_closedBall hρ₂ρ hz.2⟩) fun y hyU hye hyP ↦ ?_
  rw [hS y hyU hye (hyP.trans hρ₂ρ)]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, ⟨hz.1, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
    rwa [hPΓ hz] at hyP
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, ⟨hz.1, closedBall_subset_closedBall hρ₂ρ hz.2⟩, rfl⟩

/-- **The unstable set of a smooth negative gradient flow is a slice of a smooth chart near the
critical point.** Under the hypotheses of
`SymplecticGeometry.exists_mem_maximalAtlas_infty_stableSet_negGradientFlow_iff`, there is a chart
`q` of the maximal smooth atlas with `a` in its source, and a point `y` of that source belongs to
the unstable set of `a` under the flow of `-∇f` exactly when `q y` is in the range of `1 - P`. -/
theorem exists_mem_maximalAtlas_infty_unstableSet_negGradientFlow_iff
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    ∃ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, a ∈ q.source ∧ ∀ y ∈ q.source,
      y ∈ Flow.unstableSet (negGradientFlow g hf) a ↔ q y ∈ range ⇑(1 - P) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- As for `exists_mem_maximalAtlas_unstableSet_negGradientFlow_iff`: the unstable set for `f`
  -- is the stable set for `-f`.
  have hA' : ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) (-f)) a := by
    have hneg : -mgradient 𝓘(ℝ, E) (-f) = -(-mgradient 𝓘(ℝ, E) f) :=
      congrArg Neg.neg (funext fun _ ↦ mgradient_neg)
    rw [hneg, vectorFieldChartDerivative_neg, ← hA, ContinuousLinearMap.toLinearMap_neg]
  obtain ⟨hs', hu'⟩ := ContinuousLinearMap.exponential_bounds_neg_one_sub hs hu
  obtain ⟨q, hq, haq, hqy⟩ := exists_mem_maximalAtlas_infty_stableSet_negGradientFlow_iff g hf.neg
    hf'.neg ha.neg hA' hP.one_sub ((Commute.one_right _).sub_right hAP).neg_left hα hs' hu'
  refine ⟨q, hq, haq, fun y hy ↦ ?_⟩
  rw [← hqy y hy, negGradientFlow_neg hf hf.neg, Flow.stableSet_reverse]

/-- **Smooth slice charts of the stable set of a smooth negative gradient flow.** Under the
hypotheses of `SymplecticGeometry.exists_mem_maximalAtlas_infty_stableSet_negGradientFlow_iff`,
every point `p` of the stable set of `a` under the flow of `-∇f` lies in the source of a chart of
the maximal smooth atlas that is a slice chart for that stable set, with slice the range of `P`. -/
theorem exists_isSliceChart_infty_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {p : M} (hp : p ∈ Flow.stableSet (negGradientFlow g hf) a) :
    ∃ q : OpenPartialHomeomorph M E, p ∈ q.source ∧ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart q (range P) (Flow.stableSet (negGradientFlow g hf) a) := by
  obtain ⟨e, he, hae, hDW⟩ :=
    exists_mem_maximalAtlas_infty_stableSet_negGradientFlow_iff g hf hf' ha hA hP hAP hα hs hu
  obtain ⟨T, hT⟩ := ((Flow.mem_stableSet.1 hp).eventually (e.open_source.mem_nhds hae)).exists
  exact Flow.exists_isSliceChart_of_mem
    (contMDiff_negGradientFlow_apply g hf le_top (hf'.of_le (by simp))) he
    (Flow.isInvariant_stableSet _ a) e.open_source subset_rfl hDW hT

/-- **Smooth slice charts of the unstable set of a smooth negative gradient flow.** Under the
hypotheses of `SymplecticGeometry.exists_mem_maximalAtlas_infty_stableSet_negGradientFlow_iff`,
every point `p` of the unstable set of `a` under the flow of `-∇f` lies in the source of a chart
of the maximal smooth atlas that is a slice chart for that unstable set, with slice the range of
`1 - P`. -/
theorem exists_isSliceChart_infty_unstableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖)
    {p : M} (hp : p ∈ Flow.unstableSet (negGradientFlow g hf) a) :
    ∃ q : OpenPartialHomeomorph M E, p ∈ q.source ∧ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
      IsSliceChart q (range ⇑(1 - P)) (Flow.unstableSet (negGradientFlow g hf) a) := by
  obtain ⟨e, he, hae, hDW⟩ :=
    exists_mem_maximalAtlas_infty_unstableSet_negGradientFlow_iff g hf hf' ha hA hP hAP hα hs hu
  obtain ⟨T, hT⟩ := ((Flow.mem_unstableSet.1 hp).eventually (e.open_source.mem_nhds hae)).exists
  exact Flow.exists_isSliceChart_of_mem
    (contMDiff_negGradientFlow_apply g hf le_top (hf'.of_le (by simp))) he
    (Flow.isInvariant_unstableSet _ a) e.open_source subset_rfl hDW hT

/-- **The stable set of a nondegenerate critical point is an embedded submanifold.** Let `g` be a
smooth Riemannian metric on a compact boundaryless manifold, `f` a `C^2` function and `a` a
nondegenerate critical point of `f`. There is a linear subspace `L` of the model, of dimension the
Morse coindex `finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f a`, such that, for
every finite `n` for which `f` is `C^(n+1)`, every point of the stable set of `a` under the flow
of `-∇f` lies in the source of a chart of the maximal `C^n` atlas that is a slice chart for that
stable set, with slice `L`. -/
theorem exists_submodule_forall_isSliceChart_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) :
    ∃ L : Submodule ℝ E, finrank ℝ L = finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f a ∧
      ∀ n : ℕ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f →
      ∀ p ∈ Flow.stableSet (negGradientFlow g hf) a,
      ∃ q : OpenPartialHomeomorph M E, p ∈ q.source ∧
        q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M ∧
        IsSliceChart q L (Flow.stableSet (negGradientFlow g hf) a) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let A : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    ha.exists_projection_exponential_bounds_neg_mgradient g (A := A) rfl
  refine ⟨LinearMap.range (P : E →ₗ[ℝ] E),
    ha.finrank_range_eq_finrank_sub_manifoldMorseIndex_of_neg_mgradient g rfl hP hAP hα hs hu,
    fun n hfn p hp ↦ ?_⟩
  -- The chart needs `1 ≤ n`; for `n = 0` it is taken in the `C^1` atlas.
  have hfn' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ((max n 1 : ℕ) + 1) f := by
    rcases le_total n 1 with h | h
    · rw [max_eq_right h]; exact hf
    · rw [max_eq_left h]; exact hfn
  obtain ⟨q, hpq, hq, hslice⟩ := exists_isSliceChart_stableSet_negGradientFlow g hf
    (le_max_right n 1) hfn' ha rfl hP hAP hα hs hu hp
  exact ⟨q, hpq, IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast le_max_left n 1) hq,
    by rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe]⟩

/-- **The unstable set of a nondegenerate critical point is an embedded submanifold.** Let `g` be
a smooth Riemannian metric on a compact boundaryless manifold, `f` a `C^2` function and `a` a
nondegenerate critical point of `f`. There is a linear subspace `L` of the model, of dimension the
Morse index `manifoldMorseIndex 𝓘(ℝ, E) f a`, such that, for
every finite `n` for which `f` is `C^(n+1)`, every point of the unstable set of `a` under the
flow of `-∇f` lies in the source of a chart of the maximal `C^n` atlas that is a slice chart for
that unstable set, with slice `L`. -/
theorem exists_submodule_forall_isSliceChart_unstableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) :
    ∃ L : Submodule ℝ E, finrank ℝ L = manifoldMorseIndex 𝓘(ℝ, E) f a ∧
      ∀ n : ℕ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f →
      ∀ p ∈ Flow.unstableSet (negGradientFlow g hf) a,
      ∃ q : OpenPartialHomeomorph M E, p ∈ q.source ∧
        q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M ∧
        IsSliceChart q L (Flow.unstableSet (negGradientFlow g hf) a) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let A : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    ha.exists_projection_exponential_bounds_neg_mgradient g (A := A) rfl
  refine ⟨LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E),
    ha.finrank_range_one_sub_eq_manifoldMorseIndex_of_neg_mgradient g rfl hP hAP hα hs hu,
    fun n hfn p hp ↦ ?_⟩
  -- The chart needs `1 ≤ n`; for `n = 0` it is taken in the `C^1` atlas.
  have hfn' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ((max n 1 : ℕ) + 1) f := by
    rcases le_total n 1 with h | h
    · rw [max_eq_right h]; exact hf
    · rw [max_eq_left h]; exact hfn
  obtain ⟨q, hpq, hq, hslice⟩ := exists_isSliceChart_unstableSet_negGradientFlow g hf
    (le_max_right n 1) hfn' ha rfl hP hAP hα hs hu hp
  exact ⟨q, hpq, IsManifold.maximalAtlas_subset_of_le (by exact_mod_cast le_max_left n 1) hq,
    by rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe]⟩

/-- **The stable set of a nondegenerate critical point of a smooth function is a smooth embedded
submanifold.** Let `g` be a smooth Riemannian metric on a compact boundaryless manifold, `f` a
smooth function and `a` a nondegenerate critical point of `f`. There is a linear subspace `L` of
the model, of dimension the Morse coindex `finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f a`, such
that every point of the stable set of `a` under the flow of `-∇f` lies in the source of a chart of
the maximal smooth atlas that is a slice chart for that stable set, with slice `L`. -/
theorem exists_submodule_forall_isSliceChart_infty_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) :
    ∃ L : Submodule ℝ E, finrank ℝ L = finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f a ∧
      ∀ p ∈ Flow.stableSet (negGradientFlow g hf) a,
      ∃ q : OpenPartialHomeomorph M E, p ∈ q.source ∧
        q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
        IsSliceChart q L (Flow.stableSet (negGradientFlow g hf) a) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let A : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    ha.exists_projection_exponential_bounds_neg_mgradient g (A := A) rfl
  refine ⟨LinearMap.range (P : E →ₗ[ℝ] E),
    ha.finrank_range_eq_finrank_sub_manifoldMorseIndex_of_neg_mgradient g rfl hP hAP hα hs hu,
    fun p hp ↦ ?_⟩
  obtain ⟨q, hpq, hq, hslice⟩ :=
    exists_isSliceChart_infty_stableSet_negGradientFlow g hf hf' ha rfl hP hAP hα hs hu hp
  exact ⟨q, hpq, hq, by rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe]⟩

/-- **The unstable set of a nondegenerate critical point of a smooth function is a smooth embedded
submanifold.** Let `g` be a smooth Riemannian metric on a compact boundaryless manifold, `f` a
smooth function and `a` a nondegenerate critical point of `f`. There is a linear subspace `L` of
the model, of dimension the Morse index `manifoldMorseIndex 𝓘(ℝ, E) f a`, such that every point
of the unstable set of `a` under the flow of `-∇f` lies in the source of a chart of the maximal
smooth atlas that is a slice chart for that unstable set, with slice `L`. -/
theorem exists_submodule_forall_isSliceChart_infty_unstableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) (hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) :
    ∃ L : Submodule ℝ E, finrank ℝ L = manifoldMorseIndex 𝓘(ℝ, E) f a ∧
      ∀ p ∈ Flow.unstableSet (negGradientFlow g hf) a,
      ∃ q : OpenPartialHomeomorph M E, p ∈ q.source ∧
        q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M ∧
        IsSliceChart q L (Flow.unstableSet (negGradientFlow g hf) a) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let A : E →L[ℝ] E :=
    LinearMap.toContinuousLinearMap (vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    ha.exists_projection_exponential_bounds_neg_mgradient g (A := A) rfl
  refine ⟨LinearMap.range ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E),
    ha.finrank_range_one_sub_eq_manifoldMorseIndex_of_neg_mgradient g rfl hP hAP hα hs hu,
    fun p hp ↦ ?_⟩
  obtain ⟨q, hpq, hq, hslice⟩ :=
    exists_isSliceChart_infty_unstableSet_negGradientFlow g hf hf' ha rfl hP hAP hα hs hu hp
  exact ⟨q, hpq, hq, by rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe]⟩

/-- **The tangent spaces of the stable set of a nondegenerate critical point.** Let `g` be a
smooth Riemannian metric on a compact boundaryless manifold, `f` a `C^2` function and `a` a
nondegenerate critical point of `f`. There is a linear subspace `L` of the model, of dimension
the Morse coindex `finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f a`, with the following property.
Every point `y` of the stable set of `a` under the flow of `-∇f` lies in the source of a slice
chart `q` of the maximal `C^1` atlas for that set, with slice `L`, and the span of the tangent cone
of the set at `y` is the preimage of `L` under the differential of `q` at `y`. -/
theorem exists_submodule_forall_span_mtangentConeAt_stableSet_negGradientFlow_eq_comap
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) :
    ∃ L : Submodule ℝ E, finrank ℝ L = finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f a ∧
      ∀ y ∈ Flow.stableSet (negGradientFlow g hf) a,
      ∃ q : OpenPartialHomeomorph M E, y ∈ q.source ∧
        q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧
        IsSliceChart q L (Flow.stableSet (negGradientFlow g hf) a) ∧
        Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) a) y) =
          L.comap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q y).toLinearMap := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨L, hL, hS⟩ := exists_submodule_forall_isSliceChart_stableSet_negGradientFlow g hf ha
  refine ⟨L, hL, fun y hy ↦ ?_⟩
  obtain ⟨q, hyq, hq, hslice⟩ := hS 1 hf y hy
  exact ⟨q, hyq, hq, hslice, hslice.span_mtangentConeAt_eq_comap one_ne_zero hq
    L.isClosed_of_finiteDimensional hyq hy⟩

/-- **The dimension of the tangent spaces of the stable set.** Let `g` be a smooth Riemannian
metric on a compact boundaryless manifold, `f` a `C^2` function and `a` a nondegenerate critical
point of `f`. At every point `y` of the stable set of `a` under the flow of `-∇f`, the span of
the tangent cone of that set has dimension the Morse coindex
`finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f a`. -/
theorem finrank_span_mtangentConeAt_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {y : M}
    (hy : y ∈ Flow.stableSet (negGradientFlow g hf) a) :
    finrank ℝ (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) a) y)) =
      finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f a := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨L, hL, hS⟩ := exists_submodule_forall_isSliceChart_stableSet_negGradientFlow g hf ha
  obtain ⟨q, hyq, hq, hslice⟩ := hS 1 hf y hy
  rw [hslice.finrank_span_mtangentConeAt one_ne_zero hq L.isClosed_of_finiteDimensional hyq hy,
    hL]

/-- **The tangent spaces of the unstable set of a nondegenerate critical point.** Let `g` be a
smooth Riemannian metric on a compact boundaryless manifold, `f` a `C^2` function and `a` a
nondegenerate critical point of `f`. There is a linear subspace `L` of the model, of dimension
the Morse index `manifoldMorseIndex 𝓘(ℝ, E) f a`, with the following property. Every point `y`
of the unstable set of `a` under the flow of `-∇f` lies in the source of a slice chart `q` of the
maximal `C^1` atlas for that set, with slice `L`, and the span of the tangent cone of the set at
`y` is the preimage of `L` under the differential of `q` at `y`. -/
theorem exists_submodule_forall_span_mtangentConeAt_unstableSet_negGradientFlow_eq_comap
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) :
    ∃ L : Submodule ℝ E, finrank ℝ L = manifoldMorseIndex 𝓘(ℝ, E) f a ∧
      ∀ y ∈ Flow.unstableSet (negGradientFlow g hf) a,
      ∃ q : OpenPartialHomeomorph M E, y ∈ q.source ∧
        q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M ∧
        IsSliceChart q L (Flow.unstableSet (negGradientFlow g hf) a) ∧
        Submodule.span ℝ
            (mtangentConeAt 𝓘(ℝ, E) (Flow.unstableSet (negGradientFlow g hf) a) y) =
          L.comap (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) q y).toLinearMap := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨L, hL, hS⟩ := exists_submodule_forall_isSliceChart_unstableSet_negGradientFlow g hf ha
  refine ⟨L, hL, fun y hy ↦ ?_⟩
  obtain ⟨q, hyq, hq, hslice⟩ := hS 1 hf y hy
  exact ⟨q, hyq, hq, hslice, hslice.span_mtangentConeAt_eq_comap one_ne_zero hq
    L.isClosed_of_finiteDimensional hyq hy⟩

/-- **The dimension of the tangent spaces of the unstable set.** Let `g` be a smooth Riemannian
metric on a compact boundaryless manifold, `f` a `C^2` function and `a` a nondegenerate critical
point of `f`. At every point `y` of the unstable set of `a` under the flow of `-∇f`, the span of
the tangent cone of that set has dimension the Morse index
`manifoldMorseIndex 𝓘(ℝ, E) f a`. -/
theorem finrank_span_mtangentConeAt_unstableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {y : M}
    (hy : y ∈ Flow.unstableSet (negGradientFlow g hf) a) :
    finrank ℝ (Submodule.span ℝ
        (mtangentConeAt 𝓘(ℝ, E) (Flow.unstableSet (negGradientFlow g hf) a) y)) =
      manifoldMorseIndex 𝓘(ℝ, E) f a := by
  have : IsManifold 𝓘(ℝ, E) 1 M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  obtain ⟨L, hL, hS⟩ := exists_submodule_forall_isSliceChart_unstableSet_negGradientFlow g hf ha
  obtain ⟨q, hyq, hq, hslice⟩ := hS 1 hf y hy
  rw [hslice.finrank_span_mtangentConeAt one_ne_zero hq L.isClosed_of_finiteDimensional hyq hy,
    hL]

end SymplecticGeometry

end
