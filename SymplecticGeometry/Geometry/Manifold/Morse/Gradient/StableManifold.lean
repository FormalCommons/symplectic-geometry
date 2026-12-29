/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
public import SymplecticGeometry.Geometry.Manifold.CenteredExtChartAt
import SymplecticGeometry.Analysis.Calculus.ProjectionGraph
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Trapping
import SymplecticGeometry.Geometry.Manifold.Flow.SliceChart
import SymplecticGeometry.Geometry.Manifold.Morse.EnergyBarrier
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Geometry.Manifold.ProjectionGraphChart
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.VectorField.HyperbolicZero
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# Stable and unstable sets of a negative gradient flow: embedded submanifolds and dimensions

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, `f` a `C^(n+1)` function with `n ≥ 1` finite or `∞`, and `a` a
nondegenerate critical point of `f`. Let `A` be the chart derivative at `a` of `-∇f`, and `P` a
projection giving an exponential dichotomy of `A`, as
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
  applies to its trajectories. These two steps make up
  `SymplecticGeometry.exists_negGradientFlow_mem_iff_eq_add_localStableGraph`, which describes in
  the same way the points near `a` whose forward orbit stays in any set squeezed between a small
  chart ball and a fixed larger one.
* The graph chart `ContinuousLinearMap.exists_projectionGraphChart_ball` straightens the graph onto
  the range of `P`; composed with the centred chart at `a`, it is a chart of the `C^n` maximal
  atlas (`SymplecticGeometry.exists_mem_maximalAtlas_mem_iff_mem_range`).

The unstable set is derived from the stable one. The flow for `-f` is the flow for `f` run
backwards (`SymplecticGeometry.negGradientFlow_neg`), so the unstable set of `a` for `f` is its
stable set for `-f` (Tau Ceti's `Flow.stableSet_reverse`). The chart derivative at `a` of the
negative gradient of `-f` is `-A` (`TauCeti.vectorFieldChartDerivative_neg`), and `1 - P` gives
an exponential dichotomy of `-A` (`ContinuousLinearMap.exponential_bounds_neg_one_sub`, which
also gives that `1 - P` is an idempotent commuting with `-A`); these facts together are
`SymplecticGeometry.vectorFieldChartDerivative_neg_mgradient_neg_and_one_sub`, in the library's
`SymplecticGeometry.Geometry.Manifold.Morse.Linearization`.
This is how Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.unstableSet_eq_stableSet_neg` treats adapted
pseudo-gradients.

Tau Ceti's local graphs are `C^n` for each finite `n`, on a ball whose radius depends on `n`, so
this gives charts in the `C^n` atlas for each finite `n`. For a smooth `f`, the graph `G` given
for `n = 1` is smooth on a smaller ball. Near a point `v` of the range of `P` close to `0`, the
point of the graph over `v` lies in the stable set, so it has a slice chart of the `C^n` atlas
with slice the range of `P`, for each finite `n`, and `G` is `C^n` at `v`
(`SymplecticGeometry.contDiffAt_of_isSliceChart_graph`). Since `G` factors through `P`, it is
then smooth on a ball (`ContinuousLinearMap.contDiffAt_infty_of_forall_nat_mem_range`), and the
chart at `a` is in the smooth atlas.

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

* `SymplecticGeometry.eventually_forall_negGradientFlow_mem_of_mem_stableSet`: near a critical
  point `q` with no other critical point nearby, the forward orbits of the points of the stable set
  of `q` stay in any given neighbourhood of `q`.
* `SymplecticGeometry.exists_negGradientFlow_mem_iff_eq_add_localStableGraph`: near `a`, read in
  the centred chart, the stable set, and the set of points whose forward orbit stays in a given
  neighbourhood of `a` that is not too large, are the local stable graph over the range of `P`.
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
  linear subspace that is the slice of such charts around every point of the set, for every `n`,
  finite or `∞`, such that `f` is `C^(n+1)`; it has dimension the Morse coindex
  `finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f a` for the stable set and the Morse index
  `manifoldMorseIndex 𝓘(ℝ, E) f a` for the unstable set.
* `exists_submodule_forall_span_mtangentConeAt_stableSet_negGradientFlow_eq_comap`
  and its unstable analogue: at every point `y` of the set, the span of its tangent cone, the
  tangent space used by `SymplecticGeometry.IsMorseSmaleGradient`, is the preimage of that
  subspace under the differential at `y` of a slice chart.
* `SymplecticGeometry.finrank_span_mtangentConeAt_stableSet_negGradientFlow` and
  `SymplecticGeometry.finrank_span_mtangentConeAt_unstableSet_negGradientFlow`: these tangent
  spaces have dimension the Morse coindex and the Morse index.
* `SymplecticGeometry.finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow`: the
  normal spaces of the stable set have dimension the Morse index.
* `SymplecticGeometry.isOpen_stableSet_negGradientFlow_of_manifoldMorseIndex_eq_zero` and
  `SymplecticGeometry.isOpen_unstableSet_negGradientFlow_of_manifoldMorseIndex_eq_finrank`: the
  stable set of a critical point of index `0` and the unstable set of one of index `finrank ℝ E`
  are open.

## Implementation notes

The argument for the stable set follows Tau Ceti's
`TauCeti.IsNondegenerateCriticalPoint.exists_stableSet_chart_neg_metricGradient_hasFDerivAt_id`
(`TauCeti.Analysis.Calculus.Morse.MetricGradient.GlobalChart`), which does this for a metric
gradient flow on a vector space, on a manifold through the extended chart at `a`. The passage from
integral curves to the stable set
(`SymplecticGeometry.mem_stableSet_negGradientFlow_of_isMIntegralCurveOn`) follows Tau Ceti's
private `TauCeti.mem_stableSet_globalFlow_of_isMIntegralCurveOn`
(`TauCeti.Geometry.Manifold.VectorField.HyperbolicZero.Global`). That the points of the stable
set near an isolated critical point have forward orbits near it
(`SymplecticGeometry.eventually_forall_negGradientFlow_mem_of_mem_stableSet`) comes from
`Flow.exists_mem_nhds_forall_apply_mem_of_le`, since `f` decreases along the flow and stays above
its value at the critical point on the stable set. The transport of the chart at `a`
to every point of the set follows Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.exists_stableSet_chart`
(`TauCeti.Geometry.Manifold.Morse.Stable.Manifold`), for the negative gradient of any metric in
place of an adapted pseudo-gradient. The openness of the stable set of a critical point of index
`0` and of the unstable set of one of index `finrank ℝ E` follows Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.isOpen_stableSet_of_manifoldMorseIndex_eq_zero` and
`TauCeti.IsAdaptedPseudoGradient.isOpen_unstableSet_of_manifoldMorseIndex_eq_finrank`, in the same
file, with the slice charts of this file in place of those of an adapted pseudo-gradient.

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

/-- A forward integral curve of `-∇f` that tends to `a` starts at a point of the stable set of
`a` under the negative gradient flow: on `[0, ∞)` it is the orbit of its initial point. -/
theorem mem_stableSet_negGradientFlow_of_isMIntegralCurveOn (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {γ : ℝ → M}
    (hγ : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      IsMIntegralCurveOn γ (-mgradient 𝓘(ℝ, E) f) (Ici 0))
    {a : M} (ha : Tendsto γ atTop (𝓝 a)) :
    γ 0 ∈ Flow.stableSet (negGradientFlow g hf) a := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have heq := eqOn_globalFlow_of_isMIntegralCurveOn (contMDiff_neg_mgradient_one hf)
    (isCompleteVectorField_of_compactSpace (contMDiff_neg_mgradient_one hf)) hγ
    isPreconnected_Ici self_mem_Ici
  exact (Flow.tendsto_atTop_iff_mem_stableSet_of_eqOn (b := 0) fun s hs ↦ by
    simpa only [sub_zero, negGradientFlow_apply, globalFlow_apply] using heq hs).1 ha

/-- **Points of the stable set near an isolated critical point stay near it.** Let `q` be a
critical point of `f` near which `f` has no other critical point. For every neighbourhood `U`
of `q`, the forward orbit of every point of the stable set of `q` close enough to `q` stays
in `U`. -/
theorem eventually_forall_negGradientFlow_mem_of_mem_stableSet
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {q : M} (hcrit : q ∈ criticalPoints 𝓘(ℝ, E) f)
    (hq : ∀ᶠ y in 𝓝[≠] q, y ∉ criticalPoints 𝓘(ℝ, E) f) {U : Set M} (hU : U ∈ 𝓝 q) :
    ∀ᶠ y in 𝓝 q, y ∈ Flow.stableSet (negGradientFlow g hf) q →
      ∀ t, 0 ≤ t → negGradientFlow g hf t y ∈ U := by
  have hisol : ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q :=
    (eventually_nhdsWithin_iff.1 hq).mono fun y hy hyc ↦ by_contra fun hne ↦ hy hne hyc
  obtain ⟨W, hW, hWU⟩ := Flow.exists_mem_nhds_forall_apply_mem_of_le hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf) (negGradientFlow_eq_self g hf hcrit)
    (eventually_forall_negGradientFlow_eq_self_imp_eq g hf hisol) hU
  filter_upwards [hW] with y hy hyS t ht
  exact hWU y hy t ht (Flow.le_of_mem_stableSet_of_antitone
    ((Flow.apply_mem_stableSet_iff _ t).2 hyS) hf.continuous.continuousAt
    (antitone_negGradientFlow g hf _))

/-- **Forward orbits confined near a critical point form the local stable graph.** Let `g` be a
smooth Riemannian metric on a compact boundaryless manifold, `1 ≤ n < ∞`, `f` a `C^(n+1)`
function, `a` a nondegenerate critical point of `f`, `A` the chart derivative at `a` of `-∇f` and
`P` a projection commuting with `A` giving an exponential dichotomy of `A`. Write `e` for the
extended chart and `κ` for the centred chart at `a`. There are `ρ > 0` and a continuous map
`G : E → E`, vanishing with derivative zero at `0`, with values in the kernel of `P`, factoring
through `P` and `C^n` on the closed ball of radius `ρ`, such that `e a + (w + G w)` lies in the
target of `e` for every `w` in the range of `P` with `‖w‖ ≤ ρ`, and such that the following hold.

* There is `η > 0` such that a point `y` of the source of `κ` with `‖κ y‖ < η` lies in the stable
  set of `a` if and only if `κ y = w + G w` for some `w` in the range of `P` with `‖w‖ ≤ ρ`.
* There is a radius `R > 0` such that, for every set `S` of points of the form `κ.symm v` with
  `‖v‖ ≤ R`, that contains every point `y` of the source of `κ` with `‖κ y‖ < δ` for some
  `δ > 0`, there is `η > 0` such that, for a point `y` of the source of `κ` with `‖κ y‖ < η`, the
  forward orbit of `y` under the flow of `-∇f` stays in `S` if and only if `κ y = w + G w` for
  some `w` in the range of `P` with `‖w‖ ≤ ρ`. -/
theorem exists_negGradientFlow_mem_iff_eq_add_localStableGraph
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
    ∃ ρ > 0, ∃ G : E → E, Continuous G ∧ G 0 = 0 ∧ (∀ v, P (G v) = 0) ∧ (∀ v, G (P v) = G v) ∧
      HasFDerivAt G (0 : E →L[ℝ] E) 0 ∧ (∀ v ∈ closedBall (0 : E) ρ, ContDiffAt ℝ n G v) ∧
      (∀ w ∈ range P ∩ closedBall 0 ρ,
        extChartAt 𝓘(ℝ, E) a a + (w + G w) ∈ (extChartAt 𝓘(ℝ, E) a).target) ∧
      (∃ η > 0, ∀ y ∈ (centeredExtChartAt 𝓘(ℝ, E) a).source,
        ‖centeredExtChartAt 𝓘(ℝ, E) a y‖ < η →
        (y ∈ Flow.stableSet (negGradientFlow g hf) a ↔
          ∃ w ∈ range P ∩ closedBall 0 ρ, centeredExtChartAt 𝓘(ℝ, E) a y = w + G w)) ∧
      ∃ R > 0, ∀ S : Set M, S ⊆ (centeredExtChartAt 𝓘(ℝ, E) a).symm '' closedBall 0 R →
        (∃ δ > 0, ∀ y ∈ (centeredExtChartAt 𝓘(ℝ, E) a).source,
          ‖centeredExtChartAt 𝓘(ℝ, E) a y‖ < δ → y ∈ S) →
        ∃ η > 0, ∀ y ∈ (centeredExtChartAt 𝓘(ℝ, E) a).source,
          ‖centeredExtChartAt 𝓘(ℝ, E) a y‖ < η →
          ((∀ t, 0 ≤ t → negGradientFlow g hf t y ∈ S) ↔
            ∃ w ∈ range P ∩ closedBall 0 ρ, centeredExtChartAt 𝓘(ℝ, E) a y = w + G w) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  -- The local stable graph of the zero `a` of the `C^n` vector field `-∇f`.
  obtain ⟨r, hr, ρ, hρ, G, C, hGL, hG0, hGd, hGn, hPG, hGP, hrt, hnorm, hset, -, -, htend⟩ :=
    A.exists_localStableGraph_of_contMDiffAt P hs hu hα hP hAP hn
      (contMDiff_neg_mgradient (n := n) hfn a)
      (neg_mgradient_eq_zero_of_mem_criticalPoints ha.mem_criticalPoints) hA
  -- The energy barrier for `-∇f`, gradient-like for `-f`.
  have hX : IsGradientLike (-f) (-mgradient 𝓘(ℝ, E) f) := by
    simpa only [mgradient_neg'] using isGradientLike_mgradient g (-f)
  have hf1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 f := hf.of_le (by norm_num)
  obtain ⟨r₀, hr₀, -, hconf⟩ := hX.exists_forall_mem_source_and_norm_centeredExtChartAt_le
    hf1.neg (contMDiff_neg_mgradient_one hf).continuous ha.neg.eventually_notMem_criticalPoints
  set e := extChartAt 𝓘(ℝ, E) a
  set κ := centeredExtChartAt 𝓘(ℝ, E) a
  have htgt (w : E) (hw : w ∈ range P ∩ closedBall 0 ρ) : e a + (w + G w) ∈ e.target :=
    hrt (by simpa [dist_eq_norm] using hnorm w hw)
  -- Both iffs, for a set `S` squeezed between a small chart ball and the chart ball of radius `r`.
  have hkey (S : Set M) (hSR : S ⊆ κ.symm '' closedBall 0 r)
      (hδS : ∃ δ > 0, ∀ y ∈ κ.source, ‖κ y‖ < δ → y ∈ S) :
      ∃ η > 0, ∀ y ∈ κ.source, ‖κ y‖ < η →
        ((∀ t, 0 ≤ t → negGradientFlow g hf t y ∈ S) ↔
          ∃ w ∈ range P ∩ closedBall 0 ρ, κ y = w + G w) ∧
        (y ∈ Flow.stableSet (negGradientFlow g hf) a ↔
          ∃ w ∈ range P ∩ closedBall 0 ρ, κ y = w + G w) := by
    obtain ⟨δ, hδ, hδS⟩ := hδS
    -- The barrier for the radius `min (δ / 2) r₀`, below which every point lies in `S`.
    set r₁ := min (δ / 2) r₀
    have hr₁ : 0 < r₁ := lt_min (half_pos hδ) hr₀
    obtain ⟨ε, hε, hconf⟩ := hconf r₁ ⟨hr₁, min_le_right _ _⟩
    obtain ⟨η₀, hη₀, -, hη₀f⟩ := exists_ball_mapsTo_centeredExtChartAt_symm 𝓘(ℝ, E) a
      (T := {y | f y < f a + ε}) ((isOpen_lt hf1.continuous continuous_const).mem_nhds
        (by simpa using hε))
    set η := min (min η₀ (r₁ / 2)) (ρ / (‖P‖ + 1))
    have hη : 0 < η := lt_min (lt_min hη₀ (half_pos hr₁)) (div_pos hρ (by positivity))
    refine ⟨η, hη, fun y hy hyη ↦ ?_⟩
    have hκy : κ y = e y - e a := centeredExtChartAt_apply _ a y
    have hyP : ‖P (e y - e a)‖ ≤ ρ := by
      rw [← hκy]
      calc ‖P (κ y)‖ ≤ ‖P‖ * ‖κ y‖ := P.le_opNorm _
        _ ≤ (‖P‖ + 1) * η := by gcongr; linarith [norm_nonneg P]
        _ ≤ ρ := by
          rw [← le_div_iff₀' (by positivity)]
          exact min_le_right _ _
    -- The set of Tau Ceti's local stable graph, through the chart `κ`.
    have hmem : y ∈ {p : M | (∃ γ : ℝ → M, IsMIntegralCurveOn γ (fun y ↦ -mgradient 𝓘(ℝ, E) f y)
        (Ici 0) ∧
        γ 0 = p ∧ MapsTo γ (Ici 0) (e.symm '' closedBall (e a) r)) ∧ ‖P (e p - e a)‖ ≤ ρ} ↔
        ∃ w ∈ range P ∩ closedBall 0 ρ, κ y = w + G w := by
      rw [hset]
      exact exists_congr fun w ↦ and_congr_right fun hw ↦
        extChartAt_symm_add_eq_iff_centeredExtChartAt_eq _ a hy (htgt w hw)
    rw [← hmem]
    simp only [mem_ofPred_eq, hyP, and_true]
    -- An orbit confined to `S` is confined to Tau Ceti's ball.
    have hSB (hyS : ∀ t, 0 ≤ t → negGradientFlow g hf t y ∈ S) :
        ∃ γ : ℝ → M, IsMIntegralCurveOn γ (fun y ↦ -mgradient 𝓘(ℝ, E) f y) (Ici 0) ∧
          γ 0 = y ∧ MapsTo γ (Ici 0) (e.symm '' closedBall (e a) r) := by
      refine ⟨fun t ↦ negGradientFlow g hf t y,
        (isMIntegralCurve_negGradientFlow g hf y).isMIntegralCurveOn _, Flow.map_zero_apply _ _,
        fun t ht ↦ ?_⟩
      obtain ⟨v, hv, hvy⟩ := hSR (hyS t ht)
      refine ⟨v + e a, by simpa [dist_eq_norm] using hv, ?_⟩
      exact (centeredExtChartAt_symm_apply _ a v).symm.trans hvy
    -- A forward integral curve confined to Tau Ceti's ball is the orbit, which tends to `a`.
    have hBs (hyB : ∃ γ : ℝ → M, IsMIntegralCurveOn γ (fun y ↦ -mgradient 𝓘(ℝ, E) f y) (Ici 0) ∧
        γ 0 = y ∧ MapsTo γ (Ici 0) (e.symm '' closedBall (e a) r)) :
        y ∈ Flow.stableSet (negGradientFlow g hf) a := by
      obtain ⟨γ, hγ, rfl, hγB⟩ := hyB
      exact mem_stableSet_negGradientFlow_of_isMIntegralCurveOn g hf hγ (htend γ hγ hγB)
    -- The barrier keeps the orbit of a point of the stable set near `a` in `S`.
    have hsS (hst : y ∈ Flow.stableSet (negGradientFlow g hf) a) :
        ∀ t, 0 ≤ t → negGradientFlow g hf t y ∈ S := by
      have h0 : negGradientFlow g hf 0 y = y := Flow.map_zero_apply _ _
      have hyf : f y < f a + ε := by
        have := hη₀f (mem_ball_zero_iff.2 (hyη.trans_le ((min_le_left _ _).trans
          (min_le_left _ _))))
        rwa [κ.left_inv hy] at this
      intro t ht
      obtain ⟨hts, htr⟩ := hconf (fun t ↦ negGradientFlow g hf t y)
        (isMIntegralCurve_negGradientFlow g hf y) (Flow.mem_stableSet.1 hst) (by rwa [h0])
        (by rw [h0]; exact hyη.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
        (by rw [h0]; simp only [Pi.neg_apply]; linarith) t ht
      exact hδS _ hts (htr.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))
    exact ⟨⟨hSB, fun h ↦ hsS (hBs h)⟩, ⟨fun h ↦ hSB (hsS h), hBs⟩⟩
  refine ⟨ρ, hρ, G, hGL.continuous, hG0, hPG, hGP, hGd, hGn, htgt, ?_, r, hr,
    fun S hSR hδS ↦ ?_⟩
  · -- The stable set does not depend on `S`: take the chart ball of radius `r`.
    obtain ⟨η, hη, h⟩ := hkey (κ.symm '' closedBall 0 r) subset_rfl
      ⟨r, hr, fun y hy hyr ↦ ⟨κ y, mem_closedBall_zero_iff.2 hyr.le, κ.left_inv hy⟩⟩
    exact ⟨η, hη, fun y hy hyη ↦ (h y hy hyη).2⟩
  · obtain ⟨η, hη, h⟩ := hkey S hSR hδS
    exact ⟨η, hη, fun y hy hyη ↦ (h y hy hyη).1⟩

/-- **Near the critical point, the stable set is a graph over the range of `P`.** Under the
hypotheses of `SymplecticGeometry.exists_mem_maximalAtlas_stableSet_negGradientFlow_iff`, with
`n` finite, write `e` for the extended chart at `a`. There are an open neighbourhood `U` of `a`, a
radius `ρ > 0` and a continuous map `G : E → E`, vanishing with derivative zero at `0`, with
values in the kernel of `P`, factoring through `P` and `C^n` on the closed ball of radius `ρ`,
such that
`e a + (z + G z)` lies in the target of `e` for every `z` in the range of `P` with `‖z‖ ≤ ρ`, and
a point `y` of `U` lies in the stable set of `a` exactly when it is `e.symm (e a + (z + G z))` for
such a `z`. -/
theorem exists_isOpen_mem_stableSet_negGradientFlow_iff_mem_image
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
      ∀ y ∈ U, (y ∈ Flow.stableSet (negGradientFlow g hf) a ↔
        y ∈ (fun z ↦ (extChartAt 𝓘(ℝ, E) a).symm
          (extChartAt 𝓘(ℝ, E) a a + (z + G z))) '' (range P ∩ closedBall 0 ρ)) := by
  obtain ⟨ρ, hρ, G, hGc, hG0, hPG, hGP, hGd, hGn, htgt, ⟨η, hη, hS⟩, -⟩ :=
    exists_negGradientFlow_mem_iff_eq_add_localStableGraph g hf hn hfn ha hA hP hAP hα hs hu
  refine ⟨chartBall 𝓘(ℝ, E) a η, (chartBall 𝓘(ℝ, E) a η).isOpen,
    (mem_chartBall_iff_norm_centeredExtChartAt_lt _ _).2
      ⟨mem_centeredExtChartAt_source _ a, by simp [hη]⟩,
    ρ, hρ, G, hGc, hG0, hPG, hGP, hGd, hGn, htgt, fun y hyb ↦ ?_⟩
  obtain ⟨hyκ, hyη⟩ := (mem_chartBall_iff_norm_centeredExtChartAt_lt _ _).1 hyb
  rw [hS y hyκ hyη]
  exact exists_congr fun w ↦ and_congr_right fun hw ↦
    (extChartAt_symm_add_eq_iff_centeredExtChartAt_eq _ a hyκ (htgt w hw)).symm

/-- **The stable set of a negative gradient flow is a slice near the critical point.** Let `g` be
a smooth Riemannian metric on a compact boundaryless manifold, `n ≥ 1` finite or `∞`, `f` a
`C^(n+1)` function, and `a` a nondegenerate critical point of `f`. Let `A` be the chart derivative
at `a` of `-∇f`, and `P` a projection commuting with `A` such that `exp (t • A)` contracts the
range of `P` exponentially forward in time and the kernel of `P` exponentially backward in time.
Then some chart `q` of the maximal `C^n` atlas has `a` in its source, and a point `y` of that
source belongs to the stable set of `a` under the flow of `-∇f` exactly when `q y` is in the range
of `P`. -/
theorem exists_mem_maximalAtlas_stableSet_negGradientFlow_iff (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {n : ℕ∞} (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {a : M}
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
  -- At a finite level `m`, the local stable graph is `C^m`, and the graph chart straightens it.
  have hfin (m : ℕ) (hm : 1 ≤ m) (hfm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (m + 1) f) :
      ∃ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) m M, a ∈ q.source ∧ ∀ y ∈ q.source,
        y ∈ Flow.stableSet (negGradientFlow g hf) a ↔ q y ∈ range P := by
    obtain ⟨U, hU, haU, ρ, hρ, G, -, -, hPG, -, hGd, hGn, htgt, hS⟩ :=
      exists_isOpen_mem_stableSet_negGradientFlow_iff_mem_image g hf hm hfm ha hA hP hAP hα hs hu
    exact exists_mem_maximalAtlas_mem_iff_mem_range a hU haU hP hPG hGd hρ hGn htgt
      fun y hy _ _ ↦ hS y hy
  induction n using ENat.recTopCoe with
  | coe n => exact hfin n (by exact_mod_cast hn) (by exact_mod_cast hfn)
  | top => ?_
  have hf' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f := by simpa using hfn
  -- The local stable graph `G` for `n = 1`, `C^1` on the ball of radius `ρ`.
  obtain ⟨U, hU, haU, ρ, hρ, G, -, hG0, hPG, hGP, hGd, hG1, htgt, hS⟩ :=
    exists_isOpen_mem_stableSet_negGradientFlow_iff_mem_image g hf le_rfl
      (hf.of_le (by norm_num)) ha hA hP hAP hα hs hu
  set e := extChartAt 𝓘(ℝ, E) a with he
  set Γ : E → M := fun z ↦ e.symm (e a + (z + G z)) with hΓ
  have hPz {z : E} (hz : z ∈ range P) : P z = z :=
    ContinuousLinearMap.IsIdempotentElem.apply_coe_range hP ⟨z, LinearMap.mem_range.2 hz⟩
  have hPΓ {z : E} (hz : z ∈ range P ∩ closedBall 0 ρ) : P (e (Γ z) - e a) = z := by
    rw [hΓ, e.right_inv (htgt z hz), add_sub_cancel_left, map_add, hPG, add_zero, hPz hz.1]
  have hz0 : (0 : E) ∈ range P ∩ closedBall 0 ρ := ⟨⟨0, map_zero P⟩, by simp [hρ.le]⟩
  have hΓc : ContinuousAt Γ 0 :=
    (continuousAt_extChartAt_symm'' (htgt 0 hz0)).comp (f := fun z ↦ e a + (z + G z))
      (continuousAt_const.add (continuousAt_id.add hGd.continuousAt))
  have hΓ0 : Γ 0 = a := by simp [hΓ, hG0, he]
  -- Near `0`, the graph lies in `U`, hence in the stable set.
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_nhds_iff.1 (hΓc.preimage_mem_nhds (hΓ0 ▸ hU.mem_nhds haU))
  set ρ₁ := min δ ρ
  have hρ₁ : 0 < ρ₁ := lt_min hδ hρ
  have hsub {z : E} (hz : z ∈ range P ∩ ball 0 ρ₁) : z ∈ range P ∩ closedBall 0 ρ :=
    ⟨hz.1, mem_closedBall_zero_iff.2 ((mem_ball_zero_iff.1 hz.2).le.trans (min_le_right _ _))⟩
  have hmemS {z : E} (hz : z ∈ range P ∩ ball 0 ρ₁) :
      Γ z ∈ Flow.stableSet (negGradientFlow g hf) a := by
    have hzρ := hsub hz
    exact (hS (Γ z) (hδU (ball_subset_ball (min_le_left _ _) hz.2))).2 ⟨z, hzρ, rfl⟩
  -- At every point `v` of the graph over that ball, `G` is `C^m` for every finite `m`: the chart
  -- of level `m` at `a`, moved along the flow, is a slice chart at the point over `v`.
  have hGn (m : ℕ) (v : E) (hv : v ∈ range P ∩ ball 0 ρ₁) : ContDiffAt ℝ m G v := by
    suffices h : ContDiffAt ℝ (max m 1 : ℕ) G v from h.of_le (by exact_mod_cast le_max_left m 1)
    have hm : 1 ≤ max m 1 := le_max_right m 1
    have hfm : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ((max m 1 : ℕ) + 1) f := hf'.of_le (by exact_mod_cast le_top)
    obtain ⟨q₀, hq₀, haq₀, hq₀S⟩ := hfin _ hm hfm
    obtain ⟨T, hT⟩ :=
      ((Flow.mem_stableSet.1 (hmemS hv)).eventually (q₀.open_source.mem_nhds haq₀)).exists
    obtain ⟨q, hvq, hq, hsl⟩ := Flow.exists_isSliceChart_of_mem
      (contMDiff_negGradientFlow_apply g hf (by exact_mod_cast hm) (by exact_mod_cast hfm)) hq₀
      (Flow.isInvariant_stableSet _ a) q₀.open_source subset_rfl hq₀S hT
    exact contDiffAt_of_isSliceChart_graph (by exact_mod_cast (zero_lt_one.trans_le hm).ne') a hP
      hPG hGP hv.1 ((hG1 v (hsub hv).2).differentiableAt one_ne_zero) (htgt v (hsub hv))
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hv.2) fun w hw hwP ↦ hmemS ⟨hwP, hw⟩) hq hvq
      hsl
  -- Since `G = G ∘ P`, `G` is smooth on a closed ball around `0`.
  set ρ₂ := ρ₁ / (2 * (‖P‖ + 1))
  have hc : 0 < 2 * (‖P‖ + 1) := by positivity
  have hρ₂ : 0 < ρ₂ := div_pos hρ₁ hc
  have hρ₂ρ : ρ₂ ≤ ρ := (div_le_self hρ₁.le (by linarith [norm_nonneg P])).trans (min_le_right _ _)
  have hGinf (z : E) (hz : z ∈ closedBall (0 : E) ρ₂) : ContDiffAt ℝ ∞ G z := by
    refine P.contDiffAt_infty_of_forall_nat_mem_range hGP (fun m v hv ↦ hGn m v hv)
      (mem_ball_zero_iff.2 ?_)
    calc ‖P z‖ ≤ ‖P‖ * ‖z‖ := P.le_opNorm z
      _ ≤ ‖P‖ * ρ₂ := by gcongr; exact mem_closedBall_zero_iff.1 hz
      _ < ρ₁ := by
        rw [mul_div_assoc', div_lt_iff₀ hc]
        nlinarith [norm_nonneg P]
  refine exists_mem_maximalAtlas_mem_iff_mem_range a hU haU hP hPG hGd hρ₂ hGinf
    (fun z hz ↦ htgt z ⟨hz.1, closedBall_subset_closedBall hρ₂ρ hz.2⟩) fun y hyU _ hyP ↦ ?_
  rw [hS y hyU]
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z, ⟨hz.1, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
    rwa [hPΓ hz] at hyP
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, ⟨hz.1, closedBall_subset_closedBall hρ₂ρ hz.2⟩, rfl⟩

/-- **The unstable set of a negative gradient flow is a slice near the critical point.** Under the
hypotheses of `SymplecticGeometry.exists_mem_maximalAtlas_stableSet_negGradientFlow_iff`, there is
a chart `q` of the maximal `C^n` atlas with `a` in its source, and a point `y` of that source
belongs to the unstable set of `a` under the flow of `-∇f` exactly when `q y` is in the range of
`1 - P`. -/
theorem exists_mem_maximalAtlas_unstableSet_negGradientFlow_iff
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {n : ℕ∞} (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {a : M}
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
  -- The unstable set for `f` is the stable set for `-f`, whose negative gradient has chart
  -- derivative `-A`, with the dichotomy `1 - P`.
  obtain ⟨hA', hP', hAP', hs', hu'⟩ :=
    vectorFieldChartDerivative_neg_mgradient_neg_and_one_sub g hA hP hAP hs hu
  obtain ⟨q, hq, haq, hqy⟩ := exists_mem_maximalAtlas_stableSet_negGradientFlow_iff g hf.neg hn
    hfn.neg ha.neg hA' hP' hAP' hα hs' hu'
  refine ⟨q, hq, haq, fun y hy ↦ ?_⟩
  rw [← hqy y hy, negGradientFlow_neg hf hf.neg, Flow.stableSet_reverse]

/-- **Slice charts of the stable set of a negative gradient flow.** Under the hypotheses of
`SymplecticGeometry.exists_mem_maximalAtlas_stableSet_negGradientFlow_iff`, every point `p` of the
stable set of `a` under the flow of `-∇f` lies in the source of a chart of the maximal `C^n` atlas
that is a slice chart for that stable set, with slice the range of `P`. -/
theorem exists_isSliceChart_stableSet_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {n : ℕ∞} (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {a : M}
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
  -- The chart at `a`, moved along the flow to a time at which the orbit of `p` is in its source.
  obtain ⟨e, he, hae, hDW⟩ :=
    exists_mem_maximalAtlas_stableSet_negGradientFlow_iff g hf hn hfn ha hA hP hAP hα hs hu
  obtain ⟨T, hT⟩ := ((Flow.mem_stableSet.1 hp).eventually (e.open_source.mem_nhds hae)).exists
  exact Flow.exists_isSliceChart_of_mem (contMDiff_negGradientFlow_apply g hf hn hfn) he
    (Flow.isInvariant_stableSet _ a) e.open_source subset_rfl hDW hT

/-- **Slice charts of the unstable set of a negative gradient flow.** Under the hypotheses of
`SymplecticGeometry.exists_mem_maximalAtlas_stableSet_negGradientFlow_iff`, every point `p` of the
unstable set of `a` under the flow of `-∇f` lies in the source of a chart of the maximal `C^n`
atlas that is a slice chart for that unstable set, with slice the range of `1 - P`. -/
theorem exists_isSliceChart_unstableSet_negGradientFlow (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {n : ℕ∞} (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {a : M}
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
  -- The chart at `a`, moved along the flow to a time at which the orbit of `p` is in its source.
  obtain ⟨e, he, hae, hDW⟩ :=
    exists_mem_maximalAtlas_unstableSet_negGradientFlow_iff g hf hn hfn ha hA hP hAP hα hs hu
  obtain ⟨T, hT⟩ := ((Flow.mem_unstableSet.1 hp).eventually (e.open_source.mem_nhds hae)).exists
  exact Flow.exists_isSliceChart_of_mem (contMDiff_negGradientFlow_apply g hf hn hfn) he
    (Flow.isInvariant_unstableSet _ a) e.open_source subset_rfl hDW hT

/-- **The stable set of a nondegenerate critical point is an embedded submanifold.** Let `g` be a
smooth Riemannian metric on a compact boundaryless manifold, `f` a `C^2` function and `a` a
nondegenerate critical point of `f`. There is a linear subspace `L` of the model, of dimension the
Morse coindex `finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f a`, such that, for every `n`, finite or
`∞`, for which `f` is `C^(n+1)`, every point of the stable set of `a` under the flow of `-∇f` lies
in the source of a chart of the maximal `C^n` atlas that is a slice chart for that stable set,
with slice `L`. -/
theorem exists_submodule_forall_isSliceChart_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) :
    ∃ L : Submodule ℝ E, finrank ℝ L = finrank ℝ E - manifoldMorseIndex 𝓘(ℝ, E) f a ∧
      ∀ n : ℕ∞, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f →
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
  have hfn' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ((max n 1 : ℕ∞) + 1) f := by
    rcases le_total n 1 with h | h
    · rw [max_eq_right h]; exact hf
    · rw [max_eq_left h]; exact hfn
  obtain ⟨q, hpq, hq, hslice⟩ := exists_isSliceChart_stableSet_negGradientFlow g hf
    (le_max_right n 1) hfn' ha rfl hP hAP hα hs hu hp
  exact ⟨q, hpq, IsManifold.maximalAtlas_subset_of_le (WithTop.coe_le_coe.2 (le_max_left n 1)) hq,
    by rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe]⟩

/-- **The unstable set of a nondegenerate critical point is an embedded submanifold.** Let `g` be
a smooth Riemannian metric on a compact boundaryless manifold, `f` a `C^2` function and `a` a
nondegenerate critical point of `f`. There is a linear subspace `L` of the model, of dimension the
Morse index `manifoldMorseIndex 𝓘(ℝ, E) f a`, such that, for every `n`, finite or `∞`, for which
`f` is `C^(n+1)`, every point of the unstable set of `a` under the flow of `-∇f` lies in the
source of a chart of the maximal `C^n` atlas that is a slice chart for that unstable set, with
slice `L`. -/
theorem exists_submodule_forall_isSliceChart_unstableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) :
    ∃ L : Submodule ℝ E, finrank ℝ L = manifoldMorseIndex 𝓘(ℝ, E) f a ∧
      ∀ n : ℕ∞, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f →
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
  have hfn' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ((max n 1 : ℕ∞) + 1) f := by
    rcases le_total n 1 with h | h
    · rw [max_eq_right h]; exact hf
    · rw [max_eq_left h]; exact hfn
  obtain ⟨q, hpq, hq, hslice⟩ := exists_isSliceChart_unstableSet_negGradientFlow g hf
    (le_max_right n 1) hfn' ha rfl hP hAP hα hs hu hp
  exact ⟨q, hpq, IsManifold.maximalAtlas_subset_of_le (WithTop.coe_le_coe.2 (le_max_left n 1)) hq,
    by rwa [LinearMap.coe_range, ContinuousLinearMap.coe_coe]⟩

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
  obtain ⟨L, hL, hS⟩ := exists_submodule_forall_isSliceChart_stableSet_negGradientFlow g hf ha
  obtain ⟨q, hyq, hq, hslice⟩ := hS 1 hf y hy
  rw [hslice.finrank_span_mtangentConeAt one_ne_zero hq L.isClosed_of_finiteDimensional hyq hy,
    hL]

/-- **The dimension of the normal spaces of the stable set.** Let `g` be a smooth Riemannian
metric on a compact boundaryless manifold, `f` a `C^2` function and `a` a nondegenerate critical
point of `f`. At every point `y` of the stable set of `a` under the flow of `-∇f`, the quotient
of the tangent space by the span of the tangent cone of that set has dimension the Morse index of
`a`. -/
theorem finrank_quotient_span_mtangentConeAt_stableSet_negGradientFlow
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {y : M}
    (hy : y ∈ Flow.stableSet (negGradientFlow g hf) a) :
    finrank ℝ (TangentSpace 𝓘(ℝ, E) y ⧸
        Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) a) y)) =
      manifoldMorseIndex 𝓘(ℝ, E) f a := by
  have h₁ := Submodule.finrank_quotient_add_finrank
    (Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) a) y))
  have h₂ : manifoldMorseIndex 𝓘(ℝ, E) f a ≤ finrank ℝ E := manifoldMorseIndex_le_finrank
  rw [finrank_span_mtangentConeAt_stableSet_negGradientFlow g hf ha hy] at h₁
  -- `Submodule.finrank_quotient_add_finrank` reads the tangent space at `y` as `E`.
  exact (by omega : finrank ℝ (E ⧸ Submodule.span ℝ
    (mtangentConeAt 𝓘(ℝ, E) (Flow.stableSet (negGradientFlow g hf) a) y)) =
      manifoldMorseIndex 𝓘(ℝ, E) f a)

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
  obtain ⟨L, hL, hS⟩ := exists_submodule_forall_isSliceChart_unstableSet_negGradientFlow g hf ha
  obtain ⟨q, hyq, hq, hslice⟩ := hS 1 hf y hy
  rw [hslice.finrank_span_mtangentConeAt one_ne_zero hq L.isClosed_of_finiteDimensional hyq hy,
    hL]

/-- **The stable set of a nondegenerate minimum is open.** Let `g` be a smooth Riemannian
metric on a compact boundaryless manifold, `f` a `C^2` function and `a` a nondegenerate critical
point of `f` of Morse index `0`. Then the stable set of `a` under the flow of `-∇f` is open. -/
theorem isOpen_stableSet_negGradientFlow_of_manifoldMorseIndex_eq_zero
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f a = 0) :
    IsOpen (Flow.stableSet (negGradientFlow g hf) a) := by
  -- The slice of the stable set has full dimension, so each slice chart's source lies in it.
  obtain ⟨L, hL, hS⟩ := exists_submodule_forall_isSliceChart_stableSet_negGradientFlow g hf ha
  have hLtop : L = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  obtain ⟨q, hpq, -, hslice⟩ := hS 1 hf p hp
  rw [hLtop, Submodule.top_coe] at hslice
  exact Filter.mem_of_superset (q.open_source.mem_nhds hpq) (isSliceChart_univ_iff.1 hslice)

/-- **The unstable set of a nondegenerate maximum is open.** Let `g` be a smooth Riemannian
metric on a compact boundaryless manifold, `f` a `C^2` function and `a` a nondegenerate critical
point of `f` of Morse index `finrank ℝ E`. Then the unstable set of `a` under the flow of `-∇f` is
open. -/
theorem isOpen_unstableSet_negGradientFlow_of_manifoldMorseIndex_eq_finrank
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a)
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f a = finrank ℝ E) :
    IsOpen (Flow.unstableSet (negGradientFlow g hf) a) := by
  -- The slice of the unstable set has full dimension, so each slice chart's source lies in it.
  obtain ⟨L, hL, hS⟩ := exists_submodule_forall_isSliceChart_unstableSet_negGradientFlow g hf ha
  have hLtop : L = ⊤ := Submodule.eq_top_of_finrank_eq (hL.trans hind)
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  obtain ⟨q, hpq, -, hslice⟩ := hS 1 hf p hp
  rw [hLtop, Submodule.top_coe] at hslice
  exact Filter.mem_of_superset (q.open_source.mem_nhds hpq) (isSliceChart_univ_iff.1 hslice)

end SymplecticGeometry

end
