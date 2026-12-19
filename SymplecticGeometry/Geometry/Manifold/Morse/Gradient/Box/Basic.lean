/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientMorseSmale
public import SymplecticGeometry.Geometry.Manifold.CenteredExtChartAt
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import SymplecticGeometry.Analysis.ODE.ExponentialDichotomy
import SymplecticGeometry.Geometry.Manifold.Morse.EnergyBarrier
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorField.HyperbolicZero

/-!
# A chart at a critical point straightening the local stable and unstable sets

Let `M` be a compact boundaryless manifold modelled on a finite-dimensional real space `E`, `g` a
smooth Riemannian metric on `M`, `f` a `C^(n+1)` function with `1 ≤ n < ∞`, and `a` a
nondegenerate critical point of `f`. Let `A` be the chart derivative at `a` of `-∇f`, and `P` a
projection giving an exponential dichotomy of `A`, as
`TauCeti.IsManifoldNondegenerateCriticalPoint.exists_projection_exponential_bounds_neg_mgradient`
provides. No assumption is made on `g` near `a`.

This file gives a chart `q` of the maximal `C^n` atlas at `a`, with `q a = 0` and derivative the
identity at `a` when read in the extended chart at `a`, and radii `0 < ρ ≤ r`, such that for a
point `z` of the closed ball of radius `ρ`, the forward orbit of `q.symm z` under the flow of
`-∇f` stays in `q.symm '' closedBall 0 r` exactly when `z` lies in the range of `P`, and its
backward orbit stays there exactly when `P z = 0`. The local stable and unstable sets are thus
straightened at once onto the two factors of `E = range P ⊕ ker P`.

The construction has two steps.

* `SymplecticGeometry.exists_negGradientFlow_mem_iff_eq_add_localStableGraph`: read in the
  centred chart `κ` at `a`, the points near `a` whose forward orbit stays in a set `S` squeezed
  between a small chart ball and a fixed larger one are those of a `C^n` graph `w ↦ w + G w` over
  the range of `P`. This is Tau Ceti's local stable graph
  `ContinuousLinearMap.exists_localStableGraph_of_contMDiffAt`, together with the energy barrier
  `SymplecticGeometry.IsGradientLike.exists_forall_mem_source_and_norm_centeredExtChartAt_le`,
  which keeps the orbits that tend to `a` inside the small ball. Applied to `-f` and `1 - P`, it
  gives the unstable graph, since the flow for `-f` is the flow for `f` reversed
  (`SymplecticGeometry.negGradientFlow_neg`).
* With the stable graph `G_s` and the unstable graph `G_u`, the map
  `Φ z = z + G_s (P z) + G_u ((1 - P) z)` is `C^n` near `0` with derivative the identity at `0`.
  Tau Ceti's inverse function theorem `ContDiffOn.exists_openPartialHomeomorph` makes it a local
  diffeomorphism `Θ`, and the chart is `κ` followed by `Θ⁻¹`. It sends the stable graph onto the
  range of `P` and the unstable graph onto the kernel of `P`.

## Main declarations

* `SymplecticGeometry.exists_negGradientFlow_mem_iff_eq_add_localStableGraph`: the forward orbits
  confined near `a` are those of the points of the local stable graph.
* `SymplecticGeometry.exists_mem_maximalAtlas_negGradientFlow_mem_iff`: the chart straightening
  both local invariant sets.

## Implementation notes

The first step follows the proof of the library's
`SymplecticGeometry.exists_isOpen_mem_stableSet_negGradientFlow_iff_mem_image`, with confinement
to a set `S` in place of membership in the stable set. The second step replaces the graph chart
`ContinuousLinearMap.exists_projectionGraphChart_ball`, which straightens one graph, by the
inverse of a map that adds both graphs, so that the inverse function theorem is needed.

## References

* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004], Chapter 4
  (the stable manifold theorem for the gradient flow of a Morse function).
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2 (charts near the critical points, there for a metric that
  is Euclidean in Morse coordinates; here for any metric).
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
  {f : M → ℝ}

/-- **Forward orbits confined near a critical point form the local stable graph.** Let `g` be a
smooth Riemannian metric on a compact boundaryless manifold, `1 ≤ n < ∞`, `f` a `C^(n+1)`
function, `a` a nondegenerate critical point of `f`, `A` the chart derivative at `a` of `-∇f` and
`P` a projection commuting with `A` giving an exponential dichotomy of `A`. Write `κ` for the
centred chart at `a`. There are `ρ > 0` and a continuous map `G : E → E`, vanishing with derivative
zero at `0`, with values in the kernel of `P` and `C^n` on the closed ball of radius `ρ`, and a
radius `R > 0`, with the following property. For every set `S` of points of the form `κ.symm v`
with `‖v‖ ≤ R`, that contains every point `y` of the source of `κ` with `‖κ y‖ < δ` for some
`δ > 0`, there is `η > 0` such that a point `y` of the source of `κ` with `‖κ y‖ < η` has its
forward orbit under the flow of `-∇f` in `S` if and only if `κ y = w + G w` for some `w` in the
range of `P` with `‖w‖ ≤ ρ`. -/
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
    ∃ ρ > 0, ∃ G : E → E, G 0 = 0 ∧ (∀ v, P (G v) = 0) ∧
      HasFDerivAt G (0 : E →L[ℝ] E) 0 ∧ (∀ v ∈ closedBall (0 : E) ρ, ContDiffAt ℝ n G v) ∧
      ∃ R > 0, ∀ S : Set M, S ⊆ (centeredExtChartAt 𝓘(ℝ, E) a).symm '' closedBall 0 R →
        (∃ δ > 0, ∀ y ∈ (centeredExtChartAt 𝓘(ℝ, E) a).source,
          ‖centeredExtChartAt 𝓘(ℝ, E) a y‖ < δ → y ∈ S) →
        ∃ η > 0, ∀ y ∈ (centeredExtChartAt 𝓘(ℝ, E) a).source,
          ‖centeredExtChartAt 𝓘(ℝ, E) a y‖ < η →
          ((∀ t, 0 ≤ t → negGradientFlow g hf t y ∈ S) ↔
            ∃ w ∈ range P ∩ closedBall 0 ρ, centeredExtChartAt 𝓘(ℝ, E) a y = w + G w) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle 𝓘(ℝ, E) n E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, E) (n + 1) M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set e := extChartAt 𝓘(ℝ, E) a
  set κ := centeredExtChartAt 𝓘(ℝ, E) a
  -- The local stable graph of the zero `a` of the `C^n` vector field `-∇f`.
  obtain ⟨r, hr, ρ, hρ, G, -, -, hG0, hGd, hGn, hPG, -, hrt, hnorm, hset, -, -, htend⟩ :=
    A.exists_localStableGraph_of_contMDiffAt P hs hu hα hP hAP hn
      (contMDiff_neg_mgradient (n := n) hfn a)
      (neg_mgradient_eq_zero_of_mem_criticalPoints ha.mem_criticalPoints) hA
  -- The energy barrier for `-∇f`, gradient-like for `-f`.
  have hX : IsGradientLike (-f) (-mgradient 𝓘(ℝ, E) f) := by
    simpa only [mgradient_neg'] using isGradientLike_mgradient g (-f)
  have hf1 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 1 f := hf.of_le (by norm_num)
  obtain ⟨r₀, hr₀, -, hconf⟩ := hX.exists_forall_mem_source_and_norm_centeredExtChartAt_le
    hf1.neg (g.contMDiff_neg_mgradient hf).continuous ha.neg.eventually_notMem_criticalPoints
  refine ⟨ρ, hρ, G, hG0, hPG, hGd, hGn, r, hr, fun S hSR ⟨δ, hδ, hδS⟩ ↦ ?_⟩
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
  have hye : y ∈ e.source := centeredExtChartAt_source_eq_extChartAt_source 𝓘(ℝ, E) a ▸ hy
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
    constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, hw, ?_⟩
      rw [hκy, e.right_inv (hrt (by simpa [dist_eq_norm] using hnorm w hw)), add_sub_cancel_left]
    · rintro ⟨w, hw, hwy⟩
      refine ⟨w, hw, ?_⟩
      simp only
      rw [← hwy, hκy, add_sub_cancel, e.left_inv hye]
  rw [← hmem]
  simp only [mem_ofPred_eq, hyP, and_true]
  constructor
  · -- An orbit confined to `S` is confined to Tau Ceti's ball.
    intro hyS
    refine ⟨fun t ↦ negGradientFlow g hf t y,
      (isMIntegralCurve_negGradientFlow g hf y).isMIntegralCurveOn _, Flow.map_zero_apply _ _,
      fun t ht ↦ ?_⟩
    obtain ⟨v, hv, hvy⟩ := hSR (hyS t ht)
    refine ⟨v + e a, by simpa [dist_eq_norm] using hv, ?_⟩
    exact (centeredExtChartAt_symm_apply _ a v).symm.trans hvy
  · -- A confined integral curve is the orbit, which tends to `a`; the barrier keeps it in `S`.
    rintro ⟨γ, hγ, rfl, hγB⟩
    have heq := eqOn_globalFlow_of_isMIntegralCurveOn (g.contMDiff_neg_mgradient hf)
      (isCompleteVectorField_of_compactSpace (g.contMDiff_neg_mgradient hf)) hγ
      isPreconnected_Ici self_mem_Ici
    have hst : γ 0 ∈ Flow.stableSet (negGradientFlow g hf) a :=
      (Flow.tendsto_atTop_iff_mem_stableSet_of_eqOn (b := 0) fun s hs ↦ by
      simpa only [sub_zero, negGradientFlow_apply, globalFlow_apply] using heq hs).1
      (htend γ hγ hγB)
    have h0 : negGradientFlow g hf 0 (γ 0) = γ 0 := Flow.map_zero_apply _ _
    have hyf : f (γ 0) < f a + ε := by
      have := hη₀f (mem_ball_zero_iff.2 (hyη.trans_le ((min_le_left _ _).trans
        (min_le_left _ _))))
      rwa [κ.left_inv hy] at this
    intro t ht
    obtain ⟨hts, htr⟩ := hconf (fun t ↦ negGradientFlow g hf t (γ 0))
      (isMIntegralCurve_negGradientFlow g hf (γ 0)) (Flow.mem_stableSet.1 hst) (by rwa [h0])
      (by rw [h0]; exact hyη.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (by rw [h0]; simp only [Pi.neg_apply]; linarith) t ht
    exact hδS _ hts (htr.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ)))

/-- **A chart at a critical point straightening the local stable and unstable sets.** Let `g` be
a smooth Riemannian metric on a compact boundaryless manifold, `1 ≤ n < ∞`, `f` a `C^(n+1)`
function, `a` a nondegenerate critical point of `f`, `A` the chart derivative at `a` of `-∇f` and
`P` a projection commuting with `A` such that `exp (t • A)` contracts the range of `P`
exponentially forward in time and the kernel of `P` exponentially backward in time. Then there
are a chart `q` of the maximal `C^n` atlas with `a` in its source, `q a = 0`, and derivative the
identity at `a` when read in the extended chart at `a`, and radii `0 < ρ ≤ r`, with the closed
ball of radius `r` inside the target of `q`, such that for every `z` with `‖z‖ ≤ ρ`:

* the forward orbit of `q.symm z` under the flow of `-∇f` stays in `q.symm '' closedBall 0 r` if
  and only if `z` lies in the range of `P`;
* its backward orbit stays there if and only if `P z = 0`. -/
theorem exists_mem_maximalAtlas_negGradientFlow_mem_iff (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    {n : ℕ} (hn : 1 ≤ n) (hfn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (n + 1) f) {a : M}
    (ha : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f a) {A P : E →L[ℝ] E}
    (hA : letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
      (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) f) a)
    (hP : IsIdempotentElem P) (hAP : Commute A P) {K α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ t : ℝ, 0 ≤ t → ∀ v : E,
      ‖NormedSpace.exp (t • A) (P v)‖ ≤ K * Real.exp (-α * t) * ‖v‖)
    (hu : ∀ t : ℝ, t ≤ 0 → ∀ v : E,
      ‖NormedSpace.exp (t • A) (v - P v)‖ ≤ K * Real.exp (α * t) * ‖v‖) :
    ∃ q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M, a ∈ q.source ∧ q a = 0 ∧
      HasFDerivAt (q ∘ (extChartAt 𝓘(ℝ, E) a).symm) (ContinuousLinearMap.id ℝ E)
        (extChartAt 𝓘(ℝ, E) a a) ∧
      ∃ ρ > 0, ∃ r ≥ ρ, closedBall (0 : E) r ⊆ q.target ∧ ∀ z ∈ closedBall (0 : E) ρ,
        ((∀ t, 0 ≤ t → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
          z ∈ range P) ∧
        ((∀ t, t ≤ 0 → negGradientFlow g hf t (q.symm z) ∈ q.symm '' closedBall 0 r) ↔
          P z = 0) := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set e := extChartAt 𝓘(ℝ, E) a
  set κ := centeredExtChartAt 𝓘(ℝ, E) a with hκ
  set Q : E →L[ℝ] E := 1 - P with hQ
  -- The local stable graph, and the local unstable graph as the stable graph for `-f`.
  obtain ⟨ρs, hρs, Gs, hGs0, hPGs, hGsd, hGsn, Rs, hRs, hSs⟩ :=
    exists_negGradientFlow_mem_iff_eq_add_localStableGraph g hf hn hfn ha hA hP hAP hα hs hu
  have hA' : ((-A : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      vectorFieldChartDerivative 𝓘(ℝ, E) (-mgradient 𝓘(ℝ, E) (-f)) a := by
    rw [mgradient_neg', vectorFieldChartDerivative_neg, ← hA, ContinuousLinearMap.toLinearMap_neg]
  obtain ⟨hs', hu'⟩ := ContinuousLinearMap.exponential_bounds_neg_one_sub hs hu
  obtain ⟨ρu, hρu, Gu, hGu0, hQGu, hGud, hGun, Ru, hRu, hSu⟩ :=
    exists_negGradientFlow_mem_iff_eq_add_localStableGraph g hf.neg hn hfn.neg ha.neg hA'
      hP.one_sub ((Commute.one_right _).sub_right hAP).neg_left hα hs' hu'
  have hQ' : IsIdempotentElem Q := hP.one_sub
  have hPQ (v : E) : P v + Q v = v := by simp [hQ]
  have hPz {v : E} (hv : v ∈ range P) : P v = v :=
    (LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hP)).1 (LinearMap.mem_range.2 hv)
  have hQz {v : E} (hv : v ∈ range Q) : Q v = v :=
    (LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.isIdempotentElem_toLinearMap_iff.2 hQ')).1 (LinearMap.mem_range.2 hv)
  -- The map adding both graphs, `C^n` near `0` with derivative the identity at `0`.
  set Φ : E → E := fun z ↦ z + Gs (P z) + Gu (Q z) with hΦ
  set s : Set E := {z | ‖P z‖ < ρs} ∩ {z | ‖Q z‖ < ρu}
  have hso : IsOpen s := (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)
  have h0s : (0 : E) ∈ s := ⟨by simpa using hρs, by simpa using hρu⟩
  have hΦn : ContDiffOn ℝ n Φ s := fun z hz ↦
    ((contDiffAt_id.add ((hGsn _ (mem_closedBall_zero_iff.2 hz.1.le)).comp z
      P.contDiff.contDiffAt)).add ((hGun _ (mem_closedBall_zero_iff.2 hz.2.le)).comp z
      Q.contDiff.contDiffAt)).contDiffWithinAt
  have hΦd : HasFDerivAt Φ (ContinuousLinearMap.id ℝ E) 0 := by
    have h1 : HasFDerivAt (Gs ∘ P) (0 : E →L[ℝ] E) 0 := by
      simpa using (show HasFDerivAt Gs (0 : E →L[ℝ] E) (P 0) by simpa using hGsd).comp 0
        P.hasFDerivAt
    have h2 : HasFDerivAt (Gu ∘ Q) (0 : E →L[ℝ] E) 0 := by
      simpa using (show HasFDerivAt Gu (0 : E →L[ℝ] E) (Q 0) by simpa using hGud).comp 0
        Q.hasFDerivAt
    have h := ((hasFDerivAt_id (0 : E)).add h1).add h2
    rw [add_zero, add_zero] at h
    exact h
  obtain ⟨Θ, hΘ, h0Θ, hΘs, hΘsymm⟩ := hΦn.exists_openPartialHomeomorph hso h0s
    (by exact_mod_cast hn) (e := ContinuousLinearEquiv.refl ℝ E)
    (by rw [hΦd.fderiv, ContinuousLinearEquiv.coe_refl])
  have hΘ0 : Θ 0 = 0 := by simp [hΘ, hΦ, hGs0, hGu0]
  have hΘs0 : Θ.symm 0 = 0 := by simpa [hΘ0] using Θ.left_inv h0Θ
  have h0t : (0 : E) ∈ Θ.target := hΘ0 ▸ Θ.map_source h0Θ
  have hΘz (z : E) : Θ z = z + Gs (P z) + Gu (Q z) := by rw [hΘ]
  -- The chart: the centred chart at `a` followed by the inverse of `Θ`.
  set q := κ.trans Θ.symm with hq
  have hqm : q ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) n M :=
    TauCeti.trans_mem_maximalAtlas_of_contDiffAt (centeredExtChartAt_mem_maximalAtlas a)
      (fun z hz ↦ (hΘsymm z hz).contDiffAt (Θ.open_target.mem_nhds hz))
      (fun z hz ↦ by
        rw [OpenPartialHomeomorph.symm_symm, hΘ]
        exact (hΦn z (hΘs hz)).contDiffAt (hso.mem_nhds (hΘs hz)))
  have hκa : κ a = 0 := centeredExtChartAt_self _ a
  have haq : a ∈ q.source := by
    rw [hq, OpenPartialHomeomorph.trans_source]
    exact ⟨mem_centeredExtChartAt_source _ a, by simpa [hκa] using h0t⟩
  have hqa : q a = 0 := by simp [hq, hκa, hΘs0]
  have hqsymm (z : E) : q.symm z = κ.symm (Θ z) := by simp [hq]
  have hqt : q.target = Θ.source ∩ Θ ⁻¹' κ.target := by simp [hq]
  -- The derivative at `a`, read in the extended chart.
  have hd : HasFDerivAt (q ∘ e.symm) (ContinuousLinearMap.id ℝ E) (e a) := by
    have hΘd : HasFDerivAt Θ.symm (ContinuousLinearMap.id ℝ E) 0 := by
      have := Θ.hasFDerivAt_symm h0t (f' := ContinuousLinearEquiv.refl ℝ E)
        (by rw [hΘs0, ContinuousLinearEquiv.coe_refl, hΘ]; exact hΦd)
      simpa using this
    have hsub : HasFDerivAt (fun v ↦ v - e a) (ContinuousLinearMap.id ℝ E) (e a) :=
      (hasFDerivAt_id _).sub_const _
    have := HasFDerivAt.comp (f := fun v ↦ v - e a) (e a)
      (show HasFDerivAt Θ.symm (ContinuousLinearMap.id ℝ E) ((fun v ↦ v - e a) (e a)) by
        simpa using hΘd) hsub
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ, E)) a] with v hv
    simp only [comp_apply, hq, OpenPartialHomeomorph.coe_trans, hκ, centeredExtChartAt_apply]
    rw [e.right_inv hv]
  -- Radii: `δ` inside the source of `Θ`, and `r` with `Θ (closedBall 0 r)` small.
  obtain ⟨δ, hδ, hδΘ⟩ := Metric.isOpen_iff.1 Θ.open_source 0 h0Θ
  have hsmall (L : E →L[ℝ] E) {v : E} (hv : ‖v‖ < δ / (‖L‖ + 1)) : ‖L v‖ < δ :=
    calc ‖L v‖ ≤ ‖L‖ * ‖v‖ := L.le_opNorm v
      _ ≤ (‖L‖ + 1) * ‖v‖ := by gcongr; linarith
      _ < δ := by rwa [← lt_div_iff₀' (by positivity)]
  set μ := min (min Rs Ru) (min (δ / (‖P‖ + 1)) (δ / (‖Q‖ + 1)))
  have hμ : 0 < μ := lt_min (lt_min hRs hRu) (lt_min (by positivity) (by positivity))
  have hκt : κ.target ∈ 𝓝 (0 : E) := κ.open_target.mem_nhds (hκa ▸ κ.map_source
    (mem_centeredExtChartAt_source _ a))
  obtain ⟨r₁, hr₁, hr₁V⟩ := Metric.mem_nhds_iff.1 ((Θ.continuousAt h0Θ).preimage_mem_nhds
    (by rw [hΘ0]; exact inter_mem hκt (ball_mem_nhds 0 hμ)))
  set r := min (r₁ / 2) (δ / 2)
  have hr : 0 < r := lt_min (half_pos hr₁) (half_pos hδ)
  have hrb {z : E} (hz : z ∈ closedBall (0 : E) r) :
      z ∈ Θ.source ∧ Θ z ∈ κ.target ∧ ‖Θ z‖ < μ := by
    have hz' := mem_closedBall_zero_iff.1 hz
    have h1 := hr₁V (mem_ball_zero_iff.2 (hz'.trans_lt ((min_le_left _ _).trans_lt
      (half_lt_self hr₁))))
    exact ⟨hδΘ (mem_ball_zero_iff.2 (hz'.trans_lt ((min_le_right _ _).trans_lt
      (half_lt_self hδ)))), h1.1, mem_ball_zero_iff.1 h1.2⟩
  have hrt : closedBall (0 : E) r ⊆ q.target := fun z hz ↦ by
    rw [hqt]
    exact ⟨(hrb hz).1, (hrb hz).2.1⟩
  set S := q.symm '' closedBall 0 r
  have hSR {R : ℝ} (hR : μ ≤ R) : S ⊆ κ.symm '' closedBall 0 R := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨Θ z, mem_closedBall_zero_iff.2 ((hrb hz).2.2.le.trans hR), (hqsymm z).symm⟩
  have hSδ : ∃ δ > 0, ∀ y ∈ κ.source, ‖κ y‖ < δ → y ∈ S := by
    obtain ⟨δ₂, hδ₂, hδ₂V⟩ := Metric.mem_nhds_iff.1 (inter_mem (Θ.open_target.mem_nhds h0t)
      ((Θ.continuousAt_symm h0t).preimage_mem_nhds (by rw [hΘs0]; exact ball_mem_nhds 0 hr)))
    refine ⟨δ₂, hδ₂, fun y hy hyδ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hδ₂V (mem_ball_zero_iff.2 hyδ)
    exact ⟨Θ.symm (κ y), ball_subset_closedBall h2, by
      rw [hqsymm, Θ.right_inv h1, κ.left_inv hy]⟩
  obtain ⟨ηs, hηs, hSs⟩ := hSs S (hSR ((min_le_left _ _).trans (min_le_left _ _))) hSδ
  obtain ⟨ηu, hηu, hSu⟩ := hSu S (hSR ((min_le_left _ _).trans (min_le_right _ _))) hSδ
  obtain ⟨ρ₁, hρ₁, hρ₁V⟩ := Metric.mem_nhds_iff.1 ((Θ.continuousAt h0Θ).preimage_mem_nhds
    (by rw [hΘ0]; exact ball_mem_nhds 0 (lt_min hηs hηu)))
  set ρ := min (ρ₁ / 2) r
  have hρ : 0 < ρ := lt_min (half_pos hρ₁) hr
  refine ⟨q, hqm, haq, hqa, hd, ρ, hρ, r, min_le_right _ _, hrt, fun z hz ↦ ?_⟩
  have hzr : z ∈ closedBall (0 : E) r := closedBall_subset_closedBall (min_le_right _ _) hz
  obtain ⟨hzΘ, hzκ, hzμ⟩ := hrb hzr
  have hzs := hΘs hzΘ
  have hy : q.symm z ∈ κ.source := by rw [hqsymm]; exact κ.map_target hzκ
  have hκy : κ (q.symm z) = Θ z := by rw [hqsymm, κ.right_inv hzκ]
  have hzη : ‖Θ z‖ < min ηs ηu := mem_ball_zero_iff.1 (hρ₁V (mem_ball_zero_iff.2
    ((mem_closedBall_zero_iff.1 hz).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hρ₁)))))
  have hμP : ‖Θ z‖ < δ / (‖P‖ + 1) :=
    hzμ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hμQ : ‖Θ z‖ < δ / (‖Q‖ + 1) :=
    hzμ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  constructor
  · rw [hSs _ hy (hκy ▸ hzη.trans_le (min_le_left _ _)), hκy]
    constructor
    · rintro ⟨w, hw, hwz⟩
      have hPw : P (Θ z) = w := by rw [hwz, map_add, hPGs, add_zero, hPz hw.1]
      have hQw : Q w = 0 := by simp [hQ, hPz hw.1]
      have hwΘ : w ∈ Θ.source := hδΘ (mem_ball_zero_iff.2 (hPw ▸ hsmall P hμP))
      have : w = z := Θ.injOn hwΘ hzΘ (by rw [hwz, hΘz, hPz hw.1, hQw, hGu0, add_zero])
      exact this ▸ hw.1
    · intro hzP
      have hQz0 : Q z = 0 := by simp [hQ, hPz hzP]
      refine ⟨z, ⟨hzP, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
      · rw [← hPz hzP]; exact hzs.1.le
      · rw [hΘz, hPz hzP, hQz0, hGu0, add_zero]
  · have hrev : (∀ t, t ≤ 0 → negGradientFlow g hf t (q.symm z) ∈ S) ↔
        ∀ t, 0 ≤ t → negGradientFlow g hf.neg t (q.symm z) ∈ S := by
      rw [negGradientFlow_neg hf hf.neg]
      simp only [Flow.reverse_apply]
      exact ⟨fun h t ht ↦ h (-t) (by linarith), fun h t ht ↦ by
        simpa using h (-t) (by linarith)⟩
    rw [hrev, hSu _ hy (hκy ▸ hzη.trans_le (min_le_right _ _)), hκy]
    constructor
    · rintro ⟨w, hw, hwz⟩
      have hQw : Q (Θ z) = w := by rw [hwz, map_add, hQGu, add_zero, hQz hw.1]
      have hPw : P w = 0 := by
        have := hPQ w
        rw [hQz hw.1] at this
        simpa using this
      have hwΘ : w ∈ Θ.source := hδΘ (mem_ball_zero_iff.2 (hQw ▸ hsmall Q hμQ))
      have : w = z := Θ.injOn hwΘ hzΘ (by rw [hwz, hΘz, hPw, hQz hw.1, hGs0, add_zero])
      exact this ▸ hPw
    · intro hzP
      have hQz' : Q z = z := by simp [hQ, hzP]
      refine ⟨z, ⟨⟨z, hQz'⟩, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
      · rw [← hQz']; exact hzs.2.le
      · rw [hΘz, hzP, hQz', hGs0, add_zero]

end SymplecticGeometry

end
