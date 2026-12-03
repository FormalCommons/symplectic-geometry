/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# The identity theorem for holomorphic maps into a complex manifold

Let `M` be a complex manifold modelled on `𝓘(ℂ, E)` and `F` a finite-dimensional complex space.
A map `F → M` that is holomorphic near a point is analytic there when read in a chart of `M`, and
two holomorphic maps `F → M`, with `M` Hausdorff, that agree near a point of a preconnected open
set agree on all of it.

## Main results

* `Filter.EventuallyEq.of_extChartAt_comp`: two maps that eventually take values in the source of
  a chart, and that eventually agree after it, eventually agree.
* `MDifferentiableOn.analyticAt_extChartAt_comp`: a map `F → M` holomorphic on a neighbourhood of
  `z`, read in a chart of `M` whose source contains its value at `z`, is analytic at `z`.
* `MDifferentiableOn.eqOn_of_preconnected_of_eventuallyEq`: the identity theorem for holomorphic
  maps from a preconnected open set of `F` into a Hausdorff complex manifold.

The identity theorem follows the proof of Tau Ceti's
`TauCeti.eqOn_of_preconnected_of_eventuallyEq_of_contMDiffAt` (the identity theorem for functions
on an analytic manifold), here for maps into a manifold instead of out of it, with Mathlib's
`AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq` applied in a chart.
-/

public section

open Set Metric Filter
open scoped Topology Manifold

/-- Two maps that eventually take values in the source of the chart at `p`, and that eventually
agree after the extended chart at `p`, eventually agree. -/
theorem Filter.EventuallyEq.of_extChartAt_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {X : Type*} {l : Filter X} {Φ Ψ : X → M} {p : M}
    (hΦ : ∀ᶠ w in l, Φ w ∈ (chartAt H p).source) (hΨ : ∀ᶠ w in l, Ψ w ∈ (chartAt H p).source)
    (h : extChartAt I p ∘ Φ =ᶠ[l] extChartAt I p ∘ Ψ) : Φ =ᶠ[l] Ψ := by
  filter_upwards [hΦ, hΨ, h] with w hwΦ hwΨ hw
  exact (extChartAt I p).injOn (by rwa [extChartAt_source]) (by rwa [extChartAt_source]) hw

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]

/-- A map from a finite-dimensional complex space into `M` that is holomorphic on a neighbourhood
`s` of `z`, read in a holomorphic chart of `M` whose source contains its value at `z`, is analytic
at `z`. -/
theorem MDifferentiableOn.analyticAt_extChartAt_comp {Φ : F → M} {s : Set F}
    (hΦ : MDifferentiableOn 𝓘(ℂ, F) 𝓘(ℂ, E) Φ s) {z : F} (hs : s ∈ 𝓝 z)
    {p : M} (hp : Φ z ∈ (chartAt E p).source) :
    AnalyticAt ℂ (extChartAt 𝓘(ℂ, E) p ∘ Φ) z := by
  have hcont : ContinuousAt Φ z := (hΦ.mdifferentiableAt hs).continuousAt
  set O := interior s ∩ Φ ⁻¹' (chartAt E p).source
  have hO : O ∈ 𝓝 z := inter_mem (interior_mem_nhds.2 hs)
    (hcont.preimage_mem_nhds ((chartAt E p).open_source.mem_nhds hp))
  refine DifferentiableOn.analyticAt_of_finiteDimensional (s := interior O) (fun w hw ↦ ?_)
    (interior_mem_nhds.2 hO)
  have hwO := interior_subset hw
  have hw' : MDifferentiableAt 𝓘(ℂ, F) 𝓘(ℂ, E) (extChartAt 𝓘(ℂ, E) p ∘ Φ) w :=
    (mdifferentiableAt_extChartAt hwO.2).comp w
      (hΦ.mdifferentiableAt (mem_interior_iff_mem_nhds.1 hwO.1))
  exact (mdifferentiableAt_iff_differentiableAt.1 hw').differentiableWithinAt

/-- **Identity theorem for holomorphic maps into a complex manifold.** Two maps from a
finite-dimensional complex space into a Hausdorff complex manifold `M`, holomorphic on a
preconnected open set `C`, that agree near a point of `C`, agree on `C`. -/
theorem MDifferentiableOn.eqOn_of_preconnected_of_eventuallyEq [T2Space M] {Φ Ψ : F → M}
    {C : Set F} (hΦ : MDifferentiableOn 𝓘(ℂ, F) 𝓘(ℂ, E) Φ C)
    (hΨ : MDifferentiableOn 𝓘(ℂ, F) 𝓘(ℂ, E) Ψ C) (hC : IsOpen C) (hCc : IsPreconnected C)
    {z₀ : F} (hz₀ : z₀ ∈ C) (h₀ : Φ =ᶠ[𝓝 z₀] Ψ) : EqOn Φ Ψ C := by
  -- the set of points near which the maps agree contains its limit points in `C`
  have hcl : closure {z | ∀ᶠ y in 𝓝 z, Φ y = Ψ y} ∩ C ⊆ {z | ∀ᶠ y in 𝓝 z, Φ y = Ψ y} := by
    rintro z ⟨hzS, hz⟩
    have hcΦ := (hΦ.mdifferentiableAt (hC.mem_nhds hz)).continuousAt
    have hcΨ := (hΨ.mdifferentiableAt (hC.mem_nhds hz)).continuousAt
    have hzz : Φ z = Ψ z := tendsto_nhds_unique_of_frequently_eq hcΦ hcΨ
      (mem_closure_iff_frequently.1 (closure_mono (t := {w | Φ w = Ψ w})
        (fun _ hw ↦ Filter.Eventually.self_of_nhds hw) hzS))
    have hsrc := chart_source_mem_nhds E (Φ z)
    have hsΦ : ∀ᶠ w in 𝓝 z, Φ w ∈ (chartAt E (Φ z)).source := hcΦ.preimage_mem_nhds hsrc
    have hsΨ : ∀ᶠ w in 𝓝 z, Ψ w ∈ (chartAt E (Φ z)).source :=
      hcΨ.preimage_mem_nhds (hzz ▸ hsrc)
    -- a ball about `z` on which both maps, read in the chart at `Φ z`, are analytic
    have haΦ := hΦ.analyticAt_extChartAt_comp (hC.mem_nhds hz) (mem_chart_source E (Φ z))
    have haΨ := hΨ.analyticAt_extChartAt_comp (hC.mem_nhds hz) (p := Φ z)
      (hzz ▸ mem_chart_source E (Ψ z))
    obtain ⟨ε, hε, hεb⟩ :=
      Metric.mem_nhds_iff.1 (haΦ.eventually_analyticAt.and haΨ.eventually_analyticAt)
    obtain ⟨w, hwz, hwS⟩ := mem_closure_iff_nhds.1 hzS _ (ball_mem_nhds z hε)
    rw [mem_ofPred_eq] at hwS
    have hagree : EqOn (extChartAt 𝓘(ℂ, E) (Φ z) ∘ Φ) (extChartAt 𝓘(ℂ, E) (Φ z) ∘ Ψ)
        (ball z ε) :=
      AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (fun v hv ↦ (hεb hv).1)
        (fun v hv ↦ (hεb hv).2) (convex_ball z ε).isPreconnected hwz
        (by filter_upwards [hwS] with v hv; simp only [Function.comp_apply, hv])
    exact Filter.EventuallyEq.of_extChartAt_comp hsΦ hsΨ
      (eventually_of_mem (ball_mem_nhds z hε) hagree)
  intro z hz
  exact (hCc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
    ⟨z₀, hz₀, h₀⟩ hcl hz).self_of_nhds
