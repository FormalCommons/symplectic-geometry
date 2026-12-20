/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Topology.MetricSpace.Lebesgue
import TauCeti.Order.Interval.Set.RealGrid

/-!
# A subdivision of the limit loop of an end into strips, each read in one chart

Let `x : ℝ → M` be a continuous loop in a manifold `M` modelled on `I` without boundary, and
`u : ℝ × ℝ → M` a map whose loops `u (s, ·)` converge to `x` in `C¹` in local charts as
`s → ∞`, in the form of the conclusion of
`SymplecticGeometry.Floer.exists_pos_tendstoUniformlyOn_extChartAt_comp_of_floer_of_tendsto_atTop`:
for every `t₀`, on some interval `[t₀ - ρ, t₀ + ρ]`, eventually `u (s, t)` lies in the source of
`extChartAt I (x t₀)`, and the `C¹` distance between `u (s, ·)` and `x` in that chart tends to `0`
uniformly.

`SymplecticGeometry.Floer.exists_subdivision_extChartAt_of_tendstoUniformlyOn` chooses, once and
for all, a subdivision `τ 0 < τ 1 < ⋯ < τ n = τ 0 + 1` of one period, and for each strip
`[τ i, τ (i + 1)]` a point `p i`, the chart `eᵢ = extChartAt I (x (p i))`, and a closed interval
`[a i, b i]` that contains the strip in its interior, on which the convergence holds in `eᵢ`, on
which `x` stays in the source of `eᵢ`, and such that the image of `x` on it under `eᵢ` keeps a
distance `δ > 0`, the same for all strips, from the complement of the target of `eᵢ`.

Around each `t₀`, the interval of the hypothesis, cut down to where `x` stays in the source of the
chart at `x t₀`, is a neighbourhood of `t₀`. The subdivision comes from a Lebesgue number `l` of
the cover of `[0, 1]` by these neighbourhoods (Tau Ceti's
`TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds`) and a subdivision of `[0, 1]` with steps
shorter than `l / 2` (Tau Ceti's `Real.exists_strictMono_subdivision_mesh_lt`): each strip,
widened by `l / 4` on both sides, lies in the ball of radius `l` about its left end. The margin
`δ` comes from the compactness of each image `eᵢ '' (x '' [a i, b i])` inside the target of
`eᵢ`, which is open since the model has no boundary.

This is the first step of the construction of thin cylinders from the far loops of an end to the
limit loop, strip by strip, as in the proof that the energy of a Floer trajectory is the drop of the
action.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1 (finite-energy Floer
  trajectories and their ends)
-/

public section

open Set Filter Topology

namespace SymplecticGeometry.Floer

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]

/-- **A subdivision of the limit loop of an end into strips, each read in one chart.** Let
`x : ℝ → M` be continuous, and suppose that for every `t₀` there is `ρ > 0` such that, on
`[t₀ - ρ, t₀ + ρ]`, eventually `u (s, t)` lies in the source of `extChartAt I (x t₀)`, and the
`C¹` distance between `u (s, ·)` and `x` in that chart tends to `0` uniformly as `s → ∞`.

Then there are `n ≥ 1`, a strictly monotone `τ : Fin (n + 1) → ℝ` with `τ n = τ 0 + 1`, points
`p i`, intervals `[a i, b i]` and `δ > 0` such that, for each strip `i : Fin n`, with
`eᵢ = extChartAt I (x (p i))`: `a i < τ i < τ (i + 1) < b i`; eventually `u (s, t)` lies in the
source of `eᵢ` for all `t ∈ [a i, b i]`; `x t` lies there for all `t ∈ [a i, b i]`; the `C¹`
distance in `eᵢ` tends to `0` uniformly on `[a i, b i]`; and the closed `δ`-thickening of the image
of `[a i, b i]` under `eᵢ ∘ x` lies in the interior of the target of `eᵢ`.

At a cut `τ (i + 1)` with `i + 1 < n`, the next strip's interval contains the cut, so the last
condition for that strip bounds the next chart there; at the cut `τ n = τ 0 + 1` the same holds for
the first strip at `τ 0`, which a periodic `x` carries over to `τ n`. -/
theorem exists_subdivision_extChartAt_of_tendstoUniformlyOn {x : ℝ → M} (hx : Continuous x)
    {u : ℝ × ℝ → M}
    (hconv : ∀ t₀, ∃ ρ > 0, (∀ᶠ s in atTop, ∀ t ∈ Icc (t₀ - ρ) (t₀ + ρ),
        u (s, t) ∈ (extChartAt I (x t₀)).source) ∧
      TendstoUniformlyOn (fun s t ↦ ‖extChartAt I (x t₀) (u (s, t)) - extChartAt I (x t₀) (x t)‖ +
        ‖fderiv ℝ (extChartAt I (x t₀) ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I (x t₀) ∘ x) t)‖)
        0 atTop (Icc (t₀ - ρ) (t₀ + ρ))) :
    ∃ n : ℕ, 0 < n ∧ ∃ τ : Fin (n + 1) → ℝ, StrictMono τ ∧ τ (Fin.last n) = τ 0 + 1 ∧
      ∃ (p a b : Fin n → ℝ) (δ : ℝ), 0 < δ ∧ ∀ i : Fin n,
        a i < τ i.castSucc ∧ τ i.succ < b i ∧
        (∀ᶠ s in atTop, ∀ t ∈ Icc (a i) (b i), u (s, t) ∈ (extChartAt I (x (p i))).source) ∧
        (∀ t ∈ Icc (a i) (b i), x t ∈ (extChartAt I (x (p i))).source) ∧
        TendstoUniformlyOn
          (fun s t ↦ ‖extChartAt I (x (p i)) (u (s, t)) - extChartAt I (x (p i)) (x t)‖ +
            ‖fderiv ℝ (extChartAt I (x (p i)) ∘ u) (s, t) -
              (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
                (deriv (extChartAt I (x (p i)) ∘ x) t)‖)
          0 atTop (Icc (a i) (b i)) ∧
        Metric.cthickening δ (extChartAt I (x (p i)) '' (x '' Icc (a i) (b i))) ⊆
          interior (extChartAt I (x (p i))).target := by
  choose ρ hρ hsrc hunif using hconv
  -- Around each `t₀`, the interval of the hypothesis on which `x` also stays in the chart.
  set U : ℝ → Set ℝ := fun t₀ ↦
    Icc (t₀ - ρ t₀) (t₀ + ρ t₀) ∩ x ⁻¹' (extChartAt I (x t₀)).source
  have hU (t₀ : ℝ) : U t₀ ∈ 𝓝 t₀ :=
    Filter.inter_mem (Icc_mem_nhds (by linarith [hρ t₀]) (by linarith [hρ t₀]))
      (hx.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (x t₀)))
  obtain ⟨l, hl, hlU⟩ := TauCeti.lebesgue_number_lemma_of_metric_of_mem_nhds (c := U)
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t _ ↦ ⟨t, hU t⟩
  obtain ⟨k, τ, hτ, hτ0, hτ1, hmesh⟩ :=
    Real.exists_strictMono_subdivision_mesh_lt zero_lt_one (half_pos hl)
  -- For each strip, a point `p i` whose interval contains the strip with a margin `l / 4`.
  have hmem (i : Fin (k + 1)) : τ i.castSucc ∈ Icc (0 : ℝ) 1 :=
    ⟨hτ0 ▸ hτ.monotone (Fin.zero_le _), hτ1 ▸ hτ.monotone (Fin.le_last _)⟩
  choose p hp using fun i ↦ hlU _ (hmem i)
  set a : Fin (k + 1) → ℝ := fun i ↦ τ i.castSucc - l / 4 with ha
  set b : Fin (k + 1) → ℝ := fun i ↦ τ i.succ + l / 4 with hb
  have hJ (i : Fin (k + 1)) : Icc (a i) (b i) ⊆ U (p i) := fun t ht ↦ hp i (by
    have := hmesh i
    simp only [ha, hb, mem_Icc] at ht
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [ht.1, ht.2, hl])
  -- A margin `δ i` for each strip, by compactness.
  have hmargin (i : Fin (k + 1)) : ∃ δ > 0, Metric.cthickening δ
      (extChartAt I (x (p i)) '' (x '' Icc (a i) (b i))) ⊆
        interior (extChartAt I (x (p i))).target := by
    have hK : IsCompact (extChartAt I (x (p i)) '' (x '' Icc (a i) (b i))) :=
      ((isCompact_Icc.image hx).image_of_continuousOn
        ((continuousOn_extChartAt (x (p i))).mono (by
          rintro _ ⟨t, ht, rfl⟩
          exact (hJ i ht).2)))
    refine hK.exists_cthickening_subset_open isOpen_interior ?_
    rw [(isOpen_extChartAt_target (x (p i))).interior_eq]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact (extChartAt I (x (p i))).map_source (hJ i ht).2
  choose δ hδ hδsub using hmargin
  have hne : (Finset.univ : Finset (Fin (k + 1))).Nonempty := Finset.univ_nonempty
  refine ⟨k + 1, k.succ_pos, τ, hτ, by rw [hτ0, hτ1, zero_add], p, a, b,
    Finset.univ.inf' hne δ, (Finset.lt_inf'_iff hne).2 fun i _ ↦ hδ i,
    fun i ↦ ⟨by simp only [ha]; linarith, by simp only [hb]; linarith, ?_, fun t ht ↦ (hJ i ht).2,
      (hunif (p i)).mono fun t ht ↦ (hJ i ht).1, ?_⟩⟩
  · filter_upwards [hsrc (p i)] with s hs t ht
    exact hs t (hJ i ht).1
  · exact (Metric.cthickening_mono (Finset.inf'_le _ (Finset.mem_univ i)) _).trans (hδsub i)

end SymplecticGeometry.Floer

end
