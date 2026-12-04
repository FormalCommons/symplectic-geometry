/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Order.SetAccumulate

/-!
# Compact tails of a function in `Lᵖ`

A function in `Lᵖ`, `p < ∞`, that vanishes almost everywhere off a σ-compact set `s` has
arbitrarily small `Lᵖ` seminorm off some compact subset of `s`
(`MeasureTheory.MemLp.exists_isCompact_subset_eLpNorm_indicator_compl_lt`). This is a compact
version of Mathlib's `MeasureTheory.MemLp.exists_eLpNorm_indicator_compl_lt`, which gives a set of
finite measure, and its proof follows the same steps; the set comes from continuity from above
(`MeasureTheory.tendsto_measure_iInter_atTop`) of the finite measure `‖f‖ₑ ^ p • μ`, along the
complements of the partial unions of the compact sets that cover `s`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [TopologicalSpace α] [T2Space α]
  [OpensMeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup β]

/-- A function in `Lᵖ`, `p < ∞`, vanishing almost everywhere off a σ-compact set `s`, has
`Lᵖ` seminorm less than any given `ε > 0` off some compact subset `K` of `s`. -/
theorem MemLp.exists_isCompact_subset_eLpNorm_indicator_compl_lt (hp_top : p ≠ ∞) {f : α → β}
    (hf : MemLp f p μ) {s : Set α} (hs : IsSigmaCompact s) (hfs : ∀ᵐ x ∂μ, x ∉ s → f x = 0)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K, IsCompact K ∧ K ⊆ s ∧ eLpNorm (Kᶜ.indicator f) p μ < ε := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · exact ⟨∅, isCompact_empty, empty_subset _,
      by simpa [hf.aestronglyMeasurable] using pos_iff_ne_zero.2 hε⟩
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  obtain ⟨L, hL, hLs⟩ := hs
  have hK : ∀ n, IsCompact (accumulate L n) := isCompact_accumulate hL
  have hKc : ∀ n, MeasurableSet (accumulate L n)ᶜ := fun n ↦ (hK n).measurableSet.compl
  set g : α → ℝ≥0∞ := fun x ↦ ‖f x‖ₑ ^ p.toReal
  have hg : AEMeasurable g μ := hf.aestronglyMeasurable.eNorm.pow_const _
  have hρ : μ.withDensity g univ ≠ ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp₀ hp_top hf.eLpNorm_lt_top).ne
  have hlim := tendsto_measure_iInter_atTop (μ := μ.withDensity g)
    (fun n ↦ (hKc n).nullMeasurableSet)
    (fun _ _ hmn ↦ compl_subset_compl.2 (monotone_accumulate hmn))
    ⟨0, ne_top_of_le_ne_top hρ (measure_mono (subset_univ _))⟩
  have h₀ : μ.withDensity g (⋂ n, (accumulate L n)ᶜ) = 0 := by
    rw [← compl_iUnion, iUnion_accumulate, hLs, withDensity_apply_eq_zero' hg]
    refine measure_mono_null (fun x ⟨hgx, hxs⟩ ↦ ?_) (ae_iff.1 hfs)
    intro hx
    exact hgx (by simp [g, hx hxs, hp])
  rw [h₀] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds
    (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.2 hε) hp.le))).exists
  refine ⟨accumulate L n, hK n, hLs ▸ accumulate_subset_iUnion n, ?_⟩
  rwa [eLpNorm_indicator_eq_eLpNorm_restrict (hKc n).nullMeasurableSet,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp₀ hp_top hf.aestronglyMeasurable.restrict, one_div,
    ENNReal.rpow_inv_lt_iff hp, ← withDensity_apply _ (hKc n)]

end MeasureTheory
