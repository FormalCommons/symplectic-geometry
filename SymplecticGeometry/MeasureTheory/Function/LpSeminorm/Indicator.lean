/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Order.SetAccumulate
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Compact tails of a function in `Lᵖ`

A function in `Lᵖ`, `p < ∞`, that vanishes almost everywhere off a σ-compact set `s` has
arbitrarily small `Lᵖ` seminorm off some compact subset of `s`
(`MeasureTheory.MemLp.exists_isCompact_subset_eLpNorm_indicator_compl_lt`). This is a compact
counterpart of Mathlib's `MeasureTheory.MemLp.exists_eLpNorm_indicator_compl_lt`, which gives a
set of finite measure instead.

Write `s` as the union of compact sets `L n`. Every point of `s` lies in the partial union
`accumulate L n` for all large `n`, so Tau Ceti's
`TauCeti.tendsto_eLpNorm_restrict_of_ae_eventually_notMem` shows that the `Lᵖ` seminorm of `f`
over the part of `s` outside `accumulate L n` tends to zero. Off `s` the function vanishes almost
everywhere, so that part carries all of the seminorm of `f` off `accumulate L n`.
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
  obtain ⟨L, hL, rfl⟩ := hs
  have hK : ∀ n, IsCompact (accumulate L n) := isCompact_accumulate hL
  have hU : MeasurableSet (⋃ n, L n) := .iUnion fun m ↦ (hL m).measurableSet
  have hlim := TauCeti.tendsto_eLpNorm_restrict_of_ae_eventually_notMem (l := atTop) hp_top hf
    (s := fun n ↦ (accumulate L n)ᶜ ∩ ⋃ n, L n)
    (.of_forall fun n ↦ ((hK n).measurableSet.compl.inter hU).nullMeasurableSet)
    (.of_forall fun x ↦ by
      by_cases hx : x ∈ ⋃ n, L n
      · rw [← iUnion_accumulate, mem_iUnion] at hx
        obtain ⟨m, hm⟩ := hx
        exact eventually_atTop.2 ⟨m, fun n hn h ↦ h.1 (monotone_accumulate hn hm)⟩
      · exact .of_forall fun n h ↦ hx h.2)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 hε))).exists
  refine ⟨accumulate L n, hK n, accumulate_subset_iUnion n, ?_⟩
  have hfU : f =ᵐ[μ] (⋃ n, L n).indicator f :=
    hfs.mono fun x hx ↦ by by_cases h : x ∈ ⋃ n, L n <;> simp [h, hx]
  rwa [eLpNorm_indicator_eq_eLpNorm_restrict (hK n).measurableSet.compl.nullMeasurableSet,
    eLpNorm_congr_ae (ae_restrict_of_ae hfU),
    eLpNorm_indicator_eq_eLpNorm_restrict hU.nullMeasurableSet, Measure.restrict_restrict hU,
    inter_comm]

end MeasureTheory
