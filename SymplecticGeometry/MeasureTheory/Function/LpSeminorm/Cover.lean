/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# `Lᵖ` membership from geometrically decaying norms on a countable cover

If a set `T` is covered by countably many sets `S n`, and the `Lᵖ` norm of `f` on `S n` is at most
`K rⁿ` with `0 ≤ r < 1` and `0 < p < ∞`, then `f` is in `Lᵖ` on `T`
(`MeasureTheory.memLp_restrict_of_subset_iUnion_of_eLpNorm_le_geometric`).

The proof takes the steps of Tau Ceti's `TauCeti.lintegral_le_of_shells` (monotonicity in the
set, `MeasureTheory.lintegral_iUnion_le`, a geometric series), for a cover of a set rather than of
the support and with the bounds on `Lᵖ` norms rather than on integrals.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞}

/-- **`Lᵖ` from geometrically decaying norms on a cover.** If `T ⊆ ⋃ n, S n`, `f` is almost
everywhere strongly measurable on `T`, and the `Lᵖ` norm of `f` on `S n` is at most `K rⁿ` with
`0 ≤ r < 1`, then `f` is in `Lᵖ` on `T`, for `0 < p < ∞`. -/
theorem memLp_restrict_of_subset_iUnion_of_eLpNorm_le_geometric {f : α → E} {T : Set α}
    {S : ℕ → Set α} (hp0 : p ≠ 0) (hp : p ≠ ∞) (hf : AEStronglyMeasurable f (μ.restrict T))
    (hT : T ⊆ ⋃ n, S n) {K r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h : ∀ n, eLpNorm f p (μ.restrict (S n)) ≤ ENNReal.ofReal (K * r ^ n)) :
    MemLp f p (μ.restrict T) := by
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp0 hp hf]
  have hTS : T ⊆ ⋃ n, T ∩ S n := by
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hT hx)
    exact mem_iUnion.2 ⟨n, hx, hn⟩
  calc ∫⁻ x in T, ‖f x‖ₑ ^ p.toReal ∂μ ≤ ∫⁻ x in ⋃ n, T ∩ S n, ‖f x‖ₑ ^ p.toReal ∂μ :=
        lintegral_mono_set hTS
    _ ≤ ∑' n, ∫⁻ x in T ∩ S n, ‖f x‖ₑ ^ p.toReal ∂μ := lintegral_iUnion_le _ _
    _ ≤ ∑' n, ENNReal.ofReal K ^ p.toReal * (ENNReal.ofReal r ^ p.toReal) ^ n := by
        refine tsum_le_tsum fun n ↦ ?_
        have hfn : AEStronglyMeasurable f (μ.restrict (T ∩ S n)) :=
          hf.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
        have hle : eLpNorm f p (μ.restrict (T ∩ S n)) ≤
            ENNReal.ofReal K * ENNReal.ofReal r ^ n := by
          refine (eLpNorm_mono_measure f (Measure.restrict_mono inter_subset_right le_rfl)).trans
            ((h n).trans_eq ?_)
          rw [← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul' (pow_nonneg hr0 n)]
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hfn] at hle
        calc ∫⁻ x in T ∩ S n, ‖f x‖ₑ ^ p.toReal ∂μ
            = ((∫⁻ x in T ∩ S n, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal)) ^ p.toReal := by
              rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
          _ ≤ (ENNReal.ofReal K * ENNReal.ofReal r ^ n) ^ p.toReal := by gcongr
          _ = _ := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_natCast,
                ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_comm p.toReal]
    _ = ENNReal.ofReal K ^ p.toReal * (1 - ENNReal.ofReal r ^ p.toReal)⁻¹ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    _ < ∞ := by
        refine ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hq.le ENNReal.ofReal_ne_top) ?_
        refine ENNReal.inv_lt_top.2 (tsub_pos_of_lt ?_)
        exact ENNReal.rpow_lt_one (ENNReal.ofReal_lt_one.2 hr1) hq

end MeasureTheory

end
