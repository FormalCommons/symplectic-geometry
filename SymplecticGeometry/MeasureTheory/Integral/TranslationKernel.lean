/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.MeasureTheory.Integral.SchurTest
import TauCeti.Data.ENNReal.Inv

/-!
# `Lᵖ` bounds for translation kernels on a subset

On a group `G` with a measure invariant under left and right translations and under negation,
a measurable kernel `h : G → ℝ≥0∞` acts on `ℝ≥0∞`-valued functions on any set `S ⊆ G` by
`g ↦ (s ↦ ∫⁻_{u ∈ S} h (u - s) g u)`, and this map sends `Lᵖ(S)` to itself, `1 ≤ p ≤ ∞`, with
norm at most `∫⁻ h` (`MeasureTheory.eLpNorm_setLIntegral_comp_sub_mul_le`).

## Method

This is Schur's test, Tau Ceti's `TauCeti.eLpNorm_lintegral_mul_le`, for the kernel
`(s, u) ↦ h (u - s)`: its row and column integrals over `S` are at most `∫⁻ h` by invariance of
the measure under translation and negation. The proof follows that of Tau Ceti's
`TauCeti.eLpNorm_le_of_enorm_le_lintegral_exp_neg_mul_abs`, which treats the kernel
`e^{-a |x - y|}` on the whole line in the same way.
-/

public section

open Filter
open scoped ENNReal

namespace MeasureTheory

/-- **Young's inequality for a translation kernel on a subset**, from Schur's test: for a
measurable kernel `h : G → ℝ≥0∞`, a set `S`, `1 ≤ p ≤ ∞` and `g : G → ℝ≥0∞`,
`‖s ↦ ∫⁻_{u ∈ S} h (u - s) g u‖_{Lᵖ(S)} ≤ (∫⁻ h) ‖g‖_{Lᵖ(S)}`. -/
theorem eLpNorm_setLIntegral_comp_sub_mul_le {G : Type*} [AddGroup G] [MeasurableSpace G]
    [MeasurableAdd G] [MeasurableNeg G] [MeasurableSub₂ G] {μ : Measure G} [SFinite μ]
    [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant] {h : G → ℝ≥0∞}
    (hh : Measurable h) {S : Set G} {g : G → ℝ≥0∞} (hg : AEMeasurable g (μ.restrict S))
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun s ↦ ∫⁻ u in S, h (u - s) * g u ∂μ) p (μ.restrict S) ≤
      (∫⁻ t, h t ∂μ) * eLpNorm g p (μ.restrict S) := by
  have hk : AEMeasurable (Function.uncurry fun s u : G ↦ h (u - s))
      ((μ.restrict S).prod (μ.restrict S)) :=
    (hh.comp (measurable_snd.sub measurable_fst)).aemeasurable
  have hrow : ∀ s, ∫⁻ u in S, h (u - s) ∂μ ≤ ∫⁻ t, h t ∂μ := fun s ↦
    setLIntegral_le_lintegral _ _ |>.trans_eq (lintegral_sub_right_eq_self h s)
  have hcol : ∀ u, ∫⁻ s in S, h (u - s) ∂μ ≤ ∫⁻ t, h t ∂μ := fun u ↦
    setLIntegral_le_lintegral _ _ |>.trans_eq (lintegral_sub_left_eq_self h u)
  refine (TauCeti.eLpNorm_lintegral_mul_le hk hg hp (Eventually.of_forall hrow)
    (Eventually.of_forall hcol)).trans_eq ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by
    simpa only [one_div] using ENNReal.one_sub_one_div_toReal_nonneg hp) (by positivity),
    sub_add_cancel, ENNReal.rpow_one]

end MeasureTheory

end
