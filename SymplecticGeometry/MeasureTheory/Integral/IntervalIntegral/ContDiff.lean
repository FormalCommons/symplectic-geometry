/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import TauCeti.Analysis.Calculus.Deriv.Measurable

/-!
# The derivative and the variation of a `C¹` map on an interval

A map `f : ℝ → E` into any normed space that is differentiable on a convex set `s ⊆ ℝ` has an
a.e. strongly measurable derivative on `s`
(`DifferentiableOn.aestronglyMeasurable_deriv_of_convex`): `s` differs from its interior by a
null set, and on the open interior this is Tau Ceti's `DifferentiableOn.aestronglyMeasurable_deriv`.
Mathlib's `aestronglyMeasurable_deriv` gives this for every `f`, but only for a complete target.

A map `f : ℝ → E` into a normed space that is `C¹` on `[x, ∞)` and tends to `c` at `∞` satisfies
`‖f x - c‖ₑ ≤ ∫⁻_{[x, ∞)} ‖f'‖ₑ` (`eNorm_sub_le_lintegral_Ici_deriv_of_contDiffOn`). This is the
half-line form of Mathlib's `eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc`.

The proof of the latter adapts that of Tau Ceti's
`TauCeti.eNorm_le_lintegral_Ici_deriv_of_tendsto_atTop` from absolutely continuous maps into a
finite-dimensional space to `C¹` maps into any normed space: the same passage to the limit
`b → ∞` in the bound on `[x, b]`.
-/

public section

open Set Filter Topology MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map `f : ℝ → E` that is differentiable on a convex set `s` has an a.e. strongly measurable
derivative on `s`, for values in any normed space. -/
theorem DifferentiableOn.aestronglyMeasurable_deriv_of_convex {f : ℝ → E} {s : Set ℝ}
    (hf : DifferentiableOn ℝ f s) (hs : Convex ℝ s) :
    AEStronglyMeasurable (deriv f) (volume.restrict s) := by
  rw [← Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (hs.addHaar_frontier volume))]
  exact (hf.mono interior_subset).aestronglyMeasurable_deriv isOpen_interior

/-- A map `f : ℝ → E` that is `C¹` on `[x, ∞)` and tends to `c` at `∞` satisfies
`‖f x - c‖ₑ ≤ ∫⁻_{[x, ∞)} ‖f'‖ₑ`. -/
theorem eNorm_sub_le_lintegral_Ici_deriv_of_contDiffOn {f : ℝ → E} {x : ℝ} {c : E}
    (hf : ContDiffOn ℝ 1 f (Ici x)) (hc : Tendsto f atTop (𝓝 c)) :
    ‖f x - c‖ₑ ≤ ∫⁻ t in Ici x, ‖deriv f t‖ₑ := by
  have hlim : Tendsto (fun b ↦ ‖f b - f x‖ₑ) atTop (𝓝 ‖f x - c‖ₑ) := by
    rw [← eNorm_neg, neg_sub]
    exact (hc.sub_const (f x)).eNorm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop x] with b hb
  exact (eNorm_sub_le_lintegral_deriv_of_contDiffOn_Icc (hf.mono Icc_subset_Ici_self) hb).trans
    (lintegral_mono_set Icc_subset_Ici_self)

end
