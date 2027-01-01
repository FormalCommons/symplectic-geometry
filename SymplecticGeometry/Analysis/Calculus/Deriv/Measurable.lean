/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Measure
import TauCeti.Analysis.Calculus.Deriv.Measurable

/-!
# Measurability of the derivative on a convex subset of `ℝ`

A map `f : ℝ → E` into any normed space that is differentiable on a convex set `s ⊆ ℝ` has an
a.e. strongly measurable derivative on `s`, for every measure absolutely continuous with respect
to Lebesgue measure (`DifferentiableOn.aestronglyMeasurable_deriv_of_convex`). The frontier of
`s` is Lebesgue-null (`Convex.addHaar_frontier`), so `s` and its interior agree a.e., and on the
open interior this is Tau Ceti's `DifferentiableOn.aestronglyMeasurable_deriv`. Mathlib's
`aestronglyMeasurable_deriv` gives the conclusion for every `f`, but only for a complete target.
-/

public section

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map `f : ℝ → E` that is differentiable on a convex set `s` has an a.e. strongly measurable
derivative on `s`, with respect to any measure absolutely continuous with respect to Lebesgue
measure, for values in any normed space. -/
theorem DifferentiableOn.aestronglyMeasurable_deriv_of_convex {μ : Measure ℝ}
    (hμ : μ ≪ volume) {f : ℝ → E} {s : Set ℝ} (hf : DifferentiableOn ℝ f s) (hs : Convex ℝ s) :
    AEStronglyMeasurable (deriv f) (μ.restrict s) := by
  rw [← Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (hμ (hs.addHaar_frontier
    volume)))]
  exact (hf.mono interior_subset).aestronglyMeasurable_deriv isOpen_interior

end
