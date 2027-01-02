/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.Lp.Tightness

/-!
# The `Lᵖ` seminorm on a set

For a set `s`, `MeasureTheory.Lp.restrictSeminorm 𝕜 s` is the seminorm on `Lp F p μ` that takes
`f` to the norm of its restriction to `s`, that is, to the `Lᵖ` norm of `f` for `μ.restrict s`
(`MeasureTheory.Lp.restrictSeminorm_eq_eLpNorm`). It is the norm composed with Mathlib's
restriction map `MeasureTheory.LpToLpRestrictCLM`. It depends only on the values of its argument
almost everywhere on `s` (`MeasureTheory.Lp.restrictSeminorm_congr`, and
`MeasureTheory.Lp.restrictSeminorm_eq_of_ae_eq` for two elements that agree there with one
function, `MeasureTheory.Lp.restrictSeminorm_eq_of_ae_eq_subtype` for one defined on `s` only),
and is at most the norm
(`MeasureTheory.Lp.restrictSeminorm_le_norm`).
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α F : Type*} (𝕜 : Type*) [MeasurableSpace α] {μ : Measure α} [NormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The `Lᵖ` seminorm on a set `s`: the seminorm on `Lp F p μ` that takes `f` to the norm of
its restriction to `s`, the `Lᵖ` norm of `f` for `μ.restrict s`
(`MeasureTheory.Lp.restrictSeminorm_eq_eLpNorm`). -/
def restrictSeminorm (s : Set α) : Seminorm 𝕜 (Lp F p μ) :=
  (normSeminorm 𝕜 (Lp F p (μ.restrict s))).comp (LpToLpRestrictCLM α F 𝕜 μ p s).toLinearMap

theorem restrictSeminorm_def (s : Set α) (f : Lp F p μ) :
    restrictSeminorm 𝕜 s f = ‖LpToLpRestrictCLM α F 𝕜 μ p s f‖ :=
  (rfl)

/-- The `Lᵖ` seminorm on `s` is the `Lᵖ` norm for `μ.restrict s`. -/
theorem restrictSeminorm_eq_eLpNorm (s : Set α) (f : Lp F p μ) :
    restrictSeminorm 𝕜 s f = (eLpNorm f p (μ.restrict s)).toReal := by
  rw [restrictSeminorm_def, norm_LpToLpRestrictCLM_eq]

/-- The `Lᵖ` seminorm on `s` of `f` is the `Lᵖ` norm on `s` of any function that agrees with `f`
almost everywhere on `s`. -/
theorem restrictSeminorm_eq_eLpNorm_of_ae_eq {s : Set α} {f : Lp F p μ} {φ : α → F}
    (hf : f =ᵐ[μ.restrict s] φ) :
    restrictSeminorm 𝕜 s f = (eLpNorm φ p (μ.restrict s)).toReal := by
  rw [restrictSeminorm_eq_eLpNorm, eLpNorm_congr_ae hf]

/-- The `Lᵖ` seminorm on `s` depends only on the values on `s`: two elements of `Lp F p μ` that
agree almost everywhere on `s` have the same seminorm. -/
theorem restrictSeminorm_congr {s : Set α} {f f' : Lp F p μ} (h : f =ᵐ[μ.restrict s] f') :
    restrictSeminorm 𝕜 s f = restrictSeminorm 𝕜 s f' := by
  rw [restrictSeminorm_eq_eLpNorm_of_ae_eq 𝕜 h, restrictSeminorm_eq_eLpNorm]

/-- Two elements of `Lp F p μ` that agree almost everywhere on `s` with one function `φ` have the
same `Lᵖ` seminorm on `s`. -/
theorem restrictSeminorm_eq_of_ae_eq {s : Set α} {f f' : Lp F p μ} {φ : α → F}
    (hf : ∀ᵐ x ∂μ.restrict s, f x = φ x) (hf' : ∀ᵐ x ∂μ.restrict s, f' x = φ x) :
    restrictSeminorm 𝕜 s f = restrictSeminorm 𝕜 s f' :=
  restrictSeminorm_congr 𝕜 (Filter.EventuallyEq.trans hf (Filter.EventuallyEq.symm hf'))

/-- Two elements of `Lp F p μ` that agree almost everywhere on a null measurable set `s` with one
function `φ` defined on `s` only have the same `Lᵖ` seminorm on `s`. -/
theorem restrictSeminorm_eq_of_ae_eq_subtype {s : Set α} (hs : NullMeasurableSet s μ)
    {f f' : Lp F p μ} {φ : ∀ x, x ∈ s → F}
    (hf : ∀ᵐ x ∂μ.restrict s, ∀ hx : x ∈ s, f x = φ x hx)
    (hf' : ∀ᵐ x ∂μ.restrict s, ∀ hx : x ∈ s, f' x = φ x hx) :
    restrictSeminorm 𝕜 s f = restrictSeminorm 𝕜 s f' := by
  refine restrictSeminorm_congr 𝕜 ?_
  filter_upwards [hf, hf', ae_restrict_mem₀ hs] with x h h' hx
  exact (h hx).trans (h' hx).symm

/-- The `Lᵖ` seminorm on a set is at most the `Lᵖ` norm. -/
theorem restrictSeminorm_le_norm (s : Set α) (f : Lp F p μ) : restrictSeminorm 𝕜 s f ≤ ‖f‖ :=
  -- `LpToLpRestrictCLM α F 𝕜 μ p s f` is by definition the class `MemLp.toLp f _` that
  -- Mathlib's bound `norm_Lp_toLp_restrict_le` is about; Mathlib has no lemma stating this.
  (restrictSeminorm_def 𝕜 s f).trans_le (norm_Lp_toLp_restrict_le s f)

end MeasureTheory.Lp

end
