/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# `Lᵖ` seminorm of a function scaled by a nonnegative real weight

For a nonnegative real weight `w` and `g` with values in a real normed space, the `Lᵖ` seminorm
of `w • g` is that of the `ℝ≥0∞`-valued function `ofReal (w x) * ‖g x‖ₑ`
(`MeasureTheory.eLpNorm_ofReal_mul_eNorm`). This moves a weighted bound into the setting of
`ℝ≥0∞`-valued integrals.
-/

public section

open scoped ENNReal

namespace MeasureTheory

/-- The `Lᵖ` seminorm of `w • g`, for a nonnegative real weight `w`, is that of the
`ℝ≥0∞`-valued function `ofReal (w x) * ‖g x‖ₑ`. -/
theorem eLpNorm_ofReal_mul_eNorm {α E : Type*} {m : MeasurableSpace α} {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) {g : α → E}
    (hwg : AEStronglyMeasurable (fun x ↦ w x • g x) μ) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ ENNReal.ofReal (w x) * ‖g x‖ₑ) p μ = eLpNorm (fun x ↦ w x • g x) p μ := by
  rw [← eLpNorm_eNorm _ hwg]
  congr 1
  ext x
  rw [eNorm_smul, Real.eNorm_eq_ofReal (hw x)]

end MeasureTheory

end
