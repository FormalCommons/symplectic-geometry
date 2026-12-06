/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-!
# The `Lᵖ` seminorm of a component of a function into a product

For `f : α → E × F` and every measure and exponent, the `Lᵖ` seminorm of each component
`fun x ↦ (f x).1`, `fun x ↦ (f x).2` is at most that of `f`, since the norm on `E × F` is the
maximum of the norms of the components. No measurability is assumed: if `f` is not almost
everywhere strongly measurable, its seminorm is `∞`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α E F : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞}
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

/-- The `Lᵖ` seminorm of the first component of `f : α → E × F` is at most that of `f`. -/
theorem eLpNorm_fst_le (f : α → E × F) : eLpNorm (fun x ↦ (f x).1) p μ ≤ eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLpNorm_mono_eNorm_ae hf.fst
      (ae_of_all _ fun x ↦ eNorm_le_iff_norm_le.2 (norm_fst_le (f x)))
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

/-- The `Lᵖ` seminorm of the second component of `f : α → E × F` is at most that of `f`. -/
theorem eLpNorm_snd_le (f : α → E × F) : eLpNorm (fun x ↦ (f x).2) p μ ≤ eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · exact eLpNorm_mono_eNorm_ae hf.snd
      (ae_of_all _ fun x ↦ eNorm_le_iff_norm_le.2 (norm_snd_le (f x)))
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

end MeasureTheory

end
