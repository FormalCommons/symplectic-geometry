/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Set integrals of nonnegative functions over differences of sets

A complement to Mathlib's `Mathlib/MeasureTheory/Integral/Bochner/Set.lean`.

## Main results

* `MeasureTheory.setIntegral_le_sub_of_subset_sdiff`: for a real function that is integrable
  and almost everywhere nonnegative on `B`, its integral over a subset of `B \ B'`, where
  `B' ⊆ B`, is at most `∫ x in B, f x ∂μ - ∫ x in B', f x ∂μ`.
-/

public section

namespace MeasureTheory

/-- For a real function that is integrable and almost everywhere nonnegative on a set `B`, its
integral over a subset `s` of `B \ B'`, for a null measurable `B' ⊆ B`, is at most its integral
over `B` minus that over `B'`. -/
theorem setIntegral_le_sub_of_subset_sdiff {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} {s B B' : Set α} (hf : IntegrableOn f B μ) (hf0 : 0 ≤ᵐ[μ.restrict B] f)
    (hB' : NullMeasurableSet B' μ) (hB'B : B' ⊆ B) (hs : s ⊆ B \ B') :
    ∫ x in s, f x ∂μ ≤ (∫ x in B, f x ∂μ) - ∫ x in B', f x ∂μ := by
  rw [← setIntegral_sdiff₀ hB' hf hB'B]
  exact setIntegral_mono_set (hf.mono_set Set.sdiff_subset)
    (ae_restrict_of_ae_restrict_of_subset Set.sdiff_subset hf0) (Filter.Eventually.of_forall hs)

end MeasureTheory

end
