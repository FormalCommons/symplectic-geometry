/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Comparing sums of powers in `ℝ≥0∞`

For `t ≥ 1` and a family `c` in `ℝ≥0∞`, `∑' i, c i ^ t ≤ (∑' i, c i) ^ t`. With `c i = b i ^ p`
and `t = r / p` this is the inclusion `ℓᵖ ⊂ ℓʳ` of norm one for `p ≤ r`.

## Main results

* `ENNReal.tsum_rpow_le_rpow_tsum`: the inequality, with no summability hypothesis.

## Proof

Each `c i` is at most the sum `S`, so `c i ^ t = c i * c i ^ (t - 1) ≤ c i * S ^ (t - 1)`, and
summing gives `S * S ^ (t - 1) = S ^ t`.
-/

public section

open scoped ENNReal

namespace ENNReal

/-- For `1 ≤ t`, the sum of the `t`-th powers of a family in `ℝ≥0∞` is at most the `t`-th power
of its sum. -/
theorem tsum_rpow_le_rpow_tsum {ι : Type*} (c : ι → ℝ≥0∞) {t : ℝ} (ht : 1 ≤ t) :
    ∑' i, c i ^ t ≤ (∑' i, c i) ^ t := by
  have hsplit : ∀ x : ℝ≥0∞, x ^ t = x * x ^ (t - 1) := fun x ↦ by
    conv_lhs => rw [show t = 1 + (t - 1) by ring]
    rw [rpow_add_of_nonneg _ _ zero_le_one (by linarith), rpow_one]
  calc ∑' i, c i ^ t ≤ ∑' i, c i * (∑' j, c j) ^ (t - 1) := by
        refine tsum_le_tsum fun i ↦ ?_
        rw [hsplit]
        exact mul_le_mul_right (rpow_le_rpow (le_tsum _ i) (by linarith)) _
    _ = (∑' i, c i) ^ t := by rw [ENNReal.tsum_mul_right, ← hsplit]

end ENNReal
