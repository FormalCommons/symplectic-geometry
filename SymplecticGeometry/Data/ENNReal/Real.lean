/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Basic.ENNReal.Inv
import Mathlib.Basic.ENNReal.Real
import Mathlib.Tactic.Linarith

/-!
# Exponent conditions in `ℝ≥0∞` and in `ℝ`

Sobolev exponent conditions such as `p⁻¹ - k / 2 ≤ r⁻¹` are stated in `ℝ≥0∞`, where the
subtraction is truncated. This file transfers them to the real exponents `p.toReal`, `r.toReal`.

## Main results

* `ENNReal.toReal_inv_sub_toReal_inv_le_of_inv_sub_le`: for `r ≠ 0`, `p⁻¹ - k / 2 ≤ r⁻¹` in `ℝ≥0∞`
  gives `p.toReal⁻¹ - r.toReal⁻¹ ≤ k / 2` in `ℝ`.
* `ENNReal.inv_sub_natCast_div_two_le_of_le`: the condition `p⁻¹ - k / 2 ≤ r⁻¹` for `k` gives it
  for every `l ≥ k`.
-/

public section

namespace ENNReal

/-- For `r ≠ 0`, the condition `p⁻¹ - k / 2 ≤ r⁻¹` in `ℝ≥0∞` gives `p.toReal⁻¹ - r.toReal⁻¹ ≤ k / 2`
in `ℝ`. -/
theorem toReal_inv_sub_toReal_inv_le_of_inv_sub_le {p r : ℝ≥0∞} {k : ℕ} (hr : r ≠ 0)
    (hk : p⁻¹ - k / 2 ≤ r⁻¹) : p.toReal⁻¹ - r.toReal⁻¹ ≤ k / 2 := by
  have hk' : p⁻¹ ≤ r⁻¹ + k / 2 := tsub_le_iff_right.1 hk
  have hk2 : (k : ℝ≥0∞) / 2 ≠ ∞ := div_ne_top (by simp) (by simp)
  have h := toReal_mono (add_ne_top.2 ⟨inv_ne_top.2 hr, hk2⟩) hk'
  rw [toReal_add (inv_ne_top.2 hr) hk2, toReal_inv, toReal_inv, toReal_div, toReal_natCast,
    toReal_ofNat] at h
  linarith

/-- The condition `p⁻¹ - k / 2 ≤ r⁻¹` in `ℝ≥0∞` for `k` gives it for every `l ≥ k`. -/
theorem inv_sub_natCast_div_two_le_of_le {p r : ℝ≥0∞} {k l : ℕ} (hkl : k ≤ l)
    (hk : p⁻¹ - k / 2 ≤ r⁻¹) : p⁻¹ - l / 2 ≤ r⁻¹ :=
  (tsub_le_tsub_left (by gcongr) _).trans hk

end ENNReal
