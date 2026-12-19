/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The rescaled arctangent `(2 / π) arctan`

The map `y ↦ tan (π y / 2)` is a bijection from `(-1, 1)` onto `ℝ`, with inverse
`u ↦ (2 / π) arctan u`. This file records the facts about this pair that are used to write down
explicit solutions of `ẏ = -π sin (π y)`:

* `Real.two_div_pi_mul_arctan_mem_Ioo`: `(2 / π) arctan u ∈ (-1, 1)`;
* `Real.two_div_pi_mul_arctan_mem_Ico`: for `0 ≤ u`, `(2 / π) arctan u ∈ [0, 1)`;
* `Real.tan_pi_mul_two_div_pi_mul_arctan_div_two`: `tan (π ((2 / π) arctan u) / 2) = u`;
* `Real.pi_mul_div_two_mem_Ioo_of_mem_Ioo`: for `y ∈ (-1, 1)`, `π y / 2` lies in
  `(-(π / 2), π / 2)`, where `arctan` inverts `tan`;
* `Real.two_div_pi_mul_arctan_tan_pi_mul_div_two`: for `y ∈ (-1, 1)`,
  `(2 / π) arctan (tan (π y / 2)) = y`.
-/

public section

open Set

open scoped Real

namespace Real

/-- For every real `u`, the number `(2 / π) arctan u` lies in `(-1, 1)`. -/
theorem two_div_pi_mul_arctan_mem_Ioo (u : ℝ) :
    2 / π * arctan u ∈ Ioo (-1 : ℝ) 1 := by
  have hpi := pi_pos
  obtain ⟨h1, h2⟩ := arctan_mem_Ioo u
  rw [div_mul_eq_mul_div, mem_Ioo, lt_div_iff₀ hpi, div_lt_one hpi]
  constructor <;> linarith

/-- For `0 ≤ u`, the number `(2 / π) arctan u` lies in `[0, 1)`. -/
theorem two_div_pi_mul_arctan_mem_Ico {u : ℝ} (hu : 0 ≤ u) :
    2 / π * arctan u ∈ Ico (0 : ℝ) 1 :=
  ⟨mul_nonneg (div_nonneg zero_le_two pi_pos.le) (arctan_nonneg.2 hu),
    (two_div_pi_mul_arctan_mem_Ioo u).2⟩

/-- The map `y ↦ tan (π y / 2)` takes `(2 / π) arctan u` to `u`. -/
theorem tan_pi_mul_two_div_pi_mul_arctan_div_two (u : ℝ) :
    tan (π * (2 / π * arctan u) / 2) = u := by
  rw [show π * (2 / π * arctan u) / 2 = arctan u by field_simp, tan_arctan]

/-- For `y ∈ (-1, 1)`, the number `π y / 2` lies in `(-(π / 2), π / 2)`, the interval on which
`tan` is strictly increasing and `arctan` inverts it. -/
theorem pi_mul_div_two_mem_Ioo_of_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    π * y / 2 ∈ Ioo (-(π / 2)) (π / 2) := by
  have := pi_pos
  constructor <;> nlinarith [hy.1, hy.2]

/-- For `y ∈ (-1, 1)`, the map `u ↦ (2 / π) arctan u` takes `tan (π y / 2)` back to `y`. -/
theorem two_div_pi_mul_arctan_tan_pi_mul_div_two {y : ℝ} (hy : y ∈ Ioo (-1 : ℝ) 1) :
    2 / π * arctan (tan (π * y / 2)) = y := by
  have hy' := pi_mul_div_two_mem_Ioo_of_mem_Ioo hy
  have := pi_pos
  rw [arctan_tan hy'.1 hy'.2]
  field_simp

end Real

end
