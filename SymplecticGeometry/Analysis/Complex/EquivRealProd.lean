/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Complex.EquivRealProd

/-!
# Annuli of `ℂ` read in real coordinates

An annulus of `ℂ`, read in the real coordinates `Complex.equivRealProdCLM`, is compared with
balls of `ℝ × ℝ`, which are balls for the sup norm. Since the norm of `ℂ` lies between the sup
norm and twice it (Tau Ceti's `TauCeti.norm_equivRealProdCLM_sub_le` and
`TauCeti.norm_sub_equivRealProdCLM_symm_le_two_mul`), the annulus `a ≤ |w - σ| ≤ b` lies in the
square of radius `b + d` about any point `c` with `‖σ - c‖ < d`, and outside the square of radius
`a / 2` about `σ`.

## Main results

* `Complex.preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset`: that containment.
-/

public section

open Metric

namespace Complex

/-- The annulus `a ≤ |w - σ| ≤ b` of `ℂ`, read in the real coordinates, lies in the sup-norm
ball of radius `b + d` about any point `c` with `‖σ - c‖ < d`, and outside the sup-norm ball of
radius `a / 2` about `σ`. -/
theorem preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset {σ c : ℝ × ℝ} {a b d : ℝ}
    (h : ‖σ - c‖ < d) :
    equivRealProdCLM.symm ⁻¹'
        {w : ℂ | a ≤ ‖w - equivRealProdCLM.symm σ‖ ∧ ‖w - equivRealProdCLM.symm σ‖ ≤ b} ⊆
      ball c (b + d) \ ball σ (a / 2) := by
  rintro y ⟨hw₁, hw₂⟩
  have hy₁ := (TauCeti.norm_equivRealProdCLM_sub_le _ σ).trans hw₂
  have hy₂ := hw₁.trans (TauCeti.norm_sub_equivRealProdCLM_symm_le_two_mul _ σ)
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hy₁ hy₂
  have h₁ := norm_sub_le_norm_sub_add_norm_sub y σ c
  simp only [Set.mem_sdiff, mem_ball, dist_eq_norm, not_lt]
  constructor <;> linarith

end Complex

end
