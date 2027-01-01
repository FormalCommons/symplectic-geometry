/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.Deriv.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# A cut-off for the flattening of a map at a point

The flattenings of `Analysis/Calculus/BumpFunction/Flattening.lean` take a cut-off `χ : ℝ → ℝ`
that vanishes on `(-∞, 1]` and equals `1` on `[2, ∞)`, and their estimates ask for a smooth `χ`
whose derivative is bounded. This file gives one such cut-off,
`flatteningCutoff t = Real.smoothTransition (t - 1)`, with those properties: it vanishes on
`(-∞, 1]` (`flatteningCutoff_of_le_one`), equals `1` on `[2, ∞)` (`flatteningCutoff_of_two_le`),
takes values in `[0, 1]`, is smooth (`contDiff_flatteningCutoff`), and has bounded derivative
(`exists_forall_abs_deriv_flatteningCutoff_le`, from Tau Ceti's
`Real.smoothTransition.exists_forall_norm_deriv_le`).

This is the cut-off used to flatten pseudo-holomorphic curves near a node, as in [Pardon2016],
§C.6.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.6.
-/

public section

namespace SymplecticGeometry

/-- **The cut-off of the flattening**: `t ↦ Real.smoothTransition (t - 1)`, a smooth function
that vanishes on `(-∞, 1]`, equals `1` on `[2, ∞)` and takes values in `[0, 1]`. -/
noncomputable def flatteningCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition (t - 1)

theorem flatteningCutoff_def (t : ℝ) : flatteningCutoff t = Real.smoothTransition (t - 1) :=
  (rfl)

theorem flatteningCutoff_of_le_one {t : ℝ} (ht : t ≤ 1) : flatteningCutoff t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem flatteningCutoff_of_two_le {t : ℝ} (ht : 2 ≤ t) : flatteningCutoff t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem flatteningCutoff_nonneg (t : ℝ) : 0 ≤ flatteningCutoff t :=
  Real.smoothTransition.nonneg _

theorem flatteningCutoff_le_one (t : ℝ) : flatteningCutoff t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem contDiff_flatteningCutoff {n : ℕ∞} : ContDiff ℝ n flatteningCutoff :=
  Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)

/-- The derivative of the cut-off of the flattening is bounded. -/
theorem exists_forall_abs_deriv_flatteningCutoff_le :
    ∃ B : ℝ, ∀ t, |deriv flatteningCutoff t| ≤ B := by
  obtain ⟨B, hB⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  refine ⟨B, fun t ↦ ?_⟩
  rw [show flatteningCutoff = fun s ↦ Real.smoothTransition (s - 1) from
    funext flatteningCutoff_def]
  exact Real.smoothTransition.abs_deriv_comp_sub_const_le hB 1 t

end SymplecticGeometry

end
