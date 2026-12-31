/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The Lebesgue integral of a growing exponential on a left half-line

For `a > 0`, `∫⁻_{(-∞, 0]} e^{a s} ds = a⁻¹` (`lintegral_Iic_ofReal_exp_mul`). This is the
mirror, under `s ↦ -s`, of Tau Ceti's `TauCeti.lintegral_Ioi_ofReal_exp_neg_mul`, from which it
is derived.
-/

public section

open MeasureTheory Set

/-- `∫_{-∞}^0 e^{a s} ds = a⁻¹` for `0 < a`, as a Lebesgue integral. -/
theorem lintegral_Iic_ofReal_exp_mul {a : ℝ} (ha : 0 < a) :
    ∫⁻ s in Iic 0, ENNReal.ofReal (Real.exp (a * s)) = ENNReal.ofReal a⁻¹ := by
  rw [← TauCeti.lintegral_Ioi_ofReal_exp_neg_mul ha, setLIntegral_congr Ioi_ae_eq_Ici,
    ← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ici,
    ← lintegral_neg_eq_self]
  congr 1
  ext t
  simp only [indicator, mem_Iic, mem_Ici, neg_nonpos, mul_neg, neg_mul]

end
