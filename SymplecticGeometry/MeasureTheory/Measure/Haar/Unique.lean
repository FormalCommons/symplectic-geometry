/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Integrals for two Haar measures

On a locally compact second countable group, a left-invariant measure `μ'` that is finite on
compact sets is `haarScalarFactor μ' μ • μ` for a Haar measure `μ`
(`MeasureTheory.Measure.isMulLeftInvariant_eq_smul`). So the lower integral of a function, over
the whole group or over a set, for `μ'` is `haarScalarFactor μ' μ` times the one for `μ`
(`MeasureTheory.Measure.lintegral_eq_haarScalarFactor_mul`,
`MeasureTheory.Measure.setLIntegral_eq_haarScalarFactor_mul`, and their additive versions with
`addHaarScalarFactor`). The same holds for Bochner integrals of functions with values in a real
normed space, the factor acting by scalar multiplication
(`MeasureTheory.Measure.integral_eq_haarScalarFactor_smul`,
`MeasureTheory.Measure.setIntegral_eq_haarScalarFactor_smul`, and their additive versions).
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- On a locally compact second countable group, the lower integral over a set `s` for a
left-invariant measure `μ'` finite on compact sets is `haarScalarFactor μ' μ` times the one for a
Haar measure `μ`. -/
@[to_additive setLIntegral_eq_addHaarScalarFactor_mul
/-- On a locally compact second countable additive group, the lower integral over a
set `s` for an additive left-invariant measure `μ'` finite on compact sets is
`addHaarScalarFactor μ' μ` times the one for an additive Haar measure `μ`. -/]
theorem setLIntegral_eq_haarScalarFactor_mul (μ' μ : Measure G) [IsHaarMeasure μ]
    [IsFiniteMeasureOnCompacts μ'] [IsMulLeftInvariant μ'] (f : G → ℝ≥0∞) (s : Set G) :
    ∫⁻ x in s, f x ∂μ' = haarScalarFactor μ' μ * ∫⁻ x in s, f x ∂μ := by
  conv_lhs => rw [isMulLeftInvariant_eq_smul μ' μ]
  rw [restrict_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]

/-- On a locally compact second countable group, the lower integral for a left-invariant measure
`μ'` finite on compact sets is `haarScalarFactor μ' μ` times the one for a Haar measure `μ`. -/
@[to_additive lintegral_eq_addHaarScalarFactor_mul
/-- On a locally compact second countable additive group, the lower integral for an
additive left-invariant measure `μ'` finite on compact sets is `addHaarScalarFactor μ' μ` times
the one for an additive Haar measure `μ`. -/]
theorem lintegral_eq_haarScalarFactor_mul (μ' μ : Measure G) [IsHaarMeasure μ]
    [IsFiniteMeasureOnCompacts μ'] [IsMulLeftInvariant μ'] (f : G → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ' = haarScalarFactor μ' μ * ∫⁻ x, f x ∂μ := by
  simpa using setLIntegral_eq_haarScalarFactor_mul μ' μ f Set.univ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a locally compact second countable group, the Bochner integral over a set `s` for a
left-invariant measure `μ'` finite on compact sets is `haarScalarFactor μ' μ` times the one for a
Haar measure `μ`. -/
@[to_additive setIntegral_eq_addHaarScalarFactor_smul
/-- On a locally compact second countable additive group, the Bochner integral over a
set `s` for an additive left-invariant measure `μ'` finite on compact sets is
`addHaarScalarFactor μ' μ` times the one for an additive Haar measure `μ`. -/]
theorem setIntegral_eq_haarScalarFactor_smul (μ' μ : Measure G) [IsHaarMeasure μ]
    [IsFiniteMeasureOnCompacts μ'] [IsMulLeftInvariant μ'] (f : G → E) (s : Set G) :
    ∫ x in s, f x ∂μ' = haarScalarFactor μ' μ • ∫ x in s, f x ∂μ := by
  conv_lhs => rw [isMulLeftInvariant_eq_smul μ' μ]
  rw [restrict_smul, integral_smul_nnreal_measure]

/-- On a locally compact second countable group, the Bochner integral for a left-invariant
measure `μ'` finite on compact sets is `haarScalarFactor μ' μ` times the one for a Haar
measure `μ`. -/
@[to_additive integral_eq_addHaarScalarFactor_smul
/-- On a locally compact second countable additive group, the Bochner integral for an
additive left-invariant measure `μ'` finite on compact sets is `addHaarScalarFactor μ' μ` times
the one for an additive Haar measure `μ`. -/]
theorem integral_eq_haarScalarFactor_smul (μ' μ : Measure G) [IsHaarMeasure μ]
    [IsFiniteMeasureOnCompacts μ'] [IsMulLeftInvariant μ'] (f : G → E) :
    ∫ x, f x ∂μ' = haarScalarFactor μ' μ • ∫ x, f x ∂μ := by
  simpa using setIntegral_eq_haarScalarFactor_smul μ' μ f Set.univ

end MeasureTheory.Measure

end
