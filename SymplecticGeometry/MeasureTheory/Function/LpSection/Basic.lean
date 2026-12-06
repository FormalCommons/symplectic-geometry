/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Basic

/-!
# The extended norm of an `Lᵖ` section

For a class `f` in Tau Ceti's space `TauCeti.LpSection 𝕜 F E p μ` of `Lᵖ` sections of a vector
bundle, `TauCeti.LpSection.eNorm_def` writes the extended norm `‖f‖ₑ` as the `Lᵖ` seminorm
`eLpNorm (fun x ↦ ‖f x‖) p μ` of the fibre norm of a representative, with no conversion through
`ENNReal.toReal`. It is the counterpart for sections of Mathlib's `MeasureTheory.Lp.eNorm_def`.
-/

public section

open Bundle MeasureTheory
open scoped ENNReal

namespace TauCeti.LpSection

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [MeasurableSpace B]
  [OpensMeasurableSpace B] [SecondCountableTopology B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)] {p : ℝ≥0∞}
  {μ : Measure B} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [Fact (1 ≤ p)]

/-- The extended norm of an `Lᵖ` section is the `Lᵖ` seminorm of the fibre norm of a
representative. -/
theorem eNorm_def (f : LpSection 𝕜 F E p μ) : ‖f‖ₑ = eLpNorm (fun x ↦ ‖f x‖) p μ := by
  rw [← ofReal_norm, norm_def, ENNReal.ofReal_toReal f.memLp_norm.eLpNorm_ne_top]

end TauCeti.LpSection

end
