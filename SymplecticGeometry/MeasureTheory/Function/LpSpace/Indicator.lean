/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Continuous functions with compact support in `Lᵖ`

`Continuous.memLp_of_hasCompactSupport_of_measure_tsupport_ne_top`: a continuous function with
compact support whose topological support has finite measure is in `Lᵖ` for every `p`.

Mathlib's `Continuous.memLp_of_hasCompactSupport` gives this when the measure is finite on
compact sets; the result here assumes only that the measure of the topological support is finite,
which holds for measures, such as weighted restrictions to an open set, that are finite on the
compact subsets of an open set only. The proof is that of
`Continuous.memLp_of_hasCompactSupport`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Continuous

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] {μ : Measure X} {f : X → E}

/-- A continuous function with compact support whose topological support has finite measure is
in `Lᵖ`, for every `p`. -/
theorem memLp_of_hasCompactSupport_of_measure_tsupport_ne_top (hf : Continuous f)
    (h'f : HasCompactSupport f) (hμ : μ (tsupport f) ≠ ∞) {p : ℝ≥0∞} : MemLp f p μ :=
  (hf.memLp_top_of_hasCompactSupport h'f μ).mono_exponent_of_measure_support_ne_top
    (fun _ ↦ image_eq_zero_of_notMem_tsupport) hμ le_top

end Continuous

end
