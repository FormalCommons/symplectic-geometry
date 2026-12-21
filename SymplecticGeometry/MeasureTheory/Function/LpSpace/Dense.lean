/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# Density in `Lᵖ` from approximation in `eLpNorm`

`MeasureTheory.Lp.dense_of_forall_exists_eLpNorm_sub_le`: let `P` be a property of functions. If
for every `f : Lp E p μ` and every `ε > 0` some function `g` with property `P` has
`eLpNorm (f - g) p μ ≤ ε`, then the classes of the functions with property `P` are dense in
`Lp E p μ`.

This is the last step of density results such as Mathlib's
`MeasureTheory.Lp.boundedContinuousFunction_dense` and
`MeasureTheory.Lp.dense_hasCompactSupport_contDiff`; the proof follows the first of them, through
the basis of closed balls of the extended distance and `MeasureTheory.Lp.edist_toLp_toLp`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [NormedAddCommGroup E]

/-- Let `P` be a property of functions `α → E`. If for every `f : Lp E p μ` and every `ε ≠ 0`
some `g` with property `P` has `eLpNorm (f - g) p μ ≤ ε`, then the classes of the functions with
property `P` are dense in `Lp E p μ`. -/
theorem dense_of_forall_exists_eLpNorm_sub_le {P : (α → E) → Prop}
    (h : ∀ (f : Lp E p μ) (ε : ℝ≥0∞), ε ≠ 0 → ∃ g : α → E, P g ∧ eLpNorm (⇑f - g) p μ ≤ ε) :
    Dense {f : Lp E p μ | ∃ g : α → E, f =ᵐ[μ] g ∧ P g} := by
  intro f
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedEBall).2 fun ε hε ↦ ?_
  -- Approximate within `min ε 1`, so that `f - g` has finite `eLpNorm` even if `ε = ∞`.
  obtain ⟨g, hgP, hfg⟩ := h f (min ε 1) (by simp [hε.ne'])
  have hfg' : MemLp (⇑f - g) p μ :=
    (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans_le Fact.out).ne').2 <|
      hfg.trans_lt <| (min_le_right _ _).trans_lt ENNReal.one_lt_top
  have hg : MemLp g p μ := (memLp_sub_iff_memLp_right (Lp.memLp f)).1 hfg'
  refine ⟨hg.toLp g, ⟨g, hg.coeFn_toLp, hgP⟩, ?_⟩
  rw [Metric.mem_closedEBall', ← Lp.toLp_coeFn f (Lp.memLp f), Lp.edist_toLp_toLp]
  exact hfg.trans (min_le_left _ _)

end MeasureTheory.Lp

end
