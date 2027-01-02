/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Classes in `Lᵖ` and `L^q` that agree almost everywhere

For two exponents `p, q ≥ 1`, the pairs `(u, v) ∈ Lᵖ × L^q` whose representatives agree
almost everywhere form a closed set. Convergence in `Lᵖ` and in `L^q` both imply convergence in
measure, whose limits are unique almost everywhere.

## Main results

* `MeasureTheory.Lp.isClosed_setOf_coeFn_ae_eq`: the closed set.
* `MeasureTheory.Lp.isClosed_setOf_coeFn_ae_eq_of_continuous`: for continuous maps `A` into
  `Lᵖ` and `B` into `L^q`, the points `x` with `A x =ᵐ B x` form a closed set.

## Proof

Along a sequence of pairs that converges in `Lᵖ × L^q`, both coordinates converge in measure
(`MeasureTheory.tendstoInMeasure_of_tendsto_Lp`), to limits that are then almost everywhere equal
(`MeasureTheory.tendstoInMeasure_ae_unique`).
-/

public section

open Filter Topology
open scoped ENNReal

namespace MeasureTheory.Lp

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]
  {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]

/-- The pairs of classes in `Lᵖ` and `L^q` whose representatives agree almost everywhere form a
closed set. -/
theorem isClosed_setOf_coeFn_ae_eq :
    IsClosed {w : Lp E p μ × Lp E q μ | (w.1 : α → E) =ᵐ[μ] w.2} := by
  refine IsSeqClosed.isClosed fun {u w} hu hlim ↦ ?_
  have h₁ := tendstoInMeasure_of_tendsto_Lp ((continuous_fst.tendsto w).comp hlim)
  have h₂ := tendstoInMeasure_of_tendsto_Lp ((continuous_snd.tendsto w).comp hlim)
  exact tendstoInMeasure_ae_unique h₁ (h₂.congr_left fun n ↦ (hu n).symm)

/-- For continuous maps `A` into `Lᵖ` and `B` into `L^q`, the points at which the representatives
of `A x` and `B x` agree almost everywhere form a closed set. -/
theorem isClosed_setOf_coeFn_ae_eq_of_continuous {X : Type*} [TopologicalSpace X]
    {A : X → Lp E p μ} {B : X → Lp E q μ} (hA : Continuous A) (hB : Continuous B) :
    IsClosed {x | (A x : α → E) =ᵐ[μ] B x} :=
  isClosed_setOf_coeFn_ae_eq.preimage (hA.prodMk hB)

end MeasureTheory.Lp
