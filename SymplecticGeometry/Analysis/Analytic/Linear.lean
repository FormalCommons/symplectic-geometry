/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear

/-!
# Analyticity after composing with a continuous linear equivalence

For a continuous linear equivalence `e : F ≃L[𝕜] G` and a map `f : E → F`, the composite `e ∘ f`
is analytic, within a set at a point, at a point, on a set or near every point of a set, exactly
when `f` is. These are the analytic counterparts of Mathlib's
`ContinuousLinearEquiv.comp_contDiffWithinAt_iff` and its variants, and are proved the same way:
`e` and `e.symm` are analytic, and analyticity is preserved by composing with an analytic map.

## Main results

* `ContinuousLinearEquiv.comp_analyticWithinAt_iff`, `ContinuousLinearEquiv.comp_analyticAt_iff`,
  `ContinuousLinearEquiv.comp_analyticOn_iff`, `ContinuousLinearEquiv.comp_analyticOnNhd_iff`:
  composing with a continuous linear equivalence neither creates nor destroys analyticity.
-/

public section

namespace ContinuousLinearEquiv

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  (e : F ≃L[𝕜] G) {f : E → F} {s : Set E} {x : E}

/-- Composing with a continuous linear equivalence on the left preserves and reflects
analyticity within a set at a point. -/
theorem comp_analyticWithinAt_iff :
    AnalyticWithinAt 𝕜 (e ∘ f) s x ↔ AnalyticWithinAt 𝕜 f s x := by
  refine ⟨fun h ↦ ?_, fun h ↦ (e.analyticAt _).comp_analyticWithinAt h⟩
  have h' := (e.symm.analyticAt _).comp_analyticWithinAt h
  rwa [← Function.comp_assoc, symm_comp_self, Function.id_comp] at h'

/-- Composing with a continuous linear equivalence on the left preserves and reflects
analyticity at a point. -/
theorem comp_analyticAt_iff : AnalyticAt 𝕜 (e ∘ f) x ↔ AnalyticAt 𝕜 f x := by
  simp_rw [← analyticWithinAt_univ, e.comp_analyticWithinAt_iff]

/-- Composing with a continuous linear equivalence on the left preserves and reflects
analyticity on a set, in the sense of `AnalyticOn`. -/
theorem comp_analyticOn_iff : AnalyticOn 𝕜 (e ∘ f) s ↔ AnalyticOn 𝕜 f s :=
  forall₂_congr fun _ _ ↦ e.comp_analyticWithinAt_iff

/-- Composing with a continuous linear equivalence on the left preserves and reflects
analyticity at every point of a set. -/
theorem comp_analyticOnNhd_iff : AnalyticOnNhd 𝕜 (e ∘ f) s ↔ AnalyticOnNhd 𝕜 f s :=
  forall₂_congr fun _ _ ↦ e.comp_analyticAt_iff

end ContinuousLinearEquiv

end
