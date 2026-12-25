/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Calculus.ContDiff.Approximation

/-!
# Smooth paths in an open set that are constant near their ends

Two points `z` and `w` joined by a path inside an open set `U` of a real normed space are joined
by a smooth curve `γ : ℝ → E` with values in `U` everywhere, equal to `z` on `(-∞, 0]` and to `w`
on `[1, ∞)` (`JoinedIn.exists_contDiff_mem_of_nonpos_of_one_le`). Such a curve can be glued to
constant curves, or extended periodically, without losing smoothness.

The proof takes Tau Ceti's smooth curve `JoinedIn.exists_contDiff_mapsTo`, which maps `[0, 1]`
into `U`, and precomposes it with Mathlib's `Real.smoothTransition`, which is `0` on `(-∞, 0]`,
`1` on `[1, ∞)` and takes values in `[0, 1]`.
-/

public section

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Smooth paths constant near their ends.** Two points `z`, `w` joined by a path in an open
set `U` of a real normed space are joined by a smooth curve `γ : ℝ → E` with values in `U`, equal
to `z` for `t ≤ 0` and to `w` for `1 ≤ t`. -/
theorem JoinedIn.exists_contDiff_mem_of_nonpos_of_one_le {U : Set E} {z w : E}
    (h : JoinedIn U z w) (hU : IsOpen U) :
    ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧ (∀ t, γ t ∈ U) ∧ (∀ t ≤ 0, γ t = z) ∧
      ∀ t, 1 ≤ t → γ t = w := by
  obtain ⟨c, hc, hc0, hc1, hcU⟩ := h.exists_contDiff_mapsTo hU
  refine ⟨c ∘ Real.smoothTransition, (hc.of_le le_top).comp Real.smoothTransition.contDiff,
    fun t ↦ hcU ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [Function.comp_apply, Real.smoothTransition.zero_of_nonpos ht, hc0]
  · rw [Function.comp_apply, Real.smoothTransition.one_of_one_le ht, hc1]
