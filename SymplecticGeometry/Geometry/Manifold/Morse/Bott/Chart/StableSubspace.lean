/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Chart.StableSubspace

/-!
# The diagonal form of a Morse–Bott chart on its stable subspace

Let `φ` be a Morse–Bott chart with weights `wᵢ` and coordinates `cᵢ`. On the stable subspace of
`φ`, where the coordinates of negative weight vanish, every term of the diagonal form
`Σᵢ wᵢ cᵢ(u)²` is nonnegative, so the form is nonnegative there. For a Morse chart, where the
weights are `±1`, Tau Ceti's `TauCeti.MorseChart.sum_weight_mul_coord_sq_pos` says moreover that
it is positive at the nonzero vectors of the stable subspace.

## Main declarations

* `TauCeti.MorseBottChart.sum_weight_mul_coord_sq_nonneg`: the diagonal form of the weights is
  nonnegative on the stable subspace.

## Implementation notes

The lemma is in the namespace `TauCeti.MorseBottChart`, since it concerns Tau Ceti's Morse–Bott
charts; dot notation finds it on a Morse chart too.
-/

public section

namespace TauCeti

namespace MorseBottChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {x : M}
  (φ : MorseBottChart E f x)

/-- The diagonal form `Σᵢ wᵢ cᵢ(u)²` of a Morse–Bott chart is nonnegative on the stable subspace,
where the coordinates of negative weight vanish. -/
theorem sum_weight_mul_coord_sq_nonneg {u : E} (hu : u ∈ φ.stableSubspace) :
    0 ≤ ∑ i, φ.weight i * φ.coord u i ^ 2 := by
  refine Finset.sum_nonneg fun i _ ↦ ?_
  by_cases hi : φ.weight i < 0
  · simp [φ.mem_stableSubspace.1 hu i hi]
  · exact mul_nonneg (not_lt.1 hi) (sq_nonneg _)

end MorseBottChart

end TauCeti

end
