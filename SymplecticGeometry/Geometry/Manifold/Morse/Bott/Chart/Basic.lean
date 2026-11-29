/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Bott.Chart.Basic

/-!
# Morse–Bott charts read on the chart's target

Tau Ceti's `TauCeti.MorseBottChart.eqOn_quadratic` says that, on the source of a Morse–Bott
chart `φ` for `f`, the function `f` is the quadratic normal form composed with the chart. This
file states the same fact on the target of the chart: there, the reading `f ∘ φ.toChart.symm`
of `f` is the quadratic normal form itself.

## Main declarations

* `TauCeti.MorseBottChart.eqOn_comp_symm_quadratic`: `f ∘ φ.toChart.symm` agrees with
  `φ.quadratic` on `φ.toChart.target`.

## Implementation notes

The lemma is in the namespace `TauCeti`, since it concerns Tau Ceti's Morse–Bott charts.
-/

public section

open Function Set

namespace TauCeti

namespace MorseBottChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {x : M}
  (φ : MorseBottChart E f x)

/-- On the target of a Morse–Bott chart `φ` for `f`, the reading `f ∘ φ.toChart.symm` of `f` is
the quadratic normal form of `φ`. -/
theorem eqOn_comp_symm_quadratic :
    EqOn (f ∘ φ.toChart.symm) φ.quadratic φ.toChart.target := fun z hz ↦ by
  have := φ.eqOn_quadratic (φ.toChart.map_target hz)
  rwa [comp_apply, φ.toChart.right_inv hz] at this

end MorseBottChart

end TauCeti

end
