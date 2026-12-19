/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.Manifold.Morse.NormalizedChart
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2

/-!
# The first coordinates of a normalized Morse chart

Let `φ` be a Morse chart of `f` at a critical point `x` of Morse index `λ`, and let `ψ` be its
normalized chart (`TauCeti.MorseChart.normalizedChart`), in which
`f = f x - Σ_{j < λ} yⱼ² + Σ_{j ≥ λ} yⱼ²`. For `m ≤ dim M`, the map
`TauCeti.MorseChart.normalizedChartTake` sends a point `y` to the first `m` coordinates of `ψ y`.
When `m = λ` these are the coordinates of negative weight, and the map is the normal coordinate
`ν_x` of the stable manifold of `x` in the chart: where it vanishes on the chart source,
`f y = f x + ‖ψ y‖²`.

## Main declarations

* `TauCeti.MorseChart.normalizedChartTake`: the map `y ↦ (ψ y)_{< m}`.
* `TauCeti.MorseChart.normalizedChartTake_eq_zero_iff`: it vanishes at `y` exactly when the
  first `m` coordinates of `ψ y` do.
* `TauCeti.MorseChart.continuousOn_normalizedChartTake`: it is continuous on the chart source.
* `TauCeti.MorseChart.apply_eq_add_norm_sq_of_normalizedChartTake_eq_zero`: for `m = λ`, on its
  zero set in the chart source, `f y = f x + ‖ψ y‖²`.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §7.
-/

public section

noncomputable section

open Module
open scoped Manifold

namespace TauCeti

namespace MorseChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {x : M}
  (φ : MorseChart E f x) {m : ℕ} (hm : m ≤ finrank ℝ E)

/-- The first `m` coordinates of the normalized chart of a Morse chart `φ`, for `m ≤ dim M`. When
`m` is the Morse index of the critical point, these are the coordinates of negative weight. The
map is meaningful on the source of the chart. -/
def normalizedChartTake (y : M) : EuclideanSpace ℝ (Fin m) :=
  EuclideanSpace.take hm (φ.normalizedChart y)

theorem normalizedChartTake_def :
    φ.normalizedChartTake hm = EuclideanSpace.take hm ∘ φ.normalizedChart :=
  (rfl)

@[simp]
theorem normalizedChartTake_apply (y : M) (j : Fin m) :
    φ.normalizedChartTake hm y j = φ.normalizedChart y (Fin.castLE hm j) := by
  rw [normalizedChartTake_def, Function.comp_apply, EuclideanSpace.take_apply]

/-- The first `m` normalized coordinates vanish at `y` exactly when the coordinates of `ψ y` of
index below `m` vanish. -/
theorem normalizedChartTake_eq_zero_iff {y : M} :
    φ.normalizedChartTake hm y = 0 ↔
      ∀ j : Fin (finrank ℝ E), j.val < m → φ.normalizedChart y j = 0 :=
  EuclideanSpace.take_eq_zero_iff hm

/-- The first `m` normalized coordinates vanish at the critical point, the centre of the chart. -/
@[simp]
theorem normalizedChartTake_self : φ.normalizedChartTake hm x = 0 := by
  rw [normalizedChartTake_def, Function.comp_apply, normalizedChart_apply_self,
    EuclideanSpace.take_zero]

/-- The first `m` normalized coordinates are continuous on the source of the chart. -/
theorem continuousOn_normalizedChartTake :
    ContinuousOn (φ.normalizedChartTake hm) φ.toChart.source := by
  rw [normalizedChartTake_def, ← normalizedChart_source]
  exact (EuclideanSpace.continuous_take hm).comp_continuousOn
    φ.normalizedChart.toOpenPartialHomeomorph.continuousOn

/-- **On the zero set of the negative coordinates, `f` is its critical value plus the square of the
norm of the normalized chart.** If `m` is the Morse index of `x` and the first `m` normalized
coordinates vanish at a point `y` of the chart source, then `f y = f x + ‖ψ y‖²`. -/
theorem apply_eq_add_norm_sq_of_normalizedChartTake_eq_zero
    (hidx : manifoldMorseIndex 𝓘(ℝ, E) f x = m) {y : M} (hy : y ∈ φ.toChart.source)
    (h0 : φ.normalizedChartTake hm y = 0) :
    f y = f x + ‖φ.normalizedChart y‖ ^ 2 := by
  rw [φ.eq_quadratic_normalizedChart hy, EuclideanSpace.real_norm_sq_eq, hidx]
  refine congrArg (f x + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  split_ifs with hj
  · rw [(φ.normalizedChartTake_eq_zero_iff hm).1 h0 j hj]
    ring
  · rw [one_mul]

end MorseChart

end TauCeti

end
