/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.NormalizedChart
public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Local.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.NormalizedChart
import SymplecticGeometry.Geometry.Manifold.Morse.DescendingCell

/-!
# Local stable sets of an adapted pseudo-gradient in normalized coordinates

Let `X` be a pseudo-gradient adapted to `f` that is the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in a Morse
chart `φ` at a critical point `x` of index `n`. Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.exists_forall_mem_stableSet_iff` describes the stable set
`W^s(x)` near `x` as a coordinate subspace, on a small cube for the sup norm of the chart
coordinates. This file reads that description in the normalized chart
`TauCeti.MorseChart.normalizedChart`, which sorts the coordinates by weight and divides them by
`√2`: on a small Euclidean ball, `W^s(x)` is the set where the first `n` normalized coordinates
vanish.

## Main declarations

* `TauCeti.IsAdaptedPseudoGradient.exists_forall_mem_stableSet_iff_normalizedChartTake_eq_zero`:
  the stable set near a critical point, in normalized coordinates.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Section 2.1.
-/

public section

open Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- **The stable set near a critical point in normalized coordinates.** Let `X` be the linear
field `z ↦ (-wᵢ zᵢ)ᵢ` in the Morse chart `φ` at a critical point `x` of index `n`. On a small
ball of the normalized chart `ψ` around `x`, a point lies in the stable set `W^s(x)` exactly when
its first `n` normalized coordinates vanish. -/
theorem exists_forall_mem_stableSet_iff_normalizedChartTake_eq_zero
    (hX : IsAdaptedPseudoGradient f X) {x : M} (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {n : ℕ} (hn : manifoldMorseIndex 𝓘(ℝ, E) f x = n) (hnE : n ≤ finrank ℝ E) :
    ∃ ρ > 0, ∀ y ∈ φ.toChart.source, ‖φ.normalizedChart y‖ < ρ →
      (y ∈ hX.flow.stableSet x ↔ φ.normalizedChartTake hnE y = 0) := by
  obtain ⟨δ, hδ, hs⟩ := hX.exists_forall_mem_stableSet_iff φ hφ
  have h2 : 0 < √2 := by positivity
  refine ⟨δ / √2, by positivity, fun y hy hyρ ↦ ?_⟩
  rw [MorseChart.normalizedChartTake_def]
  rw [MorseChart.normalizedChart_apply] at hyρ ⊢
  rw [φ.take_normalizedCoord_eq_zero_iff hn hnE]
  refine hs y hy ((pi_norm_lt_iff hδ).2 fun i ↦ ?_)
  have h1 := PiLp.norm_apply_le (φ.normalizedCoord (φ.toChart y))
    ((Tuple.sort φ.weight).symm i)
  rw [MorseChart.normalizedCoord_apply, Equiv.apply_symm_apply, norm_mul, norm_inv,
    Real.norm_of_nonneg h2.le] at h1
  rw [lt_div_iff₀ h2] at hyρ
  calc ‖φ.coord (φ.toChart y) i‖
      = √2 * ((√2)⁻¹ * ‖φ.coord (φ.toChart y) i‖) := by field_simp
    _ ≤ √2 * ‖φ.normalizedCoord (φ.toChart y)‖ := by gcongr
    _ < δ := by linarith

end IsAdaptedPseudoGradient

end TauCeti

end
