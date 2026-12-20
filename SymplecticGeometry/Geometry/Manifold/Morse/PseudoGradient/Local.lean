/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Local.Basic
public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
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
vanish. On the zero set of those coordinates, the flow is the dilation by `e^{-t}` in the
normalized chart, and the linear forward orbit of such a point stays in the chart as long as the
dilated points stay in its target.

## Main declarations

* `TauCeti.MorseChart.linearFlow_eq_exp_neg_smul`: where the coordinates of negative weight
  vanish, the linear flow of a Morse chart is the dilation by `e^{-t}`.
* `TauCeti.IsAdaptedPseudoGradient.exists_forall_mem_stableSet_iff_normalizedChartTake_eq_zero`:
  the stable set near a critical point, in normalized coordinates.
* `TauCeti.IsAdaptedPseudoGradient.flow_normalizedChart_symm_smul`: where the first `n`
  normalized coordinates vanish, the flow at time `t` is the dilation by `e^{-t}` in the
  normalized chart, as long as the dilated points stay in its target.
* `TauCeti.IsAdaptedPseudoGradient.zero_mem_linearForwardTimes_of_normalizedChartTake_eq_zero`:
  where the first `n` normalized coordinates vanish, `0` is a time of linear forward flow as
  long as the points `e^{-t} ψ y`, `t ≥ 0`, stay in the target of the normalized chart.

## The argument

The dilation lemma is Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.flow_toChart_symm_of_forall_mem_uIcc`, where the linear flow
is the dilation by `e^{-t}` on the coordinates of positive weight
(`TauCeti.MorseChart.linearFlow_eq_exp_neg_smul`, a step of the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.flow_toChart_symm_of_forall_coord_eq_zero`); it is read here in
the normalized chart and for times of either sign. The lemma on linear forward flow follows the
proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.exists_isOpen_forall_zero_mem_linearForwardTimes`, with the target
of the normalized chart in place of a small cube of chart coordinates.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Section 2.1.
-/

public section

open Module
open scoped ContDiff Manifold

namespace TauCeti

/-- The linear flow of a Morse chart is the dilation by `e^{-t}` at time `t` on the coordinates
whose entries of negative weight vanish. -/
theorem MorseChart.linearFlow_eq_exp_neg_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {f : M → ℝ} {x : M}
    (φ : MorseChart E f x)
    {z : Fin (finrank ℝ E) → ℝ} (hz : ∀ i, φ.weight i < 0 → z i = 0) (t : ℝ) :
    φ.linearFlow t z = Real.exp (-t) • z := by
  funext i
  rcases φ.weight_eq_neg_one_or_eq_one i with hi | hi
  · rw [φ.linearFlow_of_weight_eq_neg_one hi, Pi.smul_apply, hz i (by rw [hi]; norm_num),
      mul_zero, smul_zero]
  · rw [φ.linearFlow_of_weight_eq_one hi, Pi.smul_apply, smul_eq_mul]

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

/-- **The flow on the zero set of the first `n` normalized coordinates is a dilation.** Let `X`
be the linear field `z ↦ (-wᵢ zᵢ)ᵢ` in the Morse chart `φ` at a critical point `x` of index `n`,
and `v` a vector whose first `n` coordinates vanish. If `e^{-s} v` lies in the target of the
normalized chart `ψ` for every `s` between `0` and `t`, then the flow at time `t` sends `ψ⁻¹ v` to
`ψ⁻¹ (e^{-t} v)`. -/
theorem flow_normalizedChart_symm_smul (hX : IsAdaptedPseudoGradient f X) {x : M}
    (φ : MorseChart E f x)
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {n : ℕ} (hn : manifoldMorseIndex 𝓘(ℝ, E) f x = n) (hnE : n ≤ finrank ℝ E)
    {v : EuclideanSpace ℝ (Fin (finrank ℝ E))} (hv : EuclideanSpace.take hnE v = 0) {t : ℝ}
    (ht : ∀ s ∈ Set.uIcc 0 t, Real.exp (-s) • v ∈ φ.normalizedChart.target) :
    hX.flow t (φ.normalizedChart.toPartialEquiv.symm v) =
      φ.normalizedChart.toPartialEquiv.symm (Real.exp (-t) • v) := by
  set u := φ.coord (φ.normalizedCoord.symm v)
  have hu : ∀ i, φ.weight i < 0 → u i = 0 :=
    (φ.take_normalizedCoord_eq_zero_iff hn hnE _).1 (by
      rwa [ContinuousLinearEquiv.apply_symm_apply])
  -- On the coordinates of positive weight, the linear flow is the dilation by `e^{-s}`.
  have hcoord : ∀ s, φ.coord.symm (φ.linearFlow s u) =
      φ.normalizedCoord.symm (Real.exp (-s) • v) := fun s ↦ by
    rw [φ.linearFlow_eq_exp_neg_smul hu, map_smul, map_smul, LinearEquiv.symm_apply_apply]
  have hflow := hX.flow_toChart_symm_of_forall_mem_uIcc φ hφ (z := u) (t := t) fun s hs ↦ by
    rw [hcoord]
    simpa only [MorseChart.normalizedChart_target, Set.mem_preimage] using ht s hs
  rw [LinearEquiv.symm_apply_apply, hcoord] at hflow
  rw [MorseChart.normalizedChart_symm_apply, MorseChart.normalizedChart_symm_apply, hflow]

/-- **Linear forward flow on the zero set of the first `n` normalized coordinates.** Let `x` be
a critical point of index `n` and `y` a point of the source of the Morse chart `φ` whose first `n`
normalized coordinates vanish. If `e^{-t} ψ y` lies in the target of the normalized chart `ψ` for
every `t ≥ 0`, then `0` is a time of linear forward flow of `y` in `φ`. -/
theorem zero_mem_linearForwardTimes_of_normalizedChartTake_eq_zero
    (hX : IsAdaptedPseudoGradient f X) {x : M} (φ : MorseChart E f x)
    {n : ℕ} (hn : manifoldMorseIndex 𝓘(ℝ, E) f x = n) (hnE : n ≤ finrank ℝ E) {y : M}
    (hy : y ∈ φ.toChart.source) (h0 : φ.normalizedChartTake hnE y = 0)
    (ht : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) • φ.normalizedChart y ∈ φ.normalizedChart.target) :
    0 ∈ hX.linearForwardTimes φ y := by
  rw [mem_linearForwardTimes, Flow.map_zero_apply]
  refine ⟨hy, fun t htt ↦ ?_⟩
  rw [MorseChart.normalizedChartTake_def, MorseChart.normalizedChart_apply] at h0
  rw [φ.linearFlow_eq_exp_neg_smul ((φ.take_normalizedCoord_eq_zero_iff hn hnE _).1 h0),
    map_smul, LinearEquiv.symm_apply_apply]
  simpa only [MorseChart.normalizedChart_target, Set.mem_preimage,
    MorseChart.normalizedChart_apply, map_smul, ContinuousLinearEquiv.symm_apply_apply]
    using ht t htt

end IsAdaptedPseudoGradient

end TauCeti

end
