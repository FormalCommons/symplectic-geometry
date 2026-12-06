/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence for `L²` sections

Let `E → B` be a vector bundle with fibre norms and `μ` a measure on `B`. A sequence `f n` of
classes in `TauCeti.LpSection 𝕜 F E 2 μ` converges to `g` as soon as the fibre distance
`‖f n x - g x‖` tends to `0` at almost every point and its square is bounded, for every `n`, by
one integrable function (`TauCeti.LpSection.tendsto_of_dominated_convergence`). The square of
the `L²` norm of `f n - g` is the integral of `‖f n x - g x‖ ^ 2`, and Lebesgue's dominated
convergence theorem (`MeasureTheory.tendsto_integral_of_dominated_convergence`) applies to it.
-/

public section

open Bundle MeasureTheory Filter
open scoped Topology

namespace TauCeti.LpSection

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [MeasurableSpace B]
  [OpensMeasurableSpace B] [SecondCountableTopology B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)] {μ : Measure B}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E]

/-- **Dominated convergence in `L²(E, μ)`.** If `‖f n x - g x‖ → 0` for almost every `x`, and
`‖f n x - g x‖ ^ 2 ≤ bound x` almost everywhere for every `n`, with `bound` integrable, then
`f n → g` in `L²(E, μ)`. -/
theorem tendsto_of_dominated_convergence {f : ℕ → LpSection 𝕜 F E 2 μ}
    {g : LpSection 𝕜 F E 2 μ} (bound : B → ℝ) (hbound : Integrable bound μ)
    (hle : ∀ n, ∀ᵐ x ∂μ, ‖f n x - g x‖ ^ 2 ≤ bound x)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ‖f n x - g x‖) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ n, ‖f n - g‖ = (∫ x, ‖f n x - g x‖ ^ 2 ∂μ) ^ (2⁻¹ : ℝ) := fun n ↦ by
    rw [norm_eq_integral _ two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    congr 1
    exact integral_congr_ae ((coeFn_sub (f n) g).mono fun x hx ↦ by dsimp only; rw [hx])
  have hint : Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun n x ↦ ‖f n x - g x‖ ^ 2) (f := fun _ ↦ (0 : ℝ)) bound
      (fun n ↦ ((f n - g).aestronglyMeasurable_norm.pow 2).congr
        ((coeFn_sub (f n) g).mono fun x hx ↦ by rw [Pi.pow_apply, hx]))
      hbound
      (fun n ↦ (hle n).mono fun x hx ↦ by rwa [Real.norm_of_nonneg (by positivity)])
      (hlim.mono fun x hx ↦ by simpa using hx.pow 2)
  simp_rw [hnorm]
  simpa using hint.rpow_const (p := 2⁻¹) (Or.inr (by norm_num))

end TauCeti.LpSection
