/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution

/-!
# Supports of convolutions with normalized bumps

If `g` vanishes almost everywhere off a set `K`, then its convolution with a normalized bump of
outer radius `r` is supported in the closed `r`-thickening of `K`
(`ContDiffBump.tsupport_normed_convolution_subset_cthickening_of_ae`). This refines Tau Ceti's
`ContDiffBump.tsupport_normed_convolution_subset`, which bounds the support by
`closedBall 0 r + tsupport g` and so needs `g` to vanish everywhere off `K`, and Tau Ceti's
`ContDiffBump.tsupport_normed_convolution_subset_cthickening`, which is the case
`K = tsupport g`. The proof applies that lemma to the indicator of `K` times `g`, which agrees with
`g` almost everywhere.
-/

public section

open ContinuousLinearMap Filter Metric MeasureTheory Set
open scoped Convolution Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace ContDiffBump

/-- If `g` vanishes almost everywhere off a set `K`, then the convolution of `g` with the
normalized bump `ρ` is supported in the closed `ρ.rOut`-thickening of `K`. -/
theorem tsupport_normed_convolution_subset_cthickening_of_ae [μ.IsAddHaarMeasure]
    (ρ : ContDiffBump (0 : E)) {K : Set E} {g : E → F} (hgK : ∀ᵐ x ∂μ, x ∉ K → g x = 0) :
    tsupport (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) ⊆ cthickening ρ.rOut K := by
  have hgi : g =ᵐ[μ] K.indicator g := by
    filter_upwards [hgK] with y hy
    by_cases hyK : y ∈ K
    · simp [hyK]
    · simp [hyK, hy hyK]
  rw [convolution_congr _ (EventuallyEq.refl _ (ρ.normed μ)) hgi]
  rw [← cthickening_closure]
  exact ρ.tsupport_normed_convolution_subset_cthickening.trans
    (cthickening_subset_of_subset _ (closure_mono support_indicator_subset))

end ContDiffBump
