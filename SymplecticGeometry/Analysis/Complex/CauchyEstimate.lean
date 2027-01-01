/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Cauchy's estimate on a compact set

For a compact set `K` inside an open set `U` of a complex normed space,
`IsCompact.exists_norm_fderiv_le_mul` gives a constant `C`, depending only on `K` and `U`, such that
every map holomorphic on `U` and bounded there by `ε` has derivative of norm at most `C * ε` at
every point of `K`.

Some `δ > 0` has the `δ`-neighbourhood of `K` inside `U`, and Tau Ceti's estimate on a ball,
`TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le`, applied on the ball of radius `δ` about each
point of `K`, gives `C = δ⁻¹`. No finite dimension is needed.
-/

public section

open Metric Set

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **Cauchy's estimate on a compact set.** For a compact set `K` inside an open set `U` of a
complex normed space there is `C ≥ 0` such that every `f` holomorphic on `U` with `‖f‖ ≤ ε` on
`U` satisfies `‖fderiv ℂ f x‖ ≤ C * ε` at every `x ∈ K`. -/
theorem IsCompact.exists_norm_fderiv_le_mul {K U : Set V} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) :
    ∃ C, 0 ≤ C ∧ ∀ (f : V → F) (ε : ℝ), DifferentiableOn ℂ f U → (∀ y ∈ U, ‖f y‖ ≤ ε) →
      ∀ x ∈ K, ‖fderiv ℂ f x‖ ≤ C * ε := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨δ⁻¹, inv_nonneg.2 hδ.le, fun f ε hf hfε x hx ↦ ?_⟩
  have hball : ball x δ ⊆ U := (ball_subset_thickening hx δ).trans hδU
  rw [inv_mul_eq_div]
  exact TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le (hf.mono hball) hδ
    fun y hy ↦ hfε y (hball hy)
