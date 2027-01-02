/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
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

On a finite-dimensional space, where a holomorphic map is `C²`
(`DifferentiableOn.contDiffOn_of_finiteDimensional`), applying this twice, first on a compact
neighbourhood of `K` and then to the derivative on a smaller open neighbourhood, gives the same
kind of bound for the second derivative (`IsCompact.exists_norm_fderiv_fderiv_le_mul`).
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

/-- **Cauchy's estimate for the second derivative on a compact set.** For a compact set `K`
inside an open set `U` of a finite-dimensional complex normed space there is `C ≥ 0` such that
every `f` holomorphic on `U` with `‖f‖ ≤ ε` on `U` satisfies `‖fderiv ℂ (fderiv ℂ f) x‖ ≤ C * ε`
at every `x ∈ K`. -/
theorem IsCompact.exists_norm_fderiv_fderiv_le_mul [FiniteDimensional ℂ V] [CompleteSpace F]
    {K U : Set V} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ C, 0 ≤ C ∧ ∀ (f : V → F) (ε : ℝ), DifferentiableOn ℂ f U → (∀ y ∈ U, ‖f y‖ ≤ ε) →
      ∀ x ∈ K, ‖fderiv ℂ (fderiv ℂ f) x‖ ≤ C * ε := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  obtain ⟨r, hr, hrU⟩ := hK.exists_thickening_subset_open hU hKU
  -- The derivative is bounded on `cthickening (r / 2) K ⊆ thickening r K`, hence on
  -- `thickening (r / 2) K`, and Cauchy's estimate there bounds the second derivative on `K`.
  have hK₁U : cthickening (r / 2) K ⊆ thickening r K :=
    cthickening_subset_thickening' hr (half_lt_self hr) K
  obtain ⟨C₁, hC₁, h₁⟩ :=
    (hK.cthickening (r := r / 2)).exists_norm_fderiv_le_mul (F := F) isOpen_thickening hK₁U
  obtain ⟨C₂, hC₂, h₂⟩ := hK.exists_norm_fderiv_le_mul (F := V →L[ℂ] F)
    (isOpen_thickening (δ := r / 2)) (self_subset_thickening (half_pos hr) K)
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, fun f ε hf hfε x hx ↦ ?_⟩
  have hf' : DifferentiableOn ℂ (fderiv ℂ f) U :=
    ((hf.contDiffOn_of_finiteDimensional (n := 2) hU).fderiv_of_isOpen (m := 1) hU
      one_add_one_eq_two.le).differentiableOn one_ne_zero
  rw [mul_assoc]
  exact h₂ _ _ (hf'.mono ((thickening_mono (half_le_self hr.le) K).trans hrU))
    (fun y hy ↦ h₁ f ε (hf.mono hrU) (fun z hz ↦ hfε z (hrU hz)) y
      (thickening_subset_cthickening _ K hy)) x hx
