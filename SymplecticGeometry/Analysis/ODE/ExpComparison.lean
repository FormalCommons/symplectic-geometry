/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# A linear equation with almost constant coefficient stays close to the exponential

Let `𝔸` be a complete normed `ℝ`-algebra, `A : 𝔸`, and let `D : ℝ → 𝔸` solve `D' = B D` with
`D 0 = 1` on an interval `[a, b]` that contains `0`, where `‖B s - A‖ ≤ δ` there. Then `D` stays
within `δ * |s|` times an explicit constant of `exp (s • A)`, the solution for the constant
coefficient `A`. The bound is of order `|s|`, not merely small, and it holds in both time
directions.

The proof is Grönwall's inequality for `R s = D s - exp (s • A)`, which vanishes at `0` and has
derivative `B s * R s + (B s - A) * exp (s • A)`. It is applied on the interval between `0` and
`s`, from the base point `0`, by Tau Ceti's `TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le`,
and the resulting `gronwallBound` is made explicit by `TauCeti.gronwallBound_zero_le_mul_exp`.

## Main results

* `norm_sub_exp_smul_le_of_hasDerivWithinAt`: for `s ∈ [a, b]`,
  `‖D s - exp (s • A)‖ ≤ δ * |s| * ((‖1‖ + exp (‖A‖ * |s|) - 1) * exp ((‖A‖ + δ) * |s|))`.
* `norm_sub_exp_smul_le_of_hasDerivWithinAt_of_normOneClass`: when `‖1‖ = 1`, the bound
  `‖D s - exp (s • A)‖ ≤ δ * |s| * exp ((2 * ‖A‖ + δ) * |s|)`.

## References

* [P. Hartman, *Ordinary Differential Equations*][Hartman2002], Chapter III, §1
  (Grönwall's inequality)
-/

public section

open Set NormedSpace

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- Let `D : ℝ → 𝔸` have derivative `B s * D s` within `[a, b]` at every `s ∈ [a, b]`, with
`0 ∈ [a, b]`, `D 0 = 1` and `‖B s - A‖ ≤ δ` on `[a, b]`. Then for `s ∈ [a, b]`, `D s` is within
`δ * |s| * ((‖1‖ + exp (‖A‖ * |s|) - 1) * exp ((‖A‖ + δ) * |s|))` of `exp (s • A)`. -/
theorem norm_sub_exp_smul_le_of_hasDerivWithinAt {D B : ℝ → 𝔸} {A : 𝔸} {a b δ : ℝ}
    (h0 : (0 : ℝ) ∈ Icc a b) (hD : ∀ s ∈ Icc a b, HasDerivWithinAt D (B s * D s) (Icc a b) s)
    (hD0 : D 0 = 1) (hB : ∀ s ∈ Icc a b, ‖B s - A‖ ≤ δ) {s : ℝ} (hs : s ∈ Icc a b) :
    ‖D s - exp (s • A)‖ ≤
      δ * |s| * ((‖(1 : 𝔸)‖ + Real.exp (‖A‖ * |s|) - 1) * Real.exp ((‖A‖ + δ) * |s|)) := by
  let _ : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hB 0 h0)
  -- Work on the interval `I` between `0` and `s`, where `|u| ≤ |s|`.
  set I := Icc (min 0 s) (max 0 s)
  have hIab : I ⊆ Icc a b := Icc_subset_Icc (le_min h0.1 hs.1) (max_le h0.2 hs.2)
  have habs : ∀ u ∈ I, |u| ≤ |s| := fun u ⟨hu₁, hu₂⟩ ↦ by
    rcases le_total 0 s with h | h
    · rw [min_eq_left h] at hu₁
      rw [max_eq_right h] at hu₂
      rw [abs_of_nonneg hu₁, abs_of_nonneg h]
      exact hu₂
    · rw [min_eq_right h] at hu₁
      rw [max_eq_left h] at hu₂
      rw [abs_of_nonpos hu₂, abs_of_nonpos h]
      linarith
  set M := ‖(1 : 𝔸)‖ + Real.exp (‖A‖ * |s|) - 1
  have hexp : ∀ u ∈ I, ‖exp (u • A)‖ ≤ M := fun u hu ↦ by
    have h1 := TauCeti.norm_exp_sub_one_le (u • A)
    have h2 : ‖u • A‖ ≤ ‖A‖ * |s| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left (habs u hu) (norm_nonneg _)
    calc ‖exp (u • A)‖ ≤ ‖(1 : 𝔸)‖ + ‖exp (u • A) - 1‖ := norm_le_norm_add_norm_sub' _ _
      _ ≤ M := by have := Real.exp_le_exp.2 h2; simp only [M]; linarith
  have hR : ∀ u ∈ I, HasDerivWithinAt (fun u ↦ D u - exp (u • A))
      (B u * D u - A * exp (u • A)) I u := fun u hu ↦
    ((hD u (hIab hu)).mono hIab).sub (hasDerivAt_exp_smul_const' A u).hasDerivWithinAt
  have hbound : ∀ u ∈ I, ‖B u * D u - A * exp (u • A)‖ ≤
      (‖A‖ + δ) * ‖D u - exp (u • A)‖ + δ * M := fun u hu ↦ by
    have hBu : ‖B u‖ ≤ ‖A‖ + δ := by
      have := norm_le_norm_add_norm_sub' (B u) A
      linarith [hB u (hIab hu)]
    rw [show B u * D u - A * exp (u • A) =
      B u * (D u - exp (u • A)) + (B u - A) * exp (u • A) by noncomm_ring]
    refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_)
      ((norm_mul_le _ _).trans ?_))
    · exact mul_le_mul_of_nonneg_right hBu (norm_nonneg _)
    · exact mul_le_mul (hB u (hIab hu)) (hexp u hu) (norm_nonneg _) hδ
  have h0I : (0 : ℝ) ∈ I := ⟨min_le_left _ _, le_max_left _ _⟩
  have hsI : s ∈ I := ⟨min_le_right _ _, le_max_right _ _⟩
  have hg := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le h0I hR
    (by simp [hD0] : ‖D 0 - exp ((0 : ℝ) • A)‖ ≤ 0) hbound s hsI
  have hM : 0 ≤ M := by
    have := Real.add_one_le_exp (‖A‖ * |s|)
    have := mul_nonneg (norm_nonneg A) (abs_nonneg s)
    simp only [M]; linarith [norm_nonneg (1 : 𝔸)]
  rw [sub_zero] at hg
  refine hg.trans ((TauCeti.gronwallBound_zero_le_mul_exp (by positivity)
    (mul_nonneg hδ hM)).trans (le_of_eq ?_))
  ring

/-- When `‖1‖ = 1`: if `D : ℝ → 𝔸` has derivative `B s * D s` within `[a, b]` at every
`s ∈ [a, b]`, with `0 ∈ [a, b]`, `D 0 = 1` and `‖B s - A‖ ≤ δ` on `[a, b]`, then
`‖D s - exp (s • A)‖ ≤ δ * |s| * exp ((2 * ‖A‖ + δ) * |s|)` for `s ∈ [a, b]`. -/
theorem norm_sub_exp_smul_le_of_hasDerivWithinAt_of_normOneClass [NormOneClass 𝔸]
    {D B : ℝ → 𝔸} {A : 𝔸} {a b δ : ℝ} (h0 : (0 : ℝ) ∈ Icc a b)
    (hD : ∀ s ∈ Icc a b, HasDerivWithinAt D (B s * D s) (Icc a b) s) (hD0 : D 0 = 1)
    (hB : ∀ s ∈ Icc a b, ‖B s - A‖ ≤ δ) {s : ℝ} (hs : s ∈ Icc a b) :
    ‖D s - exp (s • A)‖ ≤ δ * |s| * Real.exp ((2 * ‖A‖ + δ) * |s|) := by
  refine (norm_sub_exp_smul_le_of_hasDerivWithinAt h0 hD hD0 hB hs).trans (le_of_eq ?_)
  rw [norm_one, add_sub_cancel_left, ← Real.exp_add]
  ring_nf
