/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# A function bounded by a constant plus a multiple of the square root of its derivative

Let `f : ℝ → ℝ` be continuous on `[a, ∞)`, with a right derivative `f'` at every point there, and
suppose that `f x ≤ A + K * √(f' x)` for every `x ≥ a`. Then `f ≤ A` on `[a, ∞)`
(`le_of_le_add_mul_sqrt_deriv`).

Indeed, where `g = f - A` is positive, the inequality gives `g ^ 2 ≤ K ^ 2 * g'`, a Riccati
inequality whose solutions blow up in finite time. The proof compares `f`, from a point `x₁` where
`g x₁ = c > 0`, with the explicit solution `A + (2 / c - (x - x₁) / (2 K ^ 2))⁻¹` of
`φ' = (φ - A) ^ 2 / (2 K ^ 2)`, by Mathlib's comparison theorem
`image_le_of_deriv_right_lt_deriv_boundary'`. It shows that `f` lies above this function, which
is unbounded on a bounded interval to the right of `x₁`, whereas `f` is bounded there, being
continuous.

No sign of `f'` or of `K` is assumed: where `f' x < 0` the square root vanishes, and for `K ≤ 0`
the hypothesis already says `f ≤ A`. Continuity of `f` cannot be dropped: a function that
follows a solution of `g' = g ^ 2` on each `[n, n + 1)` and jumps back down at the integers has
right derivatives everywhere and stays above `A`.

Such an inequality, with `f` an energy and `A + K √f'` the bound that an isoperimetric
inequality gives for it, is the analytic step that shows that a holomorphic half-cylinder whose
loops converge to a point has finite energy.
-/

public section

open Set

namespace SymplecticGeometry

/-- If `f` is continuous on `[a, ∞)`, has the right derivative `f' x` at every `x ≥ a`, and
satisfies `f x ≤ A + K * √(f' x)` there, then `f x ≤ A` for every `x ≥ a`. -/
theorem le_of_le_add_mul_sqrt_deriv {f f' : ℝ → ℝ} {a A K : ℝ} (hf : ContinuousOn f (Ici a))
    (hf' : ∀ x ∈ Ici a, HasDerivWithinAt f (f' x) (Ici x) x)
    (hle : ∀ x ∈ Ici a, f x ≤ A + K * √(f' x)) : ∀ x ∈ Ici a, f x ≤ A := by
  intro x₁ hx₁
  by_contra! hlt
  set c := f x₁ - A
  have hc : 0 < c := sub_pos.2 hlt
  -- `K` is positive, since otherwise the hypothesis at `x₁` already gives `f x₁ ≤ A`.
  have hK : 0 < K := by
    by_contra! hK
    have := hle x₁ hx₁
    nlinarith [Real.sqrt_nonneg (f' x₁)]
  -- The comparison function `φ x = A + (D x)⁻¹`, with `D` affine and vanishing at `T`.
  set D : ℝ → ℝ := fun x => 2 / c - (x - x₁) / (2 * K ^ 2) with hD_def
  set φ : ℝ → ℝ := fun x => A + (D x)⁻¹ with hφ_def
  have hDpos : ∀ y, y < x₁ + 4 * K ^ 2 / c → 0 < D y := by
    intro y hy
    simp only [hD_def]
    rw [sub_pos, div_lt_div_iff₀ (by positivity) hc]
    have : y - x₁ < 4 * K ^ 2 / c := by linarith
    rw [lt_div_iff₀ hc] at this
    nlinarith
  have hD' : ∀ y, HasDerivAt D (-(1 / (2 * K ^ 2))) y := by
    intro y
    have := ((hasDerivAt_id y).sub_const x₁).div_const (2 * K ^ 2)
    simpa [hD_def, neg_div] using (this.const_sub (2 / c))
  have hφ' : ∀ y, y < x₁ + 4 * K ^ 2 / c →
      HasDerivAt φ ((D y)⁻¹ ^ 2 / (2 * K ^ 2)) y := by
    intro y hy
    have := ((hD' y).inv (hDpos y hy).ne').const_add A
    convert this using 1
    field_simp
  -- `f` stays above `φ` on `[x₁, T)`.
  have habove : ∀ y ∈ Ico x₁ (x₁ + 4 * K ^ 2 / c), φ y ≤ f y := by
    intro y hy
    have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun x => -f x)
      (f' := fun x => -f' x) (a := x₁) (b := y) (B := fun x => -φ x)
      (B' := fun x => -((D x)⁻¹ ^ 2 / (2 * K ^ 2)))
      (fun x hx => (hf.mono (Icc_subset_Ici_iff hy.1 |>.2 hx₁)) x hx |>.neg)
      (fun x hx => (hf' x (hx₁.trans hx.1)).neg) ?_ ?_ ?_ ?_ ⟨hy.1, le_rfl⟩
    · simpa using key
    · -- At `x₁`, `φ x₁ = A + c / 2 < f x₁`.
      simp only [hφ_def, hD_def, sub_self, zero_div, sub_zero, inv_div, neg_le_neg_iff]
      linarith
    · intro x hx
      exact (hφ' x (hx.2.trans_lt hy.2)).continuousAt.continuousWithinAt.neg
    · intro x hx
      exact (hφ' x (hx.2.trans hy.2)).hasDerivWithinAt.neg
    · intro x hx heq
      have hxT : x < x₁ + 4 * K ^ 2 / c := hx.2.trans hy.2
      have heq' : f x - A = (D x)⁻¹ := by simp only [hφ_def, neg_inj] at heq; linarith
      have hg : 0 < f x - A := heq' ▸ inv_pos.2 (hDpos x hxT)
      have hsq : 0 < √(f' x) := by
        by_contra! h0
        have := hle x (hx₁.trans hx.1)
        nlinarith
      have hfpos : 0 < f' x := Real.sqrt_pos.1 hsq
      have hle' : f x - A ≤ K * √(f' x) := by linarith [hle x (hx₁.trans hx.1)]
      have hsq2 : (f x - A) ^ 2 ≤ K ^ 2 * f' x := by
        calc (f x - A) ^ 2 ≤ (K * √(f' x)) ^ 2 := pow_le_pow_left₀ hg.le hle' 2
          _ = K ^ 2 * f' x := by rw [mul_pow, Real.sq_sqrt hfpos.le]
      simp only [neg_lt_neg_iff]
      rw [← heq', div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * K ^ 2)]
      nlinarith [mul_pos (pow_pos hK 2) hfpos]
  -- But `f` is bounded on `[x₁, T]`, while `φ` is not bounded on `[x₁, T)`.
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := x₁) (b := x₁ + 4 * K ^ 2 / c)).bddAbove_image
    (hf.mono (Icc_subset_Ici_iff (le_add_of_nonneg_right (by positivity)) |>.2 hx₁))
  set N := |M - A| + 1 with hN_def
  have hN : 0 < N := by positivity
  set d := min (1 / N) (2 / c)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  set y := x₁ + 2 * K ^ 2 * (2 / c - d) with hy_def
  have hDy : D y = d := by
    simp only [hD_def, hy_def]
    field_simp
    ring
  have hy : y ∈ Ico x₁ (x₁ + 4 * K ^ 2 / c) := by
    refine ⟨?_, ?_⟩
    · have : 0 ≤ 2 / c - d := sub_nonneg.2 (min_le_right _ _)
      simp only [hy_def]
      nlinarith [pow_pos hK 2]
    · have : 2 * K ^ 2 * (2 / c - d) = 4 * K ^ 2 / c - 2 * K ^ 2 * d := by ring
      simp only [hy_def, this]
      nlinarith [pow_pos hK 2]
  have hfy : f y ≤ M := hM ⟨y, Ico_subset_Icc_self hy, rfl⟩
  have hφy : φ y = A + d⁻¹ := by simp only [hφ_def, hDy]
  have hdinv : N ≤ d⁻¹ := by
    rw [le_inv_comm₀ hN hd, ← one_div]
    exact min_le_left _ _
  have := habove y hy
  have : M - A < N := by rw [hN_def]; linarith [le_abs_self (M - A)]
  linarith

end SymplecticGeometry

end
