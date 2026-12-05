/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic
import Mathlib.Analysis.Convex.Deriv
import SymplecticGeometry.Analysis.Convex.Deriv

/-!
# The smoothed maximum of the identity and a convex function

For a function `g : ℝ → ℝ` and a width `δ > 0`, this file studies
`y ↦ smoothedMax δ y (g y)` when `g` is convex.

## Main declarations

* `SymplecticGeometry.eqOn_smoothedMax_id_of_convexOn`: if `g` is convex on `[a, b]` and lies at
  least `δ` below the identity at both ends, the smoothed maximum is the identity on `[a, b]`.
* `SymplecticGeometry.contDiff_deriv_pos_convex_eqOn_smoothedMax_id`: if moreover `g` is `Cⁿ`,
  `2 ≤ n`, convex on all of `ℝ` and has `g' > 0`, the smoothed maximum is `Cⁿ`, has positive
  first and nonnegative second derivative everywhere, and is the identity on `[a, b]`.
* `SymplecticGeometry.smoothedMax_id_mul_sub_two_mul`: the instance `g = A * h - 2 * ε₀` on
  `[a₀, 0]`, for a smooth `h` with `h 0 = 0`, `h' > 0` and `h'' ≥ 0`, and `A > 0`, `ε₀ > 0`, `a₀`
  with `A * h a₀ ≤ a₀ + ε₀`. This is the profile that the surrounding relative to a Stein germ
  applies off the germ.
* `SymplecticGeometry.exists_pos_mul_lt_and_mul_sub_two_mul_lt`: for `h` strictly increasing
  with `h 0 = 0`, a factor `A > 0` that meets the hypothesis of the previous lemma and puts
  `A * h - 2 * ε₀` below a given `m - ε₀` at `-δ₃` and above a given `M + ε₀` at `δ₃`.
* `SymplecticGeometry.mul_sub_lt_of_convexOn_Icc` and
  `SymplecticGeometry.mem_Ioo_of_abs_mul_sub_two_mul_sub_lt`: what these bounds give for
  `A * h - 2 * ε₀`, on `[a₀, 0]` and near the values in `[m, M]`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 3, smoothing of maxima, and the proof of Theorem 8.5.
-/

public section

noncomputable section

open Set

namespace SymplecticGeometry

variable {δ : ℝ}

/-- For `δ > 0`, if `g` is convex on `[a, b]` with `g a + δ ≤ a` and `g b + δ ≤ b`, then the
smoothed maximum of width `δ` of the identity and `g` is the identity on `[a, b]`. -/
theorem eqOn_smoothedMax_id_of_convexOn (hδ : 0 < δ) {g : ℝ → ℝ} {a b : ℝ}
    (hg : ConvexOn ℝ (Icc a b) g) (ha : g a + δ ≤ a) (hb : g b + δ ≤ b) :
    EqOn (fun y ↦ smoothedMax δ y (g y)) id (Icc a b) := by
  intro y hy
  refine smoothedMax_eq_left hδ ?_
  -- `g - id` is convex on `[a, b]`, so it is at most `-δ` there as it is at both ends.
  have hab := hy.1.trans hy.2
  have h := (hg.sub (concaveOn_id (convex_Icc a b))).le_max_of_mem_Icc
    (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hy
  simp only [Pi.sub_apply, id, le_max_iff] at h
  rcases h with h | h <;> linarith

/-- Let `g : ℝ → ℝ` be `Cⁿ`, `2 ≤ n`, convex, with `g' > 0` everywhere, and let `δ > 0` and
`a`, `b` with `g a + δ ≤ a` and `g b + δ ≤ b`. Then `κ y = smoothedMax δ y (g y)` is `Cⁿ`, has
`κ' > 0` and `κ'' ≥ 0` everywhere, and is the identity on `[a, b]`. -/
theorem contDiff_deriv_pos_convex_eqOn_smoothedMax_id {n : ℕ∞} {g : ℝ → ℝ} {a b : ℝ}
    (hδ : 0 < δ) (hg : ContDiff ℝ n g) (hn : 2 ≤ n) (hgc : ConvexOn ℝ univ g)
    (hd : ∀ y, 0 < deriv g y) (ha : g a + δ ≤ a) (hb : g b + δ ≤ b) :
    ContDiff ℝ n (fun y ↦ smoothedMax δ y (g y)) ∧
      (∀ y, 0 < deriv (fun y ↦ smoothedMax δ y (g y)) y) ∧
      (∀ y, 0 ≤ iteratedDeriv 2 (fun y ↦ smoothedMax δ y (g y)) y) ∧
      EqOn (fun y ↦ smoothedMax δ y (g y)) id (Icc a b) := by
  have hg2 : ContDiff ℝ 2 g := hg.of_le (WithTop.coe_le_coe.2 hn)
  have hg1 : Differentiable ℝ g := hg2.differentiable two_ne_zero
  refine ⟨contDiff_id.smoothedMax hg δ, fun y ↦ ?_, fun y ↦ ?_,
    eqOn_smoothedMax_id_of_convexOn hδ (hgc.subset (subset_univ _) (convex_Icc _ _)) ha hb⟩
  · refine lt_of_lt_of_le ?_ (min_deriv_le_deriv_smoothedMax (f := fun y ↦ y)
      differentiableAt_id (hg1 y))
    rw [deriv_id'']
    exact lt_min one_pos (hd y)
  · refine iteratedDeriv_two_smoothedMax_nonneg (f := fun y ↦ y) contDiffAt_id hg2.contDiffAt
      hδ.le (by rw [iteratedDeriv_fun_id]; norm_num) ?_
    exact hgc.iteratedDeriv_two_nonneg (fun y _ ↦ hg1 y) (by simp)

/-- Let `h : ℝ → ℝ` be `Cⁿ`, `2 ≤ n`, with `h 0 = 0`, `h' > 0` and `h'' ≥ 0` everywhere, and let
`ε₀ > 0`, `A > 0` and `a₀` with `A * h a₀ ≤ a₀ + ε₀`. Then
`κ y = smoothedMax ε₀ y (A * h y - 2 * ε₀)` is `Cⁿ`, has `κ' > 0` and `κ'' ≥ 0` everywhere, and
is the identity on `[a₀, 0]` (so `κ 0 = 0` when `a₀ ≤ 0`). -/
theorem smoothedMax_id_mul_sub_two_mul {n : ℕ∞} {h : ℝ → ℝ} (hh : ContDiff ℝ n h) (hn : 2 ≤ n)
    (h0 : h 0 = 0) (hd : ∀ y, 0 < deriv h y) (hd2 : ∀ y, 0 ≤ iteratedDeriv 2 h y)
    {ε₀ A a₀ : ℝ} (hε₀ : 0 < ε₀) (hA : 0 < A) (hAa₀ : A * h a₀ ≤ a₀ + ε₀) :
    ContDiff ℝ n (fun y ↦ smoothedMax ε₀ y (A * h y - 2 * ε₀)) ∧
      (∀ y, 0 < deriv (fun y ↦ smoothedMax ε₀ y (A * h y - 2 * ε₀)) y) ∧
      (∀ y, 0 ≤ iteratedDeriv 2 (fun y ↦ smoothedMax ε₀ y (A * h y - 2 * ε₀)) y) ∧
      EqOn (fun y ↦ smoothedMax ε₀ y (A * h y - 2 * ε₀)) id (Icc a₀ 0) := by
  have hh2 : ContDiff ℝ 2 h := hh.of_le (WithTop.coe_le_coe.2 hn)
  have hh1 : Differentiable ℝ h := hh2.differentiable two_ne_zero
  -- `h` is convex, as its second derivative is nonnegative, and so is `A * h - 2 * ε₀`.
  have hhc : ConvexOn ℝ univ h := convexOn_univ_of_iteratedDeriv_two_nonneg hh2 hd2
  refine contDiff_deriv_pos_convex_eqOn_smoothedMax_id hε₀
    ((contDiff_const.mul hh).sub contDiff_const) hn
    ((hhc.smul hA.le).sub (concaveOn_const _ convex_univ)) (fun y ↦ ?_)
    (by linarith) (by rw [h0]; linarith)
  rw [deriv_sub_const, deriv_const_mul _ (hh1 y)]
  exact mul_pos hA (hd y)

/-- Let `h : ℝ → ℝ` be strictly increasing with `h 0 = 0`, and let `a₀ < 0 < δ₃`. For any
`ε₀`, `m` and `M` there is `A > 0` with `A * h a₀ < a₀ + ε₀`,
`A * h (-δ₃) - 2 * ε₀ < m - ε₀` and `M + ε₀ < A * h δ₃ - 2 * ε₀`. The first is the hypothesis
of `SymplecticGeometry.smoothedMax_id_mul_sub_two_mul`; by the other two, for
`S = A * h ∘ f - 2 * ε₀`, `|S - φ| < ε₀` forces `-δ₃ < f < δ₃` wherever `m ≤ φ ≤ M`. -/
theorem exists_pos_mul_lt_and_mul_sub_two_mul_lt {h : ℝ → ℝ} (hh : StrictMono h) (h0 : h 0 = 0)
    {a₀ δ₃ : ℝ} (ha₀ : a₀ < 0) (hδ₃ : 0 < δ₃) (ε₀ m M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ A * h a₀ < a₀ + ε₀ ∧ A * h (-δ₃) - 2 * ε₀ < m - ε₀ ∧
      M + ε₀ < A * h δ₃ - 2 * ε₀ := by
  have h₁ : h a₀ < 0 := h0 ▸ hh ha₀
  have h₂ : h (-δ₃) < 0 := h0 ▸ hh (neg_neg_of_pos hδ₃)
  have h₃ : 0 < h δ₃ := h0 ▸ hh hδ₃
  have t₁ := Filter.tendsto_id.atTop_mul_const_of_neg h₁
  have t₂ := Filter.tendsto_id.atTop_mul_const_of_neg h₂
  have t₃ := Filter.tendsto_id.atTop_mul_const h₃
  obtain ⟨A, hA, e₁, e₂, e₃⟩ := ((Filter.eventually_gt_atTop 0).and
    ((t₁.eventually (Filter.eventually_lt_atBot (a₀ + ε₀))).and
    ((t₂.eventually (Filter.eventually_lt_atBot (m + ε₀))).and
    (t₃.eventually (Filter.eventually_gt_atTop (M + 3 * ε₀)))))).exists
  simp only [id] at e₁ e₂ e₃
  exact ⟨A, hA, by linarith, by linarith, by linarith⟩

/-- Let `h` be convex on `[a₀, 0]` with `h 0 = 0`, and let `ε₀ > 0` and `A ≥ 0` with
`A * h a₀ < a₀ + ε₀`. Then `A * h y - ε₀ < y` for every `y ∈ [a₀, 0]`, so
`A * h - 2 * ε₀` lies more than `ε₀` below the identity there. -/
theorem mul_sub_lt_of_convexOn_Icc {h : ℝ → ℝ} {a₀ A ε₀ y : ℝ} (hh : ConvexOn ℝ (Icc a₀ 0) h)
    (h0 : h 0 = 0) (hε₀ : 0 < ε₀) (hA : 0 ≤ A) (hAa₀ : A * h a₀ < a₀ + ε₀) (hy : y ∈ Icc a₀ 0) :
    A * h y - ε₀ < y := by
  have ha₀ := hy.1.trans hy.2
  -- `A * h - id` is convex on `[a₀, 0]`, so it is below `ε₀` there as it is at both ends.
  have hcv := ((hh.smul hA).sub (concaveOn_id (convex_Icc a₀ 0))).le_max_of_mem_Icc
    (left_mem_Icc.2 ha₀) (right_mem_Icc.2 ha₀) hy
  simp only [Pi.sub_apply, smul_eq_mul, id, le_max_iff, h0] at hcv
  rcases hcv with h | h <;> linarith

/-- Let `h` be monotone and `A ≥ 0`, with `A * h (-δ₃) - 2 * ε₀ < m - ε₀` and
`M + ε₀ < A * h δ₃ - 2 * ε₀`. If `a ∈ [m, M]` and `|A * h t - 2 * ε₀ - a| < ε₀`, then
`t ∈ (-δ₃, δ₃)`. -/
theorem mem_Ioo_of_abs_mul_sub_two_mul_sub_lt {h : ℝ → ℝ} (hh : Monotone h)
    {A ε₀ δ₃ m M a t : ℝ} (hA : 0 ≤ A) (hm : A * h (-δ₃) - 2 * ε₀ < m - ε₀)
    (hM : M + ε₀ < A * h δ₃ - 2 * ε₀) (ha : a ∈ Icc m M) (ht : |A * h t - 2 * ε₀ - a| < ε₀) :
    t ∈ Ioo (-δ₃) δ₃ := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
  refine ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hle ↦ ?_⟩
  · have := mul_le_mul_of_nonneg_left (hh hle) hA
    linarith [ha.1]
  · have := mul_le_mul_of_nonneg_left (hh hle) hA
    linarith [ha.2]

end SymplecticGeometry

end
