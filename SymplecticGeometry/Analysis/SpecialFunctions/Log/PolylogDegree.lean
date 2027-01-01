/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A degree of order `log (1 / δ)`

Quantitative transversality estimates of Donaldson's type approximate a function by polynomials
of degree `d = ⌈3 * log (1 / δ)⌉₊`, where `δ` is a small parameter: the error of a truncated
Taylor series is then of order `(d + 1) / 2 ^ d`, while bounds on polynomials of degree `d` cost
a power of `d + 1`, which is only a power of `log (1 / δ)`. This file compares these quantities.

* `Real.one_div_sq_le_two_pow_natCeil_three_mul_log`: for every `δ > 0`,
  `1 / δ ^ 2 ≤ 2 ^ ⌈3 * log (1 / δ)⌉₊`, since `3 * log 2 ≥ 2`.
* `Real.natCeil_three_mul_le_four_mul`: for `1 ≤ L`, the degree `⌈3 * L⌉₊` is at most `4 * L`.
* `Real.eventually_mul_pow_mul_add_div_two_pow_lt`: for every constant `C` and all exponents
  `a < p`, with `L = log (1 / δ)` and `d = ⌈3 * L⌉₊`, every `δ > 0` close enough to `0` has
  `1 < L` and `C * (d + 1) ^ a * (δ / L ^ p + (d + 1) / 2 ^ d) < δ`. This holds since
  `(d + 1) ^ (a + 1) / 2 ^ d` is at most a power of `L` times `δ ^ 2`.
* `Real.lt_div_mul_pow_of_mul_pow_mul_lt`: the comparison used after it, where the error `E` of
  a polynomial approximation must be less than the distance `δ / (C * e ^ a)` of avoidance: if
  `E ≤ A * X`, `0 < e ≤ M * N` and `C * M ^ a * A * N ^ a * X < δ`, then `E < δ / (C * e ^ a)`.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B.
-/

public section

open Filter Topology

namespace Real

/-- For every `δ > 0`, `1 / δ ^ 2 ≤ 2 ^ ⌈3 * log (1 / δ)⌉₊`. -/
theorem one_div_sq_le_two_pow_natCeil_three_mul_log {δ : ℝ} (hδ : 0 < δ) :
    1 / δ ^ 2 ≤ 2 ^ ⌈3 * log (1 / δ)⌉₊ := by
  set L := log (1 / δ)
  have hd : 3 * L ≤ ⌈3 * L⌉₊ := Nat.le_ceil _
  have hlog2 := log_two_gt_d9
  have hle : 2 * L ≤ ⌈3 * L⌉₊ * log 2 := by
    rcases le_or_gt 0 L with _ | _
    · nlinarith
    · nlinarith
  calc 1 / δ ^ 2 = exp (2 * L) := by
        rw [show (2 : ℝ) * L = ((2 : ℕ) : ℝ) * L by norm_num, exp_natCast_mul,
          exp_log (by positivity)]
        ring
    _ ≤ exp (⌈3 * L⌉₊ * log 2) := exp_le_exp.2 hle
    _ = 2 ^ ⌈3 * L⌉₊ := by rw [exp_natCast_mul, exp_log two_pos]

/-- For `1 ≤ L`, the degree `⌈3 * L⌉₊` is at most `4 * L`. -/
theorem natCeil_three_mul_le_four_mul {L : ℝ} (hL : 1 ≤ L) : (⌈3 * L⌉₊ : ℝ) ≤ 4 * L := by
  have := Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * L)
  linarith

/-- For every constant `C` and all exponents `a < p`, with `L = log (1 / δ)` and
`d = ⌈3 * L⌉₊`, every `δ > 0` close enough to `0` has `1 < L` and
`C * (d + 1) ^ a * (δ / L ^ p + (d + 1) / 2 ^ d) < δ`. -/
theorem eventually_mul_pow_mul_add_div_two_pow_lt (C : ℝ) {a p : ℕ} (hap : a < p) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 1 < log (1 / δ) ∧
      C * ((⌈3 * log (1 / δ)⌉₊ : ℝ) + 1) ^ a * (δ / log (1 / δ) ^ p +
        ((⌈3 * log (1 / δ)⌉₊ : ℝ) + 1) / 2 ^ ⌈3 * log (1 / δ)⌉₊) < δ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hap
  set K := |C| * 5 ^ a
  set M := max 1 (2 * K)
  set θ := 1 / (2 * (5 * K + 1))
  -- The three properties of small `δ` that the proof uses.
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ M < log δ⁻¹ ∧ log δ⁻¹ ^ (a + 1) / (1 * δ⁻¹ + 0) < θ := by
    refine eventually_mem_nhdsWithin.and
      (((tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).eventually_gt_atTop M).and
      (((tendsto_pow_log_div_mul_add_atTop 1 0 (a + 1) one_ne_zero).comp
        tendsto_inv_nhdsGT_zero).eventually_lt_const (by positivity)))
  filter_upwards [hev] with δ ⟨hδ, hML, hLθ⟩
  rw [← one_div] at hML hLθ
  rw [one_mul, add_zero, div_div_eq_mul_div, div_one] at hLθ
  set L := log (1 / δ)
  set d := ⌈3 * L⌉₊
  have hL1 : 1 < L := (le_max_left _ _).trans_lt hML
  have hL0 : 0 < L := one_pos.trans hL1
  have hKL : 2 * K < L := (le_max_right _ _).trans_lt hML
  refine ⟨hL1, ?_⟩
  -- `d + 1 ≤ 5 L` and `1 / 2 ^ d ≤ δ ^ 2`.
  have hd5 : (d : ℝ) + 1 ≤ 5 * L := by linarith [natCeil_three_mul_le_four_mul hL1.le]
  have h2d : 1 / (2 : ℝ) ^ d ≤ δ ^ 2 :=
    (one_div_le (by positivity) (by positivity)).2
      (one_div_sq_le_two_pow_natCeil_three_mul_log hδ)
  have hpow : ((d : ℝ) + 1) ^ a ≤ 5 ^ a * L ^ a := by
    rw [← mul_pow]
    gcongr
  -- The first term is at most `δ / 2`, the second less than `δ / 2`.
  have h₁ : K * L ^ a * (δ / L ^ (a + k + 1)) ≤ δ / 2 := by
    rw [show K * L ^ a * (δ / L ^ (a + k + 1)) = K / L * (δ / L ^ k) by field_simp; ring]
    have hk : δ / L ^ k ≤ δ := div_le_self hδ.le (one_le_pow₀ hL1.le)
    have : K / L ≤ 1 / 2 := by
      rw [div_le_iff₀ hL0]
      linarith
    calc K / L * (δ / L ^ k) ≤ K / L * δ := by gcongr
      _ ≤ δ / 2 := by nlinarith
  have h₂ : K * L ^ a * (((d : ℝ) + 1) / 2 ^ d) < δ / 2 := by
    calc K * L ^ a * (((d : ℝ) + 1) / 2 ^ d) = K * L ^ a * ((d + 1) * (1 / 2 ^ d)) := by ring
      _ ≤ K * L ^ a * (5 * L * δ ^ 2) := by gcongr
      _ = 5 * K * (L ^ (a + 1) * δ) * δ := by ring
      _ ≤ 5 * K * θ * δ := by gcongr
      _ < δ / 2 := by
        have : 5 * K * θ < 1 / 2 := by
          simp only [θ]
          rw [mul_one_div, div_lt_div_iff₀ (by positivity) two_pos]
          linarith
        nlinarith
  calc C * ((d : ℝ) + 1) ^ a * (δ / L ^ (a + k + 1) + ((d : ℝ) + 1) / 2 ^ d)
      ≤ |C| * ((d : ℝ) + 1) ^ a * (δ / L ^ (a + k + 1) + ((d : ℝ) + 1) / 2 ^ d) := by
        gcongr
        exact le_abs_self C
    _ ≤ |C| * (5 ^ a * L ^ a) * (δ / L ^ (a + k + 1) + ((d : ℝ) + 1) / 2 ^ d) := by gcongr
    _ = K * L ^ a * (δ / L ^ (a + k + 1)) + K * L ^ a * (((d : ℝ) + 1) / 2 ^ d) := by ring
    _ < δ := by linarith

/-- The comparison that follows `eventually_mul_pow_mul_add_div_two_pow_lt` in avoidance
estimates, where a point is kept at distance `δ / (C * e ^ a)` from a set and an error `E` must
be smaller than that distance. If `0 < C`, `0 < e ≤ M * N`, `E ≤ A * X` with `0 ≤ A * X`, and
`C * M ^ a * A * N ^ a * X < δ`, then `E < δ / (C * e ^ a)`. -/
theorem lt_div_mul_pow_of_mul_pow_mul_lt {C M N A X E δ e : ℝ} {a : ℕ} (hC : 0 < C)
    (he : 0 < e) (heM : e ≤ M * N) (hAX : 0 ≤ A * X) (hE : E ≤ A * X)
    (h : C * M ^ a * A * N ^ a * X < δ) : E < δ / (C * e ^ a) := by
  rw [lt_div_iff₀ (by positivity)]
  calc E * (C * e ^ a) ≤ A * X * (C * (M * N) ^ a) :=
        mul_le_mul hE (by gcongr) (by positivity) hAX
    _ = C * M ^ a * A * N ^ a * X := by ring
    _ < δ := h

end Real

end
