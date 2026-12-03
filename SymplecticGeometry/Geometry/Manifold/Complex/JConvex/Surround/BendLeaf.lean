/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.AxisFamily

import SymplecticGeometry.Analysis.Calculus.ContDiff.Piecewise
import SymplecticGeometry.Analysis.Calculus.Deriv.CompMul
import SymplecticGeometry.Analysis.SpecialFunctions.Log.Bounds
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.GraphMargin
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.JoinMargin
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.SpecialMargin
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.StruweMargin

/-!
# The bent leaf past the Struwe stretch

The profile of the leaves past the Struwe stretch continues Struwe's shape of Cieliebak and
Eliashberg's Theorem 4.1 (Lemma 4.31) by the line `ℓ + d r`. This file proves the estimates on
Struwe's shape that place the crossing of the two: for `0 < d ≤ 1 / 2`, `K = exp (4 / d²)` and
`S = struweShape δ K (ℓ + d K δ)`, the Struwe piece through the line at `K δ`,

* `SymplecticGeometry.struweShape_one_one_zero_exp_le`: `P₀ K ≤ 3 K d / 4`, where
  `P₀ = struweShape 1 1 0` is the shape of width `1` vanishing at `1`, so that `S` is
  `ℓ + d K δ - δ P₀ K` at `δ` (`SymplecticGeometry.struweShape_apply_self`). The integral
  `∫ u in 1..K, 1 / √(log u)` is split at `K₁ = exp (4 / (5 d / 4)²) ≤ K / 10`: up to `K₁` it is
  at most `5 d K₁ / 4` (`SymplecticGeometry.integral_one_div_sqrt_log_div_le`), and beyond, the
  integrand is at most `5 d / 8`; and, for any `0 < d`, `d (K - 1) / 2 ≤ P₀ K`
  (`SymplecticGeometry.mul_exp_sub_one_div_two_le_struweShape_one_one_zero_exp`), by concavity;
* `SymplecticGeometry.linear_add_le_struweShape_of_mem_Icc`: `S` exceeds the line by at least
  `K δ d / 5` on `[δ, K δ / 2]`, since `S` minus the line is concave and at least that at both
  ends: at `δ` by the bound on `P₀ K`, at `K δ / 2` since the slope of `S` there is at most
  `3 d / 5`;
* `SymplecticGeometry.struweShape_add_le_linear_of_le`: the line exceeds `S` by at least
  `K δ d / 2` from `2 K δ` on, since the slope of `S` is at most `d / 2` from `K δ` on (here any
  `K ≥ exp (4 / d²)` does);
* `SymplecticGeometry.add_le_struweShape_sub_div_of_mem_Icc` and
  `SymplecticGeometry.struweShape_sub_div_add_le_of_le`: the same gaps read horizontally. At the
  height `S r` of a point `r` of the Struwe piece, the line is at the radius `(S r - ℓ) / d`,
  at least `K δ / 5` to the right of `r` for `r ∈ [δ, K δ / 2]`, and at least `K δ / 2` to the
  left of `r` for `r ≥ 2 K δ`.

It then defines the bent leaf itself, a radius over the height `R`:

* `SymplecticGeometry.struweLineOffset d = d K - P₀ K`, with
  `SymplecticGeometry.struweLineOffset_def`,
  so that `S δ = ℓ + δ * struweLineOffset d` is the height `H` of the foot of the Struwe piece
  (`SymplecticGeometry.struweShape_exp_apply_self`); it is at least `d K / 4`
  (`SymplecticGeometry.mul_exp_div_four_le_struweLineOffset`), so nonnegative
  (`SymplecticGeometry.struweLineOffset_nonneg`), at most `d (K + 1) / 2` for every `d > 0`
  (`SymplecticGeometry.struweLineOffset_le_mul_exp_add_one_div_two`), and smooth for `d ≠ 0`;
* the profile `δ * A ((R - H) / δ)` of `A = SymplecticGeometry.axisStruweLeaf`, for any `δ` and
  `H`: smooth (`SymplecticGeometry.contDiff_mul_axisStruweLeaf_sub_div`) with nonnegative slope
  (`SymplecticGeometry.deriv_mul_axisStruweLeaf_sub_div_nonneg`);
* `SymplecticGeometry.bendLeaf δ ℓ d R`, with `SymplecticGeometry.bendLeaf_def`: the profile
  `δ * A ((R - H) / δ)` of `A = SymplecticGeometry.axisStruweLeaf` up to `H + δ / 2`, and its
  smoothed minimum of width `K δ / 10` with the line `(R - ℓ) / d` beyond. On `[H, H + δ]` the
  line lies at least `K δ / 10` to the right, as `A ≤ 2` there and `(H - ℓ) / d ≥ K δ / 4`, so
  that the smoothed minimum is the profile
  (`SymplecticGeometry.smoothedMin_axisStruweLeaf_eq_left_of_mem_Icc`). So for `0 < δ` and
  `0 < d ≤ 1 / 2` the leaf is the profile on `(-∞, H + δ]`
  (`SymplecticGeometry.bendLeaf_eqOn_axisStruweLeaf`) and the smoothed minimum on `[H, ∞)`
  (`SymplecticGeometry.bendLeaf_eqOn_smoothedMin`). No bound relating `δ` to `ℓ` is needed for
  this. For `0 < δ` and any `d`, the first formula alone already makes the leaf the cylinder
  `r = κ₀ δ` on `(-∞, H - 2 δ / 9]` (`SymplecticGeometry.bendLeaf_eqOn_Iic`);
* its smoothness: in `(δ, ℓ, d, R)` on `δ > 0`, `0 < d < 1 / 2`
  (`SymplecticGeometry.contDiffAt_bendLeaf`, `SymplecticGeometry.contDiffOn_bendLeaf`), and in
  `R` for `δ > 0`, `0 < d ≤ 1 / 2` (`SymplecticGeometry.contDiff_bendLeaf`);
* its line: from `δ` on, Struwe's shape through the line at `K δ` is
  `ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ))`
  (`SymplecticGeometry.struweShape_exp_eq_add_mul`), so the profile `δ * A ((R - H) / δ)` is
  that shape read over the height (`SymplecticGeometry.struweShape_exp_mul_axisStruweLeaf`, and
  conversely `SymplecticGeometry.mul_axisStruweLeaf_struweShape_exp`, and near each point
  `SymplecticGeometry.eventually_mul_axisStruweLeaf_struweShape_exp`), and where it is at least
  `2 K δ` the line lies more than `K δ / 10` to its left and the leaf is the line
  `(R - ℓ) / d` (`SymplecticGeometry.bendLeaf_eq_of_le`, for `0 < δ`, `0 < d`); in particular
  the leaf is the line from the height `ℓ + 2 d K δ` on (`SymplecticGeometry.bendLeaf_eqOn_Ici`);
* its Struwe piece, for `0 < δ` and `0 < d ≤ 1 / 2`: at the heights `R` with
  `v = (R - ℓ) / δ - struweLineOffset d ≥ 1 / 10` and `δ * struweOverR v ≤ K δ / 2` the leaf
  is `δ * struweOverR v` (`SymplecticGeometry.bendLeaf_eq_mul_struweOverR`, and near each
  such height with strict inequalities,
  `SymplecticGeometry.bendLeaf_eventuallyEq_mul_struweOverR`), and at such a height its slope
  is `√(log (ρ / δ))` (`SymplecticGeometry.deriv_bendLeaf_eq_sqrt_log_div`) and
  `ρ ρ'' = 1 / 2` (`SymplecticGeometry.bendLeaf_mul_iteratedDeriv_two_bendLeaf`), from
  `SymplecticGeometry.iteratedDeriv_two_struweOverR`. So on the radii
  `r ∈ [exp (1 / 9) δ - δ / 12, K δ / 2]`, where `1 / 10 < P₀ (r / δ)`
  (`SymplecticGeometry.one_div_ten_lt_struweShape_one_one_zero`,
  `SymplecticGeometry.one_div_ten_lt_and_mul_struweOverR_eq`), it inverts
  `Y r = ℓ + δ * (struweLineOffset d + P₀ (r / δ))`
  (`SymplecticGeometry.bendLeaf_add_mul_struweShape`), and below `K δ / 2`
  (`SymplecticGeometry.bendLeaf_eventuallyEq_mul_struweOverR_of_mem_Ico`) its slope at `Y r`
  is `√(log (r / δ))` (`SymplecticGeometry.deriv_bendLeaf_add_mul_struweShape`) and
  `r ρ'' = 1 / 2` (`SymplecticGeometry.mul_iteratedDeriv_two_bendLeaf_add_mul_struweShape`).
  The radius `exp (1 / 9) δ`, where that slope is `1 / 3`, is in this range
  (`SymplecticGeometry.exp_one_div_nine_mul_mem_Ico`), and `P₀ (exp (1 / 9)) ≥ 2 / 3`
  (`SymplecticGeometry.two_div_three_le_struweShape_one_one_zero_exp_one_div_nine`);
* for `0 < δ` and `0 < d ≤ 1 / 2`, its slope lies in `[0, 3 / d]`
  (`SymplecticGeometry.deriv_bendLeaf_mem_Icc`): that of `A`
  (`deriv_const_mul_comp_sub_div_const`), at most `√(log (2 K)) ≤ 3 / d`
  where the profile is at most `2 K δ`
  (`SymplecticGeometry.deriv_mul_axisStruweLeaf_sub_div_le`), `1 / d` on the line, and between
  the two on the join.
  So the leaf is monotone (`SymplecticGeometry.monotone_bendLeaf`) and at least its cylinder
  radius `κ₀ δ` (`SymplecticGeometry.axisTurnRadius_mul_le_bendLeaf`), so positive
  (`SymplecticGeometry.bendLeaf_pos`). Past its turn, where
  `v = (R - ℓ) / δ - struweLineOffset d > 1 / 10`, its slope is at least the smaller of
  `√(log (struweOverR v))` and `1 / d`
  (`SymplecticGeometry.min_sqrt_log_struweOverR_le_deriv_bendLeaf`), and `ρ |ρ''| ≤ C / d²` for an
  absolute `C` (`SymplecticGeometry.exists_bendLeaf_mul_abs_iteratedDeriv_two_le`). On the
  cylinder and the turn `ρ ρ''` is `A A''` at `(R - H) / δ`, so `|ρ ρ''| ≤ C / d²` holds at every
  height (`SymplecticGeometry.exists_abs_bendLeaf_mul_iteratedDeriv_two_le`);
* its margin `d² / 50`, under `82 K δ ≤ ℓ d³` (which forces `0 < ℓ`,
  `SymplecticGeometry.pos_of_mul_exp_mul_le_mul_pow`), at every height `R > 0` where it is at most
  `ℓ d³ / 2` (`SymplecticGeometry.isShapeLevelMarginAt_bendLeaf`), proved piece by piece:
  - up to `H + δ / 5`, the cylinder and the turn have the margin `1 / 10`
    (`SymplecticGeometry.isShapeLevelMarginAt_mul_axisStruweLeaf_sub_div_of_le`), that of
    `axisStruweLeaf` rescaled by `δ` (`IsShapeLevelMarginAt.shapeGraphOverR_rescale`) and moved
    out by `H - 7 δ` (`IsShapeLevelMarginAt.shapeGraphOverR_comp_sub`), the cylinder below
    having `1 / 2` (`SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_const`);
  - Struwe's shape through the line at `K δ` has `1 / (8 (1 + log (2 K))) ≥ d² / 50` on
    `(δ, 2 K δ]` (`SymplecticGeometry.isShapeLevelMarginAt_struweShape_exp_of_mem_Ioc`), so the
    Struwe piece of the profile, up to the radius `2 K δ`, has `d² / 50`
    (`SymplecticGeometry.isShapeLevelMarginAt_mul_axisStruweLeaf_of_le`), read over `R`;
  - from `H + δ` on, the join with the line keeps `d² / 50`
    (`SymplecticGeometry.isShapeLevelMarginAt_smoothedMin_mul_axisStruweLeaf`): the line has
    `d² / (8 (1 + d²))` there
    (`SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_linear_of_smoothedMin_le`), and
    near the crossing the gaps above place the profile in `(K δ / 2, 2 K δ]`, where its slope is
    at most `3 / d`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7, Theorem 4.1, Lemma 4.31, Lemma 4.32 (e) and Proposition 4.30.
-/

public section

namespace SymplecticGeometry

open Filter Real Set Topology
open scoped ContDiff

variable {δ d K : ℝ}

/-- For `0 < d ≤ 1 / 2`, Struwe's shape of width `1` vanishing at `1` is at most `3 K d / 4` at
`K = exp (4 / d²)`. -/
theorem struweShape_one_one_zero_exp_le (hd : 0 < d) (hd₂ : d ≤ 1 / 2) :
    struweShape 1 1 0 (exp (4 / d ^ 2)) ≤ 3 * exp (4 / d ^ 2) * d / 4 := by
  set d₁ := 5 * d / 4 with hd₁_def
  have hd₁ : 0 < d₁ := by positivity
  obtain ⟨hK₁, -, hs⟩ := one_lt_and_log_pos_and_two_le_mul_sqrt_log hd₁ le_rfl
  -- The split point `K₁ = exp (4 / d₁²)` is at most `K / 10`.
  have hK₁K : 10 * exp (4 / d₁ ^ 2) ≤ exp (4 / d ^ 2) := by
    have h4 : 4 / d ^ 2 = 4 / d₁ ^ 2 + 36 / (25 * d ^ 2) := by
      rw [hd₁_def]
      field_simp
      ring
    have hx : 4 ≤ 36 / (25 * d ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have h10 : 10 ≤ exp (36 / (25 * d ^ 2)) := by
      nlinarith [quadratic_le_exp_of_nonneg (x := 36 / (25 * d ^ 2)) (by positivity)]
    rw [h4, exp_add]
    nlinarith [exp_pos (4 / d₁ ^ 2)]
  -- Up to `K₁`, the integral is at most `d₁ (K₁ - 1)`.
  have h₁ := integral_one_div_sqrt_log_div_le hd₁ one_pos le_rfl
  rw [mul_one, mul_one] at h₁
  have e₁ : struweShape 1 1 0 (exp (4 / d₁ ^ 2)) =
      ∫ u in (1 : ℝ)..exp (4 / d₁ ^ 2), 1 / √(log (u / 1)) := by
    rw [struweShape_def, zero_add, mul_one]
  -- Beyond `K₁`, the integrand is at most `d₁ / 2`.
  have h₂ := struweShape_sub_struweShape_le_div one_pos le_rfl 0 hK₁ (le_of_lt (by linarith) :
    exp (4 / d₁ ^ 2) ≤ exp (4 / d ^ 2)) (by positivity : (0 : ℝ) < 2 / d₁)
    (by rw [div_one, div_le_iff₀' hd₁]; exact hs)
  rw [div_div_eq_mul_div] at h₂
  nlinarith [mul_le_mul_of_nonneg_left hK₁K hd.le]

/-- For `0 < d`, Struwe's shape of width `1` vanishing at `1` is at least `d (K - 1) / 2` at
`K = exp (4 / d²)`: by concavity it rises from `1` to `K` by at least its slope
`1 / √(log K) = d / 2` at `K` times `K - 1`. -/
theorem mul_exp_sub_one_div_two_le_struweShape_one_one_zero_exp (hd : 0 < d) :
    d * (exp (4 / d ^ 2) - 1) / 2 ≤ struweShape 1 1 0 (exp (4 / d ^ 2)) := by
  have h := le_struweShape_sub_struweShape one_pos le_rfl 0 le_rfl
    (one_le_exp (by positivity) : (1 : ℝ) ≤ exp (4 / d ^ 2))
  have hs : √(4 / d ^ 2) = 2 / d := by
    rw [show 4 / d ^ 2 = (2 / d) ^ 2 by ring, sqrt_sq (by positivity)]
  rw [struweShape_one_apply_self, div_one, log_exp, sub_zero, hs] at h
  calc d * (exp (4 / d ^ 2) - 1) / 2 = (exp (4 / d ^ 2) - 1) / (2 / d) := by
        field_simp
    _ ≤ _ := h

/-- **The Struwe piece above the line.** For `0 < d ≤ 1 / 2`, `K = exp (4 / d²)` and `δ > 0`,
Struwe's shape with value `ℓ + d K δ` at `K δ` exceeds the line `ℓ + d r` by at least `K δ d / 5`
on `[δ, K δ / 2]`. -/
theorem linear_add_le_struweShape_of_mem_Icc (hd : 0 < d) (hd₂ : d ≤ 1 / 2) (hδ : 0 < δ)
    (ℓ : ℝ) {r : ℝ} (hr : r ∈ Icc δ (exp (4 / d ^ 2) * δ / 2)) :
    ℓ + d * r + exp (4 / d ^ 2) * δ * d / 5 ≤
      struweShape δ (exp (4 / d ^ 2)) (ℓ + d * exp (4 / d ^ 2) * δ) r := by
  set K := exp (4 / d ^ 2) with hK_def
  set c := ℓ + d * K * δ
  have hK1 : 1 ≤ K := one_le_exp (by positivity)
  obtain ⟨hx, hK20⟩ := four_div_sq_le_and_quadratic_le_exp hd hd₂
  norm_num at hx hK20
  replace hK20 : 20 ≤ K := by linarith
  have hδK : δ < K * δ / 2 := by nlinarith
  -- At `δ`, the gap is at least `K δ d / 4 - d δ`.
  have hP := struweShape_one_one_zero_exp_le hd hd₂
  have e := struweShape_apply_self hδ.ne' K c
  -- At `K δ / 2`, the slope of Struwe's shape is at most `3 d / 5`.
  have hlog : log (K * δ / 2 / δ) = 4 / d ^ 2 - log 2 := by
    rw [show K * δ / 2 / δ = K / 2 by field_simp, log_div (by positivity) two_ne_zero, hK_def,
      log_exp]
  have hl2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos two_pos]
  have h25 : (5 / (3 * d)) ^ 2 = 4 / d ^ 2 - 11 / 36 * (4 / d ^ 2) := by
    field_simp
    ring
  have hs : 5 / (3 * d) ≤ √(log (K * δ / 2 / δ)) := by
    rw [le_sqrt (by positivity) (by rw [hlog]; linarith), hlog, h25]
    linarith
  have h₂ := struweShape_sub_struweShape_le_div hδ hK1 c hδK (by linarith : K * δ / 2 ≤ K * δ)
    (by positivity) hs
  have h₃ : (K * δ - K * δ / 2) / (5 / (3 * d)) = 3 * K * δ * d / 10 := by
    field_simp
    ring
  rw [struweShape_apply_mul, h₃] at h₂
  have ha : ℓ + K * δ * d / 5 + d * δ ≤ struweShape δ K c δ := by
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hP hδ.le,
      mul_nonneg (mul_nonneg hd.le hδ.le) (sub_nonneg.2 hK20)]
  have hb : ℓ + K * δ * d / 5 + d * (K * δ / 2) ≤ struweShape δ K c (K * δ / 2) := by linarith
  linarith [linear_le_struweShape_of_mem_Icc hδ hK1 le_rfl ha hb hr]

/-- **The line above the Struwe piece.** For `0 < d`, `δ > 0` and `K ≥ exp (4 / d²)`, the line
`ℓ + d r` exceeds Struwe's shape with value `ℓ + d K δ` at `K δ` by at least `K δ d / 2` from
`2 K δ` on. -/
theorem struweShape_add_le_linear_of_le (hd : 0 < d) (hδ : 0 < δ) (hK : exp (4 / d ^ 2) ≤ K)
    (ℓ : ℝ) {r : ℝ} (hr : 2 * K * δ ≤ r) :
    struweShape δ K (ℓ + d * K * δ) r + K * δ * d / 2 ≤ ℓ + d * r := by
  obtain ⟨hK1, -, hs⟩ := one_lt_and_log_pos_and_two_le_mul_sqrt_log hd hK
  have hδK : δ < K * δ := lt_mul_of_one_lt_left hδ hK1
  have h := struweShape_sub_struweShape_le_div hδ hK1.le (ℓ + d * K * δ) hδK
    (by nlinarith : K * δ ≤ r) (by positivity : (0 : ℝ) < 2 / d)
    (by rw [mul_div_cancel_right₀ _ hδ.ne', div_le_iff₀' hd]; exact hs)
  rw [struweShape_apply_mul, div_div_eq_mul_div] at h
  nlinarith

/-- **The horizontal gap below the crossing.** Under the hypotheses of
`linear_add_le_struweShape_of_mem_Icc`, at the height of Struwe's shape at `r ∈ [δ, K δ / 2]`
the line `ℓ + d r` lies at least `K δ / 5` to the right of `r`. -/
theorem add_le_struweShape_sub_div_of_mem_Icc (hd : 0 < d) (hd₂ : d ≤ 1 / 2) (hδ : 0 < δ)
    (ℓ : ℝ) {r : ℝ} (hr : r ∈ Icc δ (exp (4 / d ^ 2) * δ / 2)) :
    r + exp (4 / d ^ 2) * δ / 5 ≤
      (struweShape δ (exp (4 / d ^ 2)) (ℓ + d * exp (4 / d ^ 2) * δ) r - ℓ) / d := by
  rw [le_div_iff₀ hd]
  linarith [linear_add_le_struweShape_of_mem_Icc hd hd₂ hδ ℓ hr]

/-- **The horizontal gap above the crossing.** Under the hypotheses of
`struweShape_add_le_linear_of_le`, at the height of Struwe's shape at `r ≥ 2 K δ` the line
`ℓ + d r` lies at least `K δ / 2` to the left of `r`. -/
theorem struweShape_sub_div_add_le_of_le (hd : 0 < d) (hδ : 0 < δ) (hK : exp (4 / d ^ 2) ≤ K)
    (ℓ : ℝ) {r : ℝ} (hr : 2 * K * δ ≤ r) :
    (struweShape δ K (ℓ + d * K * δ) r - ℓ) / d + K * δ / 2 ≤ r := by
  rw [← le_sub_iff_add_le, div_le_iff₀ hd]
  linarith [struweShape_add_le_linear_of_le hd hδ hK ℓ hr]

/-! ### The offset of the line -/

/-- **The offset of the line at the foot of the Struwe piece.** For the slope `d` and
`K = exp (4 / d²)`, the number `d K - struweShape 1 1 0 K`. Struwe's shape with value `ℓ + d K δ`
at `K δ` takes the value `ℓ + δ * struweLineOffset d` at `δ`
(`SymplecticGeometry.struweShape_exp_apply_self`). -/
noncomputable def struweLineOffset (d : ℝ) : ℝ :=
  d * exp (4 / d ^ 2) - struweShape 1 1 0 (exp (4 / d ^ 2))

/-- The definition of `SymplecticGeometry.struweLineOffset`. -/
theorem struweLineOffset_def (d : ℝ) :
    struweLineOffset d = d * exp (4 / d ^ 2) - struweShape 1 1 0 (exp (4 / d ^ 2)) :=
  (rfl)

/-- For `δ ≠ 0`, Struwe's shape with value `ℓ + d K δ` at `K δ`, `K = exp (4 / d²)`, takes the
value `ℓ + δ * struweLineOffset d` at `δ`. -/
theorem struweShape_exp_apply_self (hδ : δ ≠ 0) (ℓ d : ℝ) :
    struweShape δ (exp (4 / d ^ 2)) (ℓ + d * exp (4 / d ^ 2) * δ) δ =
      ℓ + δ * struweLineOffset d := by
  rw [struweShape_apply_self hδ, struweLineOffset_def]
  ring

/-- For `0 < d ≤ 1 / 2` the offset is at least `d K / 4`, by
`SymplecticGeometry.struweShape_one_one_zero_exp_le`. -/
theorem mul_exp_div_four_le_struweLineOffset (hd : 0 < d) (hd₂ : d ≤ 1 / 2) :
    d * exp (4 / d ^ 2) / 4 ≤ struweLineOffset d := by
  rw [struweLineOffset_def]
  linarith [struweShape_one_one_zero_exp_le hd hd₂]

/-- For `0 < d ≤ 1 / 2` the offset is nonnegative. -/
theorem struweLineOffset_nonneg (hd : 0 < d) (hd₂ : d ≤ 1 / 2) : 0 ≤ struweLineOffset d :=
  le_trans (by positivity) (mul_exp_div_four_le_struweLineOffset hd hd₂)

/-- For `0 < d` the offset is at most `d (K + 1) / 2`, by
`SymplecticGeometry.mul_exp_sub_one_div_two_le_struweShape_one_one_zero_exp`. -/
theorem struweLineOffset_le_mul_exp_add_one_div_two (hd : 0 < d) :
    struweLineOffset d ≤ d * (exp (4 / d ^ 2) + 1) / 2 := by
  rw [struweLineOffset_def]
  linarith [mul_exp_sub_one_div_two_le_struweShape_one_one_zero_exp hd]

/-- The offset is smooth away from `d = 0`. -/
theorem contDiffAt_struweLineOffset (hd : d ≠ 0) : ContDiffAt ℝ ∞ struweLineOffset d := by
  have hK : ContDiffAt ℝ ∞ (fun d : ℝ ↦ exp (4 / d ^ 2)) d := by
    fun_prop (disch := exact pow_ne_zero 2 hd)
  have hP : ContDiffAt ℝ ∞ (struweShape 1 1 0) (exp (4 / d ^ 2)) :=
    (contDiffOn_struweShape one_pos le_rfl 0).contDiffAt
      (Ioi_mem_nhds (one_lt_exp_iff.2 (by positivity)))
  rw [show struweLineOffset = fun d ↦ d * exp (4 / d ^ 2) - struweShape 1 1 0 (exp (4 / d ^ 2))
    from funext struweLineOffset_def]
  exact (contDiffAt_id.mul hK).sub (hP.comp d hK)

/-! ### The profile -/

/-- **The profile is smooth**: for all `δ` and `H`, the curve `R ↦ δ * A ((R - H) / δ)`,
`A = SymplecticGeometry.axisStruweLeaf`, is smooth. -/
theorem contDiff_mul_axisStruweLeaf_sub_div (δ H : ℝ) :
    ContDiff ℝ ∞ fun R ↦ δ * axisStruweLeaf ((R - H) / δ) :=
  contDiff_const.mul (contDiff_axisStruweLeaf.comp ((contDiff_id.sub contDiff_const).div_const δ))

/-- **The slope of the profile is nonnegative**: for all `δ`, `H` and `R`, the curve
`R ↦ δ * A ((R - H) / δ)`, `A = SymplecticGeometry.axisStruweLeaf`, has a nonnegative slope at
`R`; for `δ ≠ 0` it is that of `A` at `(R - H) / δ`. -/
theorem deriv_mul_axisStruweLeaf_sub_div_nonneg (δ H R : ℝ) :
    0 ≤ deriv (fun R ↦ δ * axisStruweLeaf ((R - H) / δ)) R := by
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp
  · exact deriv_const_mul_comp_sub_div_const hδ _ H R ▸ deriv_axisStruweLeaf_nonneg _

/-! ### The bent leaf -/

/-- **The bent leaf past the Struwe stretch**, a radius as a function of the height `R`. Write
`K = exp (4 / d²)`, `A = SymplecticGeometry.axisStruweLeaf` and `H = ℓ + δ * struweLineOffset d`,
the value at `δ` of Struwe's shape with value `ℓ + d K δ` at `K δ`. Up to `H + δ / 2` the leaf is
`δ * A ((R - H) / δ)`: the cylinder `r = κ₀ δ`, its turn, and that Struwe shape read over the
height. Beyond, it is the smoothed minimum of width `K δ / 10` of the same and of the line
`R = ℓ + d r` read over the height, `(R - ℓ) / d`. For `0 < δ` and `0 < d ≤ 1 / 2` the two
formulas agree on `[H, H + δ]` (`SymplecticGeometry.bendLeaf_eqOn_axisStruweLeaf`,
`SymplecticGeometry.bendLeaf_eqOn_smoothedMin`). -/
noncomputable def bendLeaf (δ ℓ d R : ℝ) : ℝ :=
  if R ≤ ℓ + δ * struweLineOffset d + δ / 2 then
    δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ)
  else
    smoothedMin (exp (4 / d ^ 2) * δ / 10)
      (δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ)) ((R - ℓ) / d)

/-- The definition of `SymplecticGeometry.bendLeaf`. -/
theorem bendLeaf_def (δ ℓ d R : ℝ) :
    bendLeaf δ ℓ d R =
      if R ≤ ℓ + δ * struweLineOffset d + δ / 2 then
        δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ)
      else
        smoothedMin (exp (4 / d ^ 2) * δ / 10)
          (δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ)) ((R - ℓ) / d) :=
  (rfl)

/-- **The two descriptions of the bent leaf agree on `[H, H + δ]`**, with
`H = ℓ + δ * struweLineOffset d`, `0 < δ` and `0 < d ≤ 1 / 2`: there the line `(R - ℓ) / d` lies
at least `K δ / 10` to the right of the profile `δ * A ((R - H) / δ)`, so their smoothed minimum
of width `K δ / 10` is the profile. Indeed the profile is at most `2 δ` there, as
`A 1 ≤ exp (1 / 4)`, while the line is at least `(H - ℓ) / d ≥ K δ / 4`, and `K ≥ 17`. -/
theorem smoothedMin_axisStruweLeaf_eq_left_of_mem_Icc (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2)
    {ℓ R : ℝ} (hR : R ∈ Icc (ℓ + δ * struweLineOffset d) (ℓ + δ * struweLineOffset d + δ)) :
    smoothedMin (exp (4 / d ^ 2) * δ / 10)
        (δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ)) ((R - ℓ) / d) =
      δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ) := by
  set K := exp (4 / d ^ 2)
  set v := (R - (ℓ + δ * struweLineOffset d)) / δ
  have hΨ := mul_exp_div_four_le_struweLineOffset hd hd₂
  have hK : 17 ≤ K := by
    have := (four_div_sq_le_and_quadratic_le_exp hd hd₂).2
    norm_num at this
    linarith
  have hv : v ≤ 1 := by
    rw [div_le_one hδ]
    linarith [hR.2]
  have hA := axisStruweLeaf_le_two hv
  refine smoothedMin_eq_left (by positivity) ?_
  rw [le_div_iff₀ hd]
  nlinarith [mul_le_mul_of_nonneg_left hA (mul_nonneg hδ.le hd.le),
    mul_le_mul_of_nonneg_left hΨ hδ.le, mul_nonneg (mul_nonneg hδ.le hd.le) (sub_nonneg.2 hK),
    hR.1]

/-- **The bent leaf up to `H + δ`** is the profile `δ * A ((R - H) / δ)`, with
`H = ℓ + δ * struweLineOffset d`. -/
theorem bendLeaf_eqOn_axisStruweLeaf (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2) (ℓ : ℝ) :
    EqOn (bendLeaf δ ℓ d)
      (fun R ↦ δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ))
      (Iic (ℓ + δ * struweLineOffset d + δ)) := fun R hR ↦ by
  rw [bendLeaf_def]
  split_ifs with h
  · rfl
  · exact smoothedMin_axisStruweLeaf_eq_left_of_mem_Icc hδ hd hd₂
      ⟨by linarith [not_le.1 h], hR⟩

/-- **The bent leaf from `H` on** is the smoothed minimum of width `K δ / 10` of the profile
`δ * A ((R - H) / δ)` and of the line `(R - ℓ) / d`, with `K = exp (4 / d²)` and
`H = ℓ + δ * struweLineOffset d`. -/
theorem bendLeaf_eqOn_smoothedMin (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2) (ℓ : ℝ) :
    EqOn (bendLeaf δ ℓ d)
      (fun R ↦ smoothedMin (exp (4 / d ^ 2) * δ / 10)
        (δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ)) ((R - ℓ) / d))
      (Ici (ℓ + δ * struweLineOffset d)) := fun R hR ↦ by
  rw [bendLeaf_def]
  split_ifs with h
  · exact (smoothedMin_axisStruweLeaf_eq_left_of_mem_Icc hδ hd hd₂ ⟨hR, by linarith⟩).symm
  · rfl

/-- **The bent leaf near a height below `H + δ`** agrees with the profile
`δ * A ((R - H) / δ)`, with `H = ℓ + δ * struweLineOffset d`, `0 < δ` and `0 < d ≤ 1 / 2`. -/
theorem bendLeaf_eventuallyEq_axisStruweLeaf (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2)
    {ℓ R : ℝ} (hR : R < ℓ + δ * struweLineOffset d + δ) :
    bendLeaf δ ℓ d =ᶠ[𝓝 R]
      fun R ↦ δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ) :=
  (bendLeaf_eqOn_axisStruweLeaf hδ hd hd₂ ℓ).eventuallyEq_of_mem (Iic_mem_nhds hR)

/-- **The bent leaf near a height past `H`** agrees with the smoothed minimum of width
`K δ / 10` of the profile `δ * A ((R - H) / δ)` and of the line `(R - ℓ) / d`, with
`K = exp (4 / d²)`, `H = ℓ + δ * struweLineOffset d`, `0 < δ` and `0 < d ≤ 1 / 2`. -/
theorem bendLeaf_eventuallyEq_smoothedMin (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2)
    {ℓ R : ℝ} (hR : ℓ + δ * struweLineOffset d < R) :
    bendLeaf δ ℓ d =ᶠ[𝓝 R] fun R ↦ smoothedMin (exp (4 / d ^ 2) * δ / 10)
      (δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ)) ((R - ℓ) / d) :=
  (bendLeaf_eqOn_smoothedMin hδ hd hd₂ ℓ).eventuallyEq_of_mem (Ici_mem_nhds hR)

/-- **The cylinder of the bent leaf.** Up to `H - 2 δ / 9`, with `H = ℓ + δ * struweLineOffset d`,
the bent leaf is the cylinder `r = κ₀ δ`, `κ₀ = SymplecticGeometry.axisTurnRadius`. -/
theorem bendLeaf_eqOn_Iic (hδ : 0 < δ) (ℓ d : ℝ) :
    EqOn (bendLeaf δ ℓ d) (fun _ ↦ axisTurnRadius * δ)
      (Iic (ℓ + δ * struweLineOffset d - 2 * δ / 9)) := fun R hR ↦ by
  have hR' : R ≤ ℓ + δ * struweLineOffset d - 2 * δ / 9 := hR
  have hv : (R - (ℓ + δ * struweLineOffset d)) / δ ∈ Iic (-2 / 9) := by
    rw [mem_Iic, div_le_iff₀ hδ]
    linarith
  rw [bendLeaf_def, ite_eq_left (by linarith), axisStruweLeaf_eqOn_Iic hv, mul_comm]

/-- **The bent leaf is smooth in its four variables** at every `(δ, ℓ, d, R)` with `0 < δ` and
`0 < d < 1 / 2`: below `H + δ` it is the smooth profile `δ * A ((R - H) / δ)`, above `H` its
smoothed minimum with the line, of the positive width `K δ / 10`, and `H`, `K` move smoothly
with `(δ, ℓ, d)`. -/
theorem contDiffAt_bendLeaf (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d < 1 / 2) (ℓ R : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ ↦ bendLeaf p.1 p.2.1 p.2.2.1 p.2.2.2) (δ, ℓ, d, R) := by
  set p : ℝ × ℝ × ℝ × ℝ := (δ, ℓ, d, R)
  have hδ' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.1) p := contDiffAt_fst
  have hℓ' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1) p := contDiff_snd.fst.contDiffAt
  have hd' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.1) p :=
    contDiff_snd.snd.fst.contDiffAt
  have hR' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.2.2) p :=
    contDiff_snd.snd.snd.contDiffAt
  -- The height `H` at which the turn of the profile is placed.
  have hΨ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ ↦ struweLineOffset q.2.2.1) p :=
    ContDiffAt.comp (g := struweLineOffset) p (contDiffAt_struweLineOffset hd.ne') hd'
  have hH : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ q.2.1 + q.1 * struweLineOffset q.2.2.1) p :=
    hℓ'.add (hδ'.mul hΨ)
  have h₁ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ ↦
      q.1 * axisStruweLeaf ((q.2.2.2 - (q.2.1 + q.1 * struweLineOffset q.2.2.1)) / q.1)) p :=
    hδ'.mul (contDiff_axisStruweLeaf.contDiffAt.comp p ((hR'.sub hH).div hδ' hδ.ne'))
  have h₂ : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ × ℝ ↦
      smoothedMin (exp (4 / q.2.2.1 ^ 2) * q.1 / 10)
        (q.1 * axisStruweLeaf ((q.2.2.2 - (q.2.1 + q.1 * struweLineOffset q.2.2.1)) / q.1))
        ((q.2.2.2 - q.2.1) / q.2.2.1)) p :=
    contDiffAt_smoothedMin
      (((contDiffAt_const.div (hd'.pow 2) (pow_ne_zero 2 hd.ne')).exp.mul hδ').div_const 10)
      (by positivity) h₁ ((hR'.sub hℓ').div hd' hd.ne')
  have hU : Ioi 0 ×ˢ univ ×ˢ Ioo 0 (1 / 2) ×ˢ univ ∈ 𝓝 p :=
    (isOpen_Ioi.prod (isOpen_univ.prod (isOpen_Ioo.prod isOpen_univ))).mem_nhds
      ⟨hδ, trivial, ⟨hd, hd₂⟩, trivial⟩
  rcases lt_or_ge R (ℓ + δ * struweLineOffset d + δ) with h | h
  · refine h₁.congr_of_eventuallyEq ?_
    filter_upwards [hU, hR'.continuousAt.eventually_lt (hH.add hδ').continuousAt h]
      with q hq₀ hq
    obtain ⟨hq₁, -, hq₃, -⟩ := hq₀
    exact bendLeaf_eqOn_axisStruweLeaf hq₁ hq₃.1 hq₃.2.le q.2.1 hq.le
  · refine h₂.congr_of_eventuallyEq ?_
    filter_upwards [hU, hH.continuousAt.eventually_lt hR'.continuousAt (by linarith)]
      with q hq₀ hq
    obtain ⟨hq₁, -, hq₃, -⟩ := hq₀
    exact bendLeaf_eqOn_smoothedMin hq₁ hq₃.1 hq₃.2.le q.2.1 hq.le

/-- **The bent leaf is smooth in `(δ, ℓ, d, R)`** on `δ > 0`, `0 < d < 1 / 2`. -/
theorem contDiffOn_bendLeaf :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ × ℝ × ℝ ↦ bendLeaf p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Ioi 0 ×ˢ univ ×ˢ Ioo 0 (1 / 2) ×ˢ univ) := by
  rintro ⟨δ, ℓ, d, R⟩ ⟨hδ, -, hd, -⟩
  exact (contDiffAt_bendLeaf hδ hd.1 hd.2 ℓ R).contDiffWithinAt

/-- **The bent leaf is smooth in the height** for `δ > 0` and `0 < d ≤ 1 / 2`: the two
descriptions are smooth and agree on `(H, H + δ)`. -/
theorem contDiff_bendLeaf (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2) (ℓ : ℝ) :
    ContDiff ℝ ∞ (bendLeaf δ ℓ d) := by
  set H := ℓ + δ * struweLineOffset d
  have h₁ := contDiff_mul_axisStruweLeaf_sub_div δ H
  have h₂ : ContDiff ℝ ∞ fun R ↦ smoothedMin (exp (4 / d ^ 2) * δ / 10)
      (δ * axisStruweLeaf ((R - H) / δ)) ((R - ℓ) / d) :=
    h₁.smoothedMin ((contDiff_id.sub contDiff_const).div_const d) _
  rw [show bendLeaf δ ℓ d = fun R ↦ if R ≤ H + δ / 2 then δ * axisStruweLeaf ((R - H) / δ) else
    smoothedMin (exp (4 / d ^ 2) * δ / 10) (δ * axisStruweLeaf ((R - H) / δ)) ((R - ℓ) / d)
    from funext (bendLeaf_def δ ℓ d)]
  refine contDiff_ite_le_of_eqOn (a := H) (b := H + δ) (fun x _ ↦ h₁.contDiffAt)
    (fun x _ ↦ h₂.contDiffAt) (fun R hR ↦ ?_) ⟨by linarith, by linarith⟩
  exact (bendLeaf_eqOn_smoothedMin hδ hd hd₂ ℓ (le_of_lt hR.1)).symm.trans
    (bendLeaf_eqOn_axisStruweLeaf hδ hd hd₂ ℓ (le_of_lt hR.2))


/-! ### The line, the slope and the lower bound -/

/-- **Struwe's shape through the line at `K δ`, from `δ` on**, with `K = exp (4 / d²)`: for
`0 < δ ≤ r` it is `ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ))`, the height of the
foot of the Struwe piece plus `δ` times the shape of width `1` vanishing at `1`. -/
theorem struweShape_exp_eq_add_mul (hδ : 0 < δ) (ℓ d : ℝ) {r : ℝ} (hr : δ ≤ r) :
    struweShape δ (exp (4 / d ^ 2)) (ℓ + d * exp (4 / d ^ 2) * δ) r =
      ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ)) := by
  rw [struweShape_eq_struweShape_apply_mul hδ (one_le_exp (by positivity)) le_rfl _ hr, one_mul,
    struweShape_exp_apply_self hδ.ne', struweShape_eq_mul_struweShape_one hδ.ne']
  beta_reduce
  rw [struweShape_eq_add_struweShape_zero 1 1 ((ℓ + δ * struweLineOffset d) / δ)]
  field_simp
  ring

/-- **The Struwe piece of the profile, read back over `r`.** For `0 < δ`, `K = exp (4 / d²)`,
`H = ℓ + δ * struweLineOffset d` and a height `R` with `(R - H) / δ ≥ 1 / 10`, Struwe's shape
with value `ℓ + d K δ` at `K δ` takes the value `R` at the radius `δ * A ((R - H) / δ)` of the
profile, `A = SymplecticGeometry.axisStruweLeaf`. -/
theorem struweShape_exp_mul_axisStruweLeaf (hδ : 0 < δ) {ℓ R : ℝ}
    (hv : 1 / 10 ≤ (R - (ℓ + δ * struweLineOffset d)) / δ) :
    struweShape δ (exp (4 / d ^ 2)) (ℓ + d * exp (4 / d ^ 2) * δ)
      (δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ)) = R := by
  set v := (R - (ℓ + δ * struweLineOffset d)) / δ with hv_def
  have hA := one_lt_axisStruweLeaf hv
  rw [struweShape_exp_eq_add_mul hδ ℓ d (by nlinarith), mul_div_cancel_left₀ _ hδ.ne',
    struweShape_axisStruweLeaf hv, hv_def]
  field_simp
  ring

/-- **The profile inverts the Struwe piece.** For `0 < δ < r` with
`1 / 10 ≤ struweShape 1 1 0 (r / δ)`, `K = exp (4 / d²)` and `H = ℓ + δ * struweLineOffset d`,
the profile `δ * A ((R - H) / δ)`, `A = SymplecticGeometry.axisStruweLeaf`, takes the value `r`
at the height `R` that Struwe's shape with value `ℓ + d K δ` at `K δ` has at `r`. This is the
converse of `SymplecticGeometry.struweShape_exp_mul_axisStruweLeaf`. -/
theorem mul_axisStruweLeaf_struweShape_exp (hδ : 0 < δ) (ℓ d : ℝ) {r : ℝ} (hr : δ < r)
    (hP : 1 / 10 ≤ struweShape 1 1 0 (r / δ)) :
    δ * axisStruweLeaf ((struweShape δ (exp (4 / d ^ 2)) (ℓ + d * exp (4 / d ^ 2) * δ) r -
      (ℓ + δ * struweLineOffset d)) / δ) = r := by
  rw [struweShape_exp_eq_add_mul hδ ℓ d hr.le,
    show ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ)) -
      (ℓ + δ * struweLineOffset d) = δ * struweShape 1 1 0 (r / δ) by ring,
    mul_div_cancel_left₀ _ hδ.ne', axisStruweLeaf_struweShape ((one_lt_div hδ).2 hr) hP,
    mul_div_cancel₀ _ hδ.ne']

/-- **The profile inverts the Struwe piece near `r`.** For `0 < δ < r` with
`1 / 10 < struweShape 1 1 0 (r / δ)`, the identity of
`SymplecticGeometry.mul_axisStruweLeaf_struweShape_exp` holds at every point near `r`. -/
theorem eventually_mul_axisStruweLeaf_struweShape_exp (hδ : 0 < δ) (ℓ d : ℝ) {r : ℝ}
    (hr : δ < r) (hP : 1 / 10 < struweShape 1 1 0 (r / δ)) :
    ∀ᶠ r' in 𝓝 r, δ * axisStruweLeaf ((struweShape δ (exp (4 / d ^ 2))
      (ℓ + d * exp (4 / d ^ 2) * δ) r' - (ℓ + δ * struweLineOffset d)) / δ) = r' := by
  have hc : ContinuousAt (fun r' ↦ struweShape 1 1 0 (r' / δ)) r :=
    ((contDiffOn_struweShape (n := 0) one_pos le_rfl 0).continuousOn.continuousAt
      (Ioi_mem_nhds ((one_lt_div hδ).2 hr))).comp (f := fun r' ↦ r' / δ) (by fun_prop)
  filter_upwards [Ioi_mem_nhds hr, hc.eventually (lt_mem_nhds hP)] with r' hr' hP'
  exact mul_axisStruweLeaf_struweShape_exp hδ ℓ d hr' hP'.le

/-- **The line of the bent leaf.** For `0 < δ` and `0 < d`, the bent leaf is the line
`(R - ℓ) / d` at every height `R` where the profile `δ * A ((R - H) / δ)` of
`SymplecticGeometry.bendLeaf` is at least `2 K δ`, with `K = exp (4 / d²)` and
`H = ℓ + δ * struweLineOffset d`: there the line lies at least `K δ / 2` to the left of the
Struwe piece (`SymplecticGeometry.struweShape_sub_div_add_le_of_le`), more than the width
`K δ / 10` of the smoothed minimum. -/
theorem bendLeaf_eq_of_le (hδ : 0 < δ) (hd : 0 < d) {ℓ R : ℝ}
    (hR : 2 * exp (4 / d ^ 2) * δ ≤
      δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ)) :
    bendLeaf δ ℓ d R = (R - ℓ) / d := by
  set K := exp (4 / d ^ 2)
  set H := ℓ + δ * struweLineOffset d
  set v := (R - H) / δ with hv_def
  have hK : 1 < K := one_lt_exp_iff.2 (by positivity)
  have hAv : 2 * K ≤ axisStruweLeaf v := by
    rw [← mul_le_mul_iff_of_pos_right hδ]
    linarith
  -- The profile is at most `2` up to `v = 1`, so `v > 1`.
  have hv : 1 < v := by
    by_contra! h
    linarith [axisStruweLeaf_le_two h]
  have hRv : R = H + δ * v := by
    rw [hv_def]
    field_simp
    ring
  have hRH : ¬R ≤ H + δ / 2 := by
    rw [not_le, hRv]
    nlinarith
  -- At the height `R`, the Struwe piece is at the radius `δ * A v`.
  have hS := struweShape_exp_mul_axisStruweLeaf (d := d) (ℓ := ℓ) hδ (show 1 / 10 ≤ v by linarith)
  have h := struweShape_sub_div_add_le_of_le hd hδ le_rfl ℓ hR
  rw [hS] at h
  rw [bendLeaf_def, ite_eq_right hRH]
  exact smoothedMin_eq_right (by positivity) (by nlinarith [exp_pos (4 / d ^ 2)])

/-- **The bent leaf near a height on its line.** For `0 < δ` and `0 < d`, the bent leaf agrees
with the line `(R - ℓ) / d` near every height `R` where the profile `δ * A ((R - H) / δ)` is more
than `2 K δ`, with `K = exp (4 / d²)` and `H = ℓ + δ * struweLineOffset d`. -/
theorem bendLeaf_eventuallyEq_of_lt (hδ : 0 < δ) (hd : 0 < d) {ℓ R : ℝ}
    (hR : 2 * exp (4 / d ^ 2) * δ <
      δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ)) :
    bendLeaf δ ℓ d =ᶠ[𝓝 R] fun R ↦ (R - ℓ) / d := by
  filter_upwards [(contDiff_mul_axisStruweLeaf_sub_div δ _).continuous.continuousAt.eventually
    (lt_mem_nhds hR)] with R' h
  exact bendLeaf_eq_of_le hδ hd h.le

/-- **The line of the bent leaf, by height.** For `0 < δ` and `0 < d`, the bent leaf is the line
`(R - ℓ) / d` from the height `ℓ + 2 d K δ` on, `K = exp (4 / d²)`: there the Struwe piece is
past the radius `2 K δ`, as Struwe's shape at `2 K δ` lies at least `K δ d / 2` below the line
(`SymplecticGeometry.struweShape_add_le_linear_of_le`), so
`SymplecticGeometry.bendLeaf_eq_of_le` applies. -/
theorem bendLeaf_eqOn_Ici (hδ : 0 < δ) (hd : 0 < d) (ℓ : ℝ) :
    EqOn (bendLeaf δ ℓ d) (fun R ↦ (R - ℓ) / d) (Ici (ℓ + 2 * d * exp (4 / d ^ 2) * δ)) := by
  intro R hR
  rw [mem_Ici] at hR
  have hK : 1 + 4 / d ^ 2 ≤ exp (4 / d ^ 2) := by linarith [add_one_le_exp (4 / d ^ 2)]
  have hdK : 4 ≤ d * exp (4 / d ^ 2) := by
    have h : d * (1 + 4 / d ^ 2) - 4 = (d - 2) ^ 2 / d := by
      field_simp
      ring
    have h' : 0 ≤ (d - 2) ^ 2 / d := by positivity
    nlinarith
  have hΨ := struweLineOffset_le_mul_exp_add_one_div_two hd
  -- The height `R` lies at least `d K δ` above the foot `H` of the Struwe piece.
  have hv : 1 / 10 ≤ (R - (ℓ + δ * struweLineOffset d)) / δ := by
    have h₁ : 1 ≤ exp (4 / d ^ 2) := one_le_exp (by positivity)
    rw [le_div_iff₀ hδ]
    nlinarith [mul_le_mul_of_nonneg_left hΨ hδ.le, mul_le_mul_of_nonneg_left hdK hδ.le,
      mul_le_mul_of_nonneg_left h₁ (mul_nonneg hδ.le hd.le)]
  refine bendLeaf_eq_of_le hδ hd ?_
  by_contra! h
  have hA := one_lt_axisStruweLeaf hv
  have hlt := strictMonoOn_struweShape (K := exp (4 / d ^ 2)) hδ (one_le_exp (by positivity))
    (ℓ + d * exp (4 / d ^ 2) * δ) (mem_Ici.2 (by nlinarith)) (mem_Ici.2 (by nlinarith)) h
  rw [struweShape_exp_mul_axisStruweLeaf hδ hv] at hlt
  have hline := struweShape_add_le_linear_of_le hd hδ le_rfl ℓ le_rfl
  nlinarith [mul_pos (mul_pos (exp_pos (4 / d ^ 2)) hδ) hd]

/-- From `exp (1 / 9) - 1 / 12` on, Struwe's shape of width `1` vanishing at `1` exceeds
`1 / 10`, as it is at least `2 √(log x)` (`SymplecticGeometry.two_mul_sqrt_log_le_struweShape`)
and `log x ≥ 1 - 1 / x ≥ 1 / 37` there. -/
theorem one_div_ten_lt_struweShape_one_one_zero {x : ℝ} (hx : exp (1 / 9) - 1 / 12 ≤ x) :
    1 / 10 < struweShape 1 1 0 x := by
  have hx₁ : 1 + 1 / 36 ≤ x := by linarith [add_one_le_exp (1 / 9 : ℝ)]
  have hlog : 1 / 37 ≤ log x := by
    refine le_trans ?_ (one_sub_inv_le_log_of_pos (by linarith))
    rw [show (1 : ℝ) / 37 = 1 - (37 / 36)⁻¹ by norm_num]
    gcongr
    linarith
  have hs : 1 / 19 ≤ √(log x) := by
    rw [le_sqrt (by norm_num) (by linarith)]
    linarith
  linarith [two_mul_sqrt_log_le_struweShape (by linarith : (1 : ℝ) ≤ x)]

/-- At `exp (1 / 9)`, Struwe's shape of width `1` vanishing at `1` is at least `2 / 3`, as it is
at least `2 √(log x)` (`SymplecticGeometry.two_mul_sqrt_log_le_struweShape`). -/
theorem two_div_three_le_struweShape_one_one_zero_exp_one_div_nine :
    2 / 3 ≤ struweShape 1 1 0 (exp (1 / 9)) := by
  have h := two_mul_sqrt_log_le_struweShape (one_le_exp (by norm_num : (0 : ℝ) ≤ 1 / 9))
  rw [log_exp, (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).2 (by norm_num)]
    at h
  linarith

/-- Struwe's shape of width `1` vanishing at `1` rises by at least `1 / 4` from
`exp (1 / 9) - 1 / 12` to `exp (1 / 9)`: it is concave, with slope `1 / √(log x) = 3` at
`exp (1 / 9)`. -/
theorem one_div_four_le_struweShape_one_one_zero_exp_one_div_nine_sub :
    1 / 4 ≤ struweShape 1 1 0 (exp (1 / 9)) - struweShape 1 1 0 (exp (1 / 9) - 1 / 12) := by
  have he : 1 + 1 / 9 ≤ exp (1 / 9) := by linarith [add_one_le_exp (1 / 9 : ℝ)]
  have ha : (1 : ℝ) < exp (1 / 9) - 1 / 12 := by linarith
  have hlt : exp (1 / 9) - 1 / 12 < exp (1 / 9) := by linarith
  have h := le_struweShape_sub_struweShape one_pos le_rfl 0 ha.le hlt.le
  rw [div_one, log_exp,
    (sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0 : ℝ) < 1 / 3)).2 (by norm_num)] at h
  norm_num at h ⊢
  linarith

/-- **The Struwe piece of the bent leaf over the height.** For `0 < δ` and `0 < d ≤ 1 / 2`,
write `K = exp (4 / d²)` and `v = (R - ℓ) / δ - struweLineOffset d`. At a height `R` with
`1 / 10 ≤ v` and `δ * struweOverR v ≤ K δ / 2`, the bent leaf is `δ * struweOverR v`: up to
`H + δ` it is the profile, and beyond, the line lies at least `K δ / 5` to the right of the
Struwe piece (`SymplecticGeometry.add_le_struweShape_sub_div_of_mem_Icc`), more than the width
`K δ / 10` of the smoothed minimum. -/
theorem bendLeaf_eq_mul_struweOverR (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2) {ℓ R : ℝ}
    (hv : 1 / 10 ≤ (R - ℓ) / δ - struweLineOffset d)
    (hR : δ * struweOverR ((R - ℓ) / δ - struweLineOffset d) ≤ exp (4 / d ^ 2) * δ / 2) :
    bendLeaf δ ℓ d R = δ * struweOverR ((R - ℓ) / δ - struweLineOffset d) := by
  rw [div_sub' hδ.ne', sub_sub] at hv hR ⊢
  have hA := axisStruweLeaf_eqOn_struweOverR (mem_Ici.2 hv)
  rcases le_total R (ℓ + δ * struweLineOffset d + δ) with h | h
  · rw [bendLeaf_eqOn_axisStruweLeaf hδ hd hd₂ ℓ (mem_Iic.2 h)]
    beta_reduce
    rw [hA]
  rw [bendLeaf_eqOn_smoothedMin hδ hd hd₂ ℓ (mem_Ici.2 (by linarith))]
  beta_reduce
  rw [hA]
  refine smoothedMin_eq_left (by positivity) ?_
  have h₁ := struweShape_exp_mul_axisStruweLeaf (d := d) hδ hv
  rw [hA] at h₁
  have hr : δ ≤ δ * struweOverR ((R - (ℓ + δ * struweLineOffset d)) / δ) :=
    le_mul_of_one_le_right hδ.le (one_lt_struweOverR (by linarith)).le
  have hgap := add_le_struweShape_sub_div_of_mem_Icc hd hd₂ hδ ℓ ⟨hr, hR⟩
  rw [h₁] at hgap
  linarith [mul_pos (exp_pos (4 / d ^ 2)) hδ]

/-- **The Struwe piece of the bent leaf near a height.** Under the hypotheses of
`SymplecticGeometry.bendLeaf_eq_mul_struweOverR` with strict inequalities, the bent leaf agrees
with `R ↦ δ * struweOverR ((R - ℓ) / δ - struweLineOffset d)` near `R`. -/
theorem bendLeaf_eventuallyEq_mul_struweOverR (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2)
    {ℓ R : ℝ} (hv : 1 / 10 < (R - ℓ) / δ - struweLineOffset d)
    (hR : δ * struweOverR ((R - ℓ) / δ - struweLineOffset d) < exp (4 / d ^ 2) * δ / 2) :
    bendLeaf δ ℓ d =ᶠ[𝓝 R] fun R ↦ δ * struweOverR ((R - ℓ) / δ - struweLineOffset d) := by
  have hg : Continuous fun R : ℝ ↦ (R - ℓ) / δ - struweLineOffset d := by fun_prop
  have hc : ContinuousAt (fun R ↦ δ * struweOverR ((R - ℓ) / δ - struweLineOffset d)) R :=
    continuousAt_const.mul ((contDiffAt_struweOverR (by linarith)).continuousAt.comp
      hg.continuousAt)
  filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hv), hc.eventually (gt_mem_nhds hR)]
    with R' h₁ h₂
  exact bendLeaf_eq_mul_struweOverR hδ hd hd₂ h₁.le h₂.le

/-- **The slope of the Struwe piece of the bent leaf.** Under the hypotheses of
`SymplecticGeometry.bendLeaf_eventuallyEq_mul_struweOverR`, the slope of the bent leaf `ρ` at
`R` is `√(log (ρ R / δ))`. -/
theorem deriv_bendLeaf_eq_sqrt_log_div (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2) {ℓ R : ℝ}
    (hv : 1 / 10 < (R - ℓ) / δ - struweLineOffset d)
    (hR : δ * struweOverR ((R - ℓ) / δ - struweLineOffset d) < exp (4 / d ^ 2) * δ / 2) :
    deriv (bendLeaf δ ℓ d) R = √(log (bendLeaf δ ℓ d R / δ)) := by
  have he := bendLeaf_eventuallyEq_mul_struweOverR hδ hd hd₂ hv hR
  rw [he.deriv_eq, he.eq_of_nhds]
  rw [div_sub' hδ.ne', sub_sub] at hv
  simp_rw [div_sub' hδ.ne', sub_sub]
  rw [deriv_const_mul_comp_sub_div_const hδ.ne', deriv_struweOverR (by linarith),
    mul_div_cancel_left₀ _ hδ.ne']

/-- **Struwe's equation for the bent leaf.** Under the hypotheses of
`SymplecticGeometry.bendLeaf_eventuallyEq_mul_struweOverR`, the bent leaf `ρ` satisfies
`ρ * ρ'' = 1 / 2` at `R`. -/
theorem bendLeaf_mul_iteratedDeriv_two_bendLeaf (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2)
    {ℓ R : ℝ} (hv : 1 / 10 < (R - ℓ) / δ - struweLineOffset d)
    (hR : δ * struweOverR ((R - ℓ) / δ - struweLineOffset d) < exp (4 / d ^ 2) * δ / 2) :
    bendLeaf δ ℓ d R * iteratedDeriv 2 (bendLeaf δ ℓ d) R = 1 / 2 := by
  have he := bendLeaf_eventuallyEq_mul_struweOverR hδ hd hd₂ hv hR
  rw [he.iteratedDeriv_eq, he.eq_of_nhds]
  rw [div_sub' hδ.ne', sub_sub] at hv
  simp_rw [div_sub' hδ.ne', sub_sub]
  rw [iteratedDeriv_two_const_mul_comp_sub_div_const δ, iteratedDeriv_two_struweOverR
    (by linarith)]
  have hs := (zero_lt_one.trans (one_lt_struweOverR (lt_trans (by norm_num) hv))).ne'
  field_simp

/-- **The Struwe piece at a radius.** For `0 < δ` and a radius `r ≥ exp (1 / 9) δ - δ / 12`, at
the height `R = ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ))` the argument
`v = (R - ℓ) / δ - struweLineOffset d` of `SymplecticGeometry.bendLeaf_eq_mul_struweOverR` is
`struweShape 1 1 0 (r / δ)`, so that `1 / 10 < v`
(`SymplecticGeometry.one_div_ten_lt_struweShape_one_one_zero`) and `δ * struweOverR v = r`. -/
theorem one_div_ten_lt_and_mul_struweOverR_eq (hδ : 0 < δ) (ℓ d : ℝ) {r : ℝ}
    (hr : exp (1 / 9) * δ - δ / 12 ≤ r) :
    1 / 10 < (ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ)) - ℓ) / δ -
        struweLineOffset d ∧
      δ * struweOverR ((ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ)) - ℓ) / δ -
        struweLineOffset d) = r := by
  have hx : exp (1 / 9) - 1 / 12 ≤ r / δ := by
    rw [le_div_iff₀ hδ]
    linarith
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hδ.ne', add_sub_cancel_left,
    struweOverR_struweShape (by linarith [add_one_le_exp (1 / 9 : ℝ)]),
    mul_div_cancel₀ _ hδ.ne']
  exact ⟨one_div_ten_lt_struweShape_one_one_zero hx, rfl⟩

/-- **The Struwe piece from a quarter of the scale below its point of slope `1 / 3`.** For
`0 < δ` and a height `R ≥ Y - δ / 4`, where
`Y = ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (exp (1 / 9)))`, the argument
`v = (R - ℓ) / δ - struweLineOffset d` of
`SymplecticGeometry.bendLeaf_eq_mul_struweOverR` exceeds `1 / 10`, and
`struweOverR v ≥ exp (1 / 9) - 1 / 12`, as `v` is at least
`struweShape 1 1 0 (exp (1 / 9) - 1 / 12)`
(`SymplecticGeometry.one_div_four_le_struweShape_one_one_zero_exp_one_div_nine_sub`). -/
theorem one_div_ten_lt_and_le_struweOverR_of_le (hδ : 0 < δ) {ℓ R : ℝ}
    (hR : ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (exp (1 / 9))) - δ / 4 ≤ R) :
    1 / 10 < (R - ℓ) / δ - struweLineOffset d ∧
      exp (1 / 9) - 1 / 12 ≤ struweOverR ((R - ℓ) / δ - struweLineOffset d) := by
  have hI := one_div_four_le_struweShape_one_one_zero_exp_one_div_nine_sub
  have h10 := one_div_ten_lt_struweShape_one_one_zero (le_refl (exp (1 / 9) - 1 / 12))
  have hv : struweShape 1 1 0 (exp (1 / 9) - 1 / 12) ≤ (R - ℓ) / δ - struweLineOffset d := by
    rw [le_sub_iff_add_le, le_div_iff₀ hδ]
    nlinarith
  have hx : 1 < exp (1 / 9) - 1 / 12 := by linarith [add_one_le_exp (1 / 9 : ℝ)]
  refine ⟨h10.trans_le hv, ?_⟩
  rw [← struweOverR_struweShape hx]
  exact strictMonoOn_struweOverR.monotoneOn (mem_Ioi.2 (by linarith)) (mem_Ioi.2 (by linarith))
    hv

/-- For `0 < δ` and `0 < d ≤ 1 / 2`, the radius `exp (1 / 9) δ` lies in the range
`[exp (1 / 9) δ - δ / 12, K δ / 2)`, `K = exp (4 / d²)`, of
`SymplecticGeometry.bendLeaf_add_mul_struweShape` and
`SymplecticGeometry.deriv_bendLeaf_add_mul_struweShape`. -/
theorem exp_one_div_nine_mul_mem_Ico (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2) :
    exp (1 / 9) * δ ∈ Ico (exp (1 / 9) * δ - δ / 12) (exp (4 / d ^ 2) * δ / 2) := by
  -- `2 exp (1 / 9) ≤ exp 1 * exp (1 / 9) = exp (10 / 9) < K`, as `4 / d² ≥ 16`.
  have h₂ : 2 ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hK : exp 1 * exp (1 / 9) < exp (4 / d ^ 2) := by
    rw [← exp_add, exp_lt_exp, lt_div_iff₀ (by positivity)]
    nlinarith
  have he := exp_pos (1 / 9 : ℝ)
  constructor
  · linarith
  · nlinarith [mul_le_mul_of_nonneg_right h₂ he.le]

/-- **The bent leaf inverts the Struwe piece.** For `0 < δ` and `0 < d ≤ 1 / 2`, on the radii
`r ∈ [exp (1 / 9) δ - δ / 12, K δ / 2]`, `K = exp (4 / d²)`, the bent leaf takes the value `r`
at the height `ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ))` of the Struwe piece
(`SymplecticGeometry.struweShape_exp_eq_add_mul`). -/
theorem bendLeaf_add_mul_struweShape (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2) (ℓ : ℝ)
    {r : ℝ} (hr : r ∈ Icc (exp (1 / 9) * δ - δ / 12) (exp (4 / d ^ 2) * δ / 2)) :
    bendLeaf δ ℓ d (ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ))) = r := by
  obtain ⟨hv, hr'⟩ := one_div_ten_lt_and_mul_struweOverR_eq hδ ℓ d hr.1
  rw [bendLeaf_eq_mul_struweOverR hδ hd hd₂ hv.le (by rw [hr']; exact hr.2), hr']

/-- **The bent leaf near the Struwe piece.** For `0 < δ`, `0 < d ≤ 1 / 2` and a radius
`r ∈ [exp (1 / 9) δ - δ / 12, K δ / 2)`, `K = exp (4 / d²)`, the bent leaf agrees with
`R ↦ δ * struweOverR ((R - ℓ) / δ - struweLineOffset d)` near the height
`ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ))`. -/
theorem bendLeaf_eventuallyEq_mul_struweOverR_of_mem_Ico (hδ : 0 < δ) (hd : 0 < d)
    (hd₂ : d ≤ 1 / 2) (ℓ : ℝ) {r : ℝ}
    (hr : r ∈ Ico (exp (1 / 9) * δ - δ / 12) (exp (4 / d ^ 2) * δ / 2)) :
    bendLeaf δ ℓ d =ᶠ[𝓝 (ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ)))]
      fun R ↦ δ * struweOverR ((R - ℓ) / δ - struweLineOffset d) := by
  obtain ⟨hv, hr'⟩ := one_div_ten_lt_and_mul_struweOverR_eq hδ ℓ d hr.1
  exact bendLeaf_eventuallyEq_mul_struweOverR hδ hd hd₂ hv (by rw [hr']; exact hr.2)

/-- **The slope of the Struwe piece of the bent leaf at a radius.** For `0 < δ`,
`0 < d ≤ 1 / 2` and a radius `r ∈ [exp (1 / 9) δ - δ / 12, K δ / 2)`, `K = exp (4 / d²)`, the
slope of the bent leaf at the height `ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ))`,
where it is `r`, is `√(log (r / δ))`. -/
theorem deriv_bendLeaf_add_mul_struweShape (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2) (ℓ : ℝ)
    {r : ℝ} (hr : r ∈ Ico (exp (1 / 9) * δ - δ / 12) (exp (4 / d ^ 2) * δ / 2)) :
    deriv (bendLeaf δ ℓ d) (ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ))) =
      √(log (r / δ)) := by
  obtain ⟨hv, hr'⟩ := one_div_ten_lt_and_mul_struweOverR_eq hδ ℓ d hr.1
  rw [deriv_bendLeaf_eq_sqrt_log_div hδ hd hd₂ hv (by rw [hr']; exact hr.2),
    bendLeaf_add_mul_struweShape hδ hd hd₂ ℓ (Ico_subset_Icc_self hr)]

/-- **Struwe's equation for the bent leaf at a radius.** Under the hypotheses of
`SymplecticGeometry.deriv_bendLeaf_add_mul_struweShape`, the bent leaf `ρ` satisfies
`ρ * ρ'' = 1 / 2` at the height `ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ))`,
where `ρ = r`. -/
theorem mul_iteratedDeriv_two_bendLeaf_add_mul_struweShape (hδ : 0 < δ) (hd : 0 < d)
    (hd₂ : d ≤ 1 / 2) (ℓ : ℝ) {r : ℝ}
    (hr : r ∈ Ico (exp (1 / 9) * δ - δ / 12) (exp (4 / d ^ 2) * δ / 2)) :
    r * iteratedDeriv 2 (bendLeaf δ ℓ d)
      (ℓ + δ * (struweLineOffset d + struweShape 1 1 0 (r / δ))) = 1 / 2 := by
  obtain ⟨hv, hr'⟩ := one_div_ten_lt_and_mul_struweOverR_eq hδ ℓ d hr.1
  have h := bendLeaf_mul_iteratedDeriv_two_bendLeaf hδ hd hd₂ hv (by rw [hr']; exact hr.2)
  rwa [bendLeaf_add_mul_struweShape hδ hd hd₂ ℓ (Ico_subset_Icc_self hr)] at h

/-- **The slope bound of the profile** of `SymplecticGeometry.bendLeaf`: for `0 < δ`,
`0 < d ≤ 1 / 2`, `K = exp (4 / d²)` and any `H`, the slope of `R ↦ δ * A ((R - H) / δ)`,
`A = SymplecticGeometry.axisStruweLeaf`, is at most `3 / d` wherever the profile is at most
`2 K δ`: on the turn it is at most `0.109`, and on the Struwe piece it is
`√(log (A ((R - H) / δ))) ≤ √(log (2 K))`, with `log (2 K) ≤ 9 / d²`. -/
theorem deriv_mul_axisStruweLeaf_sub_div_le (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2)
    {H R : ℝ} (hR : δ * axisStruweLeaf ((R - H) / δ) ≤ 2 * exp (4 / d ^ 2) * δ) :
    deriv (fun R ↦ δ * axisStruweLeaf ((R - H) / δ)) R ≤ 3 / d := by
  set v := (R - H) / δ
  rw [deriv_const_mul_comp_sub_div_const hδ.ne' _ H R]
  have hd₆ : 6 ≤ 3 / d := by
    rw [le_div_iff₀ hd]
    linarith
  rcases lt_or_ge v (3 / 20) with h | h
  · rw [deriv_axisStruweLeaf_eq_deriv_axisLeaf h]
    linarith [(deriv_axisLeaf_mem_Icc v).2]
  have hAv : axisStruweLeaf v ≤ 2 * exp (4 / d ^ 2) := by
    rw [← mul_le_mul_iff_of_pos_right hδ]
    linarith
  have hlog : log (axisStruweLeaf v) ≤ (3 / d) ^ 2 := by
    have hA0 : 0 < axisStruweLeaf v := by linarith [le_axisStruweLeaf v]
    have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos two_pos]
    have h5 : 1 ≤ 5 / d ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    refine (log_le_log hA0 hAv).trans ?_
    rw [log_mul two_ne_zero (exp_pos _).ne', log_exp, div_pow,
      show (3 : ℝ) ^ 2 / d ^ 2 = 4 / d ^ 2 + 5 / d ^ 2 by ring]
    linarith
  rw [deriv_axisStruweLeaf_of_lt (by linarith), ← axisStruweLeaf_eqOn_struweOverR
    (show v ∈ Ici (1 / 10) from mem_Ici.2 (by linarith))]
  exact (sqrt_le_sqrt hlog).trans (sqrt_sq (by positivity)).le

/-- **The slope of the bent leaf** lies in `[0, 3 / d]` for `0 < δ` and `0 < d ≤ 1 / 2`: on the
cylinder, the turn and the Struwe piece of the profile `δ * A ((R - H) / δ)` the slope is that of
`A`, which is at most `3 / d` where the profile is at most `2 K δ`
(`SymplecticGeometry.deriv_mul_axisStruweLeaf_sub_div_le`); on the line it is `1 / d`; where the
profile is joined to the line it lies between the two
(`SymplecticGeometry.deriv_smoothedMin_nonneg`, `SymplecticGeometry.deriv_smoothedMin_le_max`). -/
theorem deriv_bendLeaf_mem_Icc (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2) (ℓ R : ℝ) :
    deriv (bendLeaf δ ℓ d) R ∈ Icc 0 (3 / d) := by
  set K := exp (4 / d ^ 2)
  set H := ℓ + δ * struweLineOffset d
  set f : ℝ → ℝ := fun R ↦ δ * axisStruweLeaf ((R - H) / δ)
  set g : ℝ → ℝ := fun R ↦ (R - ℓ) / d
  have hfd : Differentiable ℝ f :=
    (contDiff_mul_axisStruweLeaf_sub_div δ H).differentiable (by simp)
  have hgd : Differentiable ℝ g := by fun_prop
  have hd₁ : 1 / d ≤ 3 / d := by gcongr; norm_num
  have hg₀ : ∀ R, deriv g R = 1 / d := fun R ↦ by simp [g]
  have hf₀ : ∀ R, 0 ≤ deriv f R := deriv_mul_axisStruweLeaf_sub_div_nonneg δ H
  rcases lt_or_ge (2 * K * δ) (f R) with hR | hR
  · -- On the line, the slope is `1 / d`.
    have he : bendLeaf δ ℓ d =ᶠ[𝓝 R] g := bendLeaf_eventuallyEq_of_lt hδ hd hR
    rw [he.deriv_eq, hg₀]
    exact ⟨by positivity, hd₁⟩
  rcases lt_or_ge R (H + δ) with h | h
  · -- On the profile, the slope is that of `A`.
    have he : bendLeaf δ ℓ d =ᶠ[𝓝 R] f := bendLeaf_eventuallyEq_axisStruweLeaf hδ hd hd₂ h
    rw [he.deriv_eq]
    exact ⟨hf₀ R, deriv_mul_axisStruweLeaf_sub_div_le hδ hd hd₂ hR⟩
  · -- On the join, the slope lies between those of the profile and of the line.
    have he : bendLeaf δ ℓ d =ᶠ[𝓝 R] fun R ↦ smoothedMin (K * δ / 10) (f R) (g R) :=
      bendLeaf_eventuallyEq_smoothedMin hδ hd hd₂ (by linarith)
    rw [he.deriv_eq]
    exact ⟨deriv_smoothedMin_nonneg (hfd R) (hgd R) (hf₀ R) (by rw [hg₀]; positivity),
      (deriv_smoothedMin_le_max (hfd R) (hgd R)).trans
        (max_le (deriv_mul_axisStruweLeaf_sub_div_le hδ hd hd₂ hR) (hg₀ R ▸ hd₁))⟩

/-- **The bent leaf is monotone** for `0 < δ` and `0 < d ≤ 1 / 2`, as its slope is
nonnegative. -/
theorem monotone_bendLeaf (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2) (ℓ : ℝ) :
    Monotone (bendLeaf δ ℓ d) :=
  monotone_of_deriv_nonneg ((contDiff_bendLeaf hδ hd hd₂ ℓ).differentiable (by simp))
    fun R ↦ (deriv_bendLeaf_mem_Icc hδ hd hd₂ ℓ R).1

/-- **The bent leaf stays outside the cylinder** `r = κ₀ δ`,
`κ₀ = SymplecticGeometry.axisTurnRadius`, for `0 < δ` and `0 < d ≤ 1 / 2`: it is that cylinder
up to `H - 2 δ / 9`, with `H = ℓ + δ * struweLineOffset d`, and monotone. -/
theorem axisTurnRadius_mul_le_bendLeaf (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2) (ℓ R : ℝ) :
    axisTurnRadius * δ ≤ bendLeaf δ ℓ d R := by
  set R₀ := ℓ + δ * struweLineOffset d - 2 * δ / 9
  rcases le_total R R₀ with h | h
  · exact (bendLeaf_eqOn_Iic hδ ℓ d h).ge
  · exact (bendLeaf_eqOn_Iic hδ ℓ d (le_refl R₀)).symm.le.trans
      (monotone_bendLeaf hδ hd hd₂ ℓ h)

/-- **The bent leaf is positive** for `0 < δ` and `0 < d ≤ 1 / 2`: it is at least `κ₀ δ`
(`SymplecticGeometry.axisTurnRadius_mul_le_bendLeaf`), and `κ₀ > 0`. -/
theorem bendLeaf_pos (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2) (ℓ R : ℝ) :
    0 < bendLeaf δ ℓ d R :=
  (mul_pos (by linarith [axisTurnRadius_mem_Icc.1]) hδ).trans_le
    (axisTurnRadius_mul_le_bendLeaf hδ hd hd₂ ℓ R)

/-- **The slope of the bent leaf past its turn, from below.** For `0 < δ`, `0 < d ≤ 1 / 2` and a
height `R` with `v = (R - ℓ) / δ - struweLineOffset d > 1 / 10`, the slope of the bent leaf at
`R` is at least the smaller of `√(log (struweOverR v))`, the slope of its Struwe piece, and
`1 / d`, that of its line (`min_deriv_le_deriv_smoothedMin`). -/
theorem min_sqrt_log_struweOverR_le_deriv_bendLeaf (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2)
    {ℓ R : ℝ} (hv : 1 / 10 < (R - ℓ) / δ - struweLineOffset d) :
    min (√(log (struweOverR ((R - ℓ) / δ - struweLineOffset d)))) (1 / d) ≤
      deriv (bendLeaf δ ℓ d) R := by
  rw [div_sub' hδ.ne', sub_sub] at hv ⊢
  set H := ℓ + δ * struweLineOffset d
  set f : ℝ → ℝ := fun R ↦ δ * axisStruweLeaf ((R - H) / δ)
  set g : ℝ → ℝ := fun R ↦ (R - ℓ) / d
  have hRH : H < R := by
    have := (lt_div_iff₀ hδ).1 hv
    linarith
  have hfd : Differentiable ℝ f :=
    (contDiff_mul_axisStruweLeaf_sub_div δ H).differentiable (by simp)
  have hgd : Differentiable ℝ g := by fun_prop
  have he : bendLeaf δ ℓ d =ᶠ[𝓝 R] fun R ↦ smoothedMin (exp (4 / d ^ 2) * δ / 10) (f R) (g R) :=
    bendLeaf_eventuallyEq_smoothedMin hδ hd hd₂ hRH
  rw [he.deriv_eq]
  refine le_trans (le_of_eq ?_) (min_deriv_le_deriv_smoothedMin (hfd R) (hgd R))
  rw [deriv_const_mul_comp_sub_div_const hδ.ne', deriv_axisStruweLeaf_of_lt hv]
  congr 1
  simp [g]

/-- **The second derivative of the bent leaf past its turn.** There is an absolute `C` such that
for `0 < δ`, `0 < d ≤ 1 / 2` and every height `R` with
`v = (R - ℓ) / δ - struweLineOffset d > 1 / 10`, `ρ R |ρ''(R)| ≤ C / d²`, `ρ = bendLeaf δ ℓ d`:
`ρ ρ'' = 1 / 2` on the Struwe piece (`SymplecticGeometry.bendLeaf_mul_iteratedDeriv_two_bendLeaf`),
`ρ'' = 0` on the line, and on the join of width `w = K δ / 10`, `K = exp (4 / d²)`, the radius
is at most `2 K δ`, the Struwe piece has `0 ≤ ρ'' ≤ 1 / (K δ)`, the slopes are at most `3 / d`,
so `|ρ''| ≤ 1 / (K δ) + C₀ (3 / d)² / (2 w)` (`abs_iteratedDeriv_two_smoothedMin_sub_le`, with
`C₀` from `exists_forall_iteratedDeriv_two_smoothedAbs_le`). -/
theorem exists_bendLeaf_mul_abs_iteratedDeriv_two_le :
    ∃ C, ∀ δ > 0, ∀ d ∈ Ioc (0 : ℝ) (1 / 2), ∀ ℓ R : ℝ,
      1 / 10 < (R - ℓ) / δ - struweLineOffset d →
      bendLeaf δ ℓ d R * |iteratedDeriv 2 (bendLeaf δ ℓ d) R| ≤ C / d ^ 2 := by
  obtain ⟨C₀, hC₀⟩ := exists_forall_iteratedDeriv_two_smoothedAbs_le
  have hC₀₀ : 0 ≤ C₀ := by
    simpa using (iteratedDeriv_two_smoothedAbs_nonneg zero_le_one 0).trans (hC₀ 1 one_pos 0)
  refine ⟨2 + 90 * C₀, fun δ hδ d hd ℓ R hv ↦ ?_⟩
  obtain ⟨hd, hd₂⟩ := hd
  have hd2 : 0 < d ^ 2 := by positivity
  have hρ₀ := (bendLeaf_pos hδ hd hd₂ ℓ R).le
  have hv' := hv
  rw [div_sub' hδ.ne', sub_sub] at hv'
  set K := exp (4 / d ^ 2)
  set H := ℓ + δ * struweLineOffset d
  set v := (R - ℓ) / δ - struweLineOffset d
  have hvH : v = (R - H) / δ := by simp only [v, H]; rw [div_sub' hδ.ne', sub_sub]
  set f : ℝ → ℝ := fun R ↦ δ * axisStruweLeaf ((R - H) / δ)
  set g : ℝ → ℝ := fun R ↦ (R - ℓ) / d
  have hg₂: ∀ R, iteratedDeriv 2 g R = 0 := fun R ↦ by
    rw [show g = fun R ↦ -ℓ / d + d⁻¹ * R by funext R; simp only [g]; field_simp; ring,
      iteratedDeriv_two_linear]
  have hbound : 0 ≤ (2 + 90 * C₀) / d ^ 2 := by positivity
  rcases lt_or_ge (2 * K * δ) (f R) with hR | hR
  · -- On the line, `ρ'' = 0`.
    have he : bendLeaf δ ℓ d =ᶠ[𝓝 R] g := bendLeaf_eventuallyEq_of_lt hδ hd hR
    rw [he.iteratedDeriv_eq, hg₂, abs_zero, mul_zero]
    exact hbound
  rcases lt_or_ge (δ * struweOverR v) (K * δ / 2) with hS | hS
  · -- On the Struwe piece, `ρ ρ'' = 1 / 2`.
    have h := bendLeaf_mul_iteratedDeriv_two_bendLeaf hδ hd hd₂ hv hS
    rw [← abs_of_nonneg hρ₀, ← abs_mul, h, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [le_div_iff₀ hd2]
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 90) hC₀₀) hd2.le]
  · -- On the join with the line.
    have hRH : H < R := by
      have := (lt_div_iff₀ hδ).1 hv'
      linarith
    have he : bendLeaf δ ℓ d =ᶠ[𝓝 R] fun R ↦ smoothedMin (K * δ / 10) (f R) (g R) :=
      bendLeaf_eventuallyEq_smoothedMin hδ hd hd₂ hRH
    have hw : 0 < K * δ / 10 := by positivity
    have hKδ : 0 < K * δ := by positivity
    have hf₂ : iteratedDeriv 2 f R = 1 / (2 * (δ * struweOverR v)) := by
      simp only [f]
      rw [iteratedDeriv_two_const_mul_comp_sub_div_const δ, ← hvH,
        iteratedDeriv_two_axisStruweLeaf_of_lt hv]
      field_simp
    have hf₂' : |iteratedDeriv 2 f R| ≤ 1 / (K * δ) := by
      have : 0 < struweOverR v := zero_lt_one.trans (one_lt_struweOverR (by linarith))
      rw [hf₂, abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le hKδ (by linarith)
    have hf'  := (deriv_mul_axisStruweLeaf_sub_div_nonneg δ H R)
    have hf'' := deriv_mul_axisStruweLeaf_sub_div_le hδ hd hd₂ (H := H) (R := R) hR
    have hg' : deriv g R = 1 / d := by simp [g]
    have hd3 : 1 / d ≤ 3 / d := by gcongr; norm_num
    have hsq : (deriv f R - deriv g R) ^ 2 ≤ (3 / d) ^ 2 := by
      rw [hg']
      exact sq_le_sq' (by linarith [one_div_pos.2 hd]) (by linarith [one_div_pos.2 hd])
    have habs := abs_iteratedDeriv_two_smoothedMin_sub_le
      ((contDiff_mul_axisStruweLeaf_sub_div δ H).contDiffAt.of_le (by simp))
      (by fun_prop : ContDiffAt ℝ 2 g R) hw.le (hC₀ _ hw _) 0
    rw [sub_zero, sub_zero, sub_zero, hg₂, abs_zero, max_eq_left (abs_nonneg _)] at habs
    rw [he.iteratedDeriv_eq]
    have hρ₁ : bendLeaf δ ℓ d R ≤ 2 * K * δ :=
      (he.eq_of_nhds.trans_le (smoothedMin_le_left hw _ _)).trans hR
    have habs' : |iteratedDeriv 2 (fun R ↦ smoothedMin (K * δ / 10) (f R) (g R)) R| ≤
        1 / (K * δ) + C₀ * (3 / d) ^ 2 / (2 * (K * δ / 10)) :=
      habs.trans (add_le_add hf₂' (by gcongr))
    have h2d : 2 ≤ 2 / d ^ 2 := by rw [le_div_iff₀ hd2]; nlinarith
    calc bendLeaf δ ℓ d R * |iteratedDeriv 2 (fun R ↦ smoothedMin (K * δ / 10) (f R) (g R)) R|
        ≤ 2 * K * δ * (1 / (K * δ) + C₀ * (3 / d) ^ 2 / (2 * (K * δ / 10))) :=
          mul_le_mul hρ₁ habs' (abs_nonneg _) (by positivity)
      _ = 2 + 90 * C₀ / d ^ 2 := by
        have : K ≠ 0 := (exp_pos _).ne'
        field_simp; ring
      _ ≤ (2 + 90 * C₀) / d ^ 2 := by rw [add_div]; linarith

/-- **The second derivative of the bent leaf.** There is an absolute `C` such that for `0 < δ`,
`0 < d ≤ 1 / 2` and every height `R`, `|ρ R ρ''(R)| ≤ C / d²`, `ρ = bendLeaf δ ℓ d`. Past the
turn this is `SymplecticGeometry.exists_bendLeaf_mul_abs_iteratedDeriv_two_le`. On the cylinder
and the turn, where `v = (R - H) / δ ≤ 1 / 10` with `H = ℓ + δ * struweLineOffset d`, the leaf is
`δ A ((R - H) / δ)` near `R` (`SymplecticGeometry.bendLeaf_eqOn_axisStruweLeaf`), so `ρ ρ''` is
`A A''` at `v`, `A = SymplecticGeometry.axisStruweLeaf`, and `0 < A ≤ 2` there. -/
theorem exists_abs_bendLeaf_mul_iteratedDeriv_two_le :
    ∃ C, ∀ δ > 0, ∀ d ∈ Ioc (0 : ℝ) (1 / 2), ∀ ℓ R : ℝ,
      |bendLeaf δ ℓ d R * iteratedDeriv 2 (bendLeaf δ ℓ d) R| ≤ C / d ^ 2 := by
  obtain ⟨C₁, hC₁⟩ := exists_bendLeaf_mul_abs_iteratedDeriv_two_le
  obtain ⟨C₂, hC₂⟩ := exists_abs_iteratedDeriv_two_axisStruweLeaf_le
  have hC₂₀ : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
  refine ⟨max C₁ (2 * C₂), fun δ hδ d hd ℓ R ↦ ?_⟩
  obtain ⟨hd, hd₂⟩ := hd
  have hd2 : 0 < d ^ 2 := by positivity
  rcases lt_or_ge (1 / 10) ((R - ℓ) / δ - struweLineOffset d) with hv | hv
  · -- Past the turn.
    rw [abs_mul, abs_of_pos (bendLeaf_pos hδ hd hd₂ ℓ R)]
    exact (hC₁ δ hδ d ⟨hd, hd₂⟩ ℓ R hv).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hd2.le)
  · -- On the cylinder and the turn.
    set H := ℓ + δ * struweLineOffset d
    have hvH : (R - ℓ) / δ - struweLineOffset d = (R - H) / δ := by
      simp only [H]; rw [div_sub' hδ.ne', sub_sub]
    rw [hvH] at hv
    have hRH : R < H + δ := by
      have := (div_le_iff₀ hδ).1 hv
      linarith
    have he : bendLeaf δ ℓ d =ᶠ[𝓝 R] fun R ↦ δ * axisStruweLeaf ((R - H) / δ) :=
      Filter.mem_of_superset (Iio_mem_nhds hRH) fun R' h' ↦
        bendLeaf_eqOn_axisStruweLeaf hδ hd hd₂ ℓ (le_of_lt h')
    have hA₀ : 0 ≤ axisStruweLeaf ((R - H) / δ) :=
      le_trans (by norm_num) (le_axisStruweLeaf _)
    rw [he.iteratedDeriv_eq, he.eq_of_nhds, iteratedDeriv_two_const_mul_comp_sub_div_const,
      show δ * axisStruweLeaf ((R - H) / δ) * (iteratedDeriv 2 axisStruweLeaf ((R - H) / δ) / δ) =
        axisStruweLeaf ((R - H) / δ) * iteratedDeriv 2 axisStruweLeaf ((R - H) / δ) by
      field_simp, abs_mul, abs_of_nonneg hA₀]
    have hd1 : d ^ 2 ≤ 1 := by nlinarith
    calc axisStruweLeaf ((R - H) / δ) * |iteratedDeriv 2 axisStruweLeaf ((R - H) / δ)|
        ≤ 2 * C₂ :=
          mul_le_mul (axisStruweLeaf_le_two (by linarith)) (hC₂ _) (abs_nonneg _) (by norm_num)
      _ ≤ max C₁ (2 * C₂) / d ^ 2 := by
        rw [le_div_iff₀ hd2]
        nlinarith [le_max_right C₁ (2 * C₂)]

/-! ### The margin -/

/-- **The bound of the margin forces `0 < ℓ`**: for `0 < δ` and `0 < d`, the bound
`82 K δ ≤ ℓ d³`, `K = exp (4 / d²)`, of `SymplecticGeometry.isShapeLevelMarginAt_bendLeaf` makes
`ℓ` positive. -/
theorem pos_of_mul_exp_mul_le_mul_pow (hδ : 0 < δ) (hd : 0 < d) {ℓ : ℝ}
    (hℓ : 82 * exp (4 / d ^ 2) * δ ≤ ℓ * d ^ 3) : 0 < ℓ :=
  pos_of_mul_pos_left ((by positivity : (0 : ℝ) < 82 * exp (4 / d ^ 2) * δ).trans_le hℓ)
    (pow_pos hd 3).le

/-- **The margin of the profile on its cylinder and turn.** For `0 < δ`, `7 δ ≤ H`, `0 < R` and
`R ≤ H + δ / 5`, the profile `r = δ * A ((R - H) / δ)`, `A = SymplecticGeometry.axisStruweLeaf`,
has the margin `1 / 10` at its point over `R`: below `H - 7 δ` it is the cylinder `r = κ₀ δ`, of
margin `1 / 2` (`SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_const`), and above it
is the curve `r = A (y - 7)` of
`SymplecticGeometry.isShapeLevelMarginAt_axisStruweLeaf_of_le_one_fifth`, rescaled by `δ` and
shifted outwards by `H - 7 δ`. -/
theorem isShapeLevelMarginAt_mul_axisStruweLeaf_sub_div_of_le (hδ : 0 < δ) {H R : ℝ}
    (hH : 7 * δ ≤ H) (hR : 0 < R) (hRH : R ≤ H + δ / 5) :
    IsShapeLevelMarginAt (1 / 10) (shapeGraphOverR fun R ↦ δ * axisStruweLeaf ((R - H) / δ))
      (R ^ 2, (δ * axisStruweLeaf ((R - H) / δ)) ^ 2) := by
  have hA₀ (v : ℝ) : 0 < axisStruweLeaf v := by linarith [le_axisStruweLeaf v]
  rcases le_or_gt R (H - 7 * δ) with h | h
  · -- On the cylinder `r = κ₀ δ` the margin is `1 / 2`.
    have he : (fun R ↦ δ * axisStruweLeaf ((R - H) / δ)) =ᶠ[𝓝 R]
        fun _ ↦ axisTurnRadius * δ := by
      filter_upwards [Iio_mem_nhds (show R < H - 2 * δ / 9 by linarith)] with R' hR'
      have hv : (R' - H) / δ ∈ Iic (-2 / 9) := by
        rw [mem_Iic, div_le_iff₀ hδ]
        linarith [mem_Iio.1 hR']
      rw [axisStruweLeaf_eqOn_Iic hv, mul_comm]
    have hκ : 0 < axisTurnRadius * δ := mul_pos (by linarith [axisTurnRadius_mem_Icc.1]) hδ
    refine IsShapeLevelMarginAt.congr_of_eventuallyEq_shapeGraphOverR ?_ he hR.le
    exact (isShapeLevelMarginAt_shapeGraphOverR_const hR hκ).mono (by norm_num)
  -- On the turn, the curve `r = A (y - 7)` rescaled by `δ` and shifted by `H - 7 δ`.
  set y := (R - (H - 7 * δ)) / δ with hy_def
  have hy : 0 < y := div_pos (by linarith) hδ
  have hδy : δ * y = R - (H - 7 * δ) := by
    rw [hy_def]
    field_simp
  have h₀ := isShapeLevelMarginAt_axisStruweLeaf_of_le_one_fifth ⟨le_rfl, by norm_num⟩ hy
    (by rw [hy_def, sub_le_iff_le_add, div_le_iff₀ hδ]; linarith)
  have hc : ContDiffAt ℝ 2 (fun y ↦ axisStruweLeaf (y - 7)) y :=
    (contDiff_axisStruweLeaf.of_le (by simp)).contDiffAt.comp y
      (contDiffAt_id.sub contDiffAt_const)
  -- The curve `r = A (y - 7)` rescaled by `δ` is `r = ρ R`.
  set ρ : ℝ → ℝ := fun R ↦ δ * axisStruweLeaf ((R - 7 * δ) / δ) with hρ_def
  have hρ (y : ℝ) : ρ (δ * y) = δ * axisStruweLeaf (y - 7) := by
    simp only [hρ_def]
    rw [show δ * y - 7 * δ = δ * (y - 7) by ring, mul_div_cancel_left₀ _ hδ.ne']
  have hρc : ContDiffAt ℝ 2 ρ (R - (H - 7 * δ)) :=
    ((contDiff_mul_axisStruweLeaf_sub_div δ (7 * δ)).of_le (by simp)).contDiffAt
  have h₁ : IsShapeLevelMarginAt (1 / 10) (shapeGraphOverR ρ)
      ((R - (H - 7 * δ)) ^ 2, ρ (R - (H - 7 * δ)) ^ 2) := by
    have h := h₀.shapeGraphOverR_rescale hδ hc hy (hA₀ _)
    have e : (fun R' ↦ δ * (fun y ↦ axisStruweLeaf (y - 7)) (R' / δ)) = ρ := funext fun R' ↦ by
      rw [← hρ, mul_div_cancel₀ _ hδ.ne']
    rwa [e, ← hρ, hδy] at h
  have h₂ := h₁.shapeGraphOverR_comp_sub (by linarith) hρc (by linarith) (mul_pos hδ (hA₀ _))
    (deriv_mul_axisStruweLeaf_sub_div_nonneg δ (7 * δ) _)
  have e : (fun R' ↦ ρ (R' - (H - 7 * δ))) = fun R ↦ δ * axisStruweLeaf ((R - H) / δ) :=
    funext fun R' ↦ by simp only [hρ_def]; ring_nf
  rwa [e, show ρ (R - (H - 7 * δ)) = δ * axisStruweLeaf ((R - H) / δ) from congrFun e R] at h₂

/-- **The margin of the Struwe piece over `r`.** Let `0 < δ`, `0 < d ≤ 1 / 2`,
`K = exp (4 / d²)` and `82 K δ ≤ ℓ d³`. At every `r ∈ (δ, 2 K δ]`, Struwe's shape with value
`ℓ + d K δ` at `K δ` has the margin `d² / 50`: it has `1 / (8 (1 + log (2 K)))`
(`SymplecticGeometry.isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc`, with `m = ℓ` and the
radius `2 K δ`), and `log (2 K) ≤ 47 / (10 d²)`. -/
theorem isShapeLevelMarginAt_struweShape_exp_of_mem_Ioc (hδ : 0 < δ) (hd : 0 < d)
    (hd₂ : d ≤ 1 / 2) {ℓ r : ℝ} (hℓ : 82 * exp (4 / d ^ 2) * δ ≤ ℓ * d ^ 3)
    (hr : r ∈ Ioc δ (2 * exp (4 / d ^ 2) * δ)) :
    IsShapeLevelMarginAt (d ^ 2 / 50)
      (shapeGraph (struweShape δ (exp (4 / d ^ 2)) (ℓ + d * exp (4 / d ^ 2) * δ)))
      (struweShape δ (exp (4 / d ^ 2)) (ℓ + d * exp (4 / d ^ 2) * δ) r ^ 2, r ^ 2) := by
  set K := exp (4 / d ^ 2)
  have hK : 1 ≤ K := one_le_exp (by positivity)
  have hℓ₀ := pos_of_mul_exp_mul_le_mul_pow hδ hd hℓ
  have hlog : log (2 * K * δ / δ) = log 2 + 4 / d ^ 2 := by
    rw [mul_div_cancel_right₀ _ hδ.ne', log_mul two_ne_zero (exp_pos _).ne', log_exp]
  have hl2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos two_pos]
  have hL : log (2 * K * δ / δ) * d ^ 2 ≤ 47 / 10 := by
    rw [hlog, add_mul, div_mul_cancel₀ _ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hd₂ hd.le]
  have hL₀ : 0 ≤ log (2 * K * δ / δ) := by rw [hlog]; positivity
  set t := √(log (2 * K * δ / δ))
  have ht₀ : 0 ≤ t := sqrt_nonneg _
  have ht : (t * d) ^ 2 ≤ 47 / 10 := by rw [mul_pow, sq_sqrt hL₀]; exact hL
  have htd : t * d ≤ 2.17 := by nlinarith [mul_nonneg ht₀ hd.le]
  have hd3 : d ^ 3 ≤ d := by nlinarith [pow_pos hd 2]
  have hS₀ : ℓ ≤ struweShape δ K (ℓ + d * K * δ) δ := by
    rw [struweShape_exp_apply_self hδ.ne']
    exact le_add_of_nonneg_right (mul_nonneg hδ.le (struweLineOffset_nonneg hd hd₂))
  have h₁ : 4 * (2 * K * δ) * t ≤ 3 * ℓ := by
    have : 8 * K * δ * (t * d) ≤ 8 * K * δ * 2.17 :=
      mul_le_mul_of_nonneg_left htd (by positivity)
    nlinarith [exp_pos (4 / d ^ 2)]
  have h₂ : 4 * (2 * K * δ) * t ^ 3 ≤ ℓ := by
    have h3 : (t * d) ^ 3 ≤ 10.25 := by nlinarith [mul_nonneg ht₀ hd.le]
    have : 8 * K * δ * (t * d) ^ 3 ≤ 8 * K * δ * 10.25 :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h4 : 4 * (2 * K * δ) * t ^ 3 * d ^ 3 ≤ ℓ * d ^ 3 := by nlinarith [mul_pow t d 3]
    exact le_of_mul_le_mul_right h4 (pow_pos hd 3)
  have hε : d ^ 2 / 50 ≤ 1 / (8 * (1 + log (2 * K * δ / δ))) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  exact (isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc hδ hK hS₀ h₁ h₂ hr).mono hε

/-- **The margin of the profile on its Struwe piece.** Let `0 < δ`, `0 < d ≤ 1 / 2`,
`K = exp (4 / d²)`, `H = ℓ + δ * struweLineOffset d` and `82 K δ ≤ ℓ d³`. At every height `R` with
`(R - H) / δ > 1 / 10` where the profile `r = δ * A ((R - H) / δ)`,
`A = SymplecticGeometry.axisStruweLeaf`, is at most `2 K δ`, it has the margin `d² / 50`: it is
Struwe's shape with value `ℓ + d K δ` at `K δ`
(`SymplecticGeometry.isShapeLevelMarginAt_struweShape_exp_of_mem_Ioc`) read over `R`. -/
theorem isShapeLevelMarginAt_mul_axisStruweLeaf_of_le (hδ : 0 < δ) (hd : 0 < d)
    (hd₂ : d ≤ 1 / 2) {ℓ R : ℝ} (hℓ : 82 * exp (4 / d ^ 2) * δ ≤ ℓ * d ^ 3)
    (hv : 1 / 10 < (R - (ℓ + δ * struweLineOffset d)) / δ)
    (hR : δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ) ≤
      2 * exp (4 / d ^ 2) * δ) :
    IsShapeLevelMarginAt (d ^ 2 / 50)
      (shapeGraphOverR fun R ↦ δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ))
      (R ^ 2, (δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ)) ^ 2) := by
  set K := exp (4 / d ^ 2)
  set H := ℓ + δ * struweLineOffset d
  set S := struweShape δ K (ℓ + d * K * δ) with hS_def
  set r := δ * axisStruweLeaf ((R - H) / δ) with hr_def
  have hK : 1 ≤ K := one_le_exp (by positivity)
  have hA := one_lt_axisStruweLeaf hv.le
  have hr : δ < r := by nlinarith
  have hSr : S r = R := struweShape_exp_mul_axisStruweLeaf hδ hv.le
  have hPr : struweShape 1 1 0 (r / δ) = (R - H) / δ := by
    rw [hr_def, mul_div_cancel_left₀ _ hδ.ne', struweShape_axisStruweLeaf hv.le]
  have hinv := eventually_mul_axisStruweLeaf_struweShape_exp hδ ℓ d hr (hPr ▸ hv)
  have hm := isShapeLevelMarginAt_struweShape_exp_of_mem_Ioc hδ hd hd₂ hℓ ⟨hr, hR⟩
  have hSc : ContDiffAt ℝ 2 S r :=
    (contDiffOn_struweShape (n := 2) hδ hK _).contDiffAt (Ioi_mem_nhds hr)
  have hSd : 0 < deriv S r := by
    rw [hS_def, deriv_struweShape hδ hK _ hr]
    exact one_div_pos.2 (sqrt_pos.2 (log_pos ((one_lt_div hδ).2 hr)))
  have hSr₀ : 0 < S r := by
    rw [hSr]
    have := (lt_div_iff₀ hδ).1 hv
    linarith [pos_of_mul_exp_mul_le_mul_pow hδ hd hℓ,
      mul_nonneg hδ.le (struweLineOffset_nonneg hd hd₂)]
  have h := (isShapeLevelMarginAt_shapeGraphOverR_iff_shapeGraph
    (ρ := fun R ↦ δ * axisStruweLeaf ((R - H) / δ)) hSc (hδ.trans hr) hSr₀ hSd hinv).2 hm
  rwa [hSr] at h

/-- **The margin of the line next to the join.** Let `0 < δ`, `0 < d ≤ 1 / 2`,
`K = exp (4 / d²)`, `82 K δ ≤ ℓ d³` and `ℓ < R`. If the smoothed minimum of width `K δ / 10` of
some `a` and of the line `(R - ℓ) / d` is at most `ℓ d³ / 2`, and the line is at most
`a + K δ / 10`, then the line `r = (R - ℓ) / d` has the margin `d² / 50` at its point over `R`:
it is at most `3 ℓ d³ / 4`, where it has `d² / (8 (1 + d²))`
(`SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_linear`). -/
theorem isShapeLevelMarginAt_shapeGraphOverR_linear_of_smoothedMin_le (hδ : 0 < δ) (hd : 0 < d)
    (hd₂ : d ≤ 1 / 2) {ℓ R a : ℝ} (hℓ : 82 * exp (4 / d ^ 2) * δ ≤ ℓ * d ^ 3) (hR : ℓ < R)
    (hRℓ : smoothedMin (exp (4 / d ^ 2) * δ / 10) a ((R - ℓ) / d) ≤ ℓ * d ^ 3 / 2)
    (ha : (R - ℓ) / d ≤ a + exp (4 / d ^ 2) * δ / 10) :
    IsShapeLevelMarginAt (d ^ 2 / 50) (shapeGraphOverR fun R ↦ (R - ℓ) / d)
      (R ^ 2, ((R - ℓ) / d) ^ 2) := by
  set K := exp (4 / d ^ 2)
  have hKδ : 0 < K * δ := mul_pos (exp_pos _) hδ
  have hmin := min_sub_le_smoothedMin (show 0 < K * δ / 10 by positivity) a ((R - ℓ) / d)
  have hgR : (R - ℓ) / d ≤ 3 / 4 * ℓ * d ^ 3 := by
    rcases le_total a ((R - ℓ) / d) with h | h
    · rw [min_eq_left h] at hmin
      nlinarith
    · rw [min_eq_right h] at hmin
      nlinarith
  have hRℓ₁ : R - ℓ ≤ 3 / 4 * ℓ * d ^ 4 := by
    have : R - ℓ ≤ 3 / 4 * ℓ * d ^ 3 * d := (div_le_iff₀ hd).1 hgR
    linarith
  have hm := isShapeLevelMarginAt_shapeGraphOverR_linear
    (pos_of_mul_exp_mul_le_mul_pow hδ hd hℓ) hd hR hRℓ₁
  refine hm.mono ?_
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [pow_pos hd 2, mul_le_mul hd₂ hd₂ hd.le (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- **The margin of the join of the profile with the line.** Let `0 < δ`, `0 < d ≤ 1 / 2`,
`K = exp (4 / d²)`, `H = ℓ + δ * struweLineOffset d` and `82 K δ ≤ ℓ d³`. At every height
`R ≥ H + δ` where the smoothed minimum of width `K δ / 10` of the profile
`δ * A ((R - H) / δ)` and of the line `(R - ℓ) / d` is at most `ℓ d³ / 2`, that smoothed minimum
has the margin `d² / 50`: the profile has it where it is at most `2 K δ`
(`SymplecticGeometry.isShapeLevelMarginAt_mul_axisStruweLeaf_of_le`), the line has it where it
is at most the profile plus `K δ / 10`
(`SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_linear_of_smoothedMin_le`),
and where the two are within `K δ / 10` of each other the profile lies in `(K δ / 2, 2 K δ]`
(`SymplecticGeometry.add_le_struweShape_sub_div_of_mem_Icc`,
`SymplecticGeometry.struweShape_sub_div_add_le_of_le`), with slope at most `3 / d`. -/
theorem isShapeLevelMarginAt_smoothedMin_mul_axisStruweLeaf (hδ : 0 < δ) (hd : 0 < d)
    (hd₂ : d ≤ 1 / 2) {ℓ R : ℝ} (hℓ : 82 * exp (4 / d ^ 2) * δ ≤ ℓ * d ^ 3)
    (hRH : ℓ + δ * struweLineOffset d + δ ≤ R)
    (hRℓ : smoothedMin (exp (4 / d ^ 2) * δ / 10)
      (δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ)) ((R - ℓ) / d) ≤
        ℓ * d ^ 3 / 2) :
    IsShapeLevelMarginAt (d ^ 2 / 50)
      (shapeGraphOverR fun R ↦ smoothedMin (exp (4 / d ^ 2) * δ / 10)
        (δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ)) ((R - ℓ) / d))
      (R ^ 2, (smoothedMin (exp (4 / d ^ 2) * δ / 10)
        (δ * axisStruweLeaf ((R - (ℓ + δ * struweLineOffset d)) / δ)) ((R - ℓ) / d)) ^ 2) := by
  set K := exp (4 / d ^ 2)
  set H := ℓ + δ * struweLineOffset d
  set f : ℝ → ℝ := fun R ↦ δ * axisStruweLeaf ((R - H) / δ) with hf_def
  set g : ℝ → ℝ := fun R ↦ (R - ℓ) / d with hg_def
  have hK0 : 0 < K := exp_pos _
  have hℓ₀ := pos_of_mul_exp_mul_le_mul_pow hδ hd hℓ
  have hd3 : d ^ 3 ≤ d := by nlinarith [pow_pos hd 2]
  have hHℓ : ℓ ≤ H := le_add_of_nonneg_right (mul_nonneg hδ.le (struweLineOffset_nonneg hd hd₂))
  have hR : 0 < R := by linarith
  have hv : 1 ≤ (R - H) / δ := by rw [le_div_iff₀ hδ]; linarith
  have hSr := struweShape_exp_mul_axisStruweLeaf (d := d) (ℓ := ℓ) hδ
    (show 1 / 10 ≤ (R - H) / δ by linarith)
  have hA := one_lt_axisStruweLeaf (show 1 / 10 ≤ (R - H) / δ by linarith)
  have hr : δ < f R := by
    simp only [hf_def]
    nlinarith
  -- The horizontal gaps between the profile and the line.
  have hgap₁ (h : f R ≤ K * δ / 2) : f R + K * δ / 5 ≤ g R := by
    have := add_le_struweShape_sub_div_of_mem_Icc hd hd₂ hδ ℓ ⟨hr.le, h⟩
    rwa [hSr] at this
  have hgap₂ (h : 2 * K * δ ≤ f R) : g R + K * δ / 2 ≤ f R := by
    have := struweShape_sub_div_add_le_of_le hd hδ le_rfl ℓ h
    rwa [hSr] at this
  have hf2 (h : f R ≤ g R + K * δ / 10) : f R ≤ 2 * K * δ := by
    by_contra! h'
    linarith [hgap₂ h'.le, mul_pos hK0 hδ]
  have hfc : ContDiffAt ℝ 2 f R :=
    ((contDiff_mul_axisStruweLeaf_sub_div δ H).of_le (by simp)).contDiffAt
  have hgc : ContDiffAt ℝ 2 g R := by fun_prop
  have hg' : deriv g R = 1 / d := by simp [hg_def]
  refine isShapeLevelMarginAt_shapeGraphOverR_smoothedMin_of_imp hfc hgc hR (by positivity)
    (by positivity) (fun h ↦ isShapeLevelMarginAt_mul_axisStruweLeaf_of_le hδ hd hd₂ hℓ
      (by linarith) (hf2 h))
    (fun h ↦ isShapeLevelMarginAt_shapeGraphOverR_linear_of_smoothedMin_le hδ hd hd₂ hℓ
      (by linarith) hRℓ h) (fun h ↦ ?_)
  -- Near the crossing, the profile lies in `(K δ / 2, 2 K δ]`.
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have hfK : K * δ / 2 < f R := by
    by_contra! h'
    linarith [hgap₁ h']
  have hf₂ := hf2 (by linarith)
  have hf' := deriv_mul_axisStruweLeaf_sub_div_le hδ hd hd₂ hf₂
  have hf₀ : 0 ≤ deriv f R := deriv_mul_axisStruweLeaf_sub_div_nonneg δ H R
  have hdf : d * deriv f R ≤ 3 := by rwa [le_div_iff₀' hd] at hf'
  have hdg : d * deriv g R = 1 := by rw [hg']; field_simp
  rw [abs_of_nonneg hf₀, abs_of_nonneg (by rw [hg']; positivity)]
  refine ⟨by linarith, by linarith, ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hd.le hf₀]
  · nlinarith [mul_pos hd hd]
  · have : d * (K * δ / 10 * (deriv f R + deriv g R)) ≤ d * (2 * R) := by
      nlinarith
    exact le_of_mul_le_mul_left this hd

/-- **The margin of the bent leaf.** Let `0 < δ`, `0 < d ≤ 1 / 2`, `K = exp (4 / d²)` and
`82 K δ ≤ ℓ d³`. At every height `R > 0` where the bent leaf is at most `ℓ d³ / 2`, the curve
`r = bendLeaf δ ℓ d R` has the margin `d² / 50`: on its cylinder and turn it has `1 / 10`
(`SymplecticGeometry.isShapeLevelMarginAt_mul_axisStruweLeaf_sub_div_of_le`), on its Struwe piece
`d² / 50` (`SymplecticGeometry.isShapeLevelMarginAt_mul_axisStruweLeaf_of_le`), and from
`H + δ` on, with `H = ℓ + δ * struweLineOffset d`, where it is the join of that piece with the
line, `d² / 50` as well
(`SymplecticGeometry.isShapeLevelMarginAt_smoothedMin_mul_axisStruweLeaf`). -/
theorem isShapeLevelMarginAt_bendLeaf (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2) {ℓ R : ℝ}
    (hℓ : 82 * exp (4 / d ^ 2) * δ ≤ ℓ * d ^ 3) (hR : 0 < R)
    (hRℓ : bendLeaf δ ℓ d R ≤ ℓ * d ^ 3 / 2) :
    IsShapeLevelMarginAt (d ^ 2 / 50) (shapeGraphOverR (bendLeaf δ ℓ d))
      (R ^ 2, bendLeaf δ ℓ d R ^ 2) := by
  set H := ℓ + δ * struweLineOffset d
  have hℓ₀ := pos_of_mul_exp_mul_le_mul_pow hδ hd hℓ
  rcases lt_or_ge R (H + δ) with h | h
  · -- Below `H + δ`, the profile.
    have he : bendLeaf δ ℓ d =ᶠ[𝓝 R] fun R ↦ δ * axisStruweLeaf ((R - H) / δ) :=
      bendLeaf_eventuallyEq_axisStruweLeaf hδ hd hd₂ h
    refine IsShapeLevelMarginAt.congr_of_eventuallyEq_shapeGraphOverR ?_ he hR.le
    rcases le_or_gt R (H + δ / 5) with h' | h'
    · refine (isShapeLevelMarginAt_mul_axisStruweLeaf_sub_div_of_le hδ ?_ hR h').mono ?_
      · have h₁ : 0 ≤ δ * struweLineOffset d :=
          mul_nonneg hδ.le (struweLineOffset_nonneg hd hd₂)
        have h₂ : ℓ * d ^ 3 ≤ ℓ :=
          mul_le_of_le_one_right hℓ₀.le (pow_le_one₀ hd.le (by linarith))
        have h₃ : δ ≤ exp (4 / d ^ 2) * δ :=
          le_mul_of_one_le_left hδ.le (one_le_exp (by positivity))
        linarith
      · rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
        nlinarith
    · have hv : 1 / 10 < (R - H) / δ := by rw [lt_div_iff₀ hδ]; linarith
      refine isShapeLevelMarginAt_mul_axisStruweLeaf_of_le hδ hd hd₂ hℓ hv ?_
      have hA := axisStruweLeaf_le_two (show (R - H) / δ ≤ 1 by rw [div_le_one hδ]; linarith)
      nlinarith [one_le_exp (show 0 ≤ 4 / d ^ 2 by positivity)]
  · -- From `H + δ` on, the join of the profile with the line.
    have he : bendLeaf δ ℓ d =ᶠ[𝓝 R] fun R ↦ smoothedMin (exp (4 / d ^ 2) * δ / 10)
        (δ * axisStruweLeaf ((R - H) / δ)) ((R - ℓ) / d) :=
      bendLeaf_eventuallyEq_smoothedMin hδ hd hd₂ (by linarith)
    refine IsShapeLevelMarginAt.congr_of_eventuallyEq_shapeGraphOverR ?_ he hR.le
    exact isShapeLevelMarginAt_smoothedMin_mul_axisStruweLeaf hδ hd hd₂ hℓ h
      ((bendLeaf_eqOn_smoothedMin hδ hd hd₂ ℓ (mem_Ici.2 (by linarith))).symm.trans_le hRℓ)

end SymplecticGeometry

end
