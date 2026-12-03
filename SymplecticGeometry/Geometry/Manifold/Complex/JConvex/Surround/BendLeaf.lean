/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.AxisFamily

import SymplecticGeometry.Analysis.Calculus.ContDiff.Piecewise
import SymplecticGeometry.Analysis.SpecialFunctions.Log.Bounds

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
  integrand is at most `5 d / 8`;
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
  (`SymplecticGeometry.mul_exp_div_four_le_struweLineOffset`) and smooth for `d ≠ 0`;
* `SymplecticGeometry.bendLeaf δ ℓ d R`, with `SymplecticGeometry.bendLeaf_def`: the profile
  `δ * A ((R - H) / δ)` of `A = SymplecticGeometry.axisStruweLeaf` up to `H + δ / 2`, and its
  smoothed minimum of width `K δ / 10` with the line `(R - ℓ) / d` beyond. On `[H, H + δ]` the
  line lies at least `K δ / 10` to the right, as `A ≤ 2` there and `(H - ℓ) / d ≥ K δ / 4`, so
  that the smoothed minimum is the profile
  (`SymplecticGeometry.smoothedMin_axisStruweLeaf_eq_left_of_mem_Icc`). So for `0 < δ` and
  `0 < d ≤ 1 / 2` the leaf is the profile on `(-∞, H + δ]`
  (`SymplecticGeometry.bendLeaf_eqOn_axisStruweLeaf`), the cylinder `r = κ₀ δ` on
  `(-∞, H - 2 δ / 9]` (`SymplecticGeometry.bendLeaf_eqOn_Iic`), and the smoothed minimum on
  `[H, ∞)` (`SymplecticGeometry.bendLeaf_eqOn_smoothedMin`). No bound relating `δ` to `ℓ` is
  needed for this;
* its smoothness: in `(δ, ℓ, d, R)` on `δ > 0`, `0 < d < 1 / 2`
  (`SymplecticGeometry.contDiffAt_bendLeaf`, `SymplecticGeometry.contDiffOn_bendLeaf`), and in
  `R` for `δ > 0`, `0 < d ≤ 1 / 2` (`SymplecticGeometry.contDiff_bendLeaf`).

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
  have hx : 16 ≤ 4 / d ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hK20 : 20 ≤ K := by
    nlinarith [quadratic_le_exp_of_nonneg (x := 4 / d ^ 2) (by positivity)]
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
    have : 16 ≤ 4 / d ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith [add_one_le_exp (4 / d ^ 2)]
  have hv : v ≤ 1 := by
    rw [div_le_one hδ]
    linarith [hR.2]
  have hA : axisStruweLeaf v ≤ 2 := by
    refine (monotone_axisStruweLeaf hv).trans ?_
    rw [axisStruweLeaf_eqOn_struweOverR (by norm_num : (1 : ℝ) ∈ Ici (1 / 10))]
    refine (struweOverR_le_exp one_pos).trans ?_
    have := exp_bound_div_one_sub_of_interval' (x := 1 ^ 2 / 4) (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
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

/-- **The cylinder of the bent leaf.** Up to `H - 2 δ / 9`, with `H = ℓ + δ * struweLineOffset d`,
the bent leaf is the cylinder `r = κ₀ δ`, `κ₀ = SymplecticGeometry.axisTurnRadius`. -/
theorem bendLeaf_eqOn_Iic (hδ : 0 < δ) (hd : 0 < d) (hd₂ : d ≤ 1 / 2) (ℓ : ℝ) :
    EqOn (bendLeaf δ ℓ d) (fun _ ↦ axisTurnRadius * δ)
      (Iic (ℓ + δ * struweLineOffset d - 2 * δ / 9)) := fun R hR ↦ by
  have hR' : R ≤ ℓ + δ * struweLineOffset d - 2 * δ / 9 := hR
  have hv : (R - (ℓ + δ * struweLineOffset d)) / δ ∈ Iic (-2 / 9) := by
    rw [mem_Iic, div_le_iff₀ hδ]
    linarith
  rw [bendLeaf_eqOn_axisStruweLeaf hδ hd hd₂ ℓ (mem_Iic.2 (by linarith))]
  dsimp only
  rw [axisStruweLeaf_eqOn_Iic hv, mul_comm]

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
  have h₁ : ContDiff ℝ ∞ fun R ↦ δ * axisStruweLeaf ((R - H) / δ) :=
    contDiff_const.mul
      (contDiff_axisStruweLeaf.comp ((contDiff_id.sub contDiff_const).div_const δ))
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

end SymplecticGeometry

end
