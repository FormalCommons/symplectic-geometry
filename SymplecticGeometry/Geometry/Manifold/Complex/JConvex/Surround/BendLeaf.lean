/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SpecialShape

/-!
# The bent leaf past the Struwe stretch

The profile of the leaves past the Struwe stretch continues Struwe's shape of Cieliebak and
Eliashberg's Theorem 4.1 (Lemma 4.31) by the line `ℓ + d r`. This file proves the estimates on
Struwe's shape that place the crossing of the two: for `0 < d ≤ 1 / 2`, `K = exp (4 / d²)` and
`S = struweShape δ K (ℓ + d K δ)`, the Struwe piece through the line at `K δ`,

* `SymplecticGeometry.struweShape_apply_self`: Struwe's shape with value `c` at `K δ` is
  `c - δ P₀ K` at `δ`, where `P₀ = struweShape 1 1 0` is the shape of width `1` vanishing at `1`;
* `SymplecticGeometry.struweShape_one_one_zero_exp_le`: `P₀ K ≤ 3 K d / 4`. The integral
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

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7, Theorem 4.1 and Lemma 4.31.
-/

public section

namespace SymplecticGeometry

open Real Set

variable {δ d K : ℝ}

/-- For `δ > 0` and `K ≥ 1`, Struwe's shape with value `c` at `K δ` takes the value
`c - δ * struweShape 1 1 0 K` at `δ`: it rises from `δ` to `K δ` by `δ` times the rise of the shape
of width `1` from `1` to `K`. -/
theorem struweShape_apply_self (hδ : 0 < δ) (hK : 1 ≤ K) (c : ℝ) :
    struweShape δ K c δ = c - δ * struweShape 1 1 0 K := by
  have e := congrFun (struweShape_eq_mul_struweShape_one hδ.ne' K c) δ
  rw [div_self hδ.ne'] at e
  have h := struweShape_eq_struweShape_apply_mul one_pos hK (K' := 1) le_rfl (c / δ) hK
  have hK' : struweShape 1 K (c / δ) K = c / δ := by
    simpa using struweShape_apply_mul 1 K (c / δ)
  rw [hK', mul_one, struweShape_eq_add_struweShape_zero] at h
  rw [e, show struweShape 1 K (c / δ) 1 = c / δ - struweShape 1 1 0 K by linarith, mul_sub,
    mul_div_cancel₀ _ hδ.ne']

/-- For `0 < d ≤ 1 / 2`, Struwe's shape of width `1` vanishing at `1` is at most `3 K d / 4` at
`K = exp (4 / d²)`. -/
theorem struweShape_one_one_zero_exp_le (hd : 0 < d) (hd₂ : d ≤ 1 / 2) :
    struweShape 1 1 0 (exp (4 / d ^ 2)) ≤ 3 * exp (4 / d ^ 2) * d / 4 := by
  set d₁ := 5 * d / 4 with hd₁_def
  have hd₁ : 0 < d₁ := by positivity
  have hK₁ : 1 < exp (4 / d₁ ^ 2) := one_lt_exp_iff.2 (by positivity)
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
  have h₂ := struweShape_sub_struweShape_le one_pos le_rfl 0 hK₁ (le_of_lt (by linarith) :
    exp (4 / d₁ ^ 2) ≤ exp (4 / d ^ 2))
  have hs : √(log (exp (4 / d₁ ^ 2) / 1)) = 2 / d₁ := by
    rw [div_one, log_exp, sqrt_div' _ (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num), sqrt_sq hd₁.le]
  rw [hs, div_div_eq_mul_div] at h₂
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
  have hc : ConcaveOn ℝ (Ici δ) (fun x ↦ struweShape δ K c x - (ℓ + d * x)) :=
    (strictConcaveOn_struweShape hδ hK1 c).concaveOn.sub
      ((convexOn_const ℓ (convex_Ici δ)).add ((convexOn_id (convex_Ici δ)).smul hd.le))
  have h := hc.ge_on_segment (x := δ) (y := K * δ / 2) self_mem_Ici (mem_Ici.2 hδK.le)
    (by rw [segment_eq_Icc hδK.le]; exact hr)
  -- At `δ`, the gap is at least `K δ d / 4 - d δ`.
  have hP := struweShape_one_one_zero_exp_le hd hd₂
  have e := struweShape_apply_self hδ hK1 c
  -- At `K δ / 2`, the slope of Struwe's shape is at most `3 d / 5`.
  have h₂ := struweShape_sub_struweShape_le hδ hK1 c hδK (by linarith : K * δ / 2 ≤ K * δ)
  rw [struweShape_apply_mul] at h₂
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
  have h₃ : (K * δ - K * δ / 2) / √(log (K * δ / 2 / δ)) ≤ 3 * K * δ * d / 10 := by
    calc (K * δ - K * δ / 2) / √(log (K * δ / 2 / δ)) ≤ (K * δ - K * δ / 2) / (5 / (3 * d)) :=
          div_le_div_of_nonneg_left (by nlinarith) (by positivity) hs
      _ = 3 * K * δ * d / 10 := by
          field_simp
          ring
  have hm : K * δ * d / 5 ≤ min (struweShape δ K c δ - (ℓ + d * δ))
      (struweShape δ K c (K * δ / 2) - (ℓ + d * (K * δ / 2))) := by
    refine le_min ?_ (by linarith)
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hP hδ.le,
      mul_nonneg (mul_nonneg hd.le hδ.le) (sub_nonneg.2 hK20)]
  linarith

/-- **The line above the Struwe piece.** For `0 < d`, `δ > 0` and `K ≥ exp (4 / d²)`, the line
`ℓ + d r` exceeds Struwe's shape with value `ℓ + d K δ` at `K δ` by at least `K δ d / 2` from
`2 K δ` on. -/
theorem struweShape_add_le_linear_of_le (hd : 0 < d) (hδ : 0 < δ) (hK : exp (4 / d ^ 2) ≤ K)
    (ℓ : ℝ) {r : ℝ} (hr : 2 * K * δ ≤ r) :
    struweShape δ K (ℓ + d * K * δ) r + K * δ * d / 2 ≤ ℓ + d * r := by
  have hlog : 4 / d ^ 2 ≤ log K := by simpa using log_le_log (exp_pos _) hK
  have hK1 : 1 < K := (one_lt_exp_iff.2 (by positivity)).trans_le hK
  have hδK : δ < K * δ := lt_mul_of_one_lt_left hδ hK1
  have h := struweShape_sub_struweShape_le hδ hK1.le (ℓ + d * K * δ) hδK
    (by nlinarith : K * δ ≤ r)
  rw [struweShape_apply_mul, mul_div_cancel_right₀ _ hδ.ne'] at h
  have hs : 2 / d ≤ √(log K) := by
    rw [le_sqrt (by positivity) ((by positivity : (0 : ℝ) ≤ 4 / d ^ 2).trans hlog), div_pow]
    norm_num
    exact hlog
  have h₃ : (r - K * δ) / √(log K) ≤ (r - K * δ) * d / 2 := by
    calc (r - K * δ) / √(log K) ≤ (r - K * δ) / (2 / d) :=
          div_le_div_of_nonneg_left (by nlinarith) (by positivity) hs
      _ = (r - K * δ) * d / 2 := by rw [div_div_eq_mul_div]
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

end SymplecticGeometry

end
