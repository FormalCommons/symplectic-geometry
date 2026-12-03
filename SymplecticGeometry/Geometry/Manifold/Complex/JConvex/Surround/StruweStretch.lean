/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SpecialShape
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.StruweMargin

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Struwe stretch: monotonicity, its end points and its margin

Write `P c = struweShape 1 1 c` for Struwe's shape of width `1` with value `c` at `1`, whose
slope at `x > 1` is `1 / √(log x)`. This file studies the two functions
`x ↦ P c x - x * deriv (P c) x` and `x ↦ (1 - γ ^ 2 / 2) * P c x - x * deriv (P c) x`. The
first is the height at which the tangent of the graph of `P c` at `x` meets the line `x = 0`,
so its zero is the point where that tangent passes through the origin. The file locates the
zeros of both: the zero of the first is unique in `(1, ∞)`, and that of the second is unique
in `(1, exp (9 / c ^ 2)]`.

## Main results

* `SymplecticGeometry.strictMonoOn_struweShape_one_sub_mul_deriv`:
  `x ↦ P c x - x * deriv (P c) x` is strictly increasing on `(1, ∞)`, the case `δ = K = 1` of
  `SymplecticGeometry.strictMonoOn_struweShape_sub_mul_deriv`.
* `SymplecticGeometry.struweShape_one_mem_Icc_of_le_exp`: for `7 ≤ c`, `P c x ∈ [c, c + 1]` on
  `[1, exp (9 / c ^ 2)]`.
* `SymplecticGeometry.two_mul_mul_deriv_struweShape_one_le`: at `x = exp (9 / c ^ 2)`,
  `2 * x * deriv (P c) x ≤ P c x`.
* `SymplecticGeometry.existsUnique_struweShape_one_eq_mul_deriv`: for `7 ≤ c` there is exactly
  one `x > 1` with `P c x = x * deriv (P c) x`, and it lies in
  `(exp (1 / (c + 1) ^ 2), exp (4 / c ^ 2))`.
* `SymplecticGeometry.strictMonoOn_one_sub_mul_struweShape_one_sub_mul_deriv_of_pos`: for
  `γ > 0`, `x ↦ (1 - γ ^ 2 / 2) * P c x - x * deriv (P c) x` is strictly increasing on
  `(1, exp (1 / γ ^ 2)]`, its derivative at `x` being `(1 - γ ^ 2 * log x) / (2 * √(log x) ^ 3)`;
  `SymplecticGeometry.strictMonoOn_one_sub_mul_struweShape_one_sub_mul_deriv` restricts it to
  `(1, exp (9 / c ^ 2)]` for `3 * γ ≤ c`.
* `SymplecticGeometry.existsUnique_one_sub_mul_struweShape_one_eq_mul_deriv`: for `γ ∈ (0, 1)`
  and `7 ≤ c`, the second function has exactly one zero in `(1, exp (9 / c ^ 2)]`, and it lies
  beyond the zero of the first.
* `SymplecticGeometry.struweStretchEnd γ c`: that zero, as a point, with its characterizing
  lemmas `struweStretchEnd_mem_Ioc`,
  `one_sub_mul_struweShape_one_struweStretchEnd_eq_mul_deriv`,
  `eq_struweStretchEnd` and `struweStretchEnd_mem_Ioo`;
  `SymplecticGeometry.sep_struweShape_one_sub_mul_deriv_le_eq_Ioc` shows that the points of
  `(1, exp (9 / c ^ 2)]` where `P c x - x * deriv (P c) x ≤ γ ^ 2 / 2 * P c x` form the interval
  `(1, struweStretchEnd γ c]`.
* `SymplecticGeometry.isShapeLevelMarginAt_struweShape_of_le_exp`: for `0 < δ` and
  `7 * δ ≤ c`, the leaf `shapeGraph (struweShape δ 1 c)` has the margin `1 / 10` over
  `(δ, δ * exp (9 * δ ^ 2 / c ^ 2)]`. This is
  `SymplecticGeometry.isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc` with `m = c` and
  `R = δ * exp (9 * δ ^ 2 / c ^ 2)`, so that `log (R / δ) = (3 * δ / c) ^ 2 ≤ 9 / 49`, followed
  by `SymplecticGeometry.IsShapeLevelMarginAt.mono`, as `1 / 10 ≤ 1 / (8 * (1 + 9 / 49))`.

The zeros are found by the intermediate value theorem (`intermediate_value_Ioo`) and are unique
by strict monotonicity (`StrictMonoOn.injOn`). The bounds on `P c` come from
`SymplecticGeometry.struweShape_sub_struweShape_one_mem_Icc`, since `2 * (x ^ 2 - 1) ≤ 1` for
`x ≤ exp (9 / 49)`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7, Lemma 4.31 and Proposition 4.30.
-/

public section

namespace SymplecticGeometry

open Real Set

/-- For Struwe's shape `P c` of width `1` with value `c` at `1`,
`x ↦ P c x - x * deriv (P c) x` is strictly increasing on `(1, ∞)`. -/
theorem strictMonoOn_struweShape_one_sub_mul_deriv (c : ℝ) :
    StrictMonoOn (fun x ↦ struweShape 1 1 c x - x * deriv (struweShape 1 1 c) x) (Ioi 1) :=
  strictMonoOn_struweShape_sub_mul_deriv one_pos le_rfl c

/-- For `7 ≤ c` and `0 ≤ x ≤ exp (9 / c ^ 2)`, `x ^ 2 ≤ 3 / 2`. -/
private theorem sq_le_three_div_two_of_le_exp {c x : ℝ} (hc : 7 ≤ c) (hx : 0 ≤ x)
    (h : x ≤ exp (9 / c ^ 2)) : x ^ 2 ≤ 3 / 2 := by
  have h₁ : 9 / c ^ 2 ≤ 9 / 49 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h₂ : exp (9 / 49) = exp (3 / 49) ^ 3 := by
    rw [← exp_natCast_mul]
    norm_num
  have h₃ : exp (3 / 49) < 49 / 46 := by
    have := exp_bound_div_one_sub_of_interval' (x := 3 / 49) (by norm_num) (by norm_num)
    norm_num at this
    exact this
  have h₄ : x ≤ (49 / 46) ^ 3 :=
    (h.trans (exp_le_exp.2 h₁)).trans (h₂ ▸ pow_le_pow_left₀ (exp_pos _).le h₃.le 3)
  calc x ^ 2 ≤ ((49 / 46) ^ 3) ^ 2 := pow_le_pow_left₀ hx h₄ 2
    _ ≤ 3 / 2 := by norm_num

/-- For `7 ≤ c` and `x ∈ [1, exp (9 / c ^ 2)]`, Struwe's shape of width `1` with value `c` at
`1` takes a value in `[c, c + 1]` at `x`. -/
theorem struweShape_one_mem_Icc_of_le_exp {c x : ℝ} (hc : 7 ≤ c)
    (hx : x ∈ Icc 1 (exp (9 / c ^ 2))) : struweShape 1 1 c x ∈ Icc c (c + 1) := by
  have h := struweShape_sub_struweShape_one_mem_Icc le_rfl c hx.1
  rw [struweShape_one_apply_self] at h
  have hx2 := sq_le_three_div_two_of_le_exp hc (zero_le_one.trans hx.1) hx.2
  have hs : √2 * √(x ^ 2 - 1) ≤ 1 := by
    rw [← sqrt_mul zero_le_two, sqrt_le_one]
    linarith
  constructor <;> linarith [h.1, h.2]

/-- At `x = exp (9 / c ^ 2)`, for `7 ≤ c`,
`2 * x * deriv (P c) x ≤ P c x`, where `P c = struweShape 1 1 c`. -/
theorem two_mul_mul_deriv_struweShape_one_le {c : ℝ} (hc : 7 ≤ c) :
    2 * exp (9 / c ^ 2) * deriv (struweShape 1 1 c) (exp (9 / c ^ 2)) ≤
      struweShape 1 1 c (exp (9 / c ^ 2)) := by
  have hc₀ : 0 < c := by linarith
  have he1 : 1 ≤ exp (9 / c ^ 2) := one_le_exp (by positivity)
  have hP := (struweShape_one_mem_Icc_of_le_exp hc ⟨he1, le_rfl⟩).1
  have he2 := sq_le_three_div_two_of_le_exp hc (exp_pos _).le le_rfl
  have hd : deriv (struweShape 1 1 c) (exp (9 / c ^ 2)) = c / 3 := by
    rw [deriv_struweShape_one_exp le_rfl c (by positivity),
      show 9 / c ^ 2 = (3 / c) ^ 2 by ring, sqrt_sq (div_pos three_pos hc₀).le]
    field_simp
  rw [hd]
  nlinarith

/-- **The crossing point of the Struwe stretch.** For `7 ≤ c`, there is exactly one `x > 1` at
which the tangent of `P c = struweShape 1 1 c` passes through the origin, that is
`P c x = x * deriv (P c) x`, and it lies in `(exp (1 / (c + 1) ^ 2), exp (4 / c ^ 2))`. -/
theorem existsUnique_struweShape_one_eq_mul_deriv {c : ℝ} (hc : 7 ≤ c) :
    ∃ x ∈ Ioo (exp (1 / (c + 1) ^ 2)) (exp (4 / c ^ 2)),
      struweShape 1 1 c x = x * deriv (struweShape 1 1 c) x ∧
      ∀ y, 1 < y → struweShape 1 1 c y = y * deriv (struweShape 1 1 c) y → y = x := by
  have hc₀ : 0 < c := by linarith
  set a := exp (1 / (c + 1) ^ 2)
  set b := exp (4 / c ^ 2)
  have ha1 : 1 < a := one_lt_exp_iff.2 (by positivity)
  have hab : a < b := exp_lt_exp.2 <| by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hb9 : b ≤ exp (9 / c ^ 2) :=
    exp_le_exp.2 (div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hPa := struweShape_one_mem_Icc_of_le_exp hc ⟨ha1.le, hab.le.trans hb9⟩
  have hPb := struweShape_one_mem_Icc_of_le_exp hc ⟨(ha1.trans hab).le, hb9⟩
  have hb2 : b ≤ 3 / 2 := by
    have := sq_le_three_div_two_of_le_exp hc (exp_pos _).le hb9
    nlinarith [ha1.trans hab]
  have hda : deriv (struweShape 1 1 c) a = c + 1 := by
    rw [deriv_struweShape_one_exp le_rfl c (by positivity),
      (one_div_pow (c + 1) 2).symm, sqrt_sq (by positivity)]
    field_simp
  have hdb : deriv (struweShape 1 1 c) b = c / 2 := by
    rw [deriv_struweShape_one_exp le_rfl c (by positivity),
      show 4 / c ^ 2 = (2 / c) ^ 2 by ring, sqrt_sq (div_pos two_pos hc₀).le]
    field_simp
  set f := fun x ↦ struweShape 1 1 c x - x * deriv (struweShape 1 1 c) x
  have hf := strictMonoOn_struweShape_one_sub_mul_deriv c
  have hcont : ContinuousOn f (Icc a b) := by
    have := (continuousOn_mul_struweShape_sub_mul_deriv one_pos le_rfl 1 c).mono
      fun x (hx : x ∈ Icc a b) ↦ (ha1.trans_le hx.1 : x ∈ Ioi 1)
    simpa only [one_mul] using this
  have hfa : f a < 0 := by
    simp only [f, hda]
    nlinarith [hPa.2]
  have hfb : 0 < f b := by
    simp only [f, hdb]
    nlinarith [hPb.1]
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo hab.le hcont ⟨hfa, hfb⟩
  have hx1 : 1 < x := ha1.trans hx.1
  refine ⟨x, hx, sub_eq_zero.1 hfx, fun y hy hfy ↦ hf.injOn hy hx1 ?_⟩
  simp only [f] at hfx ⊢
  rw [hfx, hfy, sub_self]

/-- For `γ > 0` and every `c`, `x ↦ (1 - γ ^ 2 / 2) * P c x - x * deriv (P c) x`, with
`P c = struweShape 1 1 c`, is strictly increasing on `(1, exp (1 / γ ^ 2)]`: with
`s = √(log x)`, its derivative is `(1 - γ ^ 2 * s ^ 2) / (2 * s ^ 3)`. -/
theorem strictMonoOn_one_sub_mul_struweShape_one_sub_mul_deriv_of_pos {γ : ℝ} (hγ : 0 < γ)
    (c : ℝ) :
    StrictMonoOn
      (fun x ↦ (1 - γ ^ 2 / 2) * struweShape 1 1 c x - x * deriv (struweShape 1 1 c) x)
      (Ioc 1 (exp (1 / γ ^ 2))) := by
  have h := fun r (hr : 1 < r) ↦
    hasDerivAt_mul_struweShape_sub_mul_deriv one_pos le_rfl (1 - γ ^ 2 / 2) c hr
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 1 _)
    (fun r hr ↦ (h r hr.1).continuousAt.continuousWithinAt)
    (fun r hr ↦ (h r (by rw [interior_Ioc] at hr; exact hr.1)).hasDerivWithinAt) fun r hr ↦ ?_
  rw [interior_Ioc] at hr
  rw [div_one]
  have hL : 0 < log r := log_pos hr.1
  have hLγ : log r < 1 / γ ^ 2 := (log_lt_iff_lt_exp (by linarith [hr.1])).2 hr.2
  set t := 1 / √(log r)
  have ht : 0 < t := by positivity
  have ht2 : γ ^ 2 < t ^ 2 := by
    rw [div_pow, one_pow, sq_sqrt hL.le]
    exact (lt_one_div (pow_pos hγ 2) hL).2 hLγ
  nlinarith [mul_pos ht (sub_pos.2 ht2)]

/-- For `γ > 0` and `3 * γ ≤ c`, `x ↦ (1 - γ ^ 2 / 2) * P c x - x * deriv (P c) x`, with
`P c = struweShape 1 1 c`, is strictly increasing on `(1, exp (9 / c ^ 2)]`. -/
theorem strictMonoOn_one_sub_mul_struweShape_one_sub_mul_deriv {γ c : ℝ} (hγ : 0 < γ)
    (hc : 3 * γ ≤ c) :
    StrictMonoOn
      (fun x ↦ (1 - γ ^ 2 / 2) * struweShape 1 1 c x - x * deriv (struweShape 1 1 c) x)
      (Ioc 1 (exp (9 / c ^ 2))) :=
  (strictMonoOn_one_sub_mul_struweShape_one_sub_mul_deriv_of_pos hγ c).mono <|
    Ioc_subset_Ioc_right <| exp_le_exp.2 <| by
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith

/-- **The end of the Struwe stretch.** For `γ ∈ (0, 1)` and `7 ≤ c`, with
`P c = struweShape 1 1 c` and `x_e > 1` the point where `P c x_e = x_e * deriv (P c) x_e`,
there is exactly one `X ∈ (1, exp (9 / c ^ 2)]` with
`(1 - γ ^ 2 / 2) * P c X = X * deriv (P c) X`, and it lies in `(x_e, exp (9 / c ^ 2))`. -/
theorem existsUnique_one_sub_mul_struweShape_one_eq_mul_deriv {γ c : ℝ} (hγ : γ ∈ Ioo 0 1)
    (hc : 7 ≤ c) {xₑ : ℝ} (hxₑ : 1 < xₑ)
    (heq : struweShape 1 1 c xₑ = xₑ * deriv (struweShape 1 1 c) xₑ) :
    ∃ X ∈ Ioo xₑ (exp (9 / c ^ 2)),
      (1 - γ ^ 2 / 2) * struweShape 1 1 c X = X * deriv (struweShape 1 1 c) X ∧
      ∀ y ∈ Ioc 1 (exp (9 / c ^ 2)),
        (1 - γ ^ 2 / 2) * struweShape 1 1 c y = y * deriv (struweShape 1 1 c) y → y = X := by
  have hc₀ : 0 < c := by linarith
  set b := exp (9 / c ^ 2)
  have hb1 : 1 < b := one_lt_exp_iff.2 (by positivity)
  have hPb := struweShape_one_mem_Icc_of_le_exp hc ⟨hb1.le, le_rfl⟩
  have h2b : 2 * b * deriv (struweShape 1 1 c) b ≤ struweShape 1 1 c b :=
    two_mul_mul_deriv_struweShape_one_le hc
  have hxb : xₑ < b := by
    by_contra hbx
    have h : struweShape 1 1 c b - b * deriv (struweShape 1 1 c) b ≤
        struweShape 1 1 c xₑ - xₑ * deriv (struweShape 1 1 c) xₑ :=
      (strictMonoOn_struweShape_one_sub_mul_deriv c).monotoneOn hb1 hxₑ (not_lt.1 hbx)
    rw [← heq, sub_self] at h
    linarith [hPb.1]
  have hPx := struweShape_one_mem_Icc_of_le_exp hc ⟨hxₑ.le, hxb.le⟩
  set g := fun x ↦ (1 - γ ^ 2 / 2) * struweShape 1 1 c x - x * deriv (struweShape 1 1 c) x
  have hg := strictMonoOn_one_sub_mul_struweShape_one_sub_mul_deriv (c := c) hγ.1
    (by linarith [hγ.2])
  have hcont : ContinuousOn g (Icc xₑ b) :=
    (continuousOn_mul_struweShape_sub_mul_deriv one_pos le_rfl _ c).mono
      fun x (hx : x ∈ Icc xₑ b) ↦ (hxₑ.trans_le hx.1 : x ∈ Ioi 1)
  have hgx : g xₑ < 0 := by
    simp only [g, ← heq]
    nlinarith [hPx.1, hγ.1]
  have hgb : 0 < g b := by
    simp only [g]
    have h1 : 0 < 1 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
    nlinarith [mul_pos h1 (hc₀.trans_le hPb.1)]
  obtain ⟨X, hX, hgX⟩ := intermediate_value_Ioo hxb.le hcont ⟨hgx, hgb⟩
  have hX1 : X ∈ Ioc 1 b := ⟨hxₑ.trans hX.1, hX.2.le⟩
  refine ⟨X, hX, sub_eq_zero.1 hgX, fun y hy hgy ↦ hg.injOn hy hX1 ?_⟩
  simp only [g] at hgX ⊢
  rw [hgX, hgy, sub_self]

/-- For `γ ∈ (0, 1)` and `7 ≤ c`, with `P c = struweShape 1 1 c`, some
`X ∈ (1, exp (9 / c ^ 2)]` has `(1 - γ ^ 2 / 2) * P c X = X * deriv (P c) X`. -/
private theorem exists_mem_Ioc_one_sub_mul_struweShape_one_eq_mul_deriv {γ c : ℝ}
    (hγ : γ ∈ Ioo 0 1) (hc : 7 ≤ c) :
    ∃ X ∈ Ioc 1 (exp (9 / c ^ 2)),
      (1 - γ ^ 2 / 2) * struweShape 1 1 c X = X * deriv (struweShape 1 1 c) X := by
  obtain ⟨xₑ, hxₑ, heq, -⟩ := existsUnique_struweShape_one_eq_mul_deriv hc
  have hxₑ1 : 1 < xₑ := (one_lt_exp_iff.2 (by positivity)).trans hxₑ.1
  obtain ⟨X, hX, hgX, -⟩ :=
    existsUnique_one_sub_mul_struweShape_one_eq_mul_deriv hγ hc hxₑ1 heq
  exact ⟨X, ⟨hxₑ1.trans hX.1, hX.2.le⟩, hgX⟩

/-- **The end of the Struwe stretch.** With `P c = struweShape 1 1 c`, `struweStretchEnd γ c`
is a zero in `(1, exp (9 / c ^ 2)]` of `x ↦ (1 - γ ^ 2 / 2) * P c x - x * deriv (P c) x`, chosen
by `Function.invFunOn`, if there is one (otherwise it is an unspecified real number). For
`γ ∈ (0, 1)` and `7 ≤ c` it is the only such zero (`eq_struweStretchEnd`), and
`x ∈ (1, exp (9 / c ^ 2)]` satisfies `P c x - x * deriv (P c) x ≤ γ ^ 2 / 2 * P c x` exactly
when `x ≤ struweStretchEnd γ c` (`sep_struweShape_one_sub_mul_deriv_le_eq_Ioc`). -/
noncomputable def struweStretchEnd (γ c : ℝ) : ℝ :=
  Function.invFunOn
    (fun x ↦ (1 - γ ^ 2 / 2) * struweShape 1 1 c x - x * deriv (struweShape 1 1 c) x)
    (Ioc 1 (exp (9 / c ^ 2))) 0

/-- The body of `struweStretchEnd`. -/
theorem struweStretchEnd_def (γ c : ℝ) :
    struweStretchEnd γ c =
      Function.invFunOn
        (fun x ↦ (1 - γ ^ 2 / 2) * struweShape 1 1 c x - x * deriv (struweShape 1 1 c) x)
        (Ioc 1 (exp (9 / c ^ 2))) 0 := (rfl)

/-- For `γ ∈ (0, 1)` and `7 ≤ c`, the end of the Struwe stretch lies in
`(1, exp (9 / c ^ 2)]`. -/
theorem struweStretchEnd_mem_Ioc {γ c : ℝ} (hγ : γ ∈ Ioo 0 1) (hc : 7 ≤ c) :
    struweStretchEnd γ c ∈ Ioc 1 (exp (9 / c ^ 2)) := by
  obtain ⟨X, hX, hgX⟩ := exists_mem_Ioc_one_sub_mul_struweShape_one_eq_mul_deriv hγ hc
  rw [struweStretchEnd_def]
  exact (Function.invFunOn_pos (f := fun x ↦
    (1 - γ ^ 2 / 2) * struweShape 1 1 c x - x * deriv (struweShape 1 1 c) x)
    ⟨X, hX, sub_eq_zero.2 hgX⟩).1

/-- For `γ ∈ (0, 1)` and `7 ≤ c`, the end `X` of the Struwe stretch satisfies
`(1 - γ ^ 2 / 2) * P c X = X * deriv (P c) X`, where `P c = struweShape 1 1 c`. -/
theorem one_sub_mul_struweShape_one_struweStretchEnd_eq_mul_deriv {γ c : ℝ}
    (hγ : γ ∈ Ioo 0 1) (hc : 7 ≤ c) :
    (1 - γ ^ 2 / 2) * struweShape 1 1 c (struweStretchEnd γ c) =
      struweStretchEnd γ c * deriv (struweShape 1 1 c) (struweStretchEnd γ c) := by
  obtain ⟨X, hX, hgX⟩ := exists_mem_Ioc_one_sub_mul_struweShape_one_eq_mul_deriv hγ hc
  rw [struweStretchEnd_def]
  exact sub_eq_zero.1 (Function.invFunOn_pos (f := fun x ↦
    (1 - γ ^ 2 / 2) * struweShape 1 1 c x - x * deriv (struweShape 1 1 c) x)
    ⟨X, hX, sub_eq_zero.2 hgX⟩).2

/-- For `γ ∈ (0, 1)` and `7 ≤ c`, the end of the Struwe stretch is the only
`y ∈ (1, exp (9 / c ^ 2)]` with `(1 - γ ^ 2 / 2) * P c y = y * deriv (P c) y`, where
`P c = struweShape 1 1 c`. -/
theorem eq_struweStretchEnd {γ c y : ℝ} (hγ : γ ∈ Ioo 0 1) (hc : 7 ≤ c)
    (hy : y ∈ Ioc 1 (exp (9 / c ^ 2)))
    (hgy : (1 - γ ^ 2 / 2) * struweShape 1 1 c y = y * deriv (struweShape 1 1 c) y) :
    y = struweStretchEnd γ c := by
  have h := (strictMonoOn_one_sub_mul_struweShape_one_sub_mul_deriv (c := c) hγ.1
    (by linarith [hγ.2])).injOn.leftInvOn_invFunOn hy
  simp only [hgy, sub_self] at h
  rw [struweStretchEnd_def]
  exact h.symm

/-- For `γ ∈ (0, 1)` and `7 ≤ c`, the end of the Struwe stretch lies beyond the point
`xₑ > 1` where `P c xₑ = xₑ * deriv (P c) xₑ`, and before `exp (9 / c ^ 2)`, where
`P c = struweShape 1 1 c`. -/
theorem struweStretchEnd_mem_Ioo {γ c : ℝ} (hγ : γ ∈ Ioo 0 1) (hc : 7 ≤ c) {xₑ : ℝ}
    (hxₑ : 1 < xₑ) (heq : struweShape 1 1 c xₑ = xₑ * deriv (struweShape 1 1 c) xₑ) :
    struweStretchEnd γ c ∈ Ioo xₑ (exp (9 / c ^ 2)) := by
  obtain ⟨X, hX, hgX, -⟩ :=
    existsUnique_one_sub_mul_struweShape_one_eq_mul_deriv hγ hc hxₑ heq
  rwa [← eq_struweStretchEnd hγ hc ⟨hxₑ.trans hX.1, hX.2.le⟩ hgX]

/-- For `γ ∈ (0, 1)`, `7 ≤ c` and `x ∈ (1, exp (9 / c ^ 2)]`, with `P c = struweShape 1 1 c`,
`P c x - x * deriv (P c) x ≤ γ ^ 2 / 2 * P c x` if and only if `x` is at most the end of the
Struwe stretch. -/
theorem struweShape_one_sub_mul_deriv_le_iff_le_struweStretchEnd {γ c x : ℝ}
    (hγ : γ ∈ Ioo 0 1) (hc : 7 ≤ c) (hx : x ∈ Ioc 1 (exp (9 / c ^ 2))) :
    struweShape 1 1 c x - x * deriv (struweShape 1 1 c) x ≤ γ ^ 2 / 2 * struweShape 1 1 c x ↔
      x ≤ struweStretchEnd γ c := by
  have hg := (strictMonoOn_one_sub_mul_struweShape_one_sub_mul_deriv (c := c) hγ.1
    (by linarith [hγ.2])).le_iff_le hx (struweStretchEnd_mem_Ioc hγ hc)
  simp only [one_sub_mul_struweShape_one_struweStretchEnd_eq_mul_deriv hγ hc, sub_self] at hg
  rw [← hg]
  constructor <;> intro h <;> linarith

/-- **The Struwe stretch.** For `γ ∈ (0, 1)` and `7 ≤ c`, with `P c = struweShape 1 1 c`, the
points `x ∈ (1, exp (9 / c ^ 2)]` with `P c x - x * deriv (P c) x ≤ γ ^ 2 / 2 * P c x` form
the interval `(1, struweStretchEnd γ c]`. -/
theorem sep_struweShape_one_sub_mul_deriv_le_eq_Ioc {γ c : ℝ} (hγ : γ ∈ Ioo 0 1)
    (hc : 7 ≤ c) :
    {x ∈ Ioc 1 (exp (9 / c ^ 2)) |
        struweShape 1 1 c x - x * deriv (struweShape 1 1 c) x ≤
          γ ^ 2 / 2 * struweShape 1 1 c x} =
      Ioc 1 (struweStretchEnd γ c) := by
  ext x
  rw [mem_sep_iff]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx.1, (struweShape_one_sub_mul_deriv_le_iff_le_struweStretchEnd hγ hc hx).1 h⟩
  · rintro ⟨hx1, hxX⟩
    have hx : x ∈ Ioc 1 (exp (9 / c ^ 2)) :=
      ⟨hx1, hxX.trans (struweStretchEnd_mem_Ioc hγ hc).2⟩
    exact ⟨hx, (struweShape_one_sub_mul_deriv_le_iff_le_struweStretchEnd hγ hc hx).2 hxX⟩

/-- **The margin of the Struwe stretch.** For `0 < δ` and `7 * δ ≤ c`, at every
`r ∈ (δ, δ * exp (9 * δ ^ 2 / c ^ 2)]` the leaf `shapeGraph (struweShape δ 1 c)` has the
margin `1 / 10` at `(struweShape δ 1 c r ^ 2, r ^ 2)`. -/
theorem isShapeLevelMarginAt_struweShape_of_le_exp {δ c r : ℝ} (hδ : 0 < δ) (hc : 7 * δ ≤ c)
    (hr : r ∈ Ioc δ (δ * exp (9 * δ ^ 2 / c ^ 2))) :
    IsShapeLevelMarginAt (1 / 10) (shapeGraph (struweShape δ 1 c))
      (struweShape δ 1 c r ^ 2, r ^ 2) := by
  have hc₀ : 0 < c := by linarith
  set L := 9 * δ ^ 2 / c ^ 2 with hL
  have hlog : log (δ * exp L / δ) = L := by rw [mul_div_cancel_left₀ _ hδ.ne', log_exp]
  have hs : √L = 3 * δ / c := by
    rw [show L = (3 * δ / c) ^ 2 by rw [hL]; ring, sqrt_sq (by positivity)]
  have he : exp L ≤ 5 / 4 := by
    have h := sq_le_three_div_two_of_le_exp (c := c / δ) (x := exp L) ((le_div_iff₀ hδ).2 hc)
      (exp_pos _).le (le_of_eq (congrArg exp (by rw [hL]; field_simp)))
    nlinarith [exp_pos L]
  have hR : δ * exp L ≤ 5 / 4 * δ := by nlinarith
  have hc₄ : (7 * δ) ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (by positivity) hc 4
  refine (isShapeLevelMarginAt_struweShape_of_le_of_mem_Ioc hδ le_rfl
    (struweShape_one_apply_self δ c).ge ?_ ?_ hr).mono ?_
  · rw [hlog, hs, show 4 * (δ * exp L) * (3 * δ / c) = 12 * (δ * exp L) * δ / c by ring,
      div_le_iff₀ hc₀]
    nlinarith
  · rw [hlog, hs, div_pow,
      show 4 * (δ * exp L) * ((3 * δ) ^ 3 / c ^ 3) = 108 * (δ * exp L) * δ ^ 3 / c ^ 3 by ring,
      div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hδ 3]
  · rw [hlog]
    have hL₁ : L ≤ 1 / 4 := by
      rw [hL, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    exact one_div_le_one_div_of_le (by positivity) (by linarith)

end SymplecticGeometry

end
