/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Margin

import SymplecticGeometry.Analysis.Calculus.IteratedDeriv.Lemmas
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.SpecialShape

/-!
# Margins of the explicit leaves

Margins in the sense of `SymplecticGeometry.IsShapeLevelMarginAt` of the explicit leaves of
Cieliebak and Eliashberg's model handle, in the shape coordinates `(s, t)`.

* `SymplecticGeometry.isShapeLevelMarginAt_snd`: the level function `Prod.snd`, whose levels
  are the cylinders `t = const`, has the margin `1 / 2` at every point. Its slope `c` and its
  curvature `κ` vanish, so the condition reads `ε (a + b) ≤ a / 2 + b`.
* `SymplecticGeometry.isShapeLevelMarginAt_mul_snd_sub_fst`: for `0 < a`, the level function
  `a t - s`, whose levels are the standard leaves `s = a t + const`, has the margin
  `(a - 1) / (2 a)` at every point; for the standard level `64 t - s` this is `63 / 128`. Here
  `c = 1 / a` and `κ = 0`.

Both functions are linear, so their second derivatives vanish and the margins come from the
definition directly. By `SymplecticGeometry.isShapeLevelMarginAt_comp_iff`, the same margins
hold for `g` of these functions, for `g` `C²` with positive derivative.

The leaves `S`, `Q` and `L` are graphs `R = χ r` over `r` with `0 < χ r` and `0 < χ'`, so their
margins follow from `SymplecticGeometry.isShapeLevelMarginAt_shapeGraph_iff`, at the point
`(χ r ², r ²)`:

* `SymplecticGeometry.isShapeLevelMarginAt_sqrt_mul_sq_add`: for `0 < a`, the leaf
  `√(a r² + c)` has the margin `(a - 1) / (2 a)` wherever `0 < a r² + c`, with equality in
  both conditions; `SymplecticGeometry.isShapeLevelMarginAt_sqrt` is the leaf `S`,
  `√(ℓ² + a r²)`.
* `SymplecticGeometry.isShapeLevelMarginAt_quadratic`: the leaf `Q`,
  `ℓ + b r + c r² / (2 ℓ)`, has the margin `ε` for `ε ≤ (c - 1) / (2 c)` and `2 c ε b ≤ b³`.
* `SymplecticGeometry.isShapeLevelMarginAt_linear`: the leaf `L`, `ℓ + d r`, has the margin
  `(1 - θ) d² / (2 (1 + d²))` where `r ≤ θ ℓ d³`.

These are quantitative forms of the `i`-convexity of the same shapes,
`SymplecticGeometry.isConvexShapeAt_sqrt`, `SymplecticGeometry.isConvexShapeAt_quadratic` and
`SymplecticGeometry.isConvexShapeAt_linear` (Cieliebak and Eliashberg's Lemma 4.17 (a), (b),
(e)). None of the margins depends on `ℓ`.

Written as graphs `r = ρ R` over `R`, the leaves `L` and `S` keep these margins, by
`SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_iff_shapeGraph`:
`SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_linear` for the line
`r = (R - ℓ) / d`, where `R - ℓ ≤ θ ℓ d⁴`, and
`SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_sqrt_sq_sub` for the standard leaf
`r = √(R² - m²) / 8`, with the margin `63 / 128`. The cylinder `r = c` over `R` has the margin
`1 / 2` (`SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_const`), read off
`SymplecticGeometry.isShapeLevelMarginAt_shapeGraphOverR_iff`.

The margins are those of the cylinders, the standard leaves and the leaves `S`, `Q`, `L` in
Cieliebak and Eliashberg's Lemma 4.32 (a), (b), (e), measured as in their Proposition 4.30.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.7
-/

public section

namespace SymplecticGeometry

/-- **The margin of the cylinders.** The level function `Prod.snd`, whose levels are the
cylinders `t = const`, has the margin `1 / 2` at every point of the plane. -/
theorem isShapeLevelMarginAt_snd (q : ℝ × ℝ) : IsShapeLevelMarginAt (1 / 2) Prod.snd q := by
  have hD : fderiv ℝ (Prod.snd : ℝ × ℝ → ℝ) = fun _ ↦ ContinuousLinearMap.snd ℝ ℝ ℝ :=
    funext fun _ ↦ fderiv_snd
  refine ⟨by simp [hD], fun a b S _ hb _ _ _ ↦ ?_⟩
  simp only [hD, fderiv_fun_const, ContinuousLinearMap.coe_snd', Pi.zero_apply,
    zero_apply]
  linarith

/-- **The margin of the standard leaves.** For `0 < a`, the level function `a t - s`, whose
levels are the standard leaves `s = a t + const`, has the margin `(a - 1) / (2 a)` at every
point of the plane. For the standard level `64 t - s` this margin is `63 / 128`. -/
theorem isShapeLevelMarginAt_mul_snd_sub_fst {a : ℝ} (ha : 0 < a) (q : ℝ × ℝ) :
    IsShapeLevelMarginAt ((a - 1) / (2 * a)) (fun q ↦ a * q.2 - q.1) q := by
  set L : ℝ × ℝ →L[ℝ] ℝ := a • ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
  have hL : (fun q : ℝ × ℝ ↦ a * q.2 - q.1) = L := by
    ext q
    simp [L]
  have hD : fderiv ℝ (fun q : ℝ × ℝ ↦ a * q.2 - q.1) = fun _ ↦ L := by
    rw [hL]
    exact funext fun _ ↦ L.fderiv
  have h₁ : L (1, 0) = -1 := by simp [L]
  have h₂ : L (0, 1) = a := by simp [L]
  refine ⟨by simp [hD, h₂, ha], fun u v S _ hv _ _ _ ↦ ?_⟩
  simp only [hD, h₁, h₂, fderiv_fun_const, Pi.zero_apply, zero_apply, mul_zero, add_zero,
    zero_div, zero_mul]
  have hε : (a - 1) / (2 * a) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  have e : (1 - - -1 / a) * u / 2 = (a - 1) / (2 * a) * u := by
    field_simp
  rw [e]
  linarith [mul_le_mul_of_nonneg_right hε hv]

/-- **The margin of the square-root leaves.** For `0 < a`, `0 < r` and `0 < a r² + c`, the leaf
`R = √(a r² + c)` has the margin `(a - 1) / (2 a)` at the point over `r`, that of the standard
leaf `s = a t + c` through it. Both inequalities of `isShapeLevelMarginAt_shapeGraph_iff` are
equalities at this margin. -/
theorem isShapeLevelMarginAt_sqrt_mul_sq_add {a c r : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hc : 0 < a * r ^ 2 + c) :
    IsShapeLevelMarginAt ((a - 1) / (2 * a)) (shapeGraph fun r ↦ √(a * r ^ 2 + c))
      (a * r ^ 2 + c, r ^ 2) := by
  have hS : 0 < √(a * r ^ 2 + c) := Real.sqrt_pos.2 hc
  have hSS : √(a * r ^ 2 + c) ^ 2 = a * r ^ 2 + c := Real.sq_sqrt hc.le
  have hχ : ContDiffAt ℝ 2 (fun r ↦ √(a * r ^ 2 + c)) r := ContDiffAt.sqrt (by fun_prop) hc.ne'
  have h₁ := Real.deriv_sqrt_mul_sq_add a c r
  have h₂ := Real.iteratedDeriv_two_sqrt_mul_sq_add hc.ne'
  have hd : 0 < deriv (fun r ↦ √(a * r ^ 2 + c)) r := by rw [h₁]; positivity
  have h := isShapeLevelMarginAt_shapeGraph_iff (ε := (a - 1) / (2 * a)) hχ hr hS hd
  rw [hSS] at h
  refine h.2 ⟨le_of_eq ?_, le_of_eq ?_⟩
  · rw [h₁]
    field_simp
  · rw [h₁, h₂]
    -- Write `c` as `S ^ 2 - a r ^ 2`, `S` the value of the leaf.
    generalize √(a * r ^ 2 + c) = S at hS hSS ⊢
    obtain rfl : c = S ^ 2 - a * r ^ 2 := by linarith
    field_simp
    ring

/-- **The margin of the leaf `S`.** For `0 < a`, `0 < r` and any `ℓ`, the leaf
`R = √(ℓ² + a r²)` has the margin `(a - 1) / (2 a)` at the point over `r`, that of the standard
leaf `s = a t + ℓ²`, which it is. -/
theorem isShapeLevelMarginAt_sqrt {a ℓ r : ℝ} (ha : 0 < a) (hr : 0 < r) :
    IsShapeLevelMarginAt ((a - 1) / (2 * a)) (shapeGraph fun r ↦ √(ℓ ^ 2 + a * r ^ 2))
      (ℓ ^ 2 + a * r ^ 2, r ^ 2) := by
  simp only [add_comm (ℓ ^ 2)]
  exact isShapeLevelMarginAt_sqrt_mul_sq_add ha hr (by positivity)

/-- **The margin of the leaf `Q`.** For `0 < ℓ`, `0 ≤ b`, `0 < c` and `0 < r`, the leaf
`R = ℓ + b r + c r² / (2 ℓ)` has the margin `ε` at the point over `r` whenever
`ε ≤ (c - 1) / (2 c)` and `2 c ε b ≤ b³`. For `0 < b` the largest such `ε` is
`min (c - 1) (b²) / (2 c)`, and for `b = 0` it is `(c - 1) / (2 c)`. The second condition
comes from the region near `r = 0`, where the leaf is close to the line of slope `b`, whose
margin is of order `b²` (`isShapeLevelMarginAt_linear`). With the constants
`b = γ (a - 1) / 16` and `c = (1 + a) / 2` of `quadratic_lt_sqrt_of_mul_sq_le`, this margin is
of order `γ²`. -/
theorem isShapeLevelMarginAt_quadratic {ε ℓ b c r : ℝ} (hℓ : 0 < ℓ) (hb : 0 ≤ b) (hc : 0 < c)
    (hr : 0 < r) (hεc : ε ≤ (c - 1) / (2 * c)) (hεb : 2 * c * ε * b ≤ b ^ 3) :
    IsShapeLevelMarginAt ε (shapeGraph fun r ↦ ℓ + b * r + c * r ^ 2 / (2 * ℓ))
      ((ℓ + b * r + c * r ^ 2 / (2 * ℓ)) ^ 2, r ^ 2) := by
  have hχ : ContDiffAt ℝ 2 (fun r ↦ ℓ + b * r + c * r ^ 2 / (2 * ℓ)) r := by fun_prop
  have h₁ := deriv_quadratic ℓ b c r
  have hcrℓ : 0 ≤ c * r / ℓ := by positivity
  have hℓχ : ℓ ≤ ℓ + b * r + c * r ^ 2 / (2 * ℓ) := by
    have : 0 ≤ c * r ^ 2 / (2 * ℓ) := by positivity
    nlinarith
  have hχ₀ : 0 < ℓ + b * r + c * r ^ 2 / (2 * ℓ) := hℓ.trans_le hℓχ
  have hχ'₀ : 0 < b + c * r / ℓ := by positivity
  refine (isShapeLevelMarginAt_shapeGraph_iff hχ hr hχ₀ (by rwa [h₁])).2 ?_
  rw [h₁, iteratedDeriv_two_quadratic]
  set χ := ℓ + b * r + c * r ^ 2 / (2 * ℓ)
  set χ' := b + c * r / ℓ with hχ'def
  -- `1 ≤ c (1 - 2 ε)`, from the bound on `ε`.
  have hc₁ : 1 ≤ c * (1 - 2 * ε) := by
    rw [le_div_iff₀ (by positivity)] at hεc
    linarith
  have hε₁ : 0 ≤ 1 - 2 * ε := by
    by_contra h
    nlinarith
  constructor
  · -- `r ≤ (1 - 2 ε) χ' χ`, from `c r ≤ χ' χ`.
    have hcr : c * r ≤ χ' * χ := by
      have e : c * r = c * r / ℓ * ℓ := by field_simp
      rw [e]
      nlinarith
    have key : r ≤ (1 - 2 * ε) * χ' * χ := by
      nlinarith [mul_le_mul_of_nonneg_left hcr hε₁]
    rw [← sub_nonneg]
    have e : χ' / r - 1 / χ - 2 * ε * χ' / r = ((1 - 2 * ε) * χ' * χ - r) / (r * χ) := by
      field_simp
      ring
    rw [e]
    exact div_nonneg (by linarith) (by positivity)
  · -- `2 ε c / ℓ ≤ c / ℓ - 1 / χ` and `2 ε b ≤ (1 - 2 ε) χ'³`.
    have hA : 2 * ε * (c / ℓ) ≤ c / ℓ - 1 / χ := by
      have : 1 / χ ≤ 1 / ℓ := one_div_le_one_div_of_le hℓ hℓχ
      have : 1 / ℓ ≤ c * (1 - 2 * ε) / ℓ := div_le_div_of_nonneg_right hc₁ hℓ.le
      have e : c * (1 - 2 * ε) / ℓ = c / ℓ - 2 * ε * (c / ℓ) := by ring
      linarith
    have hB : 2 * ε * b ≤ (1 - 2 * ε) * χ' ^ 3 := by
      have h3 : b ^ 3 ≤ χ' ^ 3 := pow_le_pow_left₀ hb (by linarith) 3
      have : b ^ 3 ≤ c * (1 - 2 * ε) * χ' ^ 3 := by
        nlinarith [mul_le_mul hc₁ h3 (pow_nonneg hb 3) (by positivity)]
      have : c * (2 * ε * b) ≤ c * ((1 - 2 * ε) * χ' ^ 3) := by nlinarith
      exact le_of_mul_le_mul_left this hc
    have e : 2 * ε * (χ' ^ 3 + χ') / r =
        2 * ε * (c / ℓ) + 2 * ε * b / r + 2 * ε * χ' ^ 3 / r := by
      rw [hχ'def]
      field_simp
      ring
    rw [e]
    have : 2 * ε * b / r ≤ (1 - 2 * ε) * χ' ^ 3 / r := div_le_div_of_nonneg_right hB hr.le
    have e' : (1 - 2 * ε) * χ' ^ 3 / r = χ' ^ 3 / r - 2 * ε * χ' ^ 3 / r := by ring
    linarith

/-- **The margin of the leaf `L`.** For `0 < ℓ`, `0 < d`, `0 < r` and `r ≤ θ ℓ d³`, the line
`R = ℓ + d r` has the margin `(1 - θ) d² / (2 (1 + d²))` at the point over `r`. Here `θ` says how
far `r` lies inside the interval `(0, ℓ d³)` on which the line is an `i`-convex shape
(`isConvexShapeAt_linear`). The hypotheses force `0 < θ`, and the margin is positive only for
`θ < 1`, which is the intended case. -/
theorem isShapeLevelMarginAt_linear {θ ℓ d r : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d) (hr : 0 < r)
    (hrθ : r ≤ θ * ℓ * d ^ 3) :
    IsShapeLevelMarginAt ((1 - θ) * d ^ 2 / (2 * (1 + d ^ 2))) (shapeGraph fun r ↦ ℓ + d * r)
      ((ℓ + d * r) ^ 2, r ^ 2) := by
  have hχ : ContDiffAt ℝ 2 (fun r ↦ ℓ + d * r) r := by fun_prop
  have h₁ : deriv (fun r ↦ ℓ + d * r) r = d := by simp
  have hχ₀ : 0 < ℓ + d * r := by positivity
  have hθ : 0 < θ := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 h) hℓ.le) (pow_pos hd 3).le]
  refine (isShapeLevelMarginAt_shapeGraph_iff hχ hr hχ₀ (by rwa [h₁])).2 ?_
  rw [h₁, iteratedDeriv_two_const_add_mul]
  constructor
  · -- `r (1 + d²) ≤ (1 + θ d²) d (ℓ + d r)`, after multiplication by `θ d²`.
    have key : r * (1 + d ^ 2) ≤ (1 + θ * d ^ 2) * d * (ℓ + d * r) := by
      have h₁ : r * (1 + θ * d ^ 4) ≤ θ * d ^ 2 * (d * (ℓ + d * r)) := by nlinarith
      have h₂ : θ * d ^ 2 * (r * (1 + d ^ 2)) ≤
          θ * d ^ 2 * ((1 + θ * d ^ 2) * d * (ℓ + d * r)) := by
        nlinarith [mul_le_mul_of_nonneg_left h₁ (by positivity : (0 : ℝ) ≤ 1 + θ * d ^ 2),
          mul_pos (mul_pos hθ hθ) (mul_pos (pow_pos hd 6) hr)]
      exact le_of_mul_le_mul_left h₂ (by positivity)
    rw [← sub_nonneg]
    have e : d / r - 1 / (ℓ + d * r) - 2 * ((1 - θ) * d ^ 2 / (2 * (1 + d ^ 2))) * d / r =
        ((1 + θ * d ^ 2) * d * (ℓ + d * r) - r * (1 + d ^ 2)) /
          ((1 + d ^ 2) * r * (ℓ + d * r)) := by
      field_simp
      ring
    rw [e]
    exact div_nonneg (by linarith) (by positivity)
  · -- `r ≤ θ d³ (ℓ + d r)`.
    rw [← sub_nonneg]
    have e : 0 + d ^ 3 / r - 1 / (ℓ + d * r) -
        2 * ((1 - θ) * d ^ 2 / (2 * (1 + d ^ 2))) * (d ^ 3 + d) / r =
        (θ * d ^ 3 * (ℓ + d * r) - r) / (r * (ℓ + d * r)) := by
      field_simp
      ring
    rw [e]
    refine div_nonneg ?_ (by positivity)
    nlinarith [mul_pos (mul_pos hθ (pow_pos hd 4)) hr]

open Filter in
/-- **The margin of the leaf `L` over `R`.** For `0 < ℓ`, `0 < d`, `ℓ < R` and
`R - ℓ ≤ θ ℓ d⁴`, the line `r = (R - ℓ) / d` has the margin `(1 - θ) d² / (2 (1 + d²))` at the
point over `R`: it is the leaf `R = ℓ + d r` of `isShapeLevelMarginAt_linear` at
`r = (R - ℓ) / d`, written over `R`. -/
theorem isShapeLevelMarginAt_shapeGraphOverR_linear {θ ℓ d R : ℝ} (hℓ : 0 < ℓ) (hd : 0 < d)
    (hR : ℓ < R) (hRθ : R - ℓ ≤ θ * ℓ * d ^ 4) :
    IsShapeLevelMarginAt ((1 - θ) * d ^ 2 / (2 * (1 + d ^ 2)))
      (shapeGraphOverR fun R ↦ (R - ℓ) / d) (R ^ 2, ((R - ℓ) / d) ^ 2) := by
  have hr : 0 < (R - ℓ) / d := div_pos (by linarith) hd
  have hχ : ℓ + d * ((R - ℓ) / d) = R := by field_simp; ring
  have h := isShapeLevelMarginAt_linear (θ := θ) hℓ hd hr (by
    rw [div_le_iff₀ hd]; linarith)
  have h' := (isShapeLevelMarginAt_shapeGraphOverR_iff_shapeGraph (ρ := fun R ↦ (R - ℓ) / d)
    (χ := fun r ↦ ℓ + d * r) (by fun_prop) hr (by positivity) (by simpa using hd)
    (Eventually.of_forall fun r' ↦ by field_simp; ring)).2 h
  simpa only [hχ] using h'

/-- **The margin of a cylinder over `R`.** For `0 < R` and `0 < c`, the cylinder `r = c`, the
graph over `R` of a constant, has the margin `1 / 2` at its point over `R`. -/
theorem isShapeLevelMarginAt_shapeGraphOverR_const {c R : ℝ} (hR : 0 < R) (hc : 0 < c) :
    IsShapeLevelMarginAt (1 / 2) (shapeGraphOverR fun _ ↦ c) (R ^ 2, c ^ 2) := by
  rw [isShapeLevelMarginAt_shapeGraphOverR_iff contDiffAt_const hR hc]
  norm_num [iteratedDeriv_succ]

open Filter Topology in
/-- **The margin of the standard leaf over `R`.** For `0 < R` and `m² < R²`, the leaf
`r = √(R² - m²) / 8` has the margin `63 / 128` at the point over `R`: it is the leaf
`R = √(m² + 64 r²)` of `isShapeLevelMarginAt_sqrt`, written over `R`. -/
theorem isShapeLevelMarginAt_shapeGraphOverR_sqrt_sq_sub {m R : ℝ} (hR : 0 < R)
    (hmR : m ^ 2 < R ^ 2) :
    IsShapeLevelMarginAt (63 / 128) (shapeGraphOverR fun R ↦ √(R ^ 2 - m ^ 2) / 8)
      (R ^ 2, (√(R ^ 2 - m ^ 2) / 8) ^ 2) := by
  have hpos : 0 < R ^ 2 - m ^ 2 := by linarith
  set r := √(R ^ 2 - m ^ 2) / 8
  have hr : 0 < r := by positivity
  have hr2 : 64 * r ^ 2 = R ^ 2 - m ^ 2 := by
    simp only [r, div_pow, Real.sq_sqrt hpos.le]; ring
  have hχ : √(m ^ 2 + 64 * r ^ 2) = R := by
    rw [hr2, show m ^ 2 + (R ^ 2 - m ^ 2) = R ^ 2 by ring, Real.sqrt_sq hR.le]
  have hd : 0 < deriv (fun r ↦ √(m ^ 2 + 64 * r ^ 2)) r := by
    rw [show (fun r ↦ √(m ^ 2 + 64 * r ^ 2)) = fun r ↦ √(64 * r ^ 2 + m ^ 2) by
      funext; ring_nf, Real.deriv_sqrt_mul_sq_add]
    positivity
  -- Near `r`, the leaf over `R` is the inverse of the leaf over `r`.
  have hinv : ∀ᶠ r' in 𝓝 r, √(√(m ^ 2 + 64 * r' ^ 2) ^ 2 - m ^ 2) / 8 = r' :=
    (lt_mem_nhds hr).mono fun r' hr' ↦ by
      rw [Real.sq_sqrt (by positivity), show m ^ 2 + 64 * r' ^ 2 - m ^ 2 = (8 * r') ^ 2 by ring,
        Real.sqrt_sq (by linarith)]
      ring
  have h₀ : IsShapeLevelMarginAt (63 / 128) (shapeGraph fun r ↦ √(m ^ 2 + 64 * r ^ 2))
      (√(m ^ 2 + 64 * r ^ 2) ^ 2, r ^ 2) := by
    rw [Real.sq_sqrt (by positivity)]
    have h := isShapeLevelMarginAt_sqrt (a := 64) (ℓ := m) (by norm_num) hr
    norm_num at h ⊢
    exact h
  have h' := (isShapeLevelMarginAt_shapeGraphOverR_iff_shapeGraph (ε := 63 / 128)
    (ρ := fun R ↦ √(R ^ 2 - m ^ 2) / 8) (χ := fun r ↦ √(m ^ 2 + 64 * r ^ 2))
    (ContDiffAt.sqrt (by fun_prop) (by positivity)) hr (by positivity) hd hinv).2 h₀
  simpa only [hχ] using h'

end SymplecticGeometry

end
