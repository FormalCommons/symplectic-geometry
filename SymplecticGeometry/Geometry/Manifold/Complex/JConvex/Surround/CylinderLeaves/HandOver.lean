/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.NearBottom

/-!
# The hand-over of the cylinder leaves

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), for the leaves `u`
with `u₀ + η < u ≤ u_T`. There the radius `R_p u = smoothedMax w_R (R₀ u) (R_a u - a)` of the
profile `P_u R = P (R - R_p u) + S (R - R_s u)` (`CylinderLeaves/Profile.lean`) is `R₀ u ≤ R_T`
(`smoothedMax_sub_eqOn_Iic` and `exists_cylinderBendRadius`), and beyond `R_q` the leaf over `R`
is the standard leaf `st u R = √(R² - u) / 8`, of slope below `1 / 8`
(`SymplecticGeometry.deriv_sqrt_sq_sub_div_eight_lt`, from `hasDerivAt_sqrt_sq_sub_div_eight` of
`CylinderLeaves/NearBottom.lean`) and at most `R / 8 + δ` for `u ≥ -64 δ²`
(`SymplecticGeometry.sqrt_sq_sub_div_eight_le`). The leaf is
`ρ u R = smoothedMin w (st u R) (q u R)` with the curve `q = cylinderCurve w_Q c V Q P_u`
(`CylinderLeaves/Curve.lean`).

* `SymplecticGeometry.cylinderCurve_eq_smoothedMin_add`: `q u` is the smoothed minimum, of
  width `w_Q`, of `c u + Q + k₁` and `c u + P_u + k₂` for two constants `k₁, k₂ ∈ [0, δ / 100]`.
* With the shifts, `q u` satisfies the criterion over `R` where it is less than `w` above `st u`
  by `isConvexShapeOverRAt_smoothedMin_of_lt_add` (`Surround/ConvexShape/SmoothedMax.lean`), if
  each of the two curves does wherever it is below `st u + 2 w`. That holds for `x + Q`, on the
  gentle bend and the straight part of `Q`
  (`SymplecticGeometry.isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_left`), and
  for `x + P_u`, on its sharp bend and its straight part, for a shift `x ≤ δ / 32 + δ / 100`
  (`SymplecticGeometry.isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_right`).
* `SymplecticGeometry.sqrt_sq_sub_div_eight_add_le_const_add_left` and
  `SymplecticGeometry.sqrt_sq_sub_div_eight_add_le_const_add_right`: from `C_L` on, both curves
  are at least `st u + 2 w`; then the leaf is `st u`
  (`SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_smoothedMin_eq`).
* `SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_le`: below `C_L` the leaf is at most
  `C_L / 8 + δ`; so it is standard wherever it is at least some `γ > C_L / 8 + δ`
  (`SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_smoothedMin_eq_of_le`).
* `SymplecticGeometry.width_smoothedMin_sqrt_sq_sub_div_eight`: where `q u` is within `w` of
  `st u`, the width hypotheses of `isConvexShapeOverRAt_smoothedMin` hold for `st u` and `q u`.
* `SymplecticGeometry.deriv_smoothedMin_sqrt_sq_sub_div_eight_nonneg` and
  `SymplecticGeometry.deriv_smoothedMin_sqrt_sq_sub_div_eight_neg`: `∂ρ/∂R ≥ 0` and `∂ρ/∂u < 0`,
  by `min_deriv_le_deriv_smoothedMin` and `deriv_smoothedMin_le_max`.

The construction follows the surrounding foliation of Cieliebak and Eliashberg, §4.5–4.6, but
the book has no counterpart of this step.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

open Set Real

namespace SymplecticGeometry

/-! ### The curve as a smoothed minimum -/

/-- **The curve as a smoothed minimum of two shifted curves.** For `0 < w_Q ≤ δ / 1000` and
`0 ≤ V u ≤ 2 w_Q + δ / 160`, the curve `cylinderCurve w_Q c V Q P u` is the smoothed minimum, of
width `w_Q`, of `c u + Q` and `c u + P u`, shifted by two constants in `[0, δ / 100]`. -/
theorem cylinderCurve_eq_smoothedMin_add {w_Q δ : ℝ} (hw_Q : 0 < w_Q) (hw_Qδ : w_Q ≤ δ / 1000)
    (c V Q : ℝ → ℝ) (P : ℝ → ℝ → ℝ) {u : ℝ} (hV₀ : 0 ≤ V u) (hV : V u ≤ 2 * w_Q + δ / 160) :
    ∃ k₁ ∈ Icc 0 (δ / 100), ∃ k₂ ∈ Icc 0 (δ / 100), ∀ R,
      cylinderCurve w_Q c V Q P u R = smoothedMin w_Q (c u + Q R + k₁) (c u + P u R + k₂) := by
  set m := smoothedMin w_Q (2 * w_Q) (V u + w_Q)
  have h₁ := smoothedMin_le_min hw_Q (2 * w_Q) (V u + w_Q)
  have h₂ := min_sub_le_smoothedMin hw_Q (2 * w_Q) (V u + w_Q)
  refine ⟨2 * w_Q - m, ⟨?_, ?_⟩, V u + w_Q - m, ⟨?_, ?_⟩, fun R ↦ ?_⟩
  · linarith [min_le_left (2 * w_Q) (V u + w_Q)]
  · linarith [le_min (show w_Q ≤ 2 * w_Q by linarith) (show w_Q ≤ V u + w_Q by linarith)]
  · linarith [min_le_right (2 * w_Q) (V u + w_Q)]
  · rcases le_total (2 * w_Q) (V u + w_Q) with h | h
    · rw [min_eq_left h] at h₂
      linarith
    · rw [min_eq_right h] at h₂
      linarith
  · rw [cylinderCurve_def, show c u + Q R + (2 * w_Q - m) = Q R + 2 * w_Q + (c u - m) by ring,
      show c u + P u R + (V u + w_Q - m) = P u R + V u + w_Q + (c u - m) by ring,
      smoothedMin_add_add_right]
    ring

/-! ### The criterion over `R` -/

/-- For `0 ≤ δ`, `0 ≤ R` and `-64 δ² ≤ u`, the standard leaf `√(R² - u) / 8` is at most
`R / 8 + δ`. -/
theorem sqrt_sq_sub_div_eight_le {δ u R : ℝ} (hδ : 0 ≤ δ) (hu : -(64 * δ ^ 2) ≤ u)
    (hR : 0 ≤ R) : √(R ^ 2 - u) / 8 ≤ R / 8 + δ := by
  have : √(R ^ 2 - u) ≤ R + 8 * δ := sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

/-- **The criterion for `x + Q` below the standard leaf.** Let `0 < δ`, `w ≤ δ / 16`,
`16 δ ≤ R_q ≤ R` and `-64 δ² ≤ u`. If `0 < x + Q R < √(R² - u) / 8 + 2 w`,
`0 ≤ Q' R ≤ 1 / 2`, `Q'' R ≤ 1 / (2 R_q)` and `Q'' R ≤ 0` when `3 R_q < R`, then
`x + Q` satisfies the criterion over `R` at `R`. -/
theorem isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_left {δ w u x R_q R : ℝ}
    {Q : ℝ → ℝ} (hδ : 0 < δ) (hwδ : w ≤ δ / 16) (hR_q : 16 * δ ≤ R_q) (hR : R_q ≤ R)
    (hu : -(64 * δ ^ 2) ≤ u) (hq : 0 < x + Q R) (hqs : x + Q R < √(R ^ 2 - u) / 8 + 2 * w)
    (hd : 0 ≤ deriv Q R) (hd' : deriv Q R ≤ 1 / 2) (he : iteratedDeriv 2 Q R ≤ 1 / (2 * R_q))
    (he₀ : 3 * R_q < R → iteratedDeriv 2 Q R ≤ 0) :
    IsConvexShapeOverRAt (fun R ↦ x + Q R) R := by
  have hs := sqrt_sq_sub_div_eight_le (R := R) hδ.le hu (by linarith)
  have hd₁ : deriv (fun R ↦ x + Q R) R = deriv Q R := deriv_const_add x
  have hd₂ : iteratedDeriv 2 (fun R ↦ x + Q R) R = iteratedDeriv 2 Q R :=
    iteratedDeriv_const_add two_pos x
  rcases le_or_gt R (3 * R_q) with hR₃ | hR₃
  · refine isConvexShapeOverRAt_of_le_of_iteratedDeriv_two_le_one_div_two_mul (R_q := R_q) hq
      (by linarith) (hd₁ ▸ hd) (hd₁ ▸ hd') (hd₂ ▸ he) hR
  · refine isConvexShapeOverRAt_of_le_of_iteratedDeriv_two_le_one_div_two_mul (R_q := R) hq
      (by linarith) (hd₁ ▸ hd) (hd₁ ▸ hd')
      (hd₂ ▸ (he₀ hR₃).trans (div_nonneg zero_le_one (by linarith))) le_rfl

/-- **The criterion for `x + f` below the standard leaf, on a bend of slope at most `7 / 4`.**
Let `0 < δ`, `w ≤ δ / 16`, `40 δ ≤ R`, `-64 δ² ≤ u` and `0 < x ≤ δ / 32 + δ / 100`. If
`0 ≤ f R`, `x + f R < √(R² - u) / 8 + 2 w`, `0 ≤ f' R ≤ 7 / 4`,
`f'' R ≤ 1 / (2 (δ / 32 + f R))` and `f'' R ≤ 0` when `δ < x + f R`, then `x + f` satisfies the
criterion over `R` at `R`. -/
theorem isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_right {δ w u x R : ℝ}
    {f : ℝ → ℝ} (hδ : 0 < δ) (hwδ : w ≤ δ / 16) (hR : 40 * δ ≤ R) (hu : -(64 * δ ^ 2) ≤ u)
    (hx : 0 < x) (hxδ : x ≤ δ / 32 + δ / 100) (hf : 0 ≤ f R)
    (hqs : x + f R < √(R ^ 2 - u) / 8 + 2 * w) (hd : 0 ≤ deriv f R) (hd' : deriv f R ≤ 7 / 4)
    (he : iteratedDeriv 2 f R ≤ 1 / (2 * (δ / 32 + f R)))
    (he₀ : δ < x + f R → iteratedDeriv 2 f R ≤ 0) :
    IsConvexShapeOverRAt (fun R ↦ x + f R) R := by
  have hs := sqrt_sq_sub_div_eight_le (R := R) hδ.le hu (by linarith)
  have hd₁ : deriv (fun R ↦ x + f R) R = deriv f R := deriv_const_add x
  have hd₂ : iteratedDeriv 2 (fun R ↦ x + f R) R = iteratedDeriv 2 f R :=
    iteratedDeriv_const_add two_pos x
  have hq : 0 < x + f R := by linarith
  rcases le_or_gt (x + f R) δ with hqδ | hqδ
  · -- On the bend, the shift `x` costs less than the margin of the sharp-bend criterion.
    refine isConvexShapeOverRAt_of_iteratedDeriv_two_le_two_div_three_mul (δ := δ) hq hqδ
      (hd₁ ▸ hd) (hd₁ ▸ hd') (hd₂ ▸ he.trans ?_) hR
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  · -- On the straight part, `x + f R < R / 8 + 9 δ / 8`.
    have hR₀ : 0 < R := by linarith
    have hd₃ : deriv f R ^ 3 ≤ (7 / 4) ^ 3 := pow_le_pow_left₀ hd hd' 3
    refine isConvexShapeOverRAt_of_iteratedDeriv_two_nonpos hR₀ hq (hd₂ ▸ he₀ hqδ) ?_ ?_
    · rw [hd₁]
      nlinarith
    · rw [hd₁]
      nlinarith [mul_le_mul_of_nonneg_right hd₃ hq.le]

/-! ### From `C_L` on, the leaf is standard -/

/-- **`x + Q` is far above the standard leaf from `6 R_q` on.** For `0 ≤ δ`, `w ≤ δ / 16`,
`16 δ ≤ R_q`, `-64 δ² ≤ u`, `0 ≤ x` and `(R' - 3 R_q) / 2 ≤ Q R'` for all `R'`, at every
`R ≥ 6 R_q` the curve `x + Q` is at least `√(R² - u) / 8 + 2 w`. -/
theorem sqrt_sq_sub_div_eight_add_le_const_add_left {δ w u x R_q R : ℝ} {Q : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hwδ : w ≤ δ / 16) (hR_q : 16 * δ ≤ R_q) (hu : -(64 * δ ^ 2) ≤ u)
    (hx : 0 ≤ x) (hQ : ∀ R', (R' - 3 * R_q) / 2 ≤ Q R') (hR : 6 * R_q ≤ R) :
    √(R ^ 2 - u) / 8 + 2 * w ≤ x + Q R := by
  linarith [sqrt_sq_sub_div_eight_le hδ hu (by linarith), hQ R]

/-- **`x + P_u` is far above the standard leaf past its bend.** Let `P` be differentiable with
slope `7 / 4` on `[a, ∞)`, `P ≥ 0`, `S ≥ 0`, `R_p ≤ R_T`, `0 ≤ x`, `0 ≤ δ`, `w ≤ δ / 16` and
`-64 δ² ≤ u`, with `0 ≤ a` and `0 ≤ R_T`. At every `R` with
`7 (R_T + a) / 4 + 3 δ ≤ 13 R / 8`, the curve `x + P (R - R_p) + S (R - R_s)` is at least
`√(R² - u) / 8 + 2 w`. -/
theorem sqrt_sq_sub_div_eight_add_le_const_add_right {δ w u x a R_p R_s R_T R : ℝ}
    {P S : ℝ → ℝ} (hP : Differentiable ℝ P) (hP' : EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a))
    (hP₀ : ∀ y, 0 ≤ P y) (hS : ∀ y, 0 ≤ S y) (hR_p : R_p ≤ R_T) (hx : 0 ≤ x) (hδ : 0 ≤ δ)
    (hwδ : w ≤ δ / 16) (hu : -(64 * δ ^ 2) ≤ u) (hR : 7 * (R_T + a) / 4 + 3 * δ ≤ 13 * R / 8)
    (ha : 0 ≤ a) (hR_T : 0 ≤ R_T) :
    √(R ^ 2 - u) / 8 + 2 * w ≤ x + (P (R - R_p) + S (R - R_s)) := by
  have hR₀ : 0 ≤ R := by linarith
  have hs := sqrt_sq_sub_div_eight_le hδ hu hR₀
  -- Past `a`, `P` grows with slope `7 / 4`.
  have hPx : 7 / 4 * (R - R_p - a) ≤ P (R - R_p) := by
    rcases le_total (R - R_p) a with h | h
    · nlinarith [hP₀ (R - R_p)]
    have := (convex_Ici a).mul_sub_le_image_sub_of_le_deriv hP.continuous.continuousOn
      (fun y _ ↦ (hP y).differentiableWithinAt) (fun y hy ↦ by
        rw [interior_Ici] at hy
        exact (hP' (mem_Ici.2 hy.out.le)).ge) a (mem_Ici.2 le_rfl) (R - R_p) (mem_Ici.2 h) h
    linarith [hP₀ a]
  linarith [hS (R - R_s)]

/-- For `0 < w`, `0 ≤ δ`, `0 ≤ R ≤ C_L` and `-64 δ² ≤ u`, the smoothed minimum of the standard
leaf and any `g` is at most `C_L / 8 + δ` at `R`. -/
theorem smoothedMin_sqrt_sq_sub_div_eight_le {δ w u g C_L R : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ)
    (hu : -(64 * δ ^ 2) ≤ u) (hR₀ : 0 ≤ R) (hR : R ≤ C_L) :
    smoothedMin w (√(R ^ 2 - u) / 8) g ≤ C_L / 8 + δ := by
  linarith [(smoothedMin_le_min hw (√(R ^ 2 - u) / 8) g).trans (min_le_left _ _),
    sqrt_sq_sub_div_eight_le hδ hu hR₀]

/-- **The leaf is standard where both curves are far above it.** For `0 < w_Q ≤ 2 w`, if `a` and
`b` are at least `√(R² - u) / 8 + 2 w`, the smoothed minimum of width `w` of the standard leaf
and `smoothedMin w_Q a b` is the standard leaf. -/
theorem smoothedMin_sqrt_sq_sub_div_eight_smoothedMin_eq {w w_Q u R a b : ℝ} (hw_Q : 0 < w_Q)
    (hw_Qw : w_Q ≤ 2 * w) (ha : √(R ^ 2 - u) / 8 + 2 * w ≤ a)
    (hb : √(R ^ 2 - u) / 8 + 2 * w ≤ b) :
    smoothedMin w (√(R ^ 2 - u) / 8) (smoothedMin w_Q a b) = √(R ^ 2 - u) / 8 := by
  have hw : 0 < w := by linarith
  refine smoothedMin_eq_left hw ?_
  linarith [min_sub_le_smoothedMin hw_Q a b, le_min ha hb]

/-- **The hand-over leaves are standard where they are far from the axis.** Let `0 < w_Q ≤ 2 w`,
`0 ≤ δ`, `-64 δ² ≤ u`, `0 ≤ R` and `C_L / 8 + δ < γ`, and let `a` and `b` be at least
`√(R² - u) / 8 + 2 w` if `C_L ≤ R`. If the leaf `ρ = smoothedMin w (√(R² - u) / 8)
(smoothedMin w_Q a b)` has `γ ≤ ρ`, it is the standard leaf. -/
theorem smoothedMin_sqrt_sq_sub_div_eight_smoothedMin_eq_of_le {δ w w_Q u R a b C_L γ : ℝ}
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ 2 * w) (hδ : 0 ≤ δ) (hu : -(64 * δ ^ 2) ≤ u) (hR : 0 ≤ R)
    (hγ : C_L / 8 + δ < γ)
    (hab : C_L ≤ R → √(R ^ 2 - u) / 8 + 2 * w ≤ a ∧ √(R ^ 2 - u) / 8 + 2 * w ≤ b)
    (h : γ ≤ smoothedMin w (√(R ^ 2 - u) / 8) (smoothedMin w_Q a b)) :
    smoothedMin w (√(R ^ 2 - u) / 8) (smoothedMin w_Q a b) = √(R ^ 2 - u) / 8 := by
  rcases le_total R C_L with hR' | hR'
  · linarith [smoothedMin_sqrt_sq_sub_div_eight_le (g := smoothedMin w_Q a b)
      (by linarith : 0 < w) hδ hu hR hR']
  · exact smoothedMin_sqrt_sq_sub_div_eight_smoothedMin_eq hw_Q hw_Qw (hab hR').1 (hab hR').2

/-! ### Widths and derivatives of the leaf -/

/-- For `u < 0`, the slope `R / √(R² - u) / 8` of the standard leaf is below
`1 / 8`. -/
theorem deriv_sqrt_sq_sub_div_eight_lt {u R : ℝ} (hu : u < 0) :
    deriv (fun R ↦ √(R ^ 2 - u) / 8) R < 1 / 8 := by
  have hpos : 0 < R ^ 2 - u := by nlinarith
  have hRs : R < √(R ^ 2 - u) := lt_sqrt_of_sq_lt (by linarith)
  rw [(hasDerivAt_sqrt_sq_sub_div_eight hpos.ne').deriv]
  have : R / √(R ^ 2 - u) < 1 := (div_lt_one (sqrt_pos.2 hpos)).2 hRs
  linarith

/-- **The width hypotheses for the leaf.** Let `u < 0`, `0 < w`, `16 w ≤ √(-u)` and `2 w ≤ R`.
Where `g` is within `w` of the standard leaf, with `0 ≤ g' R ≤ 7 / 4`, the width hypotheses of
`isConvexShapeOverRAt_smoothedMin` hold for the standard leaf and `g` at `R`. -/
theorem width_smoothedMin_sqrt_sq_sub_div_eight {w u R : ℝ} {g : ℝ → ℝ} (hu : u < 0)
    (hw : 0 < w) (hwu : 16 * w ≤ √(-u)) (hR : 2 * w ≤ R) (hg : |g R - √(R ^ 2 - u) / 8| < w)
    (hd : 0 ≤ deriv g R) (hd' : deriv g R ≤ 7 / 4) :
    w ≤ √(R ^ 2 - u) / 8 ∧ w ≤ g R ∧
      w * (|deriv (fun R ↦ √(R ^ 2 - u) / 8) R| + |deriv g R|) ≤ 2 * R := by
  have hR₀ : 0 < R := by linarith
  have hpos : 0 < R ^ 2 - u := by nlinarith
  have hsu : √(-u) ≤ √(R ^ 2 - u) := sqrt_le_sqrt (by nlinarith)
  have hst : w ≤ √(R ^ 2 - u) / 8 := by linarith
  refine ⟨hst, by linarith [(abs_lt.1 hg).1], ?_⟩
  have h₀ : 0 ≤ deriv (fun R ↦ √(R ^ 2 - u) / 8) R := by
    rw [(hasDerivAt_sqrt_sq_sub_div_eight hpos.ne').deriv]
    positivity
  rw [abs_of_nonneg hd, abs_of_nonneg h₀]
  nlinarith [deriv_sqrt_sq_sub_div_eight_lt (R := R) hu]

/-- For `u < 0` and `0 ≤ R`, where `g` is differentiable with `0 ≤ g' R`, the smoothed minimum of
the standard leaf and `g` is nondecreasing at `R`: both curves are. -/
theorem deriv_smoothedMin_sqrt_sq_sub_div_eight_nonneg {w u R : ℝ} {g : ℝ → ℝ} (hu : u < 0)
    (hR : 0 ≤ R) (hg : DifferentiableAt ℝ g R) (hg' : 0 ≤ deriv g R) :
    0 ≤ deriv (fun R ↦ smoothedMin w (√(R ^ 2 - u) / 8) (g R)) R := by
  have hpos : 0 < R ^ 2 - u := by nlinarith
  have hfd := hasDerivAt_sqrt_sq_sub_div_eight hpos.ne'
  refine le_trans ?_ (min_deriv_le_deriv_smoothedMin hfd.differentiableAt hg)
  rw [hfd.deriv]
  exact le_min (by positivity) hg'

/-- For `u < 0`, where `g · R` is differentiable at `u` with negative derivative, the smoothed
minimum of the standard leaf `√(R² - u) / 8` and `g u R` is decreasing in `u` at `u`: both
curves are. -/
theorem deriv_smoothedMin_sqrt_sq_sub_div_eight_neg {w u R : ℝ} {g : ℝ → ℝ → ℝ} (hu : u < 0)
    (hg : DifferentiableAt ℝ (g · R) u) (hg' : deriv (g · R) u < 0) :
    deriv (fun u ↦ smoothedMin w (√(R ^ 2 - u) / 8) (g u R)) u < 0 := by
  have hpos : 0 < R ^ 2 - u := by nlinarith
  have hfd : HasDerivAt (fun u ↦ √(R ^ 2 - u) / 8) (-1 / (2 * √(R ^ 2 - u)) / 8) u :=
    (((hasDerivAt_id u).const_sub (R ^ 2)).sqrt hpos.ne').div_const 8
  refine (deriv_smoothedMin_le_max hfd.differentiableAt hg).trans_lt ?_
  rw [hfd.deriv]
  have : 0 < √(R ^ 2 - u) := sqrt_pos.2 hpos
  exact max_lt (by rw [neg_div, neg_div]; simp only [Left.neg_neg_iff]; positivity) hg'

end SymplecticGeometry

end
