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
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.SmoothedMax
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.NearBottom

/-!
# The hand-over of the cylinder leaves

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`), for the leaves `u`
with `u₀ + η < u ≤ u_T`. There the radius `R_p u = smoothedMax w_R (R₀ u) (R_a u - a)` of the
profile `P_u R = P (R - R_p u) + S (R - R_s u)` (`CylinderLeaves/Profile.lean`) is `R₀ u ≤ R_T`
(`smoothedMax_sub_eqOn_Iic` and `exists_cylinderBendRadius`), and beyond `R_q` the leaf over `R`
is the standard leaf `st u R = √(R² - u) / 8`. The leaf is
`ρ u R = smoothedMin w (st u R) (q u R)` with the curve `q = cylinderCurve w_Q c V Q P_u`
(`CylinderLeaves/Curve.lean`). The facts about the standard leaf and a second, arbitrary curve
that this step uses are in `CylinderLeaves/NearBottom.lean`: the slope of `st u` is below `1 / 8`
and `st u R ≤ R / 8 + δ` for `u ≥ -64 δ²`; the leaf is standard where both arguments of `q u`
are at least `st u + 2 w`, and at most `C_L / 8 + δ` below `C_L`; the width hypotheses for
`st u` and `q u`; and the signs of `∂ρ/∂R` and `∂ρ/∂u`.

* `SymplecticGeometry.cylinderCurve_eq_smoothedMin_add`: `q u` is the smoothed minimum, of
  width `w_Q`, of `c u + Q + k₁` and `c u + P_u + k₂` for two constants `k₁, k₂ ∈ [0, δ / 100]`.
* `SymplecticGeometry.isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_left` and
  `SymplecticGeometry.isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_right`:
  where it is below `st u + 2 w`, the curve `x + Q` satisfies the criterion over `R`, on the
  gentle bend and the straight part of `Q`, and so does `x + P_u`, on its sharp bend and its
  straight part, for a shift `x ≤ δ / 32 + δ / 100`.
* `SymplecticGeometry.sqrt_sq_sub_div_eight_add_le_const_add_left` and
  `SymplecticGeometry.sqrt_sq_sub_div_eight_add_le_const_add_right`: from `C_L` on, both curves
  are at least `st u + 2 w`; then the leaf is `st u`
  (`SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_smoothedMin_eq`).
* `SymplecticGeometry.width_smoothedMin_const_add_add_const`: the width hypotheses for the two
  arguments of `q u`, given `w_Q ≤ c u`, since the shifts `k₁`, `k₂` may be close to `0`.
* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_smoothedMin`: the
  leaf `smoothedMin w (st u) (smoothedMin w_Q a b)` satisfies the criterion over `R`. It combines
  `isConvexShapeOverRAt_smoothedMin_of_le_add` (`Surround/ConvexShape/SmoothedMax.lean`) for the
  curve, at the points where it is at most `w` above `st u`, with
  `isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight` of `NearBottom.lean` for the leaf.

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

/-! ### The leaf over `R` -/

/-- **The width hypotheses inside the curve.** Let `0 ≤ w_Q ≤ c`, `0 ≤ k₁`, `0 ≤ k₂` and
`9 w_Q / 8 ≤ R`. If `0 ≤ Q R`, `0 ≤ P R`, `|Q' R| ≤ 1 / 2` and `|P' R| ≤ 7 / 4`, the width
hypotheses of `isConvexShapeOverRAt_smoothedMin`, for the width `w_Q`, hold for `c + Q + k₁` and
`c + P + k₂` at `R`. -/
theorem width_smoothedMin_const_add_add_const {w_Q c k₁ k₂ R : ℝ} {Q P : ℝ → ℝ}
    (hw_Q : 0 ≤ w_Q) (hc : w_Q ≤ c) (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hR : 9 * w_Q / 8 ≤ R)
    (hQ : 0 ≤ Q R) (hP : 0 ≤ P R) (hQ' : |deriv Q R| ≤ 1 / 2) (hP' : |deriv P R| ≤ 7 / 4) :
    w_Q ≤ c + Q R + k₁ ∧ w_Q ≤ c + P R + k₂ ∧
      w_Q * (|deriv (fun R ↦ c + Q R + k₁) R| + |deriv (fun R ↦ c + P R + k₂) R|) ≤ 2 * R := by
  refine ⟨by linarith, by linarith, ?_⟩
  rw [deriv_add_const, deriv_const_add, deriv_add_const, deriv_const_add]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hQ' hP') hw_Q]

/-- **The leaf is a shape over `R`.** Let `u < 0`, `0 < w`, `16 w ≤ √(-u)`, `2 w ≤ R` and
`0 < w_Q` with `3 w_Q / 2 < w`, and let `a`, `b` be `C²` at `R`. Suppose that each of `a`, `b`
satisfies the criterion over `R` at `R` if it is below `√(R² - u) / 8 + 2 w` there, that the
width hypotheses of `isConvexShapeOverRAt_smoothedMin` for the width `w_Q` hold for `a` and `b`
if `|a R - b R| ≤ w_Q` and the curve `q = smoothedMin w_Q a b` is at most
`√(R² - u) / 8 + w` at `R`, and that `a' R` and `b' R` lie in `[0, 7 / 4]` if `q` is within
`w` of `√(R² - u) / 8` at `R`. Then the leaf
`R ↦ smoothedMin w (√(R² - u) / 8) (q R)` satisfies the criterion over `R` at `R`. -/
theorem isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_smoothedMin {w w_Q u R : ℝ}
    {a b : ℝ → ℝ} (hu : u < 0) (hw : 0 < w) (hwu : 16 * w ≤ √(-u)) (hR : 2 * w ≤ R)
    (hw_Q : 0 < w_Q) (hw_Qw : 3 * w_Q / 2 < w) (ha : ContDiffAt ℝ 2 a R)
    (hb : ContDiffAt ℝ 2 b R) (hca : a R < √(R ^ 2 - u) / 8 + 2 * w → IsConvexShapeOverRAt a R)
    (hcb : b R < √(R ^ 2 - u) / 8 + 2 * w → IsConvexShapeOverRAt b R)
    (hab : smoothedMin w_Q (a R) (b R) ≤ √(R ^ 2 - u) / 8 + w → |a R - b R| ≤ w_Q →
      w_Q ≤ a R ∧ w_Q ≤ b R ∧ w_Q * (|deriv a R| + |deriv b R|) ≤ 2 * R)
    (hd : |smoothedMin w_Q (a R) (b R) - √(R ^ 2 - u) / 8| ≤ w →
      0 ≤ deriv a R ∧ deriv a R ≤ 7 / 4 ∧ 0 ≤ deriv b R ∧ deriv b R ≤ 7 / 4) :
    IsConvexShapeOverRAt
      (fun R ↦ smoothedMin w (√(R ^ 2 - u) / 8) (smoothedMin w_Q (a R) (b R))) R := by
  have hda := ha.differentiableAt two_ne_zero
  have hdb := hb.differentiableAt two_ne_zero
  refine isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight hu hw hwu hR
    (ha.smoothedMin hb w_Q)
    (fun hq ↦ isConvexShapeOverRAt_smoothedMin_of_le_add (σ := fun R ↦ √(R ^ 2 - u) / 8) ha hb
      hw_Q hw_Qw hca hcb (hab hq) hq) fun h ↦ ?_
  obtain ⟨ha₀, ha₁, hb₀, hb₁⟩ := hd h
  exact ⟨(le_min ha₀ hb₀).trans (min_deriv_le_deriv_smoothedMin hda hdb),
    (deriv_smoothedMin_le_max hda hdb).trans (max_le ha₁ hb₁)⟩

end SymplecticGeometry

end
