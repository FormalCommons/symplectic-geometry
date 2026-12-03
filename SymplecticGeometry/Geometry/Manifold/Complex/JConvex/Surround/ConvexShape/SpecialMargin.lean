/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Margin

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

The margins are those of the cylinders and the standard leaves in Cieliebak and Eliashberg's
Lemma 4.32, measured as in their Proposition 4.30.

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

end SymplecticGeometry

end
