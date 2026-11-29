/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The curve of the cylinder leaves

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`): the curve whose
graphs over the radius `R` are the cylinder leaves, indexed by the height `u`. With the smoothed
minimum `m x y = -smoothedMax w (-x) (-y)` of width `w`, a height `c u`, a step `V u`, a profile
`Q R` and the profiles `P u R` of `Profile.lean`, it is

`q u R = c u + m (Q R + 2 w) (P u R + V u + w) - m (2 w) (V u + w)`.

* `SymplecticGeometry.cylinderCurve`: the curve `q`, with `SymplecticGeometry.cylinderCurve_def`.
* `SymplecticGeometry.contDiff_cylinderCurve`: `q` is smooth in `(u, R)` when `c`, `V`, `Q` and
  `P` are.
* `SymplecticGeometry.deriv_cylinderCurve_le`: where `P · R` has nonpositive derivative, the
  `u`-derivative of `q` is at most `c' + |V'|`, since the slopes of `m` in its two arguments are
  in `[0, 1]` (`min_deriv_le_deriv_smoothedMax`, `deriv_smoothedMax_le_max`).
  `SymplecticGeometry.deriv_cylinderCurve_neg`: so it is negative when `c' < 0` and
  `|V'| ≤ -c' / 2`.
* `SymplecticGeometry.monotone_cylinderCurve`: `q u` is nondecreasing in `R` when `Q` and `P u`
  are; so its `R`-derivative is nonnegative (`Monotone.deriv_nonneg`).

Its values where one smoothed minimum or both take an argument, by `smoothedMax_eq_left`,
`smoothedMax_eq_right` and `smoothedMax_add_add_right`:

* `SymplecticGeometry.cylinderCurve_eq_add_left`: `q u R = c u + Q R` where `2 w ≤ V u` and
  `Q R + 2 w ≤ P u R + V u`.
* `SymplecticGeometry.cylinderCurve_eq_of_eq_zero`: `q u R = c u` where `Q R = 0 = P u R`.
* `SymplecticGeometry.cylinderCurve_eq_of_step_eq_zero`: where `V u = 0`,
  `q u R = c u + m (Q R + w) (P u R)`; so `q u R = c u + P u R` where moreover `P u R ≤ Q R`
  (`SymplecticGeometry.cylinderCurve_eq_add_right`), and `q u R = c u` where `P u R = 0 ≤ Q R`
  (`SymplecticGeometry.cylinderCurve_eq_of_step_eq_zero_of_eq_zero`).

Its upper bounds, from `neg_smoothedMax_neg_le_min` and `min_sub_le_neg_smoothedMax_neg`:

* `SymplecticGeometry.cylinderCurve_le`: `q u R ≤ c u + P u R + max (V u - w) 0 + w / 2`.
* `SymplecticGeometry.cylinderCurve_lt_sub`: the bound below the bend, `q u R < δ - w'` where
  `c u ≤ δ / 32`, `V u ≤ 2 w + δ / 160` and `P u R ≤ 7 δ / 8`, for `0 < w ≤ w' / 1000` and
  `w' ≤ δ / 16`. The term `max (V u - w) 0` can reach `w + δ / 160`, so the bound holds with
  `δ / 32 + 7 δ / 8 + δ / 160 + 3 w / 2`, and not in general with `δ / 32 + 7 δ / 8 + 3 w`.

The criterion over `R` (`isConvexShapeOverRAt_iff`) from bounds on `ρ R`, `ρ' R` and `ρ'' R`,
for a nondecreasing `ρ` (`isConvexShapeOverRAt_of_neg_div_le_deriv`):

* `SymplecticGeometry.isConvexShapeOverRAt_of_le_div_two`: on a gentle bend, `0 < ρ ≤ R_q / 2`,
  `0 ≤ ρ' ≤ 1 / 2`, `ρ'' ≤ 1 / (2 R_q)` and `R_q ≤ R`.
* `SymplecticGeometry.isConvexShapeOverRAt_of_iteratedDeriv_two_le_two_div_three_mul`: on a
  sharp bend, `0 < ρ ≤ δ`, `0 ≤ ρ' ≤ 7 / 4`, `ρ'' ≤ 2 / (3 ρ)` and `40 δ ≤ R`.
* `SymplecticGeometry.isConvexShapeOverRAt_of_iteratedDeriv_two_nonpos`: on a straight part,
  `ρ'' ≤ 0`, `0 < ρ`, `0 ≤ ρ' ≤ s`, `ρ < R / s ^ 3` and `ρ' ρ < R`.

For the curve, where it is `c u + Q` or `c u + P u` near `R`
(`SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_iff_add_left`,
`SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_iff_add_right`):
`SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_of_le_div_two` on the bend of `c u + Q`,
`SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_le` on the bend of
`c u + P u`, with the bound `(P u)'' ≤ 1 / (2 (δ / 32 + P u))` and `0 < c u ≤ δ / 32`, and
`SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_nonpos_left` and
`SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_nonpos_right` on
their straight parts.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

namespace SymplecticGeometry

/-- The curve `q u R = c u + m (Q R + 2 w) (P u R + V u + w) - m (2 w) (V u + w)` of the cylinder
leaves, where `m x y = -smoothedMax w (-x) (-y)` is the smoothed minimum of width `w`. -/
noncomputable def cylinderCurve (w : ℝ) (c V Q : ℝ → ℝ) (P : ℝ → ℝ → ℝ) (u R : ℝ) : ℝ :=
  c u + -smoothedMax w (-(Q R + 2 * w)) (-(P u R + V u + w)) -
    -smoothedMax w (-(2 * w)) (-(V u + w))

theorem cylinderCurve_def (w : ℝ) (c V Q : ℝ → ℝ) (P : ℝ → ℝ → ℝ) (u R : ℝ) :
    cylinderCurve w c V Q P u R =
      c u + -smoothedMax w (-(Q R + 2 * w)) (-(P u R + V u + w)) -
        -smoothedMax w (-(2 * w)) (-(V u + w)) :=
  (rfl)

/-- The curve `cylinderCurve w c V Q P` is `Cⁿ` in `(u, R)` when `c`, `V`, `Q` and `P` are. -/
theorem contDiff_cylinderCurve {n : ℕ∞} (w : ℝ) {c V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ}
    (hc : ContDiff ℝ n c) (hV : ContDiff ℝ n V) (hQ : ContDiff ℝ n Q)
    (hP : ContDiff ℝ n fun p : ℝ × ℝ ↦ P p.1 p.2) :
    ContDiff ℝ n fun p : ℝ × ℝ ↦ cylinderCurve w c V Q P p.1 p.2 := by
  simp only [cylinderCurve_def]
  have hc' := hc.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hV' := hV.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  refine (hc'.add (ContDiff.neg ?_)).sub (ContDiff.neg ?_)
  · exact ((hQ.comp contDiff_snd).add contDiff_const).neg.smoothedMax
      ((hP.add hV').add contDiff_const).neg w
  · exact contDiff_const.smoothedMax (hV'.add contDiff_const).neg w

/-- Where `c`, `V` and `P · R` are differentiable at `u` and `P · R` has nonpositive derivative
there, the `u`-derivative of `cylinderCurve w c V Q P · R` is at most `c' u + |V' u|`. -/
theorem deriv_cylinderCurve_le (w : ℝ) {c V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ}
    (hc : DifferentiableAt ℝ c u) (hV : DifferentiableAt ℝ V u)
    (hP : DifferentiableAt ℝ (P · R) u) (hP' : deriv (P · R) u ≤ 0) :
    deriv (fun u ↦ cylinderCurve w c V Q P u R) u ≤ deriv c u + |deriv V u| := by
  set P' := deriv (P · R) u
  set V' := deriv V u
  have hg₁ : HasDerivAt (fun u ↦ -(P u R + V u + w)) (-(P' + V')) u :=
    ((hP.hasDerivAt.add hV.hasDerivAt).add_const w).neg
  have hg₂ : HasDerivAt (fun u ↦ -(V u + w)) (-V') u := (hV.hasDerivAt.add_const w).neg
  have hf₁ := hasDerivAt_const u (-(Q R + 2 * w))
  have hf₂ := hasDerivAt_const u (-(2 * w))
  have d₁ := (hasDerivAt_smoothedMax (δ := w) hf₁ hg₁).differentiableAt
  have d₂ := (hasDerivAt_smoothedMax (δ := w) hf₂ hg₂).differentiableAt
  -- The slopes of the two smoothed maxima lie between those of their arguments.
  have h₁ := min_deriv_le_deriv_smoothedMax (δ := w) hf₁.differentiableAt hg₁.differentiableAt
  have h₂ := deriv_smoothedMax_le_max (δ := w) hf₂.differentiableAt hg₂.differentiableAt
  rw [hf₁.deriv, hg₁.deriv] at h₁
  rw [hf₂.deriv, hg₂.deriv] at h₂
  simp only [cylinderCurve_def]
  rw [deriv_fun_sub (hc.fun_add d₁.fun_neg) d₂.fun_neg, deriv_fun_add hc d₁.fun_neg,
    deriv.fun_neg, deriv.fun_neg]
  -- As `P' ≤ 0`, the first slope is at least `min 0 (-V')`.
  replace h₁ := (min_le_min_left 0 (by linarith : -V' ≤ -(P' + V'))).trans h₁
  rcases le_total 0 V' with h0 | h0
  · rw [abs_of_nonneg h0]
    rw [max_eq_left (by linarith)] at h₂
    rw [min_eq_right (by linarith)] at h₁
    linarith
  · rw [abs_of_nonpos h0]
    rw [max_eq_right (by linarith)] at h₂
    rw [min_eq_left (by linarith)] at h₁
    linarith

/-- Where `c` and `V` are differentiable at `u` with `c' u < 0` and `|V' u| ≤ -c' u / 2`, and
`P · R` is differentiable at `u` with nonpositive derivative, the `u`-derivative of
`cylinderCurve w c V Q P · R` is negative. -/
theorem deriv_cylinderCurve_neg (w : ℝ) {c V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ}
    (hc : DifferentiableAt ℝ c u) (hV : DifferentiableAt ℝ V u)
    (hP : DifferentiableAt ℝ (P · R) u) (hP' : deriv (P · R) u ≤ 0) (hc' : deriv c u < 0)
    (hV' : |deriv V u| ≤ -deriv c u / 2) :
    deriv (fun u ↦ cylinderCurve w c V Q P u R) u < 0 := by
  linarith [deriv_cylinderCurve_le w (Q := Q) hc hV hP hP']

/-- When `Q` and `P u` are nondecreasing, `cylinderCurve w c V Q P u` is nondecreasing in `R`;
so its `R`-derivative is nonnegative (`Monotone.deriv_nonneg`). -/
theorem monotone_cylinderCurve (w : ℝ) (c V : ℝ → ℝ) {Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} (u : ℝ)
    (hQ : Monotone Q) (hP : Monotone (P u)) :
    Monotone (cylinderCurve w c V Q P u) := fun R R' h ↦ by
  simp only [cylinderCurve_def]
  have : smoothedMax w (-(Q R' + 2 * w)) (-(P u R' + V u + w)) ≤
      smoothedMax w (-(Q R + 2 * w)) (-(P u R + V u + w)) := by
    gcongr
    exacts [hQ h, hP h]
  linarith

/-! ### Values of the curve -/

/-- Where the step is at least `2 w` and the second argument of the first smoothed minimum
exceeds the first by at least `w`, the curve is `c u + Q R`: both smoothed minima take their
first argument. -/
theorem cylinderCurve_eq_add_left {w : ℝ} (hw : 0 < w) (c : ℝ → ℝ) {V Q : ℝ → ℝ}
    {P : ℝ → ℝ → ℝ} {u R : ℝ} (hV : 2 * w ≤ V u) (h : Q R + 2 * w ≤ P u R + V u) :
    cylinderCurve w c V Q P u R = c u + Q R := by
  rw [cylinderCurve_def, smoothedMax_eq_left hw (by linarith),
    smoothedMax_eq_left hw (by linarith)]
  ring

/-- Where `Q R = 0` and `P u R = 0`, the two smoothed minima of the curve agree, and it is the
height `c u`. -/
theorem cylinderCurve_eq_of_eq_zero (w : ℝ) (c V : ℝ → ℝ) {Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ}
    (hQ : Q R = 0) (hP : P u R = 0) : cylinderCurve w c V Q P u R = c u := by
  rw [cylinderCurve_def, hQ, hP, zero_add, zero_add, add_sub_cancel_right]

/-- Where the step `V u` vanishes, the curve is `c u + m (Q R + w) (P u R)`, with
`m x y = -smoothedMax w (-x) (-y)` the smoothed minimum of width `w`. -/
theorem cylinderCurve_eq_of_step_eq_zero {w : ℝ} (hw : 0 < w) (c : ℝ → ℝ) {V Q : ℝ → ℝ}
    {P : ℝ → ℝ → ℝ} {u R : ℝ} (hV : V u = 0) :
    cylinderCurve w c V Q P u R = c u + -smoothedMax w (-(Q R + w)) (-P u R) := by
  have h₁ : smoothedMax w (-(Q R + 2 * w)) (-(P u R + 0 + w)) =
      smoothedMax w (-(Q R + w)) (-P u R) + -w := by
    rw [← smoothedMax_add_add_right]
    ring_nf
  rw [cylinderCurve_def, hV, h₁, zero_add,
    smoothedMax_eq_right (a := -(2 * w)) (b := -w) hw (by linarith)]
  ring

/-- Where the step `V u` vanishes and `P u R ≤ Q R`, the curve is `c u + P u R`. -/
theorem cylinderCurve_eq_add_right {w : ℝ} (hw : 0 < w) (c : ℝ → ℝ) {V Q : ℝ → ℝ}
    {P : ℝ → ℝ → ℝ} {u R : ℝ} (hV : V u = 0) (h : P u R ≤ Q R) :
    cylinderCurve w c V Q P u R = c u + P u R := by
  rw [cylinderCurve_eq_of_step_eq_zero hw c hV, smoothedMax_eq_right hw (by linarith), neg_neg]

/-- Where the step `V u` vanishes, `P u R = 0` and `0 ≤ Q R`, the curve is the height `c u`. -/
theorem cylinderCurve_eq_of_step_eq_zero_of_eq_zero {w : ℝ} (hw : 0 < w) (c : ℝ → ℝ)
    {V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ} (hV : V u = 0) (hP : P u R = 0) (hQ : 0 ≤ Q R) :
    cylinderCurve w c V Q P u R = c u := by
  rw [cylinderCurve_eq_add_right hw c hV (hP.trans_le hQ), hP, add_zero]

/-! ### Upper bounds -/

/-- The curve is at most `c u + P u R + max (V u - w) 0 + w / 2`: the first smoothed minimum is
at most its second argument, and the second one is at least `min (2 w) (V u + w) - w / 2`. -/
theorem cylinderCurve_le {w : ℝ} (hw : 0 < w) (c V Q : ℝ → ℝ) (P : ℝ → ℝ → ℝ) (u R : ℝ) :
    cylinderCurve w c V Q P u R ≤ c u + P u R + max (V u - w) 0 + w / 2 := by
  have h₁ := (neg_smoothedMax_neg_le_min hw (Q R + 2 * w) (P u R + V u + w)).trans
    (min_le_right _ _)
  have h₂ := min_sub_le_neg_smoothedMax_neg hw (2 * w) (V u + w)
  rw [cylinderCurve_def]
  rcases le_total w (V u) with h | h
  · rw [min_eq_left (by linarith)] at h₂
    linarith [le_max_left (V u - w) 0]
  · rw [min_eq_right (by linarith)] at h₂
    linarith [le_max_right (V u - w) 0]

/-- Where `c u ≤ δ / 32`, `V u ≤ 2 w_Q + δ / 160` and `P u R ≤ 7 δ / 8`, the curve of width
`w_Q` is below `δ - w`, for `0 < w_Q ≤ w / 1000` and `w ≤ δ / 16`: by `cylinderCurve_le`, it is
at most `δ / 32 + 7 δ / 8 + δ / 160 + 3 w_Q / 2`. -/
theorem cylinderCurve_lt_sub {w_Q w δ : ℝ} (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ w / 1000)
    (hwδ : w ≤ δ / 16) {c V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ} (hc : c u ≤ δ / 32)
    (hV : V u ≤ 2 * w_Q + δ / 160) (hP : P u R ≤ 7 * δ / 8) :
    cylinderCurve w_Q c V Q P u R < δ - w := by
  have := cylinderCurve_le hw_Q c V Q P u R
  rcases le_total (V u - w_Q) 0 with h | h
  · rw [max_eq_right h] at this
    linarith
  · rw [max_eq_left h] at this
    linarith

/-! ### The criterion over `R` on the bends and the straight parts -/

/-- The criterion over `R` on a gentle bend: `ρ` satisfies it at `R` if `0 < ρ R ≤ R_q / 2`,
`0 ≤ ρ' R ≤ 1 / 2`, `ρ'' R ≤ 1 / (2 R_q)` and `R_q ≤ R`. Then `ρ' ρ ≤ R_q / 4 < R` and
`1 / ρ - ρ' ³ / R ≥ 2 / R_q - 1 / (8 R_q) > ρ''`. -/
theorem isConvexShapeOverRAt_of_le_div_two {ρ : ℝ → ℝ} {R R_q : ℝ} (hρ : 0 < ρ R)
    (hρR_q : ρ R ≤ R_q / 2) (hd : 0 ≤ deriv ρ R) (hd' : deriv ρ R ≤ 1 / 2)
    (he : iteratedDeriv 2 ρ R ≤ 1 / (2 * R_q)) (hR : R_q ≤ R) : IsConvexShapeOverRAt ρ R := by
  have hR_q : 0 < R_q := by linarith
  have hR₀ : 0 < R := hR_q.trans_le hR
  refine isConvexShapeOverRAt_of_neg_div_le_deriv hR₀ hρ
    ((div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le).trans hd) ?_ ?_
  · rw [div_lt_div_iff₀ hR₀ hρ]
    nlinarith
  · have h₁ : 2 / R_q ≤ 1 / ρ R := by
      rw [div_le_div_iff₀ hR_q hρ]
      linarith
    have h₂ : deriv ρ R ^ 3 / R ≤ 1 / (8 * R_q) := by
      rw [div_le_div_iff₀ hR₀ (by positivity)]
      have : deriv ρ R ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hd hd' 3
      nlinarith
    have h₃ : 1 / (2 * R_q) < 2 / R_q - 1 / (8 * R_q) := by
      field_simp
      norm_num
    linarith

/-- The criterion over `R` on a sharp bend of slope at most `7 / 4`: `ρ` satisfies it at `R` if
`0 < ρ R ≤ δ`, `0 ≤ ρ' R ≤ 7 / 4`, `ρ'' R ≤ 2 / (3 ρ R)` and `40 δ ≤ R`. Then
`ρ' ρ ≤ 7 δ / 4 < R` and `3 ρ' ³ ρ ≤ 1029 δ / 64 < R`. The bound `2 / (3 ρ)` on `ρ''` covers
both `ρ'' ≤ 1 / (2 ρ)` and `ρ'' ≤ 1 / (2 x)` for `ρ ≤ x + δ / 100` and `δ / 32 ≤ x`, the bound on
a bend that is shifted up by at most `δ / 100`. -/
theorem isConvexShapeOverRAt_of_iteratedDeriv_two_le_two_div_three_mul {ρ : ℝ → ℝ} {R δ : ℝ}
    (hρ : 0 < ρ R) (hρδ : ρ R ≤ δ) (hd : 0 ≤ deriv ρ R) (hd' : deriv ρ R ≤ 7 / 4)
    (he : iteratedDeriv 2 ρ R ≤ 2 / (3 * ρ R)) (hR : 40 * δ ≤ R) :
    IsConvexShapeOverRAt ρ R := by
  have hR₀ : 0 < R := by linarith
  refine isConvexShapeOverRAt_of_neg_div_le_deriv hR₀ hρ
    ((div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le).trans hd) ?_ ?_
  · rw [div_lt_div_iff₀ hR₀ hρ]
    nlinarith
  · have h₁ : deriv ρ R ^ 3 ≤ (7 / 4) ^ 3 := pow_le_pow_left₀ hd hd' 3
    have h₂ : 3 * (deriv ρ R ^ 3 * ρ R) < R := by
      nlinarith [mul_le_mul h₁ hρδ hρ.le (by norm_num)]
    have h₃ : 2 / (3 * ρ R) < 1 / ρ R - deriv ρ R ^ 3 / R := by
      rw [lt_sub_iff_add_lt, div_add_div _ _ (by positivity) hR₀.ne',
        div_lt_div_iff₀ (by positivity) hρ]
      nlinarith
    linarith

/-- The criterion over `R` on a straight part, or wherever `ρ'' R ≤ 0`: `ρ` satisfies it at `R`
if `0 < ρ R`, `0 ≤ ρ' R ≤ s`, `ρ R < R / s ^ 3` and `ρ' R ρ R < R`. -/
theorem isConvexShapeOverRAt_of_iteratedDeriv_two_nonpos {ρ : ℝ → ℝ} {R s : ℝ} (hρ : 0 < ρ R)
    (hd : 0 ≤ deriv ρ R) (hds : deriv ρ R ≤ s) (he : iteratedDeriv 2 ρ R ≤ 0)
    (hρs : ρ R < R / s ^ 3) (hdρ : deriv ρ R * ρ R < R) : IsConvexShapeOverRAt ρ R := by
  have hR₀ : 0 < R := (mul_nonneg hd hρ.le).trans_lt hdρ
  refine isConvexShapeOverRAt_of_neg_div_le_deriv hR₀ hρ
    ((div_nonpos_of_nonpos_of_nonneg (by linarith) hρ.le).trans hd) ?_ ?_
  · rwa [div_lt_div_iff₀ hR₀ hρ, one_mul]
  · -- `s = 0` would make `R / s ^ 3 = 0 < ρ R`.
    have hs : 0 < s ^ 3 := by
      rcases (hd.trans hds).eq_or_lt with h | h
      · rw [← h, zero_pow three_ne_zero, div_zero] at hρs
        exact absurd hρs (not_lt.2 hρ.le)
      · positivity
    have h₁ : deriv ρ R ^ 3 * ρ R < R := by
      rw [lt_div_iff₀ hs] at hρs
      nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hds 3) hρ.le]
    have h₂ : 0 < 1 / ρ R - deriv ρ R ^ 3 / R := by
      rw [sub_pos, div_lt_div_iff₀ hR₀ hρ, one_mul]
      exact h₁
    linarith

/-! ### The criterion over `R` for the curve -/

open Topology

/-- Near a radius where both smoothed minima of the curve take their first argument, the curve
satisfies the criterion over `R` if and only if `c u + Q` does. -/
theorem isConvexShapeOverRAt_cylinderCurve_iff_add_left {w : ℝ} (hw : 0 < w) (c : ℝ → ℝ)
    {V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ} (hV : 2 * w ≤ V u)
    (h : ∀ᶠ R' in 𝓝 R, Q R' + 2 * w ≤ P u R' + V u) :
    IsConvexShapeOverRAt (cylinderCurve w c V Q P u) R ↔
      IsConvexShapeOverRAt (fun R ↦ c u + Q R) R := by
  have he : cylinderCurve w c V Q P u =ᶠ[𝓝 R] fun R ↦ c u + Q R :=
    h.mono fun _ h ↦ cylinderCurve_eq_add_left hw c hV h
  exact ⟨fun h ↦ h.congr_of_eventuallyEq he.symm, fun h ↦ h.congr_of_eventuallyEq he⟩

/-- Near a radius where the step `V u` vanishes and `P u ≤ Q`, the curve satisfies the criterion
over `R` if and only if `c u + P u` does. -/
theorem isConvexShapeOverRAt_cylinderCurve_iff_add_right {w : ℝ} (hw : 0 < w) (c : ℝ → ℝ)
    {V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ} (hV : V u = 0) (h : ∀ᶠ R' in 𝓝 R, P u R' ≤ Q R') :
    IsConvexShapeOverRAt (cylinderCurve w c V Q P u) R ↔
      IsConvexShapeOverRAt (fun R ↦ c u + P u R) R := by
  have he : cylinderCurve w c V Q P u =ᶠ[𝓝 R] fun R ↦ c u + P u R :=
    h.mono fun _ h ↦ cylinderCurve_eq_add_right hw c hV h
  exact ⟨fun h ↦ h.congr_of_eventuallyEq he.symm, fun h ↦ h.congr_of_eventuallyEq he⟩

/-- On the bend of `c u + Q`, where the curve is `c u + Q` near `R`: it satisfies the criterion
over `R` if `0 < c u + Q R ≤ R_q / 2`, `0 ≤ Q' R ≤ 1 / 2`, `Q'' R ≤ 1 / (2 R_q)` and
`R_q ≤ R`. -/
theorem isConvexShapeOverRAt_cylinderCurve_of_le_div_two {w : ℝ} (hw : 0 < w) (c : ℝ → ℝ)
    {V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R R_q : ℝ} (hV : 2 * w ≤ V u)
    (h : ∀ᶠ R' in 𝓝 R, Q R' + 2 * w ≤ P u R' + V u) (hq : 0 < c u + Q R)
    (hqR_q : c u + Q R ≤ R_q / 2) (hd : 0 ≤ deriv Q R) (hd' : deriv Q R ≤ 1 / 2)
    (he : iteratedDeriv 2 Q R ≤ 1 / (2 * R_q)) (hR : R_q ≤ R) :
    IsConvexShapeOverRAt (cylinderCurve w c V Q P u) R := by
  refine (isConvexShapeOverRAt_cylinderCurve_iff_add_left hw c hV h).2 ?_
  refine isConvexShapeOverRAt_of_le_div_two (R_q := R_q) hq hqR_q ?_ ?_ ?_ hR <;>
    simpa only [deriv_const_add, iteratedDeriv_const_add two_pos]

/-- On a straight part of `c u + Q`, where the curve is `c u + Q` near `R` and `Q'' R ≤ 0`: it
satisfies the criterion over `R` if `0 < c u + Q R`, `0 ≤ Q' R ≤ s`, `c u + Q R < R / s ^ 3`
and `Q' R (c u + Q R) < R`. -/
theorem isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_nonpos_left {w : ℝ}
    (hw : 0 < w) (c : ℝ → ℝ) {V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R s : ℝ} (hV : 2 * w ≤ V u)
    (h : ∀ᶠ R' in 𝓝 R, Q R' + 2 * w ≤ P u R' + V u) (hq : 0 < c u + Q R)
    (hd : 0 ≤ deriv Q R) (hds : deriv Q R ≤ s) (he : iteratedDeriv 2 Q R ≤ 0)
    (hqs : c u + Q R < R / s ^ 3) (hdq : deriv Q R * (c u + Q R) < R) :
    IsConvexShapeOverRAt (cylinderCurve w c V Q P u) R := by
  refine (isConvexShapeOverRAt_cylinderCurve_iff_add_left hw c hV h).2 ?_
  refine isConvexShapeOverRAt_of_iteratedDeriv_two_nonpos (s := s) hq ?_ ?_ ?_ hqs ?_ <;>
    simpa only [deriv_const_add, iteratedDeriv_const_add two_pos]

/-- On the bend of `c u + P u`, where the curve is `c u + P u` near `R` (the step `V u` vanishes
and `P u ≤ Q` there): it satisfies the criterion over `R` if `0 < c u ≤ δ / 32`, `0 ≤ P u R`,
`c u + P u R ≤ δ`, `0 ≤ (P u)' R ≤ 7 / 4`, `(P u)'' R ≤ 1 / (2 (δ / 32 + P u R))` and
`40 δ ≤ R`. -/
theorem isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_le {w : ℝ} (hw : 0 < w)
    (c : ℝ → ℝ) {V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R δ : ℝ} (hV : V u = 0)
    (h : ∀ᶠ R' in 𝓝 R, P u R' ≤ Q R') (hc : 0 < c u) (hcδ : c u ≤ δ / 32) (hP : 0 ≤ P u R)
    (hqδ : c u + P u R ≤ δ) (hd : 0 ≤ deriv (P u) R) (hd' : deriv (P u) R ≤ 7 / 4)
    (he : iteratedDeriv 2 (P u) R ≤ 1 / (2 * (δ / 32 + P u R))) (hR : 40 * δ ≤ R) :
    IsConvexShapeOverRAt (cylinderCurve w c V Q P u) R := by
  refine (isConvexShapeOverRAt_cylinderCurve_iff_add_right hw c hV h).2 ?_
  have hq : 0 < c u + P u R := by linarith
  -- As `c u ≤ δ / 32`, the bound on `(P u)''` is at most `1 / (2 (c u + P u R))`.
  have he' : iteratedDeriv 2 (P u) R ≤ 2 / (3 * (c u + P u R)) := by
    refine he.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  refine isConvexShapeOverRAt_of_iteratedDeriv_two_le_two_div_three_mul (δ := δ) hq hqδ ?_ ?_
    ?_ hR <;> simpa only [deriv_const_add, iteratedDeriv_const_add two_pos]

/-- On a straight part of `c u + P u`, where the curve is `c u + P u` near `R` (the step `V u`
vanishes and `P u ≤ Q` there) and `(P u)'' R ≤ 0`: it satisfies the criterion over `R` if
`0 < c u + P u R`, `0 ≤ (P u)' R ≤ s`, `c u + P u R < R / s ^ 3` and
`(P u)' R (c u + P u R) < R`. -/
theorem isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_nonpos_right {w : ℝ}
    (hw : 0 < w) (c : ℝ → ℝ) {V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R s : ℝ} (hV : V u = 0)
    (h : ∀ᶠ R' in 𝓝 R, P u R' ≤ Q R') (hq : 0 < c u + P u R) (hd : 0 ≤ deriv (P u) R)
    (hds : deriv (P u) R ≤ s) (he : iteratedDeriv 2 (P u) R ≤ 0)
    (hqs : c u + P u R < R / s ^ 3) (hdq : deriv (P u) R * (c u + P u R) < R) :
    IsConvexShapeOverRAt (cylinderCurve w c V Q P u) R := by
  refine (isConvexShapeOverRAt_cylinderCurve_iff_add_right hw c hV h).2 ?_
  refine isConvexShapeOverRAt_of_iteratedDeriv_two_nonpos (s := s) hq ?_ ?_ ?_ hqs ?_ <;>
    simpa only [deriv_const_add, iteratedDeriv_const_add two_pos]

end SymplecticGeometry

end
