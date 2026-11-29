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
import Mathlib.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Analysis.Calculus.IteratedDeriv.Defs
import SymplecticGeometry.Analysis.SpecialFunctions.Sqrt
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.SmoothedMax
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Curve

/-!
# The cylinder leaves near the bottom leaf

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`): the leaves whose label
`u` lies in `[u₀, u₀ + η]`, a little above the bottom leaf `u₀ = -64 δ²`. Over the radius `R`
such a leaf is the smoothed minimum

`ρ u R = smoothedMin w (√(R² - u) / 8) (c u + Q R)`

of the standard leaf `√(R² - u) / 8` (the leaf `s = 64 t + u` as a curve over `R`) and the curve
`c u + Q R`, which is the cylinder of radius `c u` up to `R_q` and then bends away with the slope
of the profile `Q` of `exists_cylinderLeafProfile` (`Profile.lean`). The statements below are
about one leaf, with `c = c u` a number.

* `SymplecticGeometry.sqrt_sq_sub_div_eight_add_le_add` and
  `SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le`: if `c` exceeds the
  standard leaf at `3 R_q` by `w`, then `c + Q` exceeds it by `w` on `[0, ∞)`, and the leaf is
  the standard leaf there. These are the leaves just above the bottom one.
* `SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le_sqrt_neg`: if `Q` vanishes
  on `(-∞, R_q]` and `c ≤ √(-u) / 8 - w`, the leaf is the cylinder `c` on `(-∞, R_q]`. In
  place of the standard leaf, any curve that is at least `c + w` gives the cylinder `c` where
  `Q R = 0`, by `smoothedMin_eq_right`; so the choice of that curve does not show there.
* `SymplecticGeometry.sqrt_sq_sub_div_eight_add_lt_add`: for `c > 0`, `-64 δ² ≤ u` and
  `w ≤ 5 δ / 4`, the crossing has ended by `R_e = 4 R_q + 6 δ`: from there on `c + Q` exceeds the
  standard leaf by more than `w`, so the leaf is the standard leaf
  (`SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le_add`). Since
  `R_e / 8 + δ = R_q / 2 + 7 δ / 4`, the leaf is standard wherever its radius is at least some
  `γ > R_q / 2 + 7 δ / 4`
  (`SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le_smoothedMin`, from
  `SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_eq_of_le` with `C_L = R_e`); with
  `R_q = 8 (r₀ + 2 δ)` this bound is `4 r₀ + 39 δ / 4`.
* `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_add`: for
  `16 δ ≤ R_q`, `w ≤ δ / 16`, `16 w ≤ √(-u)` and the slope bounds of `Q`, the leaf satisfies the
  criterion over `R` at every `R > 0`, by
  `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight`. The curve `c + Q`
  comes within `w` of the standard leaf only before `R_e`. There it satisfies the criterion on
  the cylinder, and on the bend and the straight part of `Q` by
  `SymplecticGeometry.isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_left`; and
  its slope is `0` on the cylinder and at most `1 / 2` beyond.

The last section states these facts for the leaves of the family, with the hypotheses of the
paragraph on the leaves near `u₀` of `design/stein-weinstein.md` (`R_q = 8 (r₀ + 2 δ)`,
`C_L = 6 R_q`, `w ≤ δ / 16` and `w ≤ √(-u₃') / 16`), and with the properties of the profile of
`exists_cylinderLeafProfile` in place of bounds on the slopes of `Q`:
`SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_add_of_monotone_deriv`
(the criterion over `R`),
`SymplecticGeometry.deriv_smoothedMin_sqrt_sq_sub_div_eight_add_nonneg` and
`SymplecticGeometry.deriv_smoothedMin_sqrt_sq_sub_div_eight_add_neg` (the signs of `∂ρ/∂R` and
`∂ρ/∂u`), `SymplecticGeometry.exists_forall_smoothedMin_sqrt_sq_sub_div_eight_add_eq` (for
`c ≤ √(-u) / 8 - w` the leaf is `c + Q` on `(-∞, R_q + ε)`, for one `ε > 0` that serves every
such leaf, which lets the family be glued across `u₀ + η` there) and
`SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le_or_le` (the leaf is standard
where `γ ≤ ρ` or `64 γ² + u ≤ R²`, for `r₀ < γ / 8` and `δ < γ / 20`). For
`√((3 R_q)² - u) / 8 + w ≤ c` the leaf is the standard leaf on `[0, ∞)` by
`SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le` above.

The section on the standard leaf also proves, as API, facts about the smoothed minimum of the
standard leaf and an arbitrary curve `g`: `SymplecticGeometry.sqrt_sq_sub_div_eight_le` bounds
the standard leaf;
`SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_le`,
`SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_eq_of_le` and
`SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_smoothedMin_eq_of_le` say where the leaf is
standard; `SymplecticGeometry.width_smoothedMin_sqrt_sq_sub_div_eight` gives the width hypotheses
and `SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight` the criterion
over `R`, which holds for the standard leaf as `u < 0`
(`SymplecticGeometry.isConvexShapeOverRAt_sqrt_sq_sub_div_eight`);
`SymplecticGeometry.isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_left` gives
the criterion for a shifted gentle bend `x + Q` below the standard leaf
(`isConvexShapeOverRAt_of_le_of_iteratedDeriv_two_le_one_div_two_mul`, `Curve.lean`);
`SymplecticGeometry.deriv_smoothedMin_sqrt_sq_sub_div_eight_nonneg` and
`SymplecticGeometry.deriv_smoothedMin_sqrt_sq_sub_div_eight_neg` give the sign of the derivative
in `R` where `g` has nonnegative slope, and in `u` for a family `g u R` with negative slope in `u`.
The proofs below use `SymplecticGeometry.sqrt_sq_sub_div_eight_le`,
`SymplecticGeometry.smoothedMin_sqrt_sq_sub_div_eight_eq_of_le`,
`SymplecticGeometry.isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight` and
`SymplecticGeometry.isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_left`; the
proofs of the later leaves (`CylinderLeaves/HandOver.lean`) use the first and the third of these.

The book has no counterpart of this step: it smooths the corner of its shapes in another way
(see the paragraph on the corner in `design/stein-weinstein.md`).

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

namespace SymplecticGeometry

open Real Set Filter Topology

/-! ### The standard leaf over `R` -/

/-- The standard leaf `R ↦ √(R² - u) / 8` has slope `R / √(R² - u) / 8` where `R² - u ≠ 0`. -/
theorem hasDerivAt_sqrt_sq_sub_div_eight {u R : ℝ} (h : R ^ 2 - u ≠ 0) :
    HasDerivAt (fun R ↦ √(R ^ 2 - u) / 8) (R / √(R ^ 2 - u) / 8) R := by
  simpa only [one_mul] using
    (hasDerivAt_sqrt_sub (a := 1) (c := u) (by rwa [one_mul])).div_const 8

/-- For `u < 0`, the standard leaf `R ↦ √(R² - u) / 8` satisfies the criterion over `R` at every
`R > 0`: it is `√(T (R²))` for the line `T s = (s - u) / 64`, of slope `1 / 64 < 1`. -/
theorem isConvexShapeOverRAt_sqrt_sq_sub_div_eight {u R : ℝ} (hu : u < 0) (hR : 0 < R) :
    IsConvexShapeOverRAt (fun R ↦ √(R ^ 2 - u) / 8) R := by
  have e (R : ℝ) : √(R ^ 2 - u) / 8 = √((R ^ 2 - u) / 64) := by
    rw [sqrt_div' _ (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
      sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
  have hd : deriv (fun s : ℝ ↦ (s - u) / 64) = fun _ ↦ 1 / 64 := by
    ext s
    exact (((hasDerivAt_id s).sub_const u).div_const 64).deriv
  refine (isConvexShapeOverRAt_sqrt_comp_sq (T := fun s ↦ (s - u) / 64) (by fun_prop) hR
    (by nlinarith) ?_).congr_of_eventuallyEq
    (Eventually.of_forall e)
  rw [hd, iteratedDeriv_two, hd, deriv_const]
  norm_num

/-- For `0 ≤ δ`, `0 ≤ R` and `-64 δ² ≤ u`, the standard leaf `√(R² - u) / 8` is at most
`R / 8 + δ`. -/
theorem sqrt_sq_sub_div_eight_le {δ u R : ℝ} (hδ : 0 ≤ δ) (hu : -(64 * δ ^ 2) ≤ u)
    (hR : 0 ≤ R) : √(R ^ 2 - u) / 8 ≤ R / 8 + δ := by
  have : √(R ^ 2 - u) ≤ R + 8 * δ := sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  linarith

/-- For `0 < w`, `0 ≤ δ`, `0 ≤ R ≤ C_L` and `-64 δ² ≤ u`, the smoothed minimum of the standard
leaf and any `g` is at most `C_L / 8 + δ` at `R`. -/
theorem smoothedMin_sqrt_sq_sub_div_eight_le {δ w u g C_L R : ℝ} (hw : 0 < w) (hδ : 0 ≤ δ)
    (hu : -(64 * δ ^ 2) ≤ u) (hR₀ : 0 ≤ R) (hR : R ≤ C_L) :
    smoothedMin w (√(R ^ 2 - u) / 8) g ≤ C_L / 8 + δ := by
  linarith [smoothedMin_le_left hw (√(R ^ 2 - u) / 8) g,
    sqrt_sq_sub_div_eight_le hδ hu hR₀]

/-- **The leaf is standard where it is far from the axis.** Let `0 < w`, `0 ≤ δ`,
`-64 δ² ≤ u`, `0 ≤ R` and `C_L / 8 + δ < γ`, and let `g` be at least `√(R² - u) / 8 + w` if
`C_L ≤ R`. If the smoothed minimum `ρ = smoothedMin w (√(R² - u) / 8) g` has `γ ≤ ρ`, it is the
standard leaf. -/
theorem smoothedMin_sqrt_sq_sub_div_eight_eq_of_le {δ w u g C_L R γ : ℝ} (hw : 0 < w)
    (hδ : 0 ≤ δ) (hu : -(64 * δ ^ 2) ≤ u) (hR : 0 ≤ R) (hγ : C_L / 8 + δ < γ)
    (hg : C_L ≤ R → √(R ^ 2 - u) / 8 + w ≤ g) (h : γ ≤ smoothedMin w (√(R ^ 2 - u) / 8) g) :
    smoothedMin w (√(R ^ 2 - u) / 8) g = √(R ^ 2 - u) / 8 := by
  rcases le_total R C_L with hR' | hR'
  · linarith [smoothedMin_sqrt_sq_sub_div_eight_le (g := g) hw hδ hu hR hR']
  · exact smoothedMin_eq_left hw (hg hR')

/-- **The leaf is standard where it is far from the axis**, for the second curve
`smoothedMin w_Q a b`. Let `0 < w_Q ≤ 2 w`, `0 ≤ δ`, `-64 δ² ≤ u`, `0 ≤ R` and
`C_L / 8 + δ < γ`, and let `a` and `b` be at least `√(R² - u) / 8 + 2 w` if `C_L ≤ R`. If the
leaf `ρ = smoothedMin w (√(R² - u) / 8) (smoothedMin w_Q a b)` has `γ ≤ ρ`, it is the standard
leaf. -/
theorem smoothedMin_sqrt_sq_sub_div_eight_smoothedMin_eq_of_le {δ w w_Q u R a b C_L γ : ℝ}
    (hw_Q : 0 < w_Q) (hw_Qw : w_Q ≤ 2 * w) (hδ : 0 ≤ δ) (hu : -(64 * δ ^ 2) ≤ u) (hR : 0 ≤ R)
    (hγ : C_L / 8 + δ < γ)
    (hab : C_L ≤ R → √(R ^ 2 - u) / 8 + 2 * w ≤ a ∧ √(R ^ 2 - u) / 8 + 2 * w ≤ b)
    (h : γ ≤ smoothedMin w (√(R ^ 2 - u) / 8) (smoothedMin w_Q a b)) :
    smoothedMin w (√(R ^ 2 - u) / 8) (smoothedMin w_Q a b) = √(R ^ 2 - u) / 8 :=
  smoothedMin_sqrt_sq_sub_div_eight_eq_of_le (by linarith) hδ hu hR hγ (fun hR' ↦ by
    linarith [min_sub_le_smoothedMin hw_Q a b, le_min (hab hR').1 (hab hR').2]) h

/-- **The width hypotheses for the leaf.** Let `u < 0`, `0 < w`, `16 w ≤ √(-u)` and `0 ≤ R`.
Where `g` is within `w` of the standard leaf, with `0 ≤ g' R` and `w g' R ≤ R`, the width
hypotheses of `isConvexShapeOverRAt_smoothedMin` hold for the standard leaf and `g` at `R`. -/
theorem width_smoothedMin_sqrt_sq_sub_div_eight {w u R : ℝ} {g : ℝ → ℝ} (hu : u < 0)
    (hw : 0 < w) (hwu : 16 * w ≤ √(-u)) (hR : 0 ≤ R) (hg : |g R - √(R ^ 2 - u) / 8| ≤ w)
    (hd : 0 ≤ deriv g R) (hd' : w * deriv g R ≤ R) :
    w ≤ √(R ^ 2 - u) / 8 ∧ w ≤ g R ∧
      w * (|deriv (fun R ↦ √(R ^ 2 - u) / 8) R| + |deriv g R|) ≤ 2 * R := by
  have hpos : 0 < R ^ 2 - u := by nlinarith
  have hsu : √(-u) ≤ √(R ^ 2 - u) := sqrt_le_sqrt (by nlinarith)
  have : 2 * w ≤ √(R ^ 2 - u) / 8 := by linarith
  refine ⟨by linarith, by linarith [(abs_le.1 hg).1], ?_⟩
  -- The slope `R / √(R² - u) / 8` of the standard leaf is at most `R / (128 w)`.
  rw [(hasDerivAt_sqrt_sq_sub_div_eight hpos.ne').deriv, abs_of_nonneg (by positivity),
    abs_of_nonneg hd]
  have h₁ : R / √(R ^ 2 - u) / 8 ≤ R / (16 * w) / 8 := by
    gcongr
    linarith
  have h₂ : w * (R / (16 * w) / 8) = R / 128 := by
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left h₁ hw.le]

/-- **The smoothed minimum of the standard leaf and a curve is a shape over `R`.** Let `u < 0`,
`0 < w`, `16 w ≤ √(-u)` and `0 < R`, and let `g` be `C²` at `R`. Suppose that `g` satisfies the
criterion over `R` at `R` if `g R ≤ √(R² - u) / 8 + w`, and that `0 ≤ g' R` and `w g' R ≤ R` if
`g R` is within `w` of `√(R² - u) / 8`. Then `R ↦ smoothedMin w (√(R² - u) / 8) (g R)` satisfies
the criterion over `R` at `R`. -/
theorem isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight {w u R : ℝ} {g : ℝ → ℝ}
    (hu : u < 0) (hw : 0 < w) (hwu : 16 * w ≤ √(-u)) (hR : 0 < R) (hg : ContDiffAt ℝ 2 g R)
    (hc : g R ≤ √(R ^ 2 - u) / 8 + w → IsConvexShapeOverRAt g R)
    (hd : |g R - √(R ^ 2 - u) / 8| ≤ w → 0 ≤ deriv g R ∧ w * deriv g R ≤ R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (√(R ^ 2 - u) / 8) (g R)) R := by
  have hpos : 0 < R ^ 2 - u := by nlinarith
  have hf : ContDiffAt ℝ 2 (fun R ↦ √(R ^ 2 - u) / 8) R :=
    ((((contDiff_id.pow 2).sub contDiff_const).contDiffAt).sqrt hpos.ne').div_const 8
  refine isConvexShapeOverRAt_smoothedMin_of_imp hf hg hw
    (fun _ ↦ isConvexShapeOverRAt_sqrt_sq_sub_div_eight hu hR) hc (fun h ↦ ?_)
  rw [abs_sub_comm] at h
  obtain ⟨hd₀, hd₁⟩ := hd h
  exact width_smoothedMin_sqrt_sq_sub_div_eight hu hw hwu hR.le h hd₀ hd₁

/-- **The criterion for `x + Q` below the standard leaf.** Let `0 < δ`, `w ≤ δ / 16`,
`16 δ ≤ R_q ≤ R` and `-64 δ² ≤ u`. If `0 < x + Q R < √(R² - u) / 8 + 2 w`,
`0 ≤ Q' R ≤ 1 / 2`, `Q'' R ≤ 1 / (2 R_q)` and `Q'' R ≤ 0` when `6 R_q < R`, then
`x + Q` satisfies the criterion over `R` at `R`. -/
theorem isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_left {δ w u x R_q R : ℝ}
    {Q : ℝ → ℝ} (hδ : 0 < δ) (hwδ : w ≤ δ / 16) (hR_q : 16 * δ ≤ R_q) (hR : R_q ≤ R)
    (hu : -(64 * δ ^ 2) ≤ u) (hq : 0 < x + Q R) (hqs : x + Q R < √(R ^ 2 - u) / 8 + 2 * w)
    (hd : 0 ≤ deriv Q R) (hd' : deriv Q R ≤ 1 / 2) (he : iteratedDeriv 2 Q R ≤ 1 / (2 * R_q))
    (he₀ : 6 * R_q < R → iteratedDeriv 2 Q R ≤ 0) :
    IsConvexShapeOverRAt (fun R ↦ x + Q R) R := by
  have hs := sqrt_sq_sub_div_eight_le (R := R) hδ.le hu (by linarith)
  have hd₁ : deriv (fun R ↦ x + Q R) R = deriv Q R := deriv_const_add x
  have hd₂ : iteratedDeriv 2 (fun R ↦ x + Q R) R = iteratedDeriv 2 Q R :=
    iteratedDeriv_const_add two_pos x
  rcases le_or_gt R (6 * R_q) with hR₆ | hR₆
  · refine isConvexShapeOverRAt_of_le_of_iteratedDeriv_two_le_one_div_two_mul (R_q := R_q) hq
      (by linarith) (hd₁ ▸ hd) (hd₁ ▸ hd') (hd₂ ▸ he) hR
  · refine isConvexShapeOverRAt_of_le_of_iteratedDeriv_two_le_one_div_two_mul (R_q := R) hq
      (by linarith) (hd₁ ▸ hd) (hd₁ ▸ hd')
      (hd₂ ▸ (he₀ hR₆).trans (div_nonneg zero_le_one (by linarith))) le_rfl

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

/-! ### The leaves just above the bottom one -/

/-- For `u ≤ 0`, if `c` exceeds the standard leaf at `3 R_q` by `w`, and `Q ≥ 0` with
`(x - 3 R_q) / 2 ≤ Q x`, then `c + Q R` exceeds the standard leaf by at least `w` at every
`R ≥ 0`: up to `3 R_q` as the standard leaf increases, and beyond as its slope is at most
`1 / 8`. -/
theorem sqrt_sq_sub_div_eight_add_le_add {w c u R_q R : ℝ} {Q : ℝ → ℝ} (hu : u ≤ 0)
    (hR_q : 0 ≤ R_q) (hQ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQ₀ : ∀ x, 0 ≤ Q x)
    (hc : √((3 * R_q) ^ 2 - u) / 8 + w ≤ c) (hR : 0 ≤ R) :
    √(R ^ 2 - u) / 8 + w ≤ c + Q R := by
  rcases le_total R (3 * R_q) with hR' | hR'
  · have : √(R ^ 2 - u) ≤ √((3 * R_q) ^ 2 - u) := sqrt_le_sqrt (by nlinarith)
    linarith [hQ₀ R]
  · -- `√(R² - u) ≤ √(a² - u) + (R - a)` for `a = 3 R_q`, as `√(a² - u) ≥ a`.
    set a := 3 * R_q
    have hs : a ≤ √(a ^ 2 - u) := le_sqrt_of_sq_le (by linarith)
    have hs' := sq_sqrt (show 0 ≤ a ^ 2 - u by nlinarith)
    have : √(R ^ 2 - u) ≤ √(a ^ 2 - u) + (R - a) :=
      sqrt_le_iff.2 ⟨by linarith, by nlinarith [mul_le_mul_of_nonneg_right hs (sub_nonneg.2 hR')]⟩
    linarith [hQ R]

/-- For `u ≤ 0` and `w > 0`, if `c` exceeds the standard leaf at `3 R_q` by `w`, and `Q ≥ 0`
with `(x - 3 R_q) / 2 ≤ Q x`, then the smoothed minimum of the standard leaf and `c + Q` is the
standard leaf on `[0, ∞)`. -/
theorem smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le {w c u R_q R : ℝ} {Q : ℝ → ℝ} (hw : 0 < w)
    (hu : u ≤ 0) (hR_q : 0 ≤ R_q) (hQ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQ₀ : ∀ x, 0 ≤ Q x)
    (hc : √((3 * R_q) ^ 2 - u) / 8 + w ≤ c) (hR : 0 ≤ R) :
    smoothedMin w (√(R ^ 2 - u) / 8) (c + Q R) = √(R ^ 2 - u) / 8 :=
  smoothedMin_eq_left hw (sqrt_sq_sub_div_eight_add_le_add hu hR_q hQ hQ₀ hc hR)

/-! ### The cylinder -/

/-- If `Q` vanishes on `(-∞, R_q]` and `c ≤ √(-u) / 8 - w`, the smoothed minimum of the standard
leaf and `c + Q` is the cylinder radius `c` on `(-∞, R_q]`, as the standard leaf is at least
`√(-u) / 8`. -/
theorem smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le_sqrt_neg {w c u R_q R : ℝ} {Q : ℝ → ℝ}
    (hw : 0 < w) (hQ : EqOn Q (fun _ ↦ 0) (Iic R_q)) (hc : c ≤ √(-u) / 8 - w) (hR : R ≤ R_q) :
    smoothedMin w (√(R ^ 2 - u) / 8) (c + Q R) = c := by
  rw [hQ hR, add_zero]
  refine smoothedMin_eq_right hw ?_
  have : √(-u) ≤ √(R ^ 2 - u) := sqrt_le_sqrt (by nlinarith)
  linarith

/-! ### The end of the crossing -/

/-- For `0 ≤ δ`, `-64 δ² ≤ u`, `0 < c`, `w ≤ 5 δ / 4`, `0 ≤ R_q` and `(x - 3 R_q) / 2 ≤ Q x`,
the curve `c + Q R` exceeds the standard leaf by more than `w` at every `R ≥ 4 R_q + 6 δ`: there
`√(R² - u) ≤ R + 8 δ`. -/
theorem sqrt_sq_sub_div_eight_add_lt_add {δ w c u R_q R : ℝ} {Q : ℝ → ℝ} (hδ : 0 ≤ δ)
    (hu : -(64 * δ ^ 2) ≤ u) (hc : 0 < c) (hw : w ≤ 5 * δ / 4) (hR_q : 0 ≤ R_q)
    (hQ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hR : 4 * R_q + 6 * δ ≤ R) :
    √(R ^ 2 - u) / 8 + w < c + Q R := by
  linarith [hQ R, sqrt_sq_sub_div_eight_le hδ hu (by linarith : 0 ≤ R)]

/-- Under the hypotheses of `sqrt_sq_sub_div_eight_add_lt_add`, with `0 < w`, the smoothed
minimum of the standard leaf and `c + Q` is the standard leaf from `4 R_q + 6 δ` on. -/
theorem smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le_add {δ w c u R_q R : ℝ} {Q : ℝ → ℝ}
    (hδ : 0 ≤ δ) (hu : -(64 * δ ^ 2) ≤ u) (hc : 0 < c) (hw : 0 < w) (hwδ : w ≤ 5 * δ / 4)
    (hR_q : 0 ≤ R_q) (hQ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hR : 4 * R_q + 6 * δ ≤ R) :
    smoothedMin w (√(R ^ 2 - u) / 8) (c + Q R) = √(R ^ 2 - u) / 8 :=
  smoothedMin_eq_left hw (sqrt_sq_sub_div_eight_add_lt_add hδ hu hc hwδ hR_q hQ hR).le

/-- **The leaves near the bottom are standard where they are far from the axis.** Under the
hypotheses of `smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le_add`, if
`R_q / 2 + 7 δ / 4 < γ` then at every `R ≥ 0` where the smoothed minimum `ρ` of the standard leaf
and `c + Q` has `γ ≤ ρ`, it is the standard leaf. -/
theorem smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le_smoothedMin {δ w c u R_q R γ : ℝ}
    {Q : ℝ → ℝ} (hδ : 0 ≤ δ) (hu : -(64 * δ ^ 2) ≤ u) (hc : 0 < c) (hw : 0 < w)
    (hwδ : w ≤ 5 * δ / 4) (hR_q : 0 ≤ R_q) (hQ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x)
    (hγ : R_q / 2 + 7 * δ / 4 < γ) (hR : 0 ≤ R)
    (h : γ ≤ smoothedMin w (√(R ^ 2 - u) / 8) (c + Q R)) :
    smoothedMin w (√(R ^ 2 - u) / 8) (c + Q R) = √(R ^ 2 - u) / 8 :=
  smoothedMin_sqrt_sq_sub_div_eight_eq_of_le (C_L := 4 * R_q + 6 * δ) hw hδ hu hR
    (by linarith) (fun hR' ↦ (sqrt_sq_sub_div_eight_add_lt_add hδ hu hc hwδ hR_q hQ hR').le) h

/-! ### The criterion over `R` -/

/-- **The leaves near the bottom are shapes over `R`.** Let `0 < δ`, `0 < w ≤ δ / 16`,
`16 δ ≤ R_q`, `-64 δ² ≤ u < 0`, `16 w ≤ √(-u)` and `0 < c`, and let `Q` be `C²`, nonnegative,
zero on `(-∞, R_q]`, with `(x - 3 R_q) / 2 ≤ Q x` everywhere and `0 ≤ Q' ≤ 1 / 2`,
`Q'' ≤ 1 / (2 R_q)` on `[R_q, 4 R_q + 6 δ]`. Then `R ↦ smoothedMin w (√(R² - u) / 8) (c + Q R)`
satisfies the criterion over `R` at every `R > 0`. -/
theorem isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_add {δ w c u R_q R : ℝ}
    {Q : ℝ → ℝ} (hδ : 0 < δ) (hw : 0 < w) (hwδ : w ≤ δ / 16) (hR_q : 16 * δ ≤ R_q)
    (hu₀ : -(64 * δ ^ 2) ≤ u) (hu : u < 0) (hwu : 16 * w ≤ √(-u)) (hc : 0 < c)
    (hQ : ContDiff ℝ 2 Q) (hQ₀ : EqOn Q (fun _ ↦ 0) (Iic R_q)) (hQnn : ∀ x, 0 ≤ Q x)
    (hQge : ∀ x, (x - 3 * R_q) / 2 ≤ Q x)
    (hQ' : ∀ x ∈ Icc R_q (4 * R_q + 6 * δ), 0 ≤ deriv Q x ∧ deriv Q x ≤ 1 / 2)
    (hQ'' : ∀ x ∈ Icc R_q (4 * R_q + 6 * δ), deriv (deriv Q) x ≤ 1 / (2 * R_q)) (hR : 0 < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (√(R ^ 2 - u) / 8) (c + Q R)) R := by
  have hRq : 0 < R_q := by linarith
  -- Where `c + Q` is at most `w` above the standard leaf, `R < 4 R_q + 6 δ`.
  have hRe : c + Q R ≤ √(R ^ 2 - u) / 8 + w → R < 4 * R_q + 6 * δ := fun h ↦ by
    by_contra! hR'
    have := sqrt_sq_sub_div_eight_add_lt_add (w := w) hδ.le hu₀ hc (by linarith) hRq.le hQge hR'
    linarith
  -- Below `R_q`, `Q` vanishes near `R`.
  have hQloc : R < R_q → Q =ᶠ[𝓝 R] fun _ ↦ 0 := fun h ↦ by
    filter_upwards [Iio_mem_nhds h] with x hx
    exact hQ₀ (mem_Iic.2 hx.le)
  refine isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight (g := fun R ↦ c + Q R) hu hw hwu
    hR (contDiffAt_const.add hQ.contDiffAt) (fun h ↦ ?_) (fun h ↦ ?_)
  · rcases lt_or_ge R R_q with hR' | hR'
    · -- On the cylinder, `c + Q` is the constant `c` near `R`.
      refine IsConvexShapeOverRAt.congr_of_eventuallyEq (ρ := fun _ ↦ c) ?_
        ((hQloc hR').mono fun x hx ↦ by simpa using hx)
      refine isConvexShapeOverRAt_of_iteratedDeriv_two_nonpos hR hc
        (by rw [iteratedDeriv_two]; simp) ?_ ?_ <;>
        simpa using hR
    -- On the bend and the straight part of `Q`.
    have hmem : R ∈ Icc R_q (4 * R_q + 6 * δ) := ⟨hR', (hRe h).le⟩
    obtain ⟨hd₀, hd₁⟩ := hQ' R hmem
    refine isConvexShapeOverRAt_const_add_of_lt_sqrt_sq_sub_div_eight_add_left hδ hwδ hR_q hR'
      hu₀ (by linarith [hQnn R]) (by linarith) hd₀ hd₁
      (by simpa only [iteratedDeriv_two] using hQ'' R hmem) fun h₆ ↦ ?_
    linarith [hRe h]
  · -- The slope of `c + Q`: zero on the cylinder, at most `1 / 2` beyond.
    rw [deriv_const_add]
    rcases lt_or_ge R R_q with hR' | hR'
    · rw [(hQloc hR').deriv_eq, deriv_const, mul_zero]
      exact ⟨le_rfl, hR.le⟩
    · obtain ⟨hd₀, hd₁⟩ := hQ' R ⟨hR', (hRe (by linarith [(abs_le.1 h).2])).le⟩
      exact ⟨hd₀, by nlinarith [mul_le_mul_of_nonneg_left hd₁ hw.le]⟩

/-! ### The leaves near the bottom, leaf by leaf

The facts below take for `Q` the properties that `exists_cylinderLeafProfile` (`Profile.lean`)
gives the profile with `C_L = 6 R_q`, and for `w` a bound `w ≤ √(-u₃') / 16` by a label
`u₃' < 0` above every leaf considered, as the paragraph on the leaves near `u₀` of
`design/stein-weinstein.md` chooses them. -/

/-- **The leaves near the bottom are shapes over `R`, for the profile.** Let `0 < δ`,
`0 < w ≤ δ / 16`, `16 δ ≤ R_q`, `-64 δ² ≤ u ≤ u₃'`, `w ≤ √(-u₃') / 16` and `0 < c`, and let `Q`
be `C²` with the properties of the profile of `exists_cylinderLeafProfile` for `C_L = 6 R_q`. Then
`R ↦ smoothedMin w (√(R² - u) / 8) (c + Q R)` satisfies the criterion over `R` at every
`R > 0`. -/
theorem isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_add_of_monotone_deriv
    {δ w c u u₃' R_q R : ℝ} {Q : ℝ → ℝ} (hδ : 0 < δ) (hw : 0 < w) (hwδ : w ≤ δ / 16)
    (hR_q : 16 * δ ≤ R_q) (hu₀ : -(64 * δ ^ 2) ≤ u) (hu : u ≤ u₃') (hwu : w ≤ √(-u₃') / 16)
    (hc : 0 < c) (hQ : ContDiff ℝ 2 Q) (hQ₀ : EqOn Q (fun _ ↦ 0) (Iic R_q))
    (hQm : Monotone (deriv Q))
    (hQ'₁ : EqOn (deriv Q) (fun _ ↦ 1 / 2) (Icc (3 * R_q) (6 * R_q + δ)))
    (hQ'' : ∀ x ≤ 6 * R_q + δ, deriv (deriv Q) x ≤ 1 / (2 * R_q))
    (hQge : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hQnn : ∀ x, 0 ≤ Q x) (hR : 0 < R) :
    IsConvexShapeOverRAt (fun R ↦ smoothedMin w (√(R ^ 2 - u) / 8) (c + Q R)) R := by
  have hu₃ : 0 < -u₃' := sqrt_pos.1 (by linarith)
  have hwu' : 16 * w ≤ √(-u) := by linarith [sqrt_le_sqrt (show -u₃' ≤ -u by linarith)]
  have hmax : deriv Q (6 * R_q + δ) = 1 / 2 := hQ'₁ ⟨by linarith, le_rfl⟩
  have hQmono := monotone_of_eqOn_Iic_of_monotone_deriv (hQ.differentiable (by norm_num)) hQ₀ hQm
  refine isConvexShapeOverRAt_smoothedMin_sqrt_sq_sub_div_eight_add hδ hw hwδ hR_q hu₀
    (by linarith) hwu' hc hQ hQ₀ hQnn hQge (fun x hx ↦
      ⟨hQmono.deriv_nonneg, hmax ▸ hQm (by linarith [hx.2])⟩)
    (fun x hx ↦ hQ'' x (by linarith [hx.2])) hR

/-- **The leaves near the bottom are nondecreasing over `R`.** For `u < 0` and `0 ≤ R`, if `Q`
is differentiable at `R` and has a monotone derivative that vanishes on `(-∞, R_q]`, then
`R ↦ smoothedMin w (√(R² - u) / 8) (c + Q R)` has nonnegative derivative at `R`. -/
theorem deriv_smoothedMin_sqrt_sq_sub_div_eight_add_nonneg {w c u R_q R : ℝ} {Q : ℝ → ℝ}
    (hu : u < 0) (hR : 0 ≤ R) (hQ : DifferentiableAt ℝ Q R) (hQm : Monotone (deriv Q))
    (hQ'₀ : EqOn (deriv Q) (fun _ ↦ 0) (Iic R_q)) :
    0 ≤ deriv (fun R ↦ smoothedMin w (√(R ^ 2 - u) / 8) (c + Q R)) R :=
  deriv_smoothedMin_sqrt_sq_sub_div_eight_nonneg hu hR (hQ.const_add c)
    (by
      rw [deriv_const_add]
      rcases le_total R R_q with h | h
      · exact (hQ'₀ h).ge
      · exact (hQ'₀ (le_refl R_q)).symm.le.trans (hQm h))

/-- **The leaves near the bottom decrease in the label.** For `u < 0`, if `c` is differentiable
at `u` with `c' u < 0`, then `u ↦ smoothedMin w (√(R² - u) / 8) (c u + Q R)` has negative
derivative at `u`. -/
theorem deriv_smoothedMin_sqrt_sq_sub_div_eight_add_neg {w u R : ℝ} {c Q : ℝ → ℝ} (hu : u < 0)
    (hc : DifferentiableAt ℝ c u) (hc' : deriv c u < 0) :
    deriv (fun u ↦ smoothedMin w (√(R ^ 2 - u) / 8) (c u + Q R)) u < 0 :=
  deriv_smoothedMin_sqrt_sq_sub_div_eight_neg (g := fun u R ↦ c u + Q R) hu
    (hc.add_const (Q R)) (by rw [deriv_add_const]; exact hc')

/-- **The leaves near the bottom are the curve near the cylinder.** Let `0 < δ`, `0 < w`,
`16 δ ≤ R_q`, and let `Q` be continuous at `R_q` and zero on `(-∞, R_q]`. There is `ε > 0` such
that for every `u` with `-64 δ² ≤ u ≤ 0` and every `c ≤ √(-u) / 8 - w`, the smoothed minimum of the
standard leaf and `c + Q` is `c + Q` on `(-∞, R_q + ε)`. The same `ε` serves every such leaf. -/
theorem exists_forall_smoothedMin_sqrt_sq_sub_div_eight_add_eq {δ w R_q : ℝ} {Q : ℝ → ℝ}
    (hδ : 0 < δ) (hw : 0 < w) (hR_q : 16 * δ ≤ R_q) (hQ : ContinuousAt Q R_q)
    (hQ₀ : EqOn Q (fun _ ↦ 0) (Iic R_q)) :
    ∃ ε > 0, ∀ u c R, -(64 * δ ^ 2) ≤ u → u ≤ 0 → c ≤ √(-u) / 8 - w → R < R_q + ε →
      smoothedMin w (√(R ^ 2 - u) / 8) (c + Q R) = c + Q R := by
  have hRq : 0 < R_q := by linarith
  have h₀ : Q R_q < R_q / 16 := by rw [hQ₀ (le_refl R_q)]; positivity
  obtain ⟨ε, hε, hQε⟩ := Metric.eventually_nhds_iff.1
    (hQ.eventually (gt_mem_nhds h₀))
  refine ⟨ε, hε, fun u c R hu₀ hu hc hR ↦ ?_⟩
  rcases le_or_gt R R_q with h | h
  · rw [smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le_sqrt_neg hw hQ₀ hc h, hQ₀ h, add_zero]
  refine smoothedMin_eq_right hw ?_
  have hQR : Q R < R_q / 16 := hQε (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  -- `c + w ≤ √(-u) / 8 ≤ δ ≤ R_q / 16`, and the standard leaf is at least `R / 8 ≥ R_q / 8`.
  have h₁ : √(-u) ≤ 8 * δ := sqrt_le_iff.2 ⟨by linarith, by linarith⟩
  have h₂ : R ≤ √(R ^ 2 - u) := le_sqrt_of_sq_le (by linarith)
  linarith

/-- **The leaves near the bottom are standard far from the axis.** Let `0 ≤ r₀`, `0 ≤ δ`,
`R_q = 8 (r₀ + 2 δ)`, `r₀ < γ / 8` and `δ < γ / 20`, and let `0 < w ≤ 5 δ / 4`,
`-64 δ² ≤ u`, `0 < c` and `(x - 3 R_q) / 2 ≤ Q x` for every `x`. At every `R ≥ 0` where the
smoothed minimum `ρ` of the standard leaf and `c + Q` has `γ ≤ ρ`, or where
`64 γ² + u ≤ R²`, it is the standard leaf. -/
theorem smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le_or_le {r₀ δ w c u R_q R γ : ℝ}
    {Q : ℝ → ℝ} (hr₀ : 0 ≤ r₀) (hδ : 0 ≤ δ) (hR_q : R_q = 8 * (r₀ + 2 * δ)) (hr₀γ : r₀ < γ / 8)
    (hδγ : δ < γ / 20) (hw : 0 < w) (hwδ : w ≤ 5 * δ / 4) (hu : -(64 * δ ^ 2) ≤ u) (hc : 0 < c)
    (hQ : ∀ x, (x - 3 * R_q) / 2 ≤ Q x) (hR : 0 ≤ R)
    (h : γ ≤ smoothedMin w (√(R ^ 2 - u) / 8) (c + Q R) ∨ 64 * γ ^ 2 + u ≤ R ^ 2) :
    smoothedMin w (√(R ^ 2 - u) / 8) (c + Q R) = √(R ^ 2 - u) / 8 := by
  have hR_q₀ : 0 ≤ R_q := by rw [hR_q]; positivity
  rcases h with h | h
  · exact smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le_smoothedMin hδ hu hc hw hwδ hR_q₀
      hQ (by rw [hR_q]; linarith) hR h
  · -- Here `R² ≥ 64 (γ² - δ²) > (15 γ / 2)²` and `15 γ / 2 > 4 R_q + 6 δ`: the crossing has
    -- ended.
    refine smoothedMin_sqrt_sq_sub_div_eight_add_eq_of_le_add hδ hu hc hw hwδ hR_q₀ hQ ?_
    have h₁ : 4 * R_q + 6 * δ < 15 * γ / 2 := by rw [hR_q]; linarith
    have h₂ : (15 * γ / 2) ^ 2 < R ^ 2 := by nlinarith
    exact (h₁.trans (lt_of_pow_lt_pow_left₀ 2 hR h₂)).le

end SymplecticGeometry

end
