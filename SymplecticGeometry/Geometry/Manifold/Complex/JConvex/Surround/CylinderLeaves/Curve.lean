/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedMin
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.ConvexShape.Basic
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.CylinderLeaves.Profile
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# The curve of the cylinder leaves

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle/Basic.lean`): the curve whose
graphs over the radius `R` are the cylinder leaves, indexed by the height `u`. With the smoothed
minimum `m = smoothedMin w` of width `w`, a height `c u`, a step `V u`, a profile
`Q R` and the profiles `P u R` of `Profile.lean`, it is

`q u R = c u + m (Q R + 2 w) (P u R + V u + w) - m (2 w) (V u + w)`.

* `SymplecticGeometry.cylinderCurve`: the curve `q`, with `SymplecticGeometry.cylinderCurve_def`;
  `SymplecticGeometry.cylinderCurve_congr`: the leaf `q u` depends on `P` only through `P u`.
* `SymplecticGeometry.contDiff_cylinderCurve`: `q` is smooth in `(u, R)` when `c`, `V`, `Q` and
  `P` are; `SymplecticGeometry.contDiff_cylinderCurve_right`: the leaf `q u` is `Cⁿ` in `R` when
  `Q` and `P u` are.
* `SymplecticGeometry.deriv_cylinderCurve_le`: where `P · R` has nonpositive derivative, the
  `u`-derivative of `q` is at most `c' + |V'|`, since the slopes of `m` in its two arguments are
  in `[0, 1]` (`min_deriv_le_deriv_smoothedMin`, `deriv_smoothedMin_le_max`).
  `SymplecticGeometry.deriv_cylinderCurve_neg`: so it is negative when `c' < 0` and
  `|V'| ≤ -c' / 2`.
* `SymplecticGeometry.monotone_cylinderCurve`: `q u` is nondecreasing in `R` when `Q` and `P u`
  are; so its `R`-derivative is nonnegative (`Monotone.deriv_nonneg`).
* `SymplecticGeometry.differentiableAt_cylinderCurve`: `q · R` is differentiable at `u` when `c`,
  `V` and `P · R` are; `differentiableAt_cylinderCurve_right`: `q u` is differentiable at `R`
  when `Q` and `P u` are.
* `SymplecticGeometry.deriv_smoothedMin_cylinderCurve_nonneg` and
  `SymplecticGeometry.deriv_smoothedMin_cylinderCurve_neg`: for `ρ u R = m' (g u R) (q u R)`,
  with `m'` a smoothed minimum of any width, `∂ρ/∂R ≥ 0` and `∂ρ/∂u < 0` wherever `g` has the same
  signs, by `deriv_smoothedMin_nonneg` and `deriv_smoothedMin_neg`.

Its values where one smoothed minimum or both take an argument, by `smoothedMin_eq_left`,
`smoothedMin_eq_right` and `smoothedMin_add_add_right`:

* `SymplecticGeometry.cylinderCurve_eq_add_left`: `q u R = c u + Q R` where `2 w ≤ V u` and
  `Q R + 2 w ≤ P u R + V u`.
* `SymplecticGeometry.cylinderCurve_eq_of_eq_zero`: `q u R = c u` where `Q R = 0 = P u R`;
  `SymplecticGeometry.cylinderCurve_eq_of_le_bendRadius`: so `q u R = c u` for the profile
  `cylinderProfile P S R_p R_s`, with `P` and `S` zero on `(-∞, 0]`, where `Q R = 0`,
  `R ≤ R_p u` and `R ≤ R_s u` (`cylinderProfile_eq_zero_of_le`).
* `SymplecticGeometry.cylinderCurve_eq_of_step_eq_zero`: where `V u = 0`,
  `q u R = c u + m (Q R + w) (P u R)`; so `q u R = c u + P u R` where moreover `P u R ≤ Q R`
  (`SymplecticGeometry.cylinderCurve_eq_add_right`), and `q u R = c u` where `P u R = 0 ≤ Q R`
  (`SymplecticGeometry.cylinderCurve_eq_of_step_eq_zero_of_eq_zero`).

Its upper bounds, from `smoothedMin_le_right` and `min_sub_le_smoothedMin`:

* `SymplecticGeometry.cylinderCurve_le`: `q u R ≤ c u + P u R + max (V u - w) 0 + w / 2`.
* `SymplecticGeometry.cylinderCurve_lt_sub`: the bound below the bend, `q u R < δ - w'` where
  `c u ≤ δ / 32`, `V u ≤ 2 w + δ / 160` and `P u R ≤ 7 δ / 8`, for `0 < w ≤ w' / 1000` and
  `w' ≤ δ / 16`. The term `max (V u - w) 0` can reach `w + δ / 160`, so the bound holds with
  `δ / 32 + 7 δ / 8 + δ / 160 + 3 w / 2`, and not in general with `δ / 32 + 7 δ / 8 + 3 w`.

Its lower bound, from `smoothedMin_le_smoothedMin`:

* `SymplecticGeometry.le_cylinderCurve`: `c u ≤ q u R` where `0 ≤ Q R` and `0 ≤ P u R`.

The criterion over `R` (`isConvexShapeOverRAt_iff`) from bounds on `ρ R`, `ρ' R` and `ρ'' R`,
for a nondecreasing `ρ` (`isConvexShapeOverRAt_of_deriv_nonneg`):

* `SymplecticGeometry.isConvexShapeOverRAt_of_le_of_iteratedDeriv_two_le_one_div_two_mul`: on a
  gentle bend, `0 < ρ ≤ R_q`, `0 ≤ ρ' ≤ 1 / 2`, `ρ'' ≤ 1 / (2 R_q)` and `R_q ≤ R`.
* `SymplecticGeometry.isConvexShapeOverRAt_of_iteratedDeriv_two_le_two_div_three_mul`: on a
  sharp bend, `0 < ρ ≤ δ`, `0 ≤ ρ' ≤ 7 / 4`, `ρ'' ≤ 2 / (3 ρ)` and `40 δ ≤ R`.

For the curve, where it is `c u + Q` or `c u + P u` near `R`
(`SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_iff_add_left`,
`SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_iff_add_right`):
`isConvexShapeOverRAt_cylinderCurve_of_le_of_iteratedDeriv_two_le_one_div_two_mul`
on the bend of `c u + Q`,
`SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_le` on the bend of
`c u + P u`, with the bound `(P u)'' ≤ 1 / (2 (δ / 32 + P u))` and `0 < c u ≤ δ / 32`, and
`SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_nonpos_left` and
`SymplecticGeometry.isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_nonpos_right` on
their straight parts, by `isConvexShapeOverRAt_of_iteratedDeriv_two_nonpos`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 and §4.6.
-/

public section

namespace SymplecticGeometry

/-- The curve `q u R = c u + m (Q R + 2 w) (P u R + V u + w) - m (2 w) (V u + w)` of the cylinder
leaves, where `m = smoothedMin w` is the smoothed minimum of width `w`. -/
noncomputable def cylinderCurve (w : ℝ) (c V Q : ℝ → ℝ) (P : ℝ → ℝ → ℝ) (u R : ℝ) : ℝ :=
  c u + smoothedMin w (Q R + 2 * w) (P u R + V u + w) - smoothedMin w (2 * w) (V u + w)

theorem cylinderCurve_def (w : ℝ) (c V Q : ℝ → ℝ) (P : ℝ → ℝ → ℝ) (u R : ℝ) :
    cylinderCurve w c V Q P u R =
      c u + smoothedMin w (Q R + 2 * w) (P u R + V u + w) - smoothedMin w (2 * w) (V u + w) :=
  (rfl)

/-- The leaf `u` of `cylinderCurve w c V Q P` depends on `P` only through the profile `P u`. -/
theorem cylinderCurve_congr {w : ℝ} {c V Q : ℝ → ℝ} {P P' : ℝ → ℝ → ℝ} {u : ℝ}
    (h : P u = P' u) : cylinderCurve w c V Q P u = cylinderCurve w c V Q P' u := by
  ext R
  rw [cylinderCurve_def, cylinderCurve_def, h]

/-- The curve `cylinderCurve w c V Q P` is `Cⁿ` in `(u, R)` when `c`, `V`, `Q` and `P` are. -/
theorem contDiff_cylinderCurve {n : ℕ∞} (w : ℝ) {c V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ}
    (hc : ContDiff ℝ n c) (hV : ContDiff ℝ n V) (hQ : ContDiff ℝ n Q)
    (hP : ContDiff ℝ n fun p : ℝ × ℝ ↦ P p.1 p.2) :
    ContDiff ℝ n fun p : ℝ × ℝ ↦ cylinderCurve w c V Q P p.1 p.2 := by
  simp only [cylinderCurve_def]
  have hc' := hc.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hV' := hV.comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  exact (hc'.add (((hQ.comp contDiff_snd).add contDiff_const).smoothedMin
    ((hP.add hV').add contDiff_const) w)).sub
    (contDiff_const.smoothedMin (hV'.add contDiff_const) w)

/-- The leaf `cylinderCurve w c V Q P u` is `Cⁿ` in `R` when `Q` and `P u` are; unlike
`contDiff_cylinderCurve`, this asks nothing of `c`, `V` and `P · R`. -/
@[fun_prop]
theorem contDiff_cylinderCurve_right {n : ℕ∞} (w : ℝ) (c V : ℝ → ℝ) {Q : ℝ → ℝ}
    {P : ℝ → ℝ → ℝ} (u : ℝ) (hQ : ContDiff ℝ n Q) (hP : ContDiff ℝ n (P u)) :
    ContDiff ℝ n (cylinderCurve w c V Q P u) := by
  have e : cylinderCurve w c V Q P u = fun R ↦ c u + smoothedMin w (Q R + 2 * w)
      (P u R + V u + w) - smoothedMin w (2 * w) (V u + w) :=
    funext fun R ↦ cylinderCurve_def _ _ _ _ _ _ _
  rw [e]
  exact (contDiff_const.add ((hQ.add contDiff_const).smoothedMin
    ((hP.add contDiff_const).add contDiff_const) w)).sub contDiff_const

/-- Where `c`, `V` and `P · R` are differentiable at `u` and `P · R` has nonpositive derivative
there, the `u`-derivative of `cylinderCurve w c V Q P · R` is at most `c' u + |V' u|`. -/
theorem deriv_cylinderCurve_le (w : ℝ) {c V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ}
    (hc : DifferentiableAt ℝ c u) (hV : DifferentiableAt ℝ V u)
    (hP : DifferentiableAt ℝ (P · R) u) (hP' : deriv (P · R) u ≤ 0) :
    deriv (fun u ↦ cylinderCurve w c V Q P u R) u ≤ deriv c u + |deriv V u| := by
  set P' := deriv (P · R) u
  set V' := deriv V u
  have hg₁ : HasDerivAt (fun u ↦ P u R + V u + w) (P' + V') u :=
    (hP.hasDerivAt.add hV.hasDerivAt).add_const w
  have hg₂ : HasDerivAt (fun u ↦ V u + w) V' u := hV.hasDerivAt.add_const w
  have hf₁ := hasDerivAt_const u (Q R + 2 * w)
  have hf₂ := hasDerivAt_const u (2 * w)
  have d₁ := (hasDerivAt_smoothedMin_weighted (δ := w) hf₁ hg₁).differentiableAt
  have d₂ := (hasDerivAt_smoothedMin_weighted (δ := w) hf₂ hg₂).differentiableAt
  -- The slopes of the two smoothed minima lie between those of their arguments.
  have h₁ := deriv_smoothedMin_le_max (δ := w) hf₁.differentiableAt hg₁.differentiableAt
  have h₂ := min_deriv_le_deriv_smoothedMin (δ := w) hf₂.differentiableAt hg₂.differentiableAt
  rw [hf₁.deriv, hg₁.deriv] at h₁
  rw [hf₂.deriv, hg₂.deriv] at h₂
  simp only [cylinderCurve_def]
  rw [deriv_fun_sub (hc.fun_add d₁) d₂, deriv_fun_add hc d₁]
  -- As `P' ≤ 0`, the first slope is at most `max 0 V'`.
  replace h₁ := h₁.trans (max_le_max_left 0 (by linarith : P' + V' ≤ V'))
  rcases le_total 0 V' with h0 | h0
  · rw [abs_of_nonneg h0]
    rw [max_eq_right h0] at h₁
    rw [min_eq_left h0] at h₂
    linarith
  · rw [abs_of_nonpos h0]
    rw [max_eq_left h0] at h₁
    rw [min_eq_right h0] at h₂
    linarith

/-- Where `c' u < 0`, `V` is differentiable at `u` with `|V' u| ≤ -c' u / 2`, and `P · R` is
differentiable at `u` with nonpositive derivative, the `u`-derivative of
`cylinderCurve w c V Q P · R` is negative. (A nonzero derivative of `c` at `u` makes `c`
differentiable there.) -/
theorem deriv_cylinderCurve_neg (w : ℝ) {c V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ}
    (hV : DifferentiableAt ℝ V u) (hP : DifferentiableAt ℝ (P · R) u)
    (hP' : deriv (P · R) u ≤ 0) (hc' : deriv c u < 0) (hV' : |deriv V u| ≤ -deriv c u / 2) :
    deriv (fun u ↦ cylinderCurve w c V Q P u R) u < 0 := by
  linarith [deriv_cylinderCurve_le w (Q := Q) (differentiableAt_of_deriv_ne_zero hc'.ne) hV hP
    hP']

/-- When `Q` and `P u` are nondecreasing, `cylinderCurve w c V Q P u` is nondecreasing in `R`;
so its `R`-derivative is nonnegative (`Monotone.deriv_nonneg`). -/
theorem monotone_cylinderCurve (w : ℝ) (c V : ℝ → ℝ) {Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} (u : ℝ)
    (hQ : Monotone Q) (hP : Monotone (P u)) :
    Monotone (cylinderCurve w c V Q P u) := fun R R' h ↦ by
  simp only [cylinderCurve_def]
  gcongr
  exacts [hQ h, hP h]

/-- Where `c`, `V` and `P · R` are differentiable at `u`, so is `cylinderCurve w c V Q P · R`. -/
theorem differentiableAt_cylinderCurve (w : ℝ) {c V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ}
    (hc : DifferentiableAt ℝ c u) (hV : DifferentiableAt ℝ V u)
    (hP : DifferentiableAt ℝ (P · R) u) :
    DifferentiableAt ℝ (fun u ↦ cylinderCurve w c V Q P u R) u := by
  simp only [cylinderCurve_def]
  exact (hc.add (hasDerivAt_smoothedMin_weighted (δ := w) (hasDerivAt_const u (Q R + 2 * w))
    ((hP.hasDerivAt.add hV.hasDerivAt).add_const w)).differentiableAt).sub
    (hasDerivAt_smoothedMin_weighted (δ := w) (hasDerivAt_const u (2 * w))
      (hV.hasDerivAt.add_const w)).differentiableAt

/-- Where `Q` and `P u` are differentiable at `R`, so is `cylinderCurve w c V Q P u`, as a
function of `R`. -/
theorem differentiableAt_cylinderCurve_right (w : ℝ) {c V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ}
    (hQ : DifferentiableAt ℝ Q R) (hP : DifferentiableAt ℝ (P u) R) :
    DifferentiableAt ℝ (cylinderCurve w c V Q P u) R := by
  have e : cylinderCurve w c V Q P u = fun R ↦ c u + smoothedMin w (Q R + 2 * w)
      (P u R + V u + w) - smoothedMin w (2 * w) (V u + w) :=
    funext fun R ↦ cylinderCurve_def _ _ _ _ _ _ _
  rw [e]
  exact ((hasDerivAt_smoothedMin_weighted (δ := w) (hQ.hasDerivAt.add_const (2 * w))
    ((hP.hasDerivAt.add_const (V u)).add_const w)).differentiableAt.const_add _).sub_const _

/-- **A smoothed minimum with the curve is nondecreasing in `R`.** Let `Q` and `P u` be
nondecreasing, let `cylinderCurve w_Q c V Q P u` be differentiable at `R`, and let `g` be
differentiable at `R` with `0 ≤ g' R`. Then `R ↦ smoothedMin w (g R) (cylinderCurve … u R)` has
nonnegative derivative at `R`: the curve is nondecreasing (`monotone_cylinderCurve`), and the
slope of the smoothed minimum is then nonnegative too (`deriv_smoothedMin_nonneg`). -/
theorem deriv_smoothedMin_cylinderCurve_nonneg {w_Q w : ℝ} {c V Q g : ℝ → ℝ} {P : ℝ → ℝ → ℝ}
    {u R : ℝ} (hQ : Monotone Q) (hP : Monotone (P u))
    (hq : DifferentiableAt ℝ (cylinderCurve w_Q c V Q P u) R)
    (hg : DifferentiableAt ℝ g R) (hg' : 0 ≤ deriv g R) :
    0 ≤ deriv (fun R ↦ smoothedMin w (g R) (cylinderCurve w_Q c V Q P u R)) R :=
  deriv_smoothedMin_nonneg hg hq hg' (monotone_cylinderCurve w_Q c V u hQ hP).deriv_nonneg

/-- **A smoothed minimum with the curve is decreasing in `u`.** Let `c' u < 0`, let `V` be
differentiable at `u` with `|V' u| ≤ -c' u / 2`, let `P · R` be differentiable at
`u` with nonpositive derivative, and let `g · R` have negative derivative at `u`. Then
`u ↦ smoothedMin w (g u R) (cylinderCurve w_Q c V Q P u R)` has negative derivative at `u`:
that of the curve is negative (`deriv_cylinderCurve_neg`), so that of the smoothed minimum is
too (`deriv_smoothedMin_neg`). -/
theorem deriv_smoothedMin_cylinderCurve_neg {w_Q w : ℝ} {c V Q : ℝ → ℝ} {P g : ℝ → ℝ → ℝ}
    {u R : ℝ} (hV : DifferentiableAt ℝ V u) (hc' : deriv c u < 0)
    (hV' : |deriv V u| ≤ -deriv c u / 2)
    (hPu : DifferentiableAt ℝ (P · R) u) (hP' : deriv (P · R) u ≤ 0)
    (hg' : deriv (g · R) u < 0) :
    deriv (fun u ↦ smoothedMin w (g u R) (cylinderCurve w_Q c V Q P u R)) u < 0 :=
  deriv_smoothedMin_neg hg' (deriv_cylinderCurve_neg w_Q hV hPu hP' hc' hV')

/-! ### Values of the curve -/

/-- Where the step is at least `2 w` and the second argument of the first smoothed minimum
exceeds the first by at least `w`, the curve is `c u + Q R`: both smoothed minima take their
first argument. -/
theorem cylinderCurve_eq_add_left {w : ℝ} (hw : 0 < w) (c : ℝ → ℝ) {V Q : ℝ → ℝ}
    {P : ℝ → ℝ → ℝ} {u R : ℝ} (hV : 2 * w ≤ V u) (h : Q R + 2 * w ≤ P u R + V u) :
    cylinderCurve w c V Q P u R = c u + Q R := by
  rw [cylinderCurve_def, smoothedMin_eq_left hw (by linarith),
    smoothedMin_eq_left hw (by linarith)]
  ring

/-- Where `Q R = 0` and `P u R = 0`, the two smoothed minima of the curve agree, and it is the
height `c u`. -/
theorem cylinderCurve_eq_of_eq_zero (w : ℝ) (c V : ℝ → ℝ) {Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ}
    (hQ : Q R = 0) (hP : P u R = 0) : cylinderCurve w c V Q P u R = c u := by
  rw [cylinderCurve_def, hQ, hP, zero_add, zero_add, add_sub_cancel_right]

/-- Let `P` and `S` vanish on `(-∞, 0]`. Where `Q R = 0`, `R ≤ R_p u` and `R ≤ R_s u`, the curve
with the profile `cylinderProfile P S R_p R_s` is the height `c u`. -/
theorem cylinderCurve_eq_of_le_bendRadius (w : ℝ) (c V : ℝ → ℝ) {Q P S R_p R_s : ℝ → ℝ}
    {u R : ℝ} (hQ : Q R = 0) (hP : Set.EqOn P 0 (Set.Iic 0)) (hS : Set.EqOn S 0 (Set.Iic 0))
    (hR : R ≤ R_p u) (hRs : R ≤ R_s u) :
    cylinderCurve w c V Q (cylinderProfile P S R_p R_s) u R = c u :=
  cylinderCurve_eq_of_eq_zero w c V hQ (cylinderProfile_eq_zero_of_le hP hS hR hRs)

/-- Where the step `V u` vanishes, the curve is `c u + smoothedMin w (Q R + w) (P u R)`. -/
theorem cylinderCurve_eq_of_step_eq_zero {w : ℝ} (hw : 0 < w) (c : ℝ → ℝ) {V Q : ℝ → ℝ}
    {P : ℝ → ℝ → ℝ} {u R : ℝ} (hV : V u = 0) :
    cylinderCurve w c V Q P u R = c u + smoothedMin w (Q R + w) (P u R) := by
  have h₁ : smoothedMin w (Q R + 2 * w) (P u R + 0 + w) =
      smoothedMin w (Q R + w) (P u R) + w := by
    rw [← smoothedMin_add_add_right]
    ring_nf
  rw [cylinderCurve_def, hV, h₁, zero_add,
    smoothedMin_eq_right (a := 2 * w) (b := w) hw (by linarith)]
  ring

/-- Where the step `V u` vanishes and `P u R ≤ Q R`, the curve is `c u + P u R`. -/
theorem cylinderCurve_eq_add_right {w : ℝ} (hw : 0 < w) (c : ℝ → ℝ) {V Q : ℝ → ℝ}
    {P : ℝ → ℝ → ℝ} {u R : ℝ} (hV : V u = 0) (h : P u R ≤ Q R) :
    cylinderCurve w c V Q P u R = c u + P u R := by
  rw [cylinderCurve_eq_of_step_eq_zero hw c hV, smoothedMin_eq_right hw (by linarith)]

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
  have h₁ := smoothedMin_le_right hw (Q R + 2 * w) (P u R + V u + w)
  have h₂ := min_sub_le_smoothedMin hw (2 * w) (V u + w)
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

/-! ### A lower bound -/

/-- Where `0 ≤ Q R` and `0 ≤ P u R`, the curve is at least the height `c u`: the arguments of
its first smoothed minimum are at least those of the second one. -/
theorem le_cylinderCurve (w : ℝ) (c V : ℝ → ℝ) {Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ}
    (hQ : 0 ≤ Q R) (hP : 0 ≤ P u R) : c u ≤ cylinderCurve w c V Q P u R := by
  have := smoothedMin_le_smoothedMin (δ := w) (by linarith : 2 * w ≤ Q R + 2 * w)
    (by linarith : V u + w ≤ P u R + V u + w)
  rw [cylinderCurve_def]
  linarith

/-! ### The criterion over `R` on the bends and the straight parts -/

/-- The criterion over `R` on a gentle bend: `ρ` satisfies it at `R` if `0 < ρ R ≤ R_q`,
`0 ≤ ρ' R ≤ 1 / 2`, `ρ'' R ≤ 1 / (2 R_q)` and `R_q ≤ R`. Then `ρ' ρ ≤ R_q / 2 < R` and
`1 / ρ - ρ' ³ / R ≥ 1 / R_q - 1 / (8 R_q) > ρ''`. -/
theorem isConvexShapeOverRAt_of_le_of_iteratedDeriv_two_le_one_div_two_mul {ρ : ℝ → ℝ}
    {R R_q : ℝ} (hρ : 0 < ρ R) (hρR_q : ρ R ≤ R_q) (hd : 0 ≤ deriv ρ R) (hd' : deriv ρ R ≤ 1 / 2)
    (he : iteratedDeriv 2 ρ R ≤ 1 / (2 * R_q)) (hR : R_q ≤ R) : IsConvexShapeOverRAt ρ R := by
  have hR_q : 0 < R_q := by linarith
  have hR₀ : 0 < R := hR_q.trans_le hR
  refine isConvexShapeOverRAt_of_deriv_nonneg hR₀ hρ hd ?_ ?_
  · rw [div_lt_div_iff₀ hR₀ hρ]
    nlinarith
  · have h₁ : 1 / R_q ≤ 1 / ρ R := by
      rw [div_le_div_iff₀ hR_q hρ]
      linarith
    have h₂ : deriv ρ R ^ 3 / R ≤ 1 / (8 * R_q) := by
      rw [div_le_div_iff₀ hR₀ (by positivity)]
      have : deriv ρ R ^ 3 ≤ (1 / 2) ^ 3 := pow_le_pow_left₀ hd hd' 3
      nlinarith
    have h₃ : 1 / (2 * R_q) < 1 / R_q - 1 / (8 * R_q) := by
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
  refine isConvexShapeOverRAt_of_deriv_nonneg hR₀ hρ hd ?_ ?_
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
over `R` if `0 < c u + Q R ≤ R_q`, `0 ≤ Q' R ≤ 1 / 2`, `Q'' R ≤ 1 / (2 R_q)` and
`R_q ≤ R`. -/
theorem isConvexShapeOverRAt_cylinderCurve_of_le_of_iteratedDeriv_two_le_one_div_two_mul {w : ℝ}
    (hw : 0 < w) (c : ℝ → ℝ) {V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R R_q : ℝ} (hV : 2 * w ≤ V u)
    (h : ∀ᶠ R' in 𝓝 R, Q R' + 2 * w ≤ P u R' + V u) (hq : 0 < c u + Q R)
    (hqR_q : c u + Q R ≤ R_q) (hd : 0 ≤ deriv Q R) (hd' : deriv Q R ≤ 1 / 2)
    (he : iteratedDeriv 2 Q R ≤ 1 / (2 * R_q)) (hR : R_q ≤ R) :
    IsConvexShapeOverRAt (cylinderCurve w c V Q P u) R := by
  refine (isConvexShapeOverRAt_cylinderCurve_iff_add_left hw c hV h).2 ?_
  refine isConvexShapeOverRAt_of_le_of_iteratedDeriv_two_le_one_div_two_mul hq hqR_q ?_ ?_ ?_
    hR <;>
    simpa only [deriv_const_add, iteratedDeriv_const_add two_pos]

/-- On a straight part of `c u + Q`, where the curve is `c u + Q` near `R` and `Q'' R ≤ 0`: it
satisfies the criterion over `R` if `0 < R`, `0 < c u + Q R`, `Q' R (c u + Q R) < R` and
`Q' R ³ (c u + Q R) < R`. -/
theorem isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_nonpos_left {w : ℝ}
    (hw : 0 < w) (c : ℝ → ℝ) {V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ} (hV : 2 * w ≤ V u)
    (h : ∀ᶠ R' in 𝓝 R, Q R' + 2 * w ≤ P u R' + V u) (hR : 0 < R) (hq : 0 < c u + Q R)
    (he : iteratedDeriv 2 Q R ≤ 0)
    (hdq : deriv Q R * (c u + Q R) < R) (hd₃ : deriv Q R ^ 3 * (c u + Q R) < R) :
    IsConvexShapeOverRAt (cylinderCurve w c V Q P u) R := by
  refine (isConvexShapeOverRAt_cylinderCurve_iff_add_left hw c hV h).2 ?_
  refine isConvexShapeOverRAt_of_iteratedDeriv_two_nonpos hR hq ?_ ?_ ?_ <;>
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
`0 < R`, `0 < c u + P u R`, `(P u)' R (c u + P u R) < R` and
`(P u)' R ³ (c u + P u R) < R`. -/
theorem isConvexShapeOverRAt_cylinderCurve_of_iteratedDeriv_two_nonpos_right {w : ℝ}
    (hw : 0 < w) (c : ℝ → ℝ) {V Q : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {u R : ℝ} (hV : V u = 0)
    (h : ∀ᶠ R' in 𝓝 R, P u R' ≤ Q R') (hR : 0 < R) (hq : 0 < c u + P u R)
    (he : iteratedDeriv 2 (P u) R ≤ 0)
    (hdq : deriv (P u) R * (c u + P u R) < R)
    (hd₃ : deriv (P u) R ^ 3 * (c u + P u R) < R) :
    IsConvexShapeOverRAt (cylinderCurve w c V Q P u) R := by
  refine (isConvexShapeOverRAt_cylinderCurve_iff_add_right hw c hV h).2 ?_
  refine isConvexShapeOverRAt_of_iteratedDeriv_two_nonpos hR hq ?_ ?_ ?_ <;>
    simpa only [deriv_const_add, iteratedDeriv_const_add two_pos]

end SymplecticGeometry

end
