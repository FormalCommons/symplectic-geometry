/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import SymplecticGeometry.Analysis.Calculus.IteratedDeriv.Defs
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Deriv

/-!
# A smoothed absolute value

For `δ > 0`, `SymplecticGeometry.smoothedSign δ` is a smooth odd nondecreasing step from `-1` to
`1` across `[-δ, δ]`, built from `Real.smoothTransition`. Its primitive
`SymplecticGeometry.smoothedAbs δ`, normalized to be `t` for `t ≥ δ`, is a smooth even convex
function with slope in `[-1, 1]` that is equal to `|t|` wherever `δ ≤ |t|`. It is the building
block of the smoothed maximum of `SmoothedMax/Basic.lean`.

## Main declarations

* `SymplecticGeometry.smoothedSign`: the smooth step, with `smoothedSign_of_le`,
  `smoothedSign_of_le_neg`, `smoothedSign_neg`, `abs_smoothedSign_le_one`,
  `abs_smoothedSign_lt_one`, `monotone_smoothedSign`, its signs `smoothedSign_nonneg` and
  `smoothedSign_nonpos`, and its derivative `hasDerivAt_smoothedSign`, `deriv_smoothedSign`.
* `SymplecticGeometry.smoothedAbs`: the smoothing of `|t|` on `(-δ, δ)`.
* `SymplecticGeometry.contDiff_smoothedAbs`, `SymplecticGeometry.deriv_smoothedAbs`,
  `SymplecticGeometry.abs_deriv_smoothedAbs_le_one`,
  `SymplecticGeometry.iteratedDeriv_two_smoothedAbs`,
  `SymplecticGeometry.iteratedDeriv_two_smoothedAbs_nonneg`: smoothness, the first two
  derivatives, and bounds on them.
* `SymplecticGeometry.exists_pos_div_le_iteratedDeriv_two_smoothedAbs`: for each `ε > 0` there is
  `c > 0` such that `c / δ ≤ (smoothedAbs δ)''(t)` wherever `|smoothedSign δ t| ≤ 1 - ε`; it is
  a consequence of the lower bound of the next item, with `c = 2 min ε 1`.
  `SymplecticGeometry.one_sub_smoothedSign_sq_div_two_mul_lt` turns it into the bound on the error
  of a smoothing that the smoothed maximum and minimum of two `i`-convex shapes use, and
  `SymplecticGeometry.exists_pos_forall_one_sub_smoothedSign_sq_div_two_mul_lt` gives a `δ₀ > 0`
  below which that bound holds for given margins and bounds.
* `SymplecticGeometry.two_mul_one_sub_smoothedSign_sq_div_le_iteratedDeriv_two_smoothedAbs` and
  `SymplecticGeometry.exists_forall_iteratedDeriv_two_smoothedAbs_le`: the curvature of
  `smoothedAbs δ` lies between `2 (1 - s²) / δ`, with `s = smoothedSign δ t`, and `C / δ` for a
  constant `C`, which is then nonnegative
  (`SymplecticGeometry.nonneg_of_iteratedDeriv_two_smoothedAbs_le`). The lower bound follows from
  `8 ψ (1 - ψ) ≤ ψ'` for `ψ = Real.smoothTransition`
  (`Real.smoothTransition.eight_mul_mul_one_sub_le_deriv`). By the lower bound, where `T ≤ 2 / δ`
  the curvature makes up for an error `(1 - s²) / 2 · g T`
  (`SymplecticGeometry.one_sub_smoothedSign_sq_div_two_mul_le`).
* `SymplecticGeometry.convexOn_smoothedAbs`: convexity.
* `SymplecticGeometry.smoothedAbs_eq_abs`, `SymplecticGeometry.abs_le_smoothedAbs`,
  `SymplecticGeometry.smoothedAbs_le_abs_add`: comparison with `|t|`.
* `SymplecticGeometry.smoothedSign_eq_smoothedSign_one` and
  `SymplecticGeometry.smoothedAbs_eq_mul_smoothedAbs_one`: for `δ ≠ 0`, each is its width-`1`
  version rescaled by `δ`. Since `s ↦ smoothedAbs 1 s - s` is nonnegative and nonincreasing on
  `[0, ∞)`, the rescaling gives `SymplecticGeometry.monotoneOn_smoothedAbs_width`: it grows with
  the width `δ > 0`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 3, smoothing of maxima.
-/

public section

noncomputable section

open Set Filter Topology intervalIntegral

namespace SymplecticGeometry

variable {δ : ℝ}

/-! ### The smoothed sign -/

/-- A smooth odd nondecreasing step from `-1` to `1` across `[-δ, δ]`:
`s ↦ 2 ψ((s + δ) / (2 δ)) - 1`, with `ψ = Real.smoothTransition`. For `δ > 0` it is `-1` on
`(-∞, -δ]` and `1` on `[δ, ∞)`. -/
def smoothedSign (δ s : ℝ) : ℝ :=
  2 * Real.smoothTransition ((s + δ) / (2 * δ)) - 1

theorem smoothedSign_def (δ s : ℝ) :
    smoothedSign δ s = 2 * Real.smoothTransition ((s + δ) / (2 * δ)) - 1 :=
  (rfl)

theorem contDiff_smoothedSign {n : ℕ∞} (δ : ℝ) : ContDiff ℝ n (smoothedSign δ) :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    ((contDiff_id.add contDiff_const).div_const _))).sub contDiff_const

theorem continuous_smoothedSign (δ : ℝ) : Continuous (smoothedSign δ) :=
  (contDiff_smoothedSign (n := 0) δ).continuous

/-- For `δ > 0`, `smoothedSign δ s = 1` for `s ≥ δ`. -/
theorem smoothedSign_of_le (hδ : 0 < δ) {s : ℝ} (hs : δ ≤ s) : smoothedSign δ s = 1 := by
  rw [smoothedSign_def,
    Real.smoothTransition.one_of_one_le ((one_le_div (by positivity)).2 (by linarith))]
  norm_num

/-- For `δ > 0`, `smoothedSign δ` is odd. -/
@[simp]
theorem smoothedSign_neg (hδ : 0 < δ) (s : ℝ) : smoothedSign δ (-s) = -smoothedSign δ s := by
  have : (-s + δ) / (2 * δ) = 1 - (s + δ) / (2 * δ) := by field_simp; ring
  rw [smoothedSign_def, smoothedSign_def, this, Real.smoothTransition.one_sub]
  ring

/-- For `δ > 0`, `smoothedSign δ s = -1` for `s ≤ -δ`. -/
theorem smoothedSign_of_le_neg (hδ : 0 < δ) {s : ℝ} (hs : s ≤ -δ) : smoothedSign δ s = -1 := by
  rw [← neg_neg s, smoothedSign_neg hδ, smoothedSign_of_le hδ (le_neg_of_le_neg hs)]

/-- `smoothedSign δ` takes its values in `[-1, 1]`. -/
theorem abs_smoothedSign_le_one (δ s : ℝ) : |smoothedSign δ s| ≤ 1 := by
  have h₀ := Real.smoothTransition.nonneg ((s + δ) / (2 * δ))
  have h₁ := Real.smoothTransition.le_one ((s + δ) / (2 * δ))
  rw [smoothedSign_def, abs_le]
  constructor <;> linarith

/-- On `(-δ, δ)`, `smoothedSign δ` lies strictly between `-1` and `1`. -/
theorem abs_smoothedSign_lt_one {s : ℝ} (hs : |s| < δ) : |smoothedSign δ s| < 1 := by
  have hδ : 0 < δ := (abs_nonneg s).trans_lt hs
  obtain ⟨h₁, h₂⟩ := abs_lt.1 hs
  have h₀ := Real.smoothTransition.pos_of_pos (x := (s + δ) / (2 * δ))
    (div_pos (by linarith) (by positivity))
  have h₃ := Real.smoothTransition.lt_one_of_lt_one (x := (s + δ) / (2 * δ))
    ((div_lt_one (by positivity)).2 (by linarith))
  rw [smoothedSign_def, abs_lt]
  constructor <;> linarith

/-- For `δ ≥ 0`, `smoothedSign δ` is nondecreasing. -/
theorem monotone_smoothedSign (hδ : 0 ≤ δ) : Monotone (smoothedSign δ) := by
  intro s t hst
  have := Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (by linarith : s + δ ≤ t + δ) (by positivity : (0 : ℝ) ≤ 2 * δ))
  rw [smoothedSign_def, smoothedSign_def]
  linarith

/-- The derivative of `smoothedSign δ` at `s` is `ψ'((s + δ) / (2 δ)) / δ`, with
`ψ = Real.smoothTransition`. For `δ = 0` both sides vanish. -/
theorem hasDerivAt_smoothedSign (δ s : ℝ) :
    HasDerivAt (smoothedSign δ) (deriv Real.smoothTransition ((s + δ) / (2 * δ)) / δ) s := by
  have h := ((((hasDerivAt_id s).add_const δ).div_const (2 * δ)).smoothTransition.const_mul
    2).sub_const 1
  convert h using 1
  · exact funext fun x ↦ smoothedSign_def δ x
  · simp only [id_eq]
    field_simp

/-- The derivative of `smoothedSign δ` is `s ↦ ψ'((s + δ) / (2 δ)) / δ`, with
`ψ = Real.smoothTransition`. -/
@[simp]
theorem deriv_smoothedSign (δ : ℝ) :
    deriv (smoothedSign δ) = fun s ↦ deriv Real.smoothTransition ((s + δ) / (2 * δ)) / δ :=
  funext fun s ↦ (hasDerivAt_smoothedSign δ s).deriv

/-- For `δ > 0`, `smoothedSign δ` is nonnegative on `[0, ∞)`. -/
theorem smoothedSign_nonneg (hδ : 0 < δ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ smoothedSign δ s := by
  have := monotone_smoothedSign hδ.le (neg_le_self hs)
  rw [smoothedSign_neg hδ] at this
  linarith

/-- For `δ > 0`, `smoothedSign δ` is nonpositive on `(-∞, 0]`. -/
theorem smoothedSign_nonpos (hδ : 0 < δ) {s : ℝ} (hs : s ≤ 0) : smoothedSign δ s ≤ 0 := by
  have := smoothedSign_nonneg hδ (neg_nonneg.2 hs)
  rw [smoothedSign_neg hδ] at this
  linarith

/-- For `δ ≠ 0`, `smoothedSign δ` is `smoothedSign 1` rescaled by `δ`. -/
theorem smoothedSign_eq_smoothedSign_one (hδ : δ ≠ 0) (s : ℝ) :
    smoothedSign δ s = smoothedSign 1 (s / δ) := by
  rw [smoothedSign_def, smoothedSign_def]
  congr 3
  field_simp

/-! ### The smoothed absolute value -/

/-- A smoothing of the absolute value on `(-δ, δ)`: the primitive of `smoothedSign δ`, shifted so
that it is equal to `|t|` wherever `δ ≤ |t|` (`smoothedAbs_eq_abs`, for `0 < δ`). -/
def smoothedAbs (δ t : ℝ) : ℝ :=
  (∫ s in (0 : ℝ)..t, smoothedSign δ s) + (δ - ∫ s in (0 : ℝ)..δ, smoothedSign δ s)

theorem smoothedAbs_def (δ t : ℝ) :
    smoothedAbs δ t =
      (∫ s in (0 : ℝ)..t, smoothedSign δ s) + (δ - ∫ s in (0 : ℝ)..δ, smoothedSign δ s) :=
  (rfl)

/-- The derivative of `smoothedAbs δ` at `t` is `smoothedSign δ t`. -/
theorem hasDerivAt_smoothedAbs (δ t : ℝ) : HasDerivAt (smoothedAbs δ) (smoothedSign δ t) t := by
  have h := ((continuous_smoothedSign δ).integral_hasStrictDerivAt 0 t).hasDerivAt
  exact (h.add_const _).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ smoothedAbs_def δ s)

/-- The derivative of `smoothedAbs δ` is `smoothedSign δ`. -/
@[simp]
theorem deriv_smoothedAbs (δ : ℝ) : deriv (smoothedAbs δ) = smoothedSign δ :=
  funext fun t ↦ (hasDerivAt_smoothedAbs δ t).deriv

theorem differentiable_smoothedAbs (δ : ℝ) : Differentiable ℝ (smoothedAbs δ) :=
  fun t ↦ (hasDerivAt_smoothedAbs δ t).differentiableAt

/-- `smoothedAbs δ` is smooth. -/
theorem contDiff_smoothedAbs {n : ℕ∞} (δ : ℝ) : ContDiff ℝ n (smoothedAbs δ) := by
  have : ContDiff ℝ (⊤ : ℕ∞) (smoothedAbs δ) :=
    contDiff_infty_iff_deriv.2 ⟨differentiable_smoothedAbs δ, by
      rw [deriv_smoothedAbs]; exact contDiff_smoothedSign δ⟩
  exact this.of_le (by exact_mod_cast le_top)

/-- The derivative of `smoothedAbs δ` lies in `[-1, 1]`. -/
theorem abs_deriv_smoothedAbs_le_one (δ t : ℝ) : |deriv (smoothedAbs δ) t| ≤ 1 := by
  rw [deriv_smoothedAbs]
  exact abs_smoothedSign_le_one δ t

/-- For `δ ≥ 0`, `smoothedAbs δ` is convex on `ℝ`. -/
theorem convexOn_smoothedAbs (hδ : 0 ≤ δ) : ConvexOn ℝ univ (smoothedAbs δ) :=
  Monotone.convexOn_univ_of_deriv (differentiable_smoothedAbs δ)
    (by rw [deriv_smoothedAbs]; exact monotone_smoothedSign hδ)

/-- For `δ ≥ 0`, the second derivative of `smoothedAbs δ` is nonnegative. -/
theorem iteratedDeriv_two_smoothedAbs_nonneg (hδ : 0 ≤ δ) (t : ℝ) :
    0 ≤ iteratedDeriv 2 (smoothedAbs δ) t := by
  rw [iteratedDeriv_two, deriv_smoothedAbs]
  exact (monotone_smoothedSign hδ).deriv_nonneg

/-- The second derivative of `smoothedAbs δ` at `t` is `ψ'((t + δ) / (2 δ)) / δ`, with
`ψ = Real.smoothTransition`. -/
theorem iteratedDeriv_two_smoothedAbs (δ t : ℝ) :
    iteratedDeriv 2 (smoothedAbs δ) t =
      deriv Real.smoothTransition ((t + δ) / (2 * δ)) / δ := by
  rw [iteratedDeriv_two, deriv_smoothedAbs, deriv_smoothedSign]

/-- The curvature of `smoothedAbs δ` is at least `2 (1 - s²) / δ`, where `s = smoothedSign δ t` is
its slope: a lower bound of order `1 / δ` that degrades only as fast as `1 - s²` where the slope
nears `±1`. -/
theorem two_mul_one_sub_smoothedSign_sq_div_le_iteratedDeriv_two_smoothedAbs (hδ : 0 < δ)
    (t : ℝ) : 2 * (1 - smoothedSign δ t ^ 2) / δ ≤ iteratedDeriv 2 (smoothedAbs δ) t := by
  rw [iteratedDeriv_two_smoothedAbs, smoothedSign_def]
  gcongr
  linarith [Real.smoothTransition.eight_mul_mul_one_sub_le_deriv ((t + δ) / (2 * δ))]

/-- Away from the ends `±1` of its slope, `smoothedAbs δ` curves at a rate of order `1 / δ`: for
each `ε > 0` there is `c > 0`, for instance `c = 2 min ε 1`, such that
`c / δ ≤ (smoothedAbs δ)''(t)` for all `δ > 0` and all `t` with `|smoothedSign δ t| ≤ 1 - ε`. -/
theorem exists_pos_div_le_iteratedDeriv_two_smoothedAbs {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ δ > 0, ∀ t, |smoothedSign δ t| ≤ 1 - ε →
      c / δ ≤ iteratedDeriv 2 (smoothedAbs δ) t := by
  refine ⟨2 * min ε 1, by positivity, fun δ hδ t ht ↦ ?_⟩
  refine le_trans ?_ (two_mul_one_sub_smoothedSign_sq_div_le_iteratedDeriv_two_smoothedAbs hδ t)
  -- With `e = min ε 1 ∈ (0, 1]`, `|s| ≤ 1 - e` gives `1 - s² ≥ e (2 - e) ≥ e`.
  have he₀ : 0 < min ε 1 := lt_min hε one_pos
  have he₁ : min ε 1 ≤ 1 := min_le_right ε 1
  have hs : |smoothedSign δ t| ≤ 1 - min ε 1 := ht.trans (by linarith [min_le_left ε 1])
  have hsq : smoothedSign δ t ^ 2 ≤ (1 - min ε 1) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  gcongr
  nlinarith

/-- The curvature of `smoothedAbs δ` is at most of order `1 / δ`: there is `C` with
`(smoothedAbs δ)''(t) ≤ C / δ` for all `δ > 0` and all `t`. -/
theorem exists_forall_iteratedDeriv_two_smoothedAbs_le :
    ∃ C, ∀ δ > 0, ∀ t, iteratedDeriv 2 (smoothedAbs δ) t ≤ C / δ := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  refine ⟨L, fun δ hδ t ↦ ?_⟩
  rw [iteratedDeriv_two_smoothedAbs]
  gcongr
  exact (le_abs_self _).trans (hL _)

/-- A bound `(smoothedAbs δ)''(t) ≤ C / δ` with `δ > 0` forces `0 ≤ C`, since the second
derivative is nonnegative. -/
theorem nonneg_of_iteratedDeriv_two_smoothedAbs_le {C t : ℝ} (hδ : 0 < δ)
    (h : iteratedDeriv 2 (smoothedAbs δ) t ≤ C / δ) : 0 ≤ C := by
  have := (iteratedDeriv_two_smoothedAbs_nonneg hδ.le t).trans h
  rwa [le_div_iff₀ hδ, zero_mul] at this

/-- **The error of a smoothing by `smoothedAbs δ`.** Let `s = smoothedSign δ t` and
`p = (smoothedAbs δ)'' t`. If `0 ≤ g`, `0 ≤ T ≤ Q`, `g T ≤ G` and `ε G < a`, and if `c / δ ≤ p`
wherever `|s| ≤ 1 - ε`, with `δ Q ≤ c`, then `(1 - s²) / 2 · g T < a + p g / 2`: where `|s|` is
near `1` the weight `(1 - s²) / 2` is below `ε`, and elsewhere the curvature `p ≥ Q` makes up for
the error. -/
theorem one_sub_smoothedSign_sq_div_two_mul_lt {δ ε a c g T Q G t : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (hg : 0 ≤ g) (hT : 0 ≤ T) (hTQ : T ≤ Q) (hG : g * T ≤ G) (hεG : ε * G < a)
    (hc : |smoothedSign δ t| ≤ 1 - ε → c / δ ≤ iteratedDeriv 2 (smoothedAbs δ) t)
    (hδQ : δ * Q ≤ c) :
    (1 - smoothedSign δ t ^ 2) / 2 * (g * T) < a + iteratedDeriv 2 (smoothedAbs δ) t * g / 2 := by
  have hp := iteratedDeriv_two_smoothedAbs_nonneg hδ.le t
  set s := smoothedSign δ t
  set p := iteratedDeriv 2 (smoothedAbs δ) t
  have hgT : 0 ≤ g * T := mul_nonneg hg hT
  by_cases hsε : |s| ≤ 1 - ε
  · have ha : 0 < a := lt_of_le_of_lt (mul_nonneg hε.le (hgT.trans hG)) hεG
    have hpQ : Q ≤ p := le_trans ((le_div_iff₀ hδ).2 (by linarith)) (hc hsε)
    calc (1 - s ^ 2) / 2 * (g * T) ≤ 1 / 2 * (g * p) := by
          gcongr
          · linarith [sq_nonneg s]
          · exact hTQ.trans hpQ
      _ < a + p * g / 2 := by linarith
  · have hs₃ : (1 - s ^ 2) / 2 < ε := by
      rw [not_le] at hsε
      rcases le_or_gt 0 (1 - ε) with h | h
      · have : (1 - ε) ^ 2 < s ^ 2 := by
          rw [← sq_abs s]
          exact pow_lt_pow_left₀ hsε h two_ne_zero
        linarith [sq_nonneg ε]
      · linarith [sq_nonneg s]
    calc (1 - s ^ 2) / 2 * (g * T) ≤ ε * (g * T) := by gcongr
      _ ≤ ε * G := by gcongr
      _ < a := hεG
      _ ≤ a + p * g / 2 := by linarith [mul_nonneg hp hg]

/-- **A uniform choice of the smoothing parameter.** For `a > 0` and bounds `G` and `Q` there is
`δ₀ > 0` such that for every `δ ∈ (0, δ₀]`, all `g ≥ 0` and `T ∈ [0, Q]` with `g T ≤ G`, and
all `t`, `(1 - s²) / 2 · g T < a + p g / 2`, where `s = smoothedSign δ t` and
`p = (smoothedAbs δ)'' t`. -/
theorem exists_pos_forall_one_sub_smoothedSign_sq_div_two_mul_lt {a : ℝ} (ha : 0 < a) (G Q : ℝ) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ {g T : ℝ}, 0 ≤ g → 0 ≤ T → T ≤ Q → g * T ≤ G → ∀ t,
      (1 - smoothedSign δ t ^ 2) / 2 * (g * T) <
        a + iteratedDeriv 2 (smoothedAbs δ) t * g / 2 := by
  set ε := a / (2 * (|G| + 1))
  have hε : 0 < ε := by positivity
  have hεG : ε * G < a := by
    calc ε * G ≤ ε * |G| := by gcongr; exact le_abs_self G
      _ < a := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg G]
  obtain ⟨c, hc, hcδ⟩ := exists_pos_div_le_iteratedDeriv_two_smoothedAbs hε
  refine ⟨c / (|Q| + 1), by positivity, fun δ hδ hδ₀ g T hg hT hTQ hG t ↦
    one_sub_smoothedSign_sq_div_two_mul_lt hδ hε hg hT hTQ hG hεG (hcδ δ hδ t) ?_⟩
  calc δ * Q ≤ δ * |Q| := by gcongr; exact le_abs_self Q
    _ ≤ c / (|Q| + 1) * |Q| := by gcongr
    _ ≤ c := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg Q]

/-- For `δ > 0`, `g ≥ 0` and `T ≤ 2 / δ`, the curvature of `smoothedAbs δ` makes up for the error
`(1 - s²) / 2 · g T`, where `s = smoothedSign δ t`: it is at most `p g / 2`, where
`p = (smoothedAbs δ)'' t`. -/
theorem one_sub_smoothedSign_sq_div_two_mul_le (hδ : 0 < δ) {g T : ℝ} (hg : 0 ≤ g)
    (hT : T ≤ 2 / δ) (t : ℝ) :
    (1 - smoothedSign δ t ^ 2) / 2 * (g * T) ≤ iteratedDeriv 2 (smoothedAbs δ) t * g / 2 := by
  have hp := two_mul_one_sub_smoothedSign_sq_div_le_iteratedDeriv_two_smoothedAbs hδ t
  have hs := abs_le.1 (abs_smoothedSign_le_one δ t)
  have h1s : 0 ≤ 1 - smoothedSign δ t ^ 2 := by nlinarith
  calc (1 - smoothedSign δ t ^ 2) / 2 * (g * T)
      ≤ (1 - smoothedSign δ t ^ 2) / 2 * (g * (2 / δ)) := by gcongr
    _ = 2 * (1 - smoothedSign δ t ^ 2) / δ * g / 2 := by ring
    _ ≤ iteratedDeriv 2 (smoothedAbs δ) t * g / 2 := by gcongr

/-- `smoothedAbs δ t = t` for `t ≥ δ > 0`. -/
theorem smoothedAbs_of_le (hδ : 0 < δ) {t : ℝ} (ht : δ ≤ t) : smoothedAbs δ t = t := by
  have hc := continuous_smoothedSign δ
  have h₁ : (∫ s in δ..t, smoothedSign δ s) = t - δ := by
    rw [integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦ ?_]
    · simp
    · rw [uIcc_of_le ht] at hs
      exact smoothedSign_of_le hδ hs.1
  rw [smoothedAbs_def, ← integral_add_adjacent_intervals (b := δ) (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _), h₁]
  ring

/-- For `δ > 0`, `smoothedAbs δ` is even. -/
@[simp]
theorem smoothedAbs_neg (hδ : 0 < δ) (t : ℝ) : smoothedAbs δ (-t) = smoothedAbs δ t := by
  have hd : Differentiable ℝ fun s ↦ smoothedAbs δ (-s) - smoothedAbs δ s :=
    ((differentiable_smoothedAbs δ).comp differentiable_neg).sub (differentiable_smoothedAbs δ)
  have h := is_const_of_deriv_eq_zero hd (fun s ↦ by
    have : HasDerivAt (fun s ↦ smoothedAbs δ (-s) - smoothedAbs δ s) _ s :=
      ((hasDerivAt_smoothedAbs δ (-s)).comp s (hasDerivAt_neg s)).sub
        (hasDerivAt_smoothedAbs δ s)
    rw [this.deriv, smoothedSign_neg hδ]
    ring) t 0
  simp only [neg_zero, sub_self] at h
  linarith

/-- For `δ > 0`, `smoothedAbs δ t = |t|` wherever `δ ≤ |t|`. -/
theorem smoothedAbs_eq_abs (hδ : 0 < δ) {t : ℝ} (ht : δ ≤ |t|) : smoothedAbs δ t = |t| := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢
    exact smoothedAbs_of_le hδ ht
  · rw [abs_of_nonpos h] at ht ⊢
    rw [← smoothedAbs_neg hδ, smoothedAbs_of_le hδ ht]

/-- `t ↦ smoothedAbs δ t - t` is nonincreasing, since the slope of `smoothedAbs δ` is at most
`1`. -/
theorem antitone_smoothedAbs_sub_id (δ : ℝ) : Antitone fun t ↦ smoothedAbs δ t - t :=
  antitone_of_hasDerivAt_nonpos (fun t ↦ (hasDerivAt_smoothedAbs δ t).sub (hasDerivAt_id t))
    fun t ↦ sub_nonpos.2 (abs_le.1 (abs_smoothedSign_le_one δ t)).2

/-- For `δ > 0`, `smoothedAbs δ` lies above the absolute value. -/
theorem abs_le_smoothedAbs (hδ : 0 < δ) (t : ℝ) : |t| ≤ smoothedAbs δ t := by
  have key (t : ℝ) : t ≤ smoothedAbs δ t := by
    rcases le_total δ t with h | h
    · exact (smoothedAbs_of_le hδ h).ge
    · have := antitone_smoothedAbs_sub_id δ h
      simp only [smoothedAbs_of_le hδ le_rfl, sub_self] at this
      linarith
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]; exact key t
  · rw [abs_of_nonpos h, ← smoothedAbs_neg hδ]; exact key (-t)

/-- For `δ > 0`, `smoothedAbs δ` lies below `|t| + δ`. -/
theorem smoothedAbs_le_abs_add (hδ : 0 < δ) (t : ℝ) : smoothedAbs δ t ≤ |t| + δ := by
  have h0 : smoothedAbs δ 0 ≤ δ := by
    rw [smoothedAbs_def, integral_same, zero_add, sub_le_self_iff]
    exact integral_nonneg hδ.le fun s hs ↦ smoothedSign_nonneg hδ hs.1
  have key {t : ℝ} (ht : 0 ≤ t) : smoothedAbs δ t ≤ t + δ := by
    have := antitone_smoothedAbs_sub_id δ ht
    simp only [sub_zero] at this
    linarith
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h]; exact key h
  · rw [abs_of_nonpos h, ← smoothedAbs_neg hδ]; exact key (neg_nonneg.2 h)

/-- For `δ ≠ 0`, `smoothedAbs δ` is `smoothedAbs 1` rescaled by `δ`. -/
theorem smoothedAbs_eq_mul_smoothedAbs_one (hδ : δ ≠ 0) (t : ℝ) :
    smoothedAbs δ t = δ * smoothedAbs 1 (t / δ) := by
  have h (b : ℝ) : (∫ s in (0 : ℝ)..b, smoothedSign δ s) =
      δ * ∫ s in (0 : ℝ)..b / δ, smoothedSign 1 s := by
    simp_rw [smoothedSign_eq_smoothedSign_one hδ]
    rw [integral_comp_div (smoothedSign 1) hδ, zero_div, smul_eq_mul]
  rw [smoothedAbs_def, smoothedAbs_def, h, h, div_self hδ]
  ring

/-- The value of `smoothedAbs δ` at a point does not decrease as the width `δ > 0` grows. -/
theorem monotoneOn_smoothedAbs_width (t : ℝ) : MonotoneOn (fun δ ↦ smoothedAbs δ t) (Ioi 0) := by
  have key {t : ℝ} (ht : 0 ≤ t) : MonotoneOn (fun δ ↦ smoothedAbs δ t) (Ioi 0) := by
    intro δ (hδ : 0 < δ) δ' (hδ' : 0 < δ') hle
    have h₁ : t / δ' ≤ t / δ := div_le_div_of_nonneg_left ht hδ hle
    have h₂ := antitone_smoothedAbs_sub_id 1 h₁
    have h₃ : 0 ≤ smoothedAbs 1 (t / δ) - t / δ := by
      linarith [abs_le_smoothedAbs one_pos (t / δ), le_abs_self (t / δ)]
    have h₄ := mul_le_mul hle h₂ h₃ hδ'.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hδ.ne', mul_div_cancel₀ _ hδ'.ne'] at h₄
    simp only [smoothedAbs_eq_mul_smoothedAbs_one hδ.ne',
      smoothedAbs_eq_mul_smoothedAbs_one hδ'.ne']
    linarith
  rcases le_total 0 t with ht | ht
  · exact key ht
  · intro δ hδ δ' hδ' hle
    simpa only [smoothedAbs_neg (mem_Ioi.1 hδ), smoothedAbs_neg (mem_Ioi.1 hδ')] using
      key (neg_nonneg.2 ht) hδ hδ' hle

end SymplecticGeometry

end
