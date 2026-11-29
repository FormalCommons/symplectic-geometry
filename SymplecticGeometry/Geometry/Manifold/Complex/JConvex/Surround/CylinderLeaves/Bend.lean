/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity
import TauCeti.Analysis.SpecialFunctions.ConcaveTruncation
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# The bend profile of the cylinder leaves

A step of `exists_shapeFoliation_cylinder` (`Surround/ModelHandle.lean`): the profile `P` by which
the curves that leave the cylinder turn from slope `0` to slope `s₀ = 7 / 4`.

* `SymplecticGeometry.exists_bendProfile`: for `δ > 0`, a smooth, nondecreasing and nonnegative
  `P : ℝ → ℝ` that vanishes on `(-∞, 0]`, whose slope is monotone, `0` on `(-∞, 0]` and `7 / 4`
  on `[a, ∞)` for some `a ∈ (0, δ]`, with `3 δ / 5 ≤ P a ≤ 7 δ / 8` and
  `P'' ≤ 1 / (2 (δ / 32 + P))`.

With `ε = δ / 32`, the profiles with equality in the last bound satisfy
`P' ^ 2 = log (1 + P / ε)`. The time at which such a profile reaches the height `P` is, up to a
constant, Struwe's shape `SymplecticGeometry.struweShape ε K c` (`Surround/SpecialShape.lean`) at
`ε + P`, and the time at which it reaches the slope `y` is `2 ε ∫ t in 0..y, exp (t²)`. That
profile has `P'' = 1 / (2 ε)` where it leaves `0`, so it does not join the constant `0` smoothly,
and it has no closed form. The proof uses a slower profile with a closed form instead, with
enough room to cut it off at both ends. It is built for `ε = 1` and rescaled by
`P x = ε p (x / ε)`:

* the slope `y` is reached at the time `g y = 4 y (6 + y²) exp (y²) / (12 + 9 y² + 4 y⁴)`, whose
  derivative is `2 exp (y²) m y` with `m ≥ 1`, and `m` nondecreasing on `[0, √(15 / 4)]`; `g` is a
  smooth increasing bijection of `ℝ`, with smooth inverse `Y` (Mathlib's
  `Homeomorph.contDiff_symm_deriv`);
* the slope of `p` is `F (Y x)`, where `F y = 7 / 4 - T y + T (y - 7 / 4)`, for Tau Ceti's
  concave truncation `T = TauCeti.concaveTruncation 0 (1 / 64)`, is a smooth clamp of `y` to
  `[0, 7 / 4]` with `0 ≤ F' ≤ 1` and `F y ≤ y` for `y ≥ 0`, and `p` is its primitive vanishing
  at `0`;
* then `p'' = F' (Y) / g' (Y) ≤ 1 / g' (Y)`, and `g' (Y x) - 2 p x` is nondecreasing up to the time
  `a₀ = g (113 / 64)` at which the clamp is reached, as its derivative is
  `2 Y + m' (Y) / m (Y) - 2 F (Y) ≥ 0`; so `g' (Y) ≥ 2 (1 + p)` there, and `p'' = 0` beyond;
* `a₀ ≤ 32` and `96 / 5 ≤ p a₀ ≤ 28` come from `22 ≤ exp ((113 / 64)²) ≤ 23`, the lower bound on
  `p a₀` from `exp (Y²) - x / 32 - p` being nonincreasing, as `F y ≥ y - 1 / 32` on `[0, 113 / 64]`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  §4.5 (Struwe's shape) and §4.6.
-/

public section

namespace SymplecticGeometry

open Real Set Filter Topology intervalIntegral
open scoped ContDiff

/-! ### The time at which the slope reaches a given value -/

/-- The denominator of `bendTime`. -/
private theorem bendDen_pos (y : ℝ) : 0 < 12 + 9 * y ^ 2 + 4 * y ^ 4 := by positivity

/-- `y ↦ 4 y (6 + y²) exp (y²) / (12 + 9 y² + 4 y⁴)`. -/
private noncomputable def bendTime (y : ℝ) : ℝ :=
  4 * y * (6 + y ^ 2) * exp (y ^ 2) / (12 + 9 * y ^ 2 + 4 * y ^ 4)

/-- The factor by which the slope of `bendTime` exceeds `2 exp (y²)`. -/
private noncomputable def bendWeight (y : ℝ) : ℝ :=
  1 + y ^ 2 * (36 - 39 * y ^ 2 + 52 * y ^ 4) / (12 + 9 * y ^ 2 + 4 * y ^ 4) ^ 2

private theorem one_le_bendWeight (y : ℝ) : 1 ≤ bendWeight y := by
  have h : 0 ≤ 36 - 39 * y ^ 2 + 52 * y ^ 4 := by nlinarith [sq_nonneg (y ^ 2 - 3 / 8)]
  unfold bendWeight
  have := div_nonneg (mul_nonneg (sq_nonneg y) h) (sq_nonneg (12 + 9 * y ^ 2 + 4 * y ^ 4))
  linarith

private theorem bendWeight_pos (y : ℝ) : 0 < bendWeight y :=
  zero_lt_one.trans_le (one_le_bendWeight y)

/-- The slope `2 exp (y²) m y` of `bendTime`, for `m = bendWeight`. -/
private noncomputable def bendRate (y : ℝ) : ℝ := 2 * exp (y ^ 2) * bendWeight y

private theorem two_le_bendRate (y : ℝ) : 2 ≤ bendRate y := by
  have h1 := one_le_exp (sq_nonneg y)
  have h2 := one_le_bendWeight y
  rw [bendRate]
  nlinarith

private theorem bendRate_pos (y : ℝ) : 0 < bendRate y := zero_lt_two.trans_le (two_le_bendRate y)

private theorem hasDerivAt_bendTime (y : ℝ) :
    HasDerivAt bendTime (bendRate y) y := by
  have hD := bendDen_pos y
  have h := ((((hasDerivAt_id y).const_mul 4).mul ((hasDerivAt_pow 2 y).const_add 6)).mul
    (hasDerivAt_pow 2 y).exp).div
    (((hasDerivAt_pow 2 y).const_mul 9).const_add 12 |>.add ((hasDerivAt_pow 4 y).const_mul 4))
    hD.ne'
  convert h using 1
  · ext x; simp [bendTime]
  · simp only [bendRate, bendWeight, id, Pi.mul_apply, Pi.add_apply]
    field_simp
    ring

/-- The slope of `bendWeight`. -/
private noncomputable def bendWeight' (y : ℝ) : ℝ :=
  2 * y * (432 - 1260 * y ^ 2 + 1440 * y ^ 4 + 780 * y ^ 6 - 208 * y ^ 8) /
    (12 + 9 * y ^ 2 + 4 * y ^ 4) ^ 3

private theorem hasDerivAt_bendWeight (y : ℝ) : HasDerivAt bendWeight (bendWeight' y) y := by
  have hN : HasDerivAt (fun x ↦ x ^ 2 * (36 - 39 * x ^ 2 + 52 * x ^ 4))
      (2 * y * (36 - 39 * y ^ 2 + 52 * y ^ 4) + y ^ 2 * (-(39 * (2 * y)) + 52 * (4 * y ^ 3)))
      y := by
    have := (hasDerivAt_pow 2 y).mul
      (((hasDerivAt_pow 2 y).const_mul 39).const_sub 36 |>.add ((hasDerivAt_pow 4 y).const_mul 52))
    convert this using 1; simp
  have hQ : HasDerivAt (fun x ↦ (12 + 9 * x ^ 2 + 4 * x ^ 4) ^ 2)
      (2 * (12 + 9 * y ^ 2 + 4 * y ^ 4) * (9 * (2 * y) + 4 * (4 * y ^ 3))) y := by
    have := ((((hasDerivAt_pow 2 y).const_mul 9).const_add 12).add
      ((hasDerivAt_pow 4 y).const_mul 4)).pow 2
    convert this using 1; simp
  have h := (hN.div hQ (by positivity)).const_add 1
  convert h using 1
  · ext x; simp [bendWeight]
  · rw [bendWeight']
    field_simp
    ring

private theorem bendWeight'_nonneg {y : ℝ} (hy : 0 ≤ y) (hy' : y ^ 2 ≤ 15 / 4) :
    0 ≤ bendWeight' y := by
  have h1 : 0 ≤ 432 - 1260 * y ^ 2 + 1440 * y ^ 4 := by nlinarith [sq_nonneg (y ^ 2 - 7 / 16)]
  have h2 : 0 ≤ y ^ 6 * (780 - 208 * y ^ 2) := mul_nonneg (by positivity) (by linarith)
  rw [bendWeight']
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (by linarith)
  nlinarith

private theorem contDiff_bendTime : ContDiff ℝ ∞ bendTime :=
  (by fun_prop : ContDiff ℝ ∞ fun y : ℝ ↦ 4 * y * (6 + y ^ 2) * exp (y ^ 2)).div (by fun_prop)
    fun y ↦ (bendDen_pos y).ne'

private theorem bendTime_zero : bendTime 0 = 0 := by simp [bendTime]

private theorem strictMono_bendTime : StrictMono bendTime :=
  strictMono_of_deriv_pos fun y ↦ by
    rw [(hasDerivAt_bendTime y).deriv]; linarith [two_le_bendRate y]

/-- `bendTime y - 2 y` is monotone, so `bendTime` is at least `2 y` for `y ≥ 0`, and at most
`2 y` for `y ≤ 0`. -/
private theorem monotone_bendTime_sub : Monotone fun y ↦ bendTime y - 2 * y := by
  have h (y : ℝ) :
      HasDerivAt (fun y ↦ bendTime y - 2 * y) (bendRate y - 2) y := by
    simpa using (hasDerivAt_bendTime y).fun_sub ((hasDerivAt_id y).const_mul 2)
  refine monotone_of_deriv_nonneg (fun y ↦ (h y).differentiableAt) fun y ↦ ?_
  rw [(h y).deriv]
  linarith [two_le_bendRate y]

private theorem surjective_bendTime : Function.Surjective bendTime := by
  refine contDiff_bendTime.continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ((eventually_ge_atTop 0).mono fun y hy ↦ ?_)
      (tendsto_id.const_mul_atTop two_pos)
    have := monotone_bendTime_sub hy
    simp only [bendTime_zero, mul_zero, sub_zero] at this
    simp only [id]; linarith
  · refine tendsto_atBot_mono' _ ((eventually_le_atBot 0).mono fun y hy ↦ ?_)
      (tendsto_id.const_mul_atBot two_pos)
    have := monotone_bendTime_sub hy
    simp only [bendTime_zero, mul_zero, sub_zero] at this
    simp only [id]; linarith

/-- `bendTime` as an order isomorphism of `ℝ`. -/
private noncomputable def bendTimeIso : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective bendTime strictMono_bendTime surjective_bendTime

private theorem coe_bendTimeIso : ⇑bendTimeIso = bendTime :=
  StrictMono.coe_orderIsoOfSurjective _ _ _

/-- The slope of the unclamped profile at time `x`: the inverse of `bendTime`. -/
private noncomputable def bendSlope (x : ℝ) : ℝ := bendTimeIso.symm x

private theorem bendTime_bendSlope (x : ℝ) : bendTime (bendSlope x) = x :=
  congrFun coe_bendTimeIso _ ▸ bendTimeIso.apply_symm_apply x

private theorem bendSlope_bendTime (y : ℝ) : bendSlope (bendTime y) = y :=
  coe_bendTimeIso ▸ bendTimeIso.symm_apply_apply y

private theorem bendSlope_le_iff {x y : ℝ} : bendSlope x ≤ y ↔ x ≤ bendTime y :=
  coe_bendTimeIso ▸ bendTimeIso.symm_apply_le

private theorem le_bendSlope_iff {x y : ℝ} : y ≤ bendSlope x ↔ bendTime y ≤ x :=
  coe_bendTimeIso ▸ bendTimeIso.le_symm_apply

private theorem monotone_bendSlope : Monotone bendSlope := bendTimeIso.symm.monotone

private theorem contDiff_bendSlope : ContDiff ℝ ∞ bendSlope := by
  have := bendTimeIso.toHomeomorph.contDiff_symm_deriv
    (fun y ↦ (bendRate_pos y).ne') hasDerivAt_bendTime
    (by rw [OrderIso.coe_toHomeomorph]; exact contDiff_bendTime)
  rwa [OrderIso.coe_toHomeomorph_symm] at this

private theorem hasDerivAt_bendSlope (x : ℝ) :
    HasDerivAt bendSlope (bendRate (bendSlope x))⁻¹ x :=
  HasDerivAt.of_local_left_inverse contDiff_bendSlope.continuous.continuousAt
    (hasDerivAt_bendTime _) (bendRate_pos _).ne'
    (Eventually.of_forall bendTime_bendSlope)

/-! ### The clamp of the slope at `7 / 4` -/

/-- The clamp `y ↦ 7 / 4 - T y + T (y - 7 / 4)` of the slope, for the concave truncation
`T = TauCeti.concaveTruncation 0 (1 / 64)`: `0` up to `0`, `7 / 4` from `113 / 64` on, with
slope in `[0, 1]`. -/
private noncomputable def bendClamp (y : ℝ) : ℝ :=
  7 / 4 - TauCeti.concaveTruncation 0 (1 / 64) y + TauCeti.concaveTruncation 0 (1 / 64) (y - 7 / 4)

/-- The slope of `bendClamp`. -/
private noncomputable def bendClamp' (y : ℝ) : ℝ :=
  deriv (TauCeti.concaveTruncation 0 (1 / 64)) (y - 7 / 4) -
    deriv (TauCeti.concaveTruncation 0 (1 / 64)) y

private theorem hasDerivAt_bendClamp (y : ℝ) : HasDerivAt bendClamp (bendClamp' y) y := by
  have hT (z : ℝ) := (TauCeti.differentiable_concaveTruncation 0 (1 / 64) z).hasDerivAt
  convert ((hT y).const_sub (7 / 4)).add ((hT (y - 7 / 4)).comp_sub_const y (7 / 4)) using 1
  · ext x; simp [bendClamp]
  · rw [bendClamp']; ring

private theorem contDiff_bendClamp : ContDiff ℝ ∞ bendClamp := by
  have hT : ContDiff ℝ ∞ (TauCeti.concaveTruncation 0 (1 / 64)) :=
    TauCeti.contDiff_concaveTruncation (n := ⊤) 0 (1 / 64)
  exact (contDiff_const.sub hT).add (hT.comp (contDiff_id.sub contDiff_const))

private theorem bendClamp'_nonneg (y : ℝ) : 0 ≤ bendClamp' y :=
  sub_nonneg.2 (TauCeti.antitone_deriv_concaveTruncation (by norm_num) (by linarith))

private theorem bendClamp'_le_one (y : ℝ) : bendClamp' y ≤ 1 := by
  have := TauCeti.deriv_concaveTruncation_le_one 0 (1 / 64) (y - 7 / 4)
  have := TauCeti.deriv_concaveTruncation_nonneg 0 (1 / 64) y
  unfold bendClamp'; linarith

private theorem bendClamp'_eq_zero_of_nonpos {y : ℝ} (hy : y ≤ 0) : bendClamp' y = 0 := by
  rw [bendClamp', TauCeti.deriv_concaveTruncation_of_le_left (by norm_num) hy,
    TauCeti.deriv_concaveTruncation_of_le_left (by norm_num) (by linarith), sub_self]

private theorem bendClamp'_eq_zero_of_le {y : ℝ} (hy : 113 / 64 ≤ y) : bendClamp' y = 0 := by
  rw [bendClamp', TauCeti.deriv_concaveTruncation_of_right_le (by norm_num) (by linarith),
    TauCeti.deriv_concaveTruncation_of_right_le (by norm_num) (by linarith), sub_self]

private theorem monotone_bendClamp : Monotone bendClamp :=
  monotone_of_deriv_nonneg (fun y ↦ (hasDerivAt_bendClamp y).differentiableAt)
    fun y ↦ (hasDerivAt_bendClamp y).deriv ▸ bendClamp'_nonneg y

private theorem bendClamp_eq_zero {y : ℝ} (hy : y ≤ 0) : bendClamp y = 0 := by
  rw [bendClamp, TauCeti.concaveTruncation_of_le_left (by norm_num) hy,
    TauCeti.concaveTruncation_of_le_left (by norm_num) (by linarith)]
  ring

private theorem bendClamp_eq {y : ℝ} (hy : 113 / 64 ≤ y) : bendClamp y = 7 / 4 := by
  rw [bendClamp, TauCeti.concaveTruncation_of_right_le (by norm_num) (by linarith),
    TauCeti.concaveTruncation_of_right_le (a := 0) (by norm_num) (s := y - 7 / 4) (by linarith)]
  ring

private theorem bendClamp_nonneg (y : ℝ) : 0 ≤ bendClamp y := by
  rcases le_total y 0 with hy | hy
  · exact (bendClamp_eq_zero hy).ge
  · exact (bendClamp_eq_zero le_rfl).symm.le.trans (monotone_bendClamp hy)

private theorem bendClamp_le {y : ℝ} (hy : 0 ≤ y) : bendClamp y ≤ y := by
  have := TauCeti.concaveTruncation_le_self (a := 0) (b := 1 / 64) (by norm_num) (y - 7 / 4)
  have := TauCeti.min_le_concaveTruncation 0 (1 / 64) y
  rw [min_eq_right hy] at this
  unfold bendClamp; linarith

private theorem sub_le_bendClamp {y : ℝ} (hy : y ≤ 113 / 64) : y - 1 / 32 ≤ bendClamp y := by
  have h1 : TauCeti.concaveTruncation 0 (1 / 64) y ≤ 1 / 64 := by
    rcases le_total y (1 / 64) with hy | hy
    · exact (TauCeti.concaveTruncation_le_self (by norm_num) y).trans hy
    · rw [TauCeti.concaveTruncation_of_right_le (by norm_num) hy]
      exact TauCeti.concaveTruncation_le_self (by norm_num) _
  have h2 := TauCeti.min_le_concaveTruncation 0 (1 / 64) (y - 7 / 4)
  have h3 : y - 7 / 4 - 1 / 64 ≤ min (y - 7 / 4) 0 := le_min (by linarith) (by linarith)
  unfold bendClamp; linarith

/-! ### The profile for `δ = 32` -/

/-- The slope of the profile at time `x`: the clamped slope of `bendTime⁻¹`. -/
private noncomputable def bendProfileSlope (x : ℝ) : ℝ := bendClamp (bendSlope x)

private theorem contDiff_bendProfileSlope : ContDiff ℝ ∞ bendProfileSlope :=
  contDiff_bendClamp.comp contDiff_bendSlope

/-- The bend profile for `δ = 32`, the primitive of `bendProfileSlope` that vanishes at `0`. -/
private noncomputable def bendOne (x : ℝ) : ℝ := ∫ t in 0..x, bendProfileSlope t

private theorem hasDerivAt_bendOne (x : ℝ) : HasDerivAt bendOne (bendProfileSlope x) x :=
  (contDiff_bendProfileSlope.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

private theorem deriv_bendOne : deriv bendOne = bendProfileSlope :=
  funext fun x ↦ (hasDerivAt_bendOne x).deriv

private theorem contDiff_bendOne : ContDiff ℝ ∞ bendOne :=
  (contDiff_bendProfileSlope.contDiff_add_one_integral 0).of_le le_self_add

/-- The second derivative of the profile. -/
private theorem hasDerivAt_bendProfileSlope (x : ℝ) :
    HasDerivAt bendProfileSlope (bendClamp' (bendSlope x) * (bendRate (bendSlope x))⁻¹) x :=
  (hasDerivAt_bendClamp _).comp x (hasDerivAt_bendSlope x)

private theorem bendSlope_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ bendSlope x :=
  le_bendSlope_iff.2 (by rwa [bendTime_zero])

private theorem bendSlope_nonpos {x : ℝ} (hx : x ≤ 0) : bendSlope x ≤ 0 :=
  bendSlope_le_iff.2 (by rwa [bendTime_zero])

private theorem monotone_bendProfileSlope : Monotone bendProfileSlope :=
  monotone_bendClamp.comp monotone_bendSlope

private theorem bendProfileSlope_eq_zero {x : ℝ} (hx : x ≤ 0) : bendProfileSlope x = 0 :=
  bendClamp_eq_zero (bendSlope_nonpos hx)

private theorem bendProfileSlope_eq {x : ℝ} (hx : bendTime (113 / 64) ≤ x) :
    bendProfileSlope x = 7 / 4 :=
  bendClamp_eq (le_bendSlope_iff.2 hx)

private theorem bendOne_eq_zero {x : ℝ} (hx : x ≤ 0) : bendOne x = 0 := by
  rw [bendOne, integral_congr (g := fun _ ↦ 0) fun t ht ↦ ?_, integral_zero]
  rw [uIcc_of_ge hx] at ht
  exact bendProfileSlope_eq_zero ht.2

private theorem bendOne_nonneg (x : ℝ) : 0 ≤ bendOne x := by
  rcases le_total x 0 with hx | hx
  · exact (bendOne_eq_zero hx).ge
  · exact integral_nonneg hx fun t _ ↦ bendClamp_nonneg _

private theorem monotone_bendOne : Monotone bendOne :=
  monotone_of_deriv_nonneg (contDiff_bendOne.differentiable (by simp)) fun x ↦ by
    rw [deriv_bendOne]; exact bendClamp_nonneg _

private theorem bendSlope_mem_Icc {x : ℝ} (hx : x ∈ Icc 0 (bendTime (113 / 64))) :
    bendSlope x ∈ Icc 0 (113 / 64) :=
  ⟨bendSlope_nonneg hx.1, bendSlope_le_iff.2 hx.2⟩

private theorem bendSlope_zero : bendSlope 0 = 0 := by
  simpa [bendTime_zero] using bendSlope_bendTime 0

private theorem hasDerivAt_bendRate (y : ℝ) :
    HasDerivAt bendRate (2 * exp (y ^ 2) * (2 * y * bendWeight y + bendWeight' y)) y := by
  have := (((hasDerivAt_pow 2 y).exp).const_mul 2).mul (hasDerivAt_bendWeight y)
  convert this using 1
  · ext; simp [bendRate]
  · simp; ring

/-- Up to the time `bendTime (113 / 64)` at which the clamp is reached, `2 (1 + p) ≤ g' (y)` for
the profile `p`, the unclamped slope `y` and `g = bendTime`: the difference `g' (y) - 2 p` has
derivative `2 y + m' (y) / m (y) - 2 F (y) ≥ 0`, for `m = bendWeight` and `F = bendClamp`. -/
private theorem two_mul_one_add_bendOne_le {x : ℝ} (hx : x ∈ Icc 0 (bendTime (113 / 64))) :
    2 * (1 + bendOne x) ≤ bendRate (bendSlope x) := by
  have hD (x : ℝ) : HasDerivAt (fun x ↦ bendRate (bendSlope x) - 2 * bendOne x)
      (2 * exp (bendSlope x ^ 2) * (2 * bendSlope x * bendWeight (bendSlope x) +
        bendWeight' (bendSlope x)) * (bendRate (bendSlope x))⁻¹ - 2 * bendProfileSlope x) x :=
    ((hasDerivAt_bendRate _).comp x (hasDerivAt_bendSlope x)).sub
      ((hasDerivAt_bendOne x).const_mul 2)
  have hmono : MonotoneOn (fun x ↦ bendRate (bendSlope x) - 2 * bendOne x)
      (Icc 0 (bendTime (113 / 64))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (HasDerivAt.continuousOn fun x _ ↦ hD x)
      (fun x _ ↦ (hD x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hD x).deriv]
    have hy := bendSlope_mem_Icc (Ioo_subset_Icc_self hx)
    have he := exp_pos (bendSlope x ^ 2)
    have hm' := bendWeight'_nonneg hy.1 (by nlinarith [hy.1, hy.2])
    have hF := bendClamp_le hy.1
    have key : 2 * bendSlope x ≤ 2 * exp (bendSlope x ^ 2) * (2 * bendSlope x *
        bendWeight (bendSlope x) + bendWeight' (bendSlope x)) * (bendRate (bendSlope x))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (bendRate_pos _), bendRate]
      nlinarith [mul_nonneg he.le hm']
    rw [bendProfileSlope]
    linarith
  have h := hmono ⟨le_rfl, bendTime_zero.ge.trans (strictMono_bendTime.monotone (by norm_num))⟩
    hx hx.1
  have h1 : bendRate 0 = 2 := by simp [bendRate, bendWeight]
  beta_reduce at h
  rw [bendSlope_zero, bendOne_eq_zero le_rfl, h1] at h
  linarith

/-- Up to the time `bendTime (113 / 64)`, `exp (y²) - 1 - x / 32 ≤ p x` for the profile `p` and
the unclamped slope `y`: the difference has derivative `F (y) - y / m (y) + 1 / 32 ≥ 0`, as
`F y ≥ y - 1 / 32` there. -/
private theorem exp_sub_le_bendOne {x : ℝ} (hx : x ∈ Icc 0 (bendTime (113 / 64))) :
    exp (bendSlope x ^ 2) - 1 - x / 32 ≤ bendOne x := by
  have hL (x : ℝ) : HasDerivAt (fun x ↦ bendOne x - exp (bendSlope x ^ 2) + x / 32)
      (bendProfileSlope x - exp (bendSlope x ^ 2) * (2 * bendSlope x * (bendRate (bendSlope x))⁻¹) +
        1 / 32) x := by
    have := ((hasDerivAt_bendSlope x).pow 2).exp
    convert ((hasDerivAt_bendOne x).fun_sub this).fun_add ((hasDerivAt_id x).div_const 32)
      using 1 <;> simp
  have hmono : MonotoneOn (fun x ↦ bendOne x - exp (bendSlope x ^ 2) + x / 32)
      (Icc 0 (bendTime (113 / 64))) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (HasDerivAt.continuousOn fun x _ ↦ hL x)
      (fun x _ ↦ (hL x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hL x).deriv]
    have hy := bendSlope_mem_Icc (Ioo_subset_Icc_self hx)
    have he := exp_pos (bendSlope x ^ 2)
    have hm := one_le_bendWeight (bendSlope x)
    have hF := sub_le_bendClamp hy.2
    have key : exp (bendSlope x ^ 2) * (2 * bendSlope x * (bendRate (bendSlope x))⁻¹) ≤
        bendSlope x := by
      rw [← div_eq_mul_inv, mul_div_assoc', div_le_iff₀ (bendRate_pos _), bendRate]
      nlinarith [mul_nonneg (mul_nonneg he.le hy.1) (sub_nonneg.2 hm)]
    rw [bendProfileSlope]
    linarith
  have h := hmono ⟨le_rfl, bendTime_zero.ge.trans (strictMono_bendTime.monotone (by norm_num))⟩
    hx hx.1
  beta_reduce at h
  rw [bendSlope_zero, bendOne_eq_zero le_rfl] at h
  norm_num at h
  linarith

/-- Bounds on `exp ((113 / 64)²)`. -/
private theorem exp_bendEnd_mem : exp ((113 / 64) ^ 2) ∈ Icc (22 : ℝ) 23 := by
  have h3 : exp 3 = exp 1 ^ 3 := by rw [← exp_natCast_mul]; norm_num
  have he1 := exp_one_gt_d9
  have he2 := exp_one_lt_d9
  constructor
  · have h : exp ((113 / 64) ^ 2) = exp 3 * exp ((113 / 64) ^ 2 - 3) := by
      rw [← exp_add]; ring_nf
    have h' := add_one_le_exp ((113 / 64) ^ 2 - 3 : ℝ)
    rw [h, h3]
    have : (2.7182818283 : ℝ) ^ 3 ≤ exp 1 ^ 3 := by gcongr
    nlinarith [exp_pos 1]
  · have h : exp ((113 / 64) ^ 2) ≤ exp 3 * exp (1 / 8) := by
      rw [← exp_add]; exact exp_le_exp.2 (by norm_num)
    have h' := exp_bound_div_one_sub_of_interval' (x := 1 / 8) (by norm_num) (by norm_num)
    rw [h3] at h
    have : exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := by gcongr
    have h8 : 0 < exp (1 / 8 : ℝ) := exp_pos _
    nlinarith

/-- The profile for `δ = 32`, with clamp time `a₀ = bendTime (113 / 64)`. -/
private theorem bendOne_spec :
    ContDiff ℝ ∞ bendOne ∧ EqOn bendOne 0 (Iic 0) ∧ Monotone (deriv bendOne) ∧
      EqOn (deriv bendOne) 0 (Iic 0) ∧
      EqOn (deriv bendOne) (fun _ ↦ 7 / 4) (Ici (bendTime (113 / 64))) ∧
      0 < bendTime (113 / 64) ∧ bendTime (113 / 64) ≤ 32 ∧
      96 / 5 ≤ bendOne (bendTime (113 / 64)) ∧ bendOne (bendTime (113 / 64)) ≤ 28 ∧
      ∀ x, deriv (deriv bendOne) x ≤ 1 / (2 * (1 + bendOne x)) := by
  set a₀ := bendTime (113 / 64)
  have ha₀ : a₀ = 4 * (113 / 64) * (6 + (113 / 64) ^ 2) /
      (12 + 9 * (113 / 64) ^ 2 + 4 * (113 / 64) ^ 4) * exp ((113 / 64) ^ 2) := by
    simp only [a₀, bendTime]; ring
  have hc := exp_bendEnd_mem
  have hpos : 0 < a₀ := by rw [ha₀]; nlinarith [hc.1]
  have hle : a₀ ≤ 32 := by rw [ha₀]; norm_num; nlinarith [hc.2]
  have hmem : a₀ ∈ Icc 0 a₀ := ⟨hpos.le, le_rfl⟩
  have hYa : bendSlope a₀ = 113 / 64 := bendSlope_bendTime _
  refine ⟨contDiff_bendOne, fun x hx ↦ bendOne_eq_zero hx,
    deriv_bendOne ▸ monotone_bendProfileSlope,
    fun x hx ↦ by rw [deriv_bendOne]; exact bendProfileSlope_eq_zero hx,
    fun x hx ↦ by rw [deriv_bendOne]; exact bendProfileSlope_eq hx, hpos, hle, ?_, ?_, fun x ↦ ?_⟩
  · have h := exp_sub_le_bendOne hmem
    rw [hYa] at h
    norm_num at ha₀ h hc ⊢
    linarith [hc.1]
  · have h := two_mul_one_add_bendOne_le hmem
    rw [hYa] at h
    simp only [bendRate, bendWeight] at h
    norm_num at h ⊢
    nlinarith [hc.2]
  · rw [deriv_bendOne, (hasDerivAt_bendProfileSlope x).deriv]
    have hp := bendOne_nonneg x
    have hY0 := bendRate_pos (bendSlope x)
    rcases le_or_gt x 0 with hx | hx
    · rw [bendClamp'_eq_zero_of_nonpos (bendSlope_nonpos hx), zero_mul]; positivity
    rcases le_or_gt x a₀ with hxa | hxa
    · have h := two_mul_one_add_bendOne_le ⟨hx.le, hxa⟩
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have := bendClamp'_le_one (bendSlope x)
      have := bendClamp'_nonneg (bendSlope x)
      nlinarith
    · rw [bendClamp'_eq_zero_of_le (le_bendSlope_iff.2 hxa.le), zero_mul]; positivity

/-! ### The bend profile -/

/-- **The bend profile.** For `δ > 0` there are a smooth `P : ℝ → ℝ` and a time `a ∈ (0, δ]`
such that `P` is nondecreasing and nonnegative and vanishes on `(-∞, 0]`, its slope is monotone,
`0` on `(-∞, 0]` and `7 / 4` on `[a, ∞)`, `3 δ / 5 ≤ P a ≤ 7 δ / 8`, and
`P'' ≤ 1 / (2 (δ / 32 + P))` everywhere. -/
theorem exists_bendProfile {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : ℝ → ℝ) (a : ℝ), ContDiff ℝ ∞ P ∧ EqOn P 0 (Iic 0) ∧ Monotone P ∧
      (∀ x, 0 ≤ P x) ∧ Monotone (deriv P) ∧ EqOn (deriv P) 0 (Iic 0) ∧
      EqOn (deriv P) (fun _ ↦ 7 / 4) (Ici a) ∧ 0 < a ∧ a ≤ δ ∧
      3 * δ / 5 ≤ P a ∧ P a ≤ 7 * δ / 8 ∧
      ∀ x, deriv (deriv P) x ≤ 1 / (2 * (δ / 32 + P x)) := by
  obtain ⟨hc, h0, hm, hd0, hd1, ha0, ha1, hlo, hhi, hdd⟩ := bendOne_spec
  set a₀ := bendTime (113 / 64)
  have hs (x : ℝ) : HasDerivAt (fun x ↦ 32 * x / δ) (32 / δ) x := by
    simpa using ((hasDerivAt_id x).const_mul 32).div_const δ
  have hsm : Monotone fun x ↦ 32 * x / δ := fun x y hxy ↦ by dsimp only; gcongr
  have hP (x : ℝ) : HasDerivAt (fun x ↦ δ / 32 * bendOne (32 * x / δ))
      (deriv bendOne (32 * x / δ)) x := by
    have := ((hasDerivAt_bendOne _).comp x (hs x)).const_mul (δ / 32)
    rw [deriv_bendOne]
    exact this.congr_deriv (by field_simp)
  have hdP : deriv (fun x ↦ δ / 32 * bendOne (32 * x / δ)) =
      fun x ↦ deriv bendOne (32 * x / δ) := funext fun x ↦ (hP x).deriv
  have hdP' (x : ℝ) : deriv (deriv fun x ↦ δ / 32 * bendOne (32 * x / δ)) x =
      deriv bendProfileSlope (32 * x / δ) * (32 / δ) := by
    rw [hdP, deriv_bendOne]
    exact (((contDiff_bendProfileSlope.differentiable (by simp)) _).hasDerivAt.comp x (hs x)).deriv
  have ha : 32 * (δ / 32 * a₀) / δ = a₀ := by field_simp
  refine ⟨fun x ↦ δ / 32 * bendOne (32 * x / δ), δ / 32 * a₀,
    contDiff_const.mul (hc.comp (by fun_prop)), fun x hx ↦ ?_,
    (monotone_bendOne.comp hsm).const_mul (by positivity),
    fun x ↦ mul_nonneg (by positivity) (bendOne_nonneg _), ?_, fun x hx ↦ ?_, fun x hx ↦ ?_,
    by positivity, by nlinarith, by beta_reduce; rw [ha]; nlinarith,
    by beta_reduce; rw [ha]; nlinarith, fun x ↦ ?_⟩
  · have : 32 * x / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [mem_Iic.1 hx]) hδ.le
    simp [h0 this]
  · rw [hdP]; exact hm.comp hsm
  · rw [hdP]
    exact hd0 (div_nonpos_of_nonpos_of_nonneg (by linarith [mem_Iic.1 hx]) hδ.le)
  · rw [hdP]
    exact hd1 (by rw [← ha]; exact hsm hx)
  · rw [hdP']
    have h := hdd (32 * x / δ)
    rw [deriv_bendOne] at h
    have hp := bendOne_nonneg (32 * x / δ)
    calc deriv bendProfileSlope (32 * x / δ) * (32 / δ)
        ≤ 1 / (2 * (1 + bendOne (32 * x / δ))) * (32 / δ) := by gcongr
      _ = 1 / (2 * (δ / 32 + δ / 32 * bendOne (32 * x / δ))) := by field_simp

end SymplecticGeometry
