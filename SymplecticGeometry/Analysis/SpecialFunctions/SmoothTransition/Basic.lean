/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import SymplecticGeometry.Analysis.Calculus.BumpFunction.Thickening
import SymplecticGeometry.Analysis.SpecialFunctions.ConcaveTruncation
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Deriv
import SymplecticGeometry.Order.Monotone.Basic
import SymplecticGeometry.Topology.MetricSpace.Thickening
public import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
import TauCeti.Analysis.Calculus.Deriv.Parity
public import TauCeti.Analysis.SpecialFunctions.ConcaveTruncation
public import TauCeti.Analysis.SpecialFunctions.LinearCutoff
public import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Cutoffs and reparametrizations built from the smooth transition function

This file collects smooth functions of one real variable built from `Real.smoothTransition`,
`expNegInvGlue` and smooth bumps, with the properties that later constructions use. For
`b ≤ a`, the transition `a - (a - b) * smoothTransition x` from `a` to `b` stays in `[b, a]`
(`Real.smoothTransition.sub_mul_mem_Icc`), and for `a ≤ b` the transition
`a + (b - a) * smoothTransition x` from `a` to `b` stays in `[a, b]`
(`Real.smoothTransition.add_mul_mem_Icc`). The facts about the derivative of
`Real.smoothTransition` itself are in
`SymplecticGeometry/Analysis/SpecialFunctions/SmoothTransition/Deriv.lean`.

For Tau Ceti's cutoff `TauCeti.linearCutoff L c s`, the map `x ↦ smoothTransition (c (L x - s))`
along a linear functional `L`, it adds that the cutoff is positive where `0 < c (L x - s)`
(`TauCeti.linearCutoff_pos`), that it has derivative `0` where `c (L x - s) ≤ 0`
(`TauCeti.hasFDerivAt_linearCutoff_of_nonpos`) and where `1 ≤ c (L x - s)`
(`TauCeti.hasFDerivAt_linearCutoff_of_one_le`), that for `0 ≤ c` it vanishes where `L x ≤ s`
(`TauCeti.linearCutoff_eq_zero_of_le`), that with slope `w⁻¹`, `0 < w`, it is one where
`s + w ≤ L x` (`TauCeti.linearCutoff_inv_eq_one_of_add_le`), and the mirror facts for a
negative slope: for `c ≤ 0` it vanishes where `s ≤ L x`
(`TauCeti.linearCutoff_eq_zero_of_nonpos_of_le`), and with slope `-w⁻¹`, `0 < w`, it is one
where `L x ≤ s - w` (`TauCeti.linearCutoff_neg_inv_eq_one_of_le_sub`). On `ℝ`, with `L` the
identity, the cutoff is `t ↦ smoothTransition (c (t - s))` (`TauCeti.linearCutoff_id_apply`);
for `0 ≤ c` it is monotone (`TauCeti.monotone_linearCutoff_id`); at `t` it has
derivative `deriv smoothTransition (c (t - s)) * c` (`TauCeti.hasDerivAt_linearCutoff_id`,
`TauCeti.deriv_linearCutoff_id`), which vanishes where `1 ≤ c (t - s)`
(`TauCeti.deriv_linearCutoff_id_of_one_le`),
that for `0 < c` it has positive derivative where `0 < c (t - s) < 1`
(`TauCeti.deriv_linearCutoff_id_pos`), and that
for any `c` its derivative is at most `2 |c|` in absolute value
(`TauCeti.abs_deriv_linearCutoff_id_le`); it also tags
`TauCeti.contDiff_linearCutoff` for `fun_prop`. For `a < b`, the cutoff
`linearCutoff (.id ℝ ℝ) (b - a)⁻¹ a` is the smooth step from `0` on `(-∞, a]` to `1` on `[b, ∞)`.

On `ℝ`, the cutoff with slope `w⁻¹` and level `s` is written out as the step
`t ↦ smoothTransition ((t - s) / w)` by `TauCeti.linearCutoff_id_inv_apply`.

For a function `G` of class `C^n`, the product `t ↦ expNegInvGlue (t - t₀) * exp (G t)` is of
class `C^n` (`expNegInvGlue.contDiff_sub_mul_exp`), and where `G` has derivative `G'` at `t`, its
derivative there is `expNegInvGlue (t - t₀) * exp (G t) * ((t - t₀)⁻¹ ^ 2 + G')`
(`expNegInvGlue.hasDerivAt_sub_mul_exp`), from Tau Ceti's `expNegInvGlue.hasDerivAt`.

For `c < c₁ < b` it gives a smooth map `ℝ → ℝ` that is the identity up to `c₁`, sends `(c, ∞)`
into `(c, b)`, and equals `c₁` from `b` on (`Real.exists_contDiff_eq_self_mapsTo_Ioo`): the map
`x ↦ c₁ + (x - c₁) (1 - σ x)` for the cutoff
`σ = TauCeti.linearCutoff (.id ℝ ℝ) (b - c₁)⁻¹ c₁`, that is,
`σ x = smoothTransition ((x - c₁) / (b - c₁))`.

For Tau Ceti's `TauCeti.collaredSmoothTransition`, the map `s ↦ smoothTransition (2 * s - 1 / 2)`,
it adds its values `0` at `0` and `1` at `1` (`TauCeti.collaredSmoothTransition_zero`,
`TauCeti.collaredSmoothTransition_one`), that the map is `0` near `0` and `1` near `1`
(`TauCeti.collaredSmoothTransition_eventuallyEq_zero`,
`TauCeti.collaredSmoothTransition_eventuallyEq_one`), that it is monotone
(`TauCeti.monotone_collaredSmoothTransition`), that `(1 - collaredSmoothTransition s) * η` lies in
`[0, η]` for `η ≥ 0` (`TauCeti.one_sub_collaredSmoothTransition_mul_mem_Icc`), and that its
derivative is positive at every point where its value is neither `0` nor `1`
(`TauCeti.deriv_collaredSmoothTransition_pos`).

For Tau Ceti's smooth lower truncation `TauCeti.smoothLowerTruncation a b`, the map
`s ↦ a + τ((s - a) / (b - a)) (s - a)` that is `a` up to `a` and the identity from `b` on, it
computes the derivative (`TauCeti.hasDerivAt_smoothLowerTruncation`) and shows that the map is
monotone for all `a` and `b` (`TauCeti.monotone_smoothLowerTruncation`), with positive derivative
on `(a, ∞)` when `a < b` (`TauCeti.deriv_smoothLowerTruncation_pos`). Conjugating by `x ↦ -x`
and composing with a smooth shift give, for `c < b ≤ d`, a smooth monotone map that is the
identity up to `c`, equal to `d` from `b` on, at most `d`, and with positive derivative on
`(-∞, b)` (`Real.exists_contDiff_monotone_eqOn_id_Iic_eqOn_const_Ici`).

For `p < q` and `κ > 0`, the step `x ↦ κ * smoothTransition ((x - p) / (q - p))` from `0` to `κ`
is a smooth monotone function that is `0` up to `p`, `κ` from `q` on, positive after `p`, and
has positive derivative on `(p, q)` (`Real.exists_contDiff_monotone_eqOn_zero_Iic_deriv_pos_Ioo`).

For Tau Ceti's concave truncation `TauCeti.concaveTruncation a b`, the primitive of
`x ↦ 1 - τ((x - a) / (b - a))` that is the identity up to `a`, the ramp
`Real.concaveTruncationRamp a b s x = s (x - concaveTruncation a b x)` is smooth
(`Real.contDiff_concaveTruncationRamp`) with slope `s τ((x - a) / (b - a))`
(`Real.deriv_concaveTruncationRamp`). For `a < b` it is `0` up to `a`
(`Real.concaveTruncationRamp_of_le_left`) and affine of slope `s` from `b` on
(`Real.concaveTruncationRamp_of_right_le`); its slope is `0` up to `a`, `s` from `b` on, and for
`0 ≤ s` lies in `[0, s]` and is monotone. For `a < b` and `0 ≤ s`, the bounds on the values and
the second derivative of the truncation in
`SymplecticGeometry/Analysis/SpecialFunctions/ConcaveTruncation.lean` give the bound
`2 s / (b - a)` on the ramp's second derivative (`Real.deriv_deriv_concaveTruncationRamp_le`), and
place the ramp between `max 0 (s (x - b))` and `s (x - a) ^ 2 / (b - a)`, and below `s (x - a)`
from `a` on.

It also gives a smooth map `c : ℝ → ℝ` that is the identity on a closed interval `[a, b]`,
takes its values in the open interval `(a - ε, b + ε)`, and is constant outside it
(`SymplecticGeometry.exists_contDiff_eqOn_id_Icc_mem_Ioo`). It is `t ↦ m + f t * (t - m)` for
the midpoint `m` of `[a, b]` and a smooth cut-off `f` with values in `[0, 1]`, equal to `1` on
`[a, b]` and supported in `(a - ε, b + ε)`, given by
`SymplecticGeometry.exists_contDiff_cutoff_cthickening`; its support lies in the closed
thickening of `[a, b]`, which is an interval (`Real.cthickening_Icc`). The construction adapts Tau
Ceti's `TauCeti.exists_contDiff_eventuallyEq_id_forall_mem_ball` to a prescribed interval on
which the map is the identity, including the degenerate case `a = b`. To
keep the values in an arbitrary open set containing `[a, b]` when constancy outside it is not
needed, use Tau Ceti's `TopologicalSpace.Opens.exists_contMDiff_eventuallyEq_id`.

For any `0 ≤ r < R ≤ 1` it also gives a smooth odd function that is the identity on `[-r, r]`,
`1` on `[R, ∞)`, bounded by `1` in absolute value, at least `t` at every `t ∈ [0, 1]`, and with
derivative bounded by `1 + 2 (1 - r) / (R - r)` (`SymplecticGeometry.exists_contDiff_odd_clip`).
Its formula `ν t * ν (-t) * t + ν (-t) - ν t`, for an antitone cutoff `ν` that is `1` up to `r`
and `0` from `R` on, adapts the one in the proof of Tau Ceti's
`TauCeti.exists_contDiff_odd_truncation`; with a single cutoff the bounds by `1` and by `t`
follow. Taking `ν` from `TauCeti.exists_contDiff_antitone_cutoff_abs_deriv_le`, with slope at
most `2 / (R - r)`, gives the bound on the derivative.

Finally it fixes a smooth odd function `SymplecticGeometry.smoothSign : ℝ → ℝ` that is the
identity on `[-1/4, 1/4]`, `1` on `[1/2, ∞)` and `-1` on `(-∞, -1/2]`, bounded by `1` in
absolute value, and has the sign of its argument, by choosing the function of
`SymplecticGeometry.exists_contDiff_odd_clip` for `r = 1/4` and `R = 1/2`; only these
properties are used, so no formula is given.

For the flat function `f = expNegInvGlue`, whose derivatives at `x > 0` are `x⁻² f x` and
`(x⁻⁴ - 2 x⁻³) f x`, the second derivative dominates `K` times the first once
`(|K| + 2) x ≤ 1` (`expNegInvGlue.mul_deriv_le_deriv_deriv`), so for every `K` at all small
`x > 0` (`expNegInvGlue.eventually_mul_deriv_le_deriv_deriv`). From it the file builds, for
`a < b`, a smooth antitone cutoff with values in `[0, 1]`, equal to `1` up to `a`, to `0` from `b`
on and positive before `b`, with derivative `0` outside `(a, b)` and with `K |β'| ≤ β''` on some
interval `[b - s, b)` for each `K`
(`SymplecticGeometry.exists_contDiff_antitone_cutoff_mul_abs_deriv_le_deriv_deriv`). It is
`χ + (1 - χ) g` for `g r = f (b - r) / f (b - a)` and a cutoff `χ` from Tau Ceti's
`TauCeti.exists_contDiff_antitone_cutoff` that vanishes from the midpoint of `[a, b]` on, so it
equals `g` near `b`. Such a cutoff in the radius is used in the modification of a function on a
half-cylinder in the proof of the symplectic h-principle (see McDuff–Salamon, Theorem 7.3.1).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
-/

public section

namespace expNegInvGlue

open Filter Topology

/-- At each `x > 0` with `(|K| + 2) x ≤ 1`, the second derivative of `expNegInvGlue` is at least
`K` times its first derivative. -/
theorem mul_deriv_le_deriv_deriv {K x : ℝ} (hx : 0 < x) (hKx : (|K| + 2) * x ≤ 1) :
    K * deriv expNegInvGlue x ≤ deriv (deriv expNegInvGlue) x := by
  rw [(hasDerivAt x).deriv, deriv_deriv]
  have hf := pos_of_pos hx
  -- After multiplying by `x ^ 4`, the inequality reads `K x ^ 2 ≤ 1 - 2 x`.
  have hx1 : x ≤ 1 := by nlinarith [abs_nonneg K]
  have key : K * x ^ 2 ≤ 1 - 2 * x := by
    nlinarith [le_abs_self K, abs_nonneg K, mul_le_mul_of_nonneg_left hx1 (abs_nonneg K),
      mul_le_mul_of_nonneg_left hx1 hx.le]
  have hxi : 0 < x⁻¹ := inv_pos.2 hx
  have h : K * x⁻¹ ^ 2 ≤ x⁻¹ ^ 4 - 2 * x⁻¹ ^ 3 := by
    have := mul_le_mul_of_nonneg_left key (pow_pos hxi 4).le
    have e₁ : x⁻¹ ^ 4 * (K * x ^ 2) = K * x⁻¹ ^ 2 := by field_simp
    have e₂ : x⁻¹ ^ 4 * (1 - 2 * x) = x⁻¹ ^ 4 - 2 * x⁻¹ ^ 3 := by field_simp
    linarith
  nlinarith [mul_le_mul_of_nonneg_right h hf.le]

/-- For every `K`, the second derivative of `expNegInvGlue` is at least `K` times its first
derivative at all `x > 0` close enough to `0`. -/
theorem eventually_mul_deriv_le_deriv_deriv (K : ℝ) :
    ∀ᶠ x in 𝓝[>] 0, K * deriv expNegInvGlue x ≤ deriv (deriv expNegInvGlue) x := by
  have hK : 0 < (|K| + 2)⁻¹ := inv_pos.2 (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hK] with x hx
  refine mul_deriv_le_deriv_deriv hx.1 ?_
  have hK2 : (0 : ℝ) < |K| + 2 := by positivity
  have := mul_lt_mul_of_pos_left hx.2 hK2
  rw [mul_inv_cancel₀ hK2.ne'] at this
  exact this.le

open Real

/-- If `G` is of class `C^n`, so is `t ↦ expNegInvGlue (t - t₀) * exp (G t)`. -/
theorem contDiff_sub_mul_exp {n : ℕ∞} {G : ℝ → ℝ} (t₀ : ℝ) (hG : ContDiff ℝ n G) :
    ContDiff ℝ n fun t ↦ expNegInvGlue (t - t₀) * exp (G t) :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul hG.exp

/-- The derivative of `t ↦ expNegInvGlue (t - t₀) * exp (G t)` at `t` is
`expNegInvGlue (t - t₀) * exp (G t) * ((t - t₀)⁻¹ ^ 2 + G')`, where `G'` is the derivative of `G`
at `t`. -/
theorem hasDerivAt_sub_mul_exp {G : ℝ → ℝ} {G' : ℝ} (t₀ : ℝ) {t : ℝ} (hG : HasDerivAt G G' t) :
    HasDerivAt (fun u ↦ expNegInvGlue (u - t₀) * exp (G u))
      (expNegInvGlue (t - t₀) * exp (G t) * ((t - t₀)⁻¹ ^ 2 + G')) t := by
  convert ((hasDerivAt (t - t₀)).comp_sub_const t t₀).mul hG.exp using 1
  ring

end expNegInvGlue

namespace Real

open Set
open scoped ContDiff

/-- For `b ≤ a`, the value `a - (a - b) * smoothTransition x` of the smooth transition from `a`
to `b` lies in `[b, a]`. -/
theorem smoothTransition.sub_mul_mem_Icc {a b : ℝ} (h : b ≤ a) (x : ℝ) :
    a - (a - b) * smoothTransition x ∈ Icc b a := by
  have h₀ := mul_nonneg (sub_nonneg.2 h) (smoothTransition.nonneg x)
  have h₁ := mul_le_of_le_one_right (sub_nonneg.2 h) (smoothTransition.le_one x)
  constructor <;> linarith

/-- For `a ≤ b`, the value `a + (b - a) * smoothTransition x` of the smooth transition from `a`
to `b` lies in `[a, b]`. -/
theorem smoothTransition.add_mul_mem_Icc {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    a + (b - a) * smoothTransition x ∈ Icc a b := by
  have h₀ := mul_nonneg (sub_nonneg.2 h) (smoothTransition.nonneg x)
  have h₁ := mul_le_of_le_one_right (sub_nonneg.2 h) (smoothTransition.le_one x)
  constructor <;> linarith

end Real

namespace TauCeti

open Filter Topology

/-- The collared smooth transition vanishes at `0`. -/
@[simp]
theorem collaredSmoothTransition_zero : collaredSmoothTransition 0 = 0 :=
  collaredSmoothTransition_eq_zero_of_le (by norm_num)

/-- The collared smooth transition is `1` at `1`. -/
@[simp]
theorem collaredSmoothTransition_one : collaredSmoothTransition 1 = 1 :=
  collaredSmoothTransition_eq_one_of_ge (by norm_num)

/-- `collaredSmoothTransition` is `0` on a neighbourhood of `0`. -/
theorem collaredSmoothTransition_eventuallyEq_zero :
    collaredSmoothTransition =ᶠ[𝓝 0] fun _ ↦ 0 := by
  filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
  exact collaredSmoothTransition_eq_zero_of_le hs.le

/-- `collaredSmoothTransition` is `1` on a neighbourhood of `1`. -/
theorem collaredSmoothTransition_eventuallyEq_one :
    collaredSmoothTransition =ᶠ[𝓝 1] fun _ ↦ 1 := by
  filter_upwards [Ioi_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)] with s hs
  exact collaredSmoothTransition_eq_one_of_ge hs.le

/-- `collaredSmoothTransition` is monotone. -/
theorem monotone_collaredSmoothTransition : Monotone collaredSmoothTransition := fun s t hst ↦ by
  rw [collaredSmoothTransition_def, collaredSmoothTransition_def]
  exact Real.smoothTransition.monotone (by linarith)

/-- For `η ≥ 0`, the multiple `(1 - collaredSmoothTransition s) * η` lies in `[0, η]`. -/
theorem one_sub_collaredSmoothTransition_mul_mem_Icc {η : ℝ} (hη : 0 ≤ η) (s : ℝ) :
    (1 - collaredSmoothTransition s) * η ∈ Set.Icc 0 η := by
  obtain ⟨h₀, h₁⟩ := collaredSmoothTransition_mem s
  exact ⟨mul_nonneg (sub_nonneg.2 h₁) hη, mul_le_of_le_one_left hη (by linarith)⟩

/-- Where `collaredSmoothTransition` is neither `0` nor `1`, its derivative is positive. -/
theorem deriv_collaredSmoothTransition_pos {s : ℝ}
    (h₀ : collaredSmoothTransition s ≠ 0) (h₁ : collaredSmoothTransition s ≠ 1) :
    0 < deriv collaredSmoothTransition s := by
  rw [collaredSmoothTransition_def] at h₀ h₁
  have hs₀ : 0 < 2 * s - 1 / 2 :=
    lt_of_not_ge fun h ↦ h₀ (Real.smoothTransition.zero_of_nonpos h)
  have hs₁ : 2 * s - 1 / 2 < 1 :=
    lt_of_not_ge fun h ↦ h₁ (Real.smoothTransition.one_of_one_le h)
  have hd := (((hasDerivAt_id' s).const_mul 2).sub_const (1 / 2)).smoothTransition
    |>.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ collaredSmoothTransition_def r)
  rw [hd.deriv, mul_one]
  exact mul_pos (Real.smoothTransition.deriv_pos hs₀ hs₁) two_pos

/-- The derivative of the smooth lower truncation `a + τ((s - a) / (b - a)) (s - a)` is
`τ'((s - a) / (b - a)) (s - a) / (b - a) + τ((s - a) / (b - a))`. -/
theorem hasDerivAt_smoothLowerTruncation (a b s : ℝ) :
    HasDerivAt (smoothLowerTruncation a b)
      (deriv Real.smoothTransition ((s - a) / (b - a)) / (b - a) * (s - a) +
        Real.smoothTransition ((s - a) / (b - a))) s := by
  have hu := ((hasDerivAt_id s).sub_const a).div_const (b - a)
  have h := (hu.smoothTransition.mul ((hasDerivAt_id s).sub_const a)).const_add a
  convert h using 1
  · exact funext (smoothLowerTruncation_def a b)
  · simp only [id]
    ring

/-- The smooth lower truncation is monotone. -/
theorem monotone_smoothLowerTruncation (a b : ℝ) : Monotone (smoothLowerTruncation a b) := by
  refine monotone_of_hasDerivAt_nonneg (hasDerivAt_smoothLowerTruncation a b) fun s ↦ ?_
  rw [Pi.zero_apply]
  have h₁ := Real.smoothTransition.mul_deriv_nonneg ((s - a) / (b - a))
  have h₂ := Real.smoothTransition.nonneg ((s - a) / (b - a))
  have : deriv Real.smoothTransition ((s - a) / (b - a)) / (b - a) * (s - a) =
      (s - a) / (b - a) * deriv Real.smoothTransition ((s - a) / (b - a)) := by ring
  linarith

/-- For `a < b`, the smooth lower truncation has positive derivative on `(a, ∞)`. -/
theorem deriv_smoothLowerTruncation_pos {a b s : ℝ} (hab : a < b) (hs : a < s) :
    0 < deriv (smoothLowerTruncation a b) s := by
  rw [(hasDerivAt_smoothLowerTruncation a b s).deriv]
  have := Real.smoothTransition.deriv_nonneg ((s - a) / (b - a))
  have := Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 hs) (sub_pos.2 hab))
  have := sub_pos.2 hab
  have := sub_pos.2 hs
  positivity

attribute [fun_prop] contDiff_linearCutoff

section linearCutoff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The cutoff along a linear functional is positive where `0 < c (L x - s)`. -/
theorem linearCutoff_pos {L : F →L[ℝ] ℝ} {c s : ℝ} {x : F} (hx : 0 < c * (L x - s)) :
    0 < linearCutoff L c s x := by
  rw [linearCutoff_def]
  exact Real.smoothTransition.pos_of_pos hx

/-- The cutoff along a linear functional has derivative `0` where `c (L x - s) ≤ 0`. -/
theorem hasFDerivAt_linearCutoff_of_nonpos {L : F →L[ℝ] ℝ} {c s : ℝ} {x : F}
    (hx : c * (L x - s) ≤ 0) : HasFDerivAt (linearCutoff L c s) (0 : F →L[ℝ] ℝ) x := by
  simpa [Real.smoothTransition.deriv_of_nonpos hx] using hasFDerivAt_linearCutoff L c s x

/-- The cutoff along a linear functional has derivative `0` where `1 ≤ c (L x - s)`. -/
theorem hasFDerivAt_linearCutoff_of_one_le {L : F →L[ℝ] ℝ} {c s : ℝ} {x : F}
    (hx : 1 ≤ c * (L x - s)) : HasFDerivAt (linearCutoff L c s) (0 : F →L[ℝ] ℝ) x := by
  simpa [Real.smoothTransition.deriv_of_one_le hx] using hasFDerivAt_linearCutoff L c s x

/-- For a nonnegative slope `c`, the cutoff along a linear functional vanishes where
`L x ≤ s`. -/
theorem linearCutoff_eq_zero_of_le {L : F →L[ℝ] ℝ} {c s : ℝ} {x : F} (hc : 0 ≤ c)
    (hx : L x ≤ s) : linearCutoff L c s x = 0 :=
  linearCutoff_eq_zero (mul_nonpos_of_nonneg_of_nonpos hc (by linarith))

/-- For `0 < w`, the cutoff `x ↦ smoothTransition ((L x - s) / w)` along a linear functional is
one where `s + w ≤ L x`. -/
theorem linearCutoff_inv_eq_one_of_add_le {L : F →L[ℝ] ℝ} {w s : ℝ} {x : F} (hw : 0 < w)
    (hx : s + w ≤ L x) : linearCutoff L w⁻¹ s x = 1 :=
  linearCutoff_eq_one (by rw [inv_mul_eq_div, one_le_div hw]; linarith)

/-- For a nonpositive slope `c`, the cutoff along a linear functional vanishes where
`s ≤ L x`. -/
theorem linearCutoff_eq_zero_of_nonpos_of_le {L : F →L[ℝ] ℝ} {c s : ℝ} {x : F} (hc : c ≤ 0)
    (hx : s ≤ L x) : linearCutoff L c s x = 0 :=
  linearCutoff_eq_zero (mul_nonpos_of_nonpos_of_nonneg hc (by linarith))

/-- For `0 < w`, the cutoff `x ↦ smoothTransition ((s - L x) / w)` along a linear functional,
of slope `-w⁻¹`, is one where `L x ≤ s - w`. -/
theorem linearCutoff_neg_inv_eq_one_of_le_sub {L : F →L[ℝ] ℝ} {w s : ℝ} {x : F} (hw : 0 < w)
    (hx : L x ≤ s - w) : linearCutoff L (-w⁻¹) s x = 1 :=
  linearCutoff_eq_one <| by
    rw [neg_mul, ← mul_neg, neg_sub, inv_mul_eq_div, one_le_div hw]
    linarith

end linearCutoff

/-- On `ℝ`, the cutoff with slope `c` and level `s` is `t ↦ smoothTransition (c (t - s))`. -/
theorem linearCutoff_id_apply (c s t : ℝ) :
    linearCutoff (.id ℝ ℝ) c s t = Real.smoothTransition (c * (t - s)) := by
  rw [linearCutoff_def, ContinuousLinearMap.id_apply]

/-- On `ℝ`, the cutoff with slope `w⁻¹` and level `a` is the step
`t ↦ smoothTransition ((t - a) / w)`. -/
theorem linearCutoff_id_inv_apply (w a t : ℝ) :
    linearCutoff (.id ℝ ℝ) w⁻¹ a t = Real.smoothTransition ((t - a) / w) := by
  rw [linearCutoff_id_apply, div_eq_inv_mul]

/-- On `ℝ`, the cutoff `t ↦ smoothTransition (c (t - s))` has derivative
`smoothTransition' (c (t - s)) * c` at `t`. -/
theorem hasDerivAt_linearCutoff_id (c s t : ℝ) :
    HasDerivAt (linearCutoff (.id ℝ ℝ) c s) (deriv Real.smoothTransition (c * (t - s)) * c) t := by
  simpa using (hasFDerivAt_linearCutoff (.id ℝ ℝ) c s t).hasDerivAt

/-- On `ℝ`, the derivative of the cutoff `t ↦ smoothTransition (c (t - s))` at `t` is
`smoothTransition' (c (t - s)) * c`. -/
@[simp]
theorem deriv_linearCutoff_id (c s t : ℝ) :
    deriv (linearCutoff (.id ℝ ℝ) c s) t = deriv Real.smoothTransition (c * (t - s)) * c :=
  (hasDerivAt_linearCutoff_id c s t).deriv

/-- On `ℝ`, the derivative of the cutoff `t ↦ smoothTransition (c (t - s))` vanishes at `t`
where `1 ≤ c (t - s)`. -/
theorem deriv_linearCutoff_id_of_one_le {c s t : ℝ} (ht : 1 ≤ c * (t - s)) :
    deriv (linearCutoff (.id ℝ ℝ) c s) t = 0 := by
  rw [deriv_linearCutoff_id, Real.smoothTransition.deriv_of_one_le ht, zero_mul]

/-- For a nonnegative slope `c`, the cutoff `t ↦ smoothTransition (c (t - s))` on `ℝ` is
monotone. -/
theorem monotone_linearCutoff_id {c : ℝ} (hc : 0 ≤ c) (s : ℝ) :
    Monotone (linearCutoff (.id ℝ ℝ) c s) := fun t u htu ↦ by
  rw [linearCutoff_id_apply, linearCutoff_id_apply]
  exact Real.smoothTransition.monotone (mul_le_mul_of_nonneg_left (by linarith) hc)

/-- The cutoff `t ↦ smoothTransition (c (t - s))` on `ℝ` has derivative at most `2 |c|` in
absolute value. -/
theorem abs_deriv_linearCutoff_id_le (c s x : ℝ) :
    |deriv (linearCutoff (.id ℝ ℝ) c s) x| ≤ 2 * |c| := by
  rw [deriv_linearCutoff_id, abs_mul,
    abs_of_nonneg (Real.smoothTransition.deriv_nonneg _)]
  gcongr
  exact Real.smoothTransition.deriv_le_two _

/-- For a positive slope `c`, the cutoff `t ↦ smoothTransition (c (t - s))` on `ℝ` has positive
derivative where `0 < c (t - s) < 1`. -/
theorem deriv_linearCutoff_id_pos {c s t : ℝ} (hc : 0 < c) (h₀ : 0 < c * (t - s))
    (h₁ : c * (t - s) < 1) : 0 < deriv (linearCutoff (.id ℝ ℝ) c s) t := by
  rw [deriv_linearCutoff_id]
  exact mul_pos (Real.smoothTransition.deriv_pos h₀ h₁) hc

end TauCeti

namespace Real

open Set
open scoped ContDiff

/-- For `c < c₁ < b` there is a smooth function `φ : ℝ → ℝ` that is the identity on `Iic c₁`,
maps `Ioi c` into `Ioo c b`, and is constant, equal to `c₁`, on `Ici b`. -/
theorem exists_contDiff_eq_self_mapsTo_Ioo {c c₁ b : ℝ} (hc : c < c₁) (hb : c₁ < b) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x ≤ c₁, φ x = x) ∧ MapsTo φ (Ioi c) (Ioo c b) ∧
      ∀ x, b ≤ x → φ x = c₁ := by
  have hδ : 0 < b - c₁ := sub_pos.2 hb
  set σ : ℝ → ℝ := TauCeti.linearCutoff (.id ℝ ℝ) (b - c₁)⁻¹ c₁
  have hzero {x : ℝ} (hx : x ≤ c₁) : σ x = 0 :=
    TauCeti.linearCutoff_eq_zero_of_le (inv_nonneg.2 hδ.le) hx
  have hone {x : ℝ} (hxb : b ≤ x) : σ x = 1 :=
    TauCeti.linearCutoff_inv_eq_one_of_add_le hδ (by linarith : c₁ + (b - c₁) ≤ x)
  refine ⟨fun x ↦ c₁ + (x - c₁) * (1 - σ x), ?_, fun x hx ↦ by simp [hzero hx], ?_,
    fun x hxb ↦ by simp [hone hxb]⟩
  · fun_prop
  intro x hx
  dsimp only
  rcases le_or_gt x c₁ with hx₁ | hx₁
  · rw [hzero hx₁]
    exact ⟨by simp only [mem_Ioi] at hx; linarith, by linarith⟩
  have h0 := TauCeti.linearCutoff_le_one (.id ℝ ℝ) (b - c₁)⁻¹ c₁ x
  have h1 := TauCeti.linearCutoff_nonneg (.id ℝ ℝ) (b - c₁)⁻¹ c₁ x
  refine ⟨by nlinarith, ?_⟩
  rcases lt_or_ge x b with hxb | hxb
  · nlinarith
  · rw [hone hxb]
    linarith

/-- For `c < b ≤ d` there is a smooth monotone function `φ : ℝ → ℝ` that is the identity on
`(-∞, c]`, equal to `d` on `[b, ∞)`, at most `d` everywhere, and with positive derivative on
`(-∞, b)`. For `b = d` it is `x ↦ -smoothLowerTruncation (-d) (-c) (-x)`; the mirror form,
constant up to `c` and the identity from `d` on, is `TauCeti.smoothLowerTruncation c d` itself
(`TauCeti.monotone_smoothLowerTruncation`, `TauCeti.deriv_smoothLowerTruncation_pos`). For
`b < d` that map is composed with `x ↦ x + (d - b) * smoothTransition ((x - c) / (b - c))`. -/
theorem exists_contDiff_monotone_eqOn_id_Iic_eqOn_const_Ici {c b d : ℝ} (hcb : c < b)
    (hbd : b ≤ d) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Monotone φ ∧ EqOn φ id (Iic c) ∧
      EqOn φ (fun _ ↦ d) (Ici b) ∧ (∀ x, φ x ≤ d) ∧ ∀ x < b, 0 < deriv φ x := by
  -- The case `b = d`: the smooth lower truncation conjugated by `x ↦ -x`.
  obtain ⟨φ, hφ, hφm, hφc, hφd, hφle, hφ'⟩ :
      ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ Monotone φ ∧ EqOn φ id (Iic c) ∧
        EqOn φ (fun _ ↦ d) (Ici d) ∧ (∀ x, φ x ≤ d) ∧ ∀ x < d, 0 < deriv φ x := by
    have hdc : -d < -c := neg_lt_neg (hcb.trans_le hbd)
    refine ⟨fun x ↦ -TauCeti.smoothLowerTruncation (-d) (-c) (-x),
      ((TauCeti.contDiff_smoothLowerTruncation _ _).comp contDiff_neg).neg,
      fun x y hxy ↦ neg_le_neg (TauCeti.monotone_smoothLowerTruncation _ _ (neg_le_neg hxy)),
      fun x hx ↦ ?_, fun x hx ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · simp [TauCeti.smoothLowerTruncation_of_right_le hdc (neg_le_neg (mem_Iic.1 hx))]
    · simp [TauCeti.smoothLowerTruncation_of_le_left hdc.le (neg_le_neg (mem_Ici.1 hx))]
    · exact neg_le.1 (TauCeti.le_smoothLowerTruncation hdc.le _)
    · rw [deriv.fun_neg, deriv_comp_neg, neg_neg]
      exact TauCeti.deriv_smoothLowerTruncation_pos hdc (neg_lt_neg hx)
  -- The general case: precompose with a smooth monotone map that sends `[b, ∞)` into `[d, ∞)`.
  have hbc : 0 < b - c := sub_pos.2 hcb
  have hdb : 0 ≤ d - b := sub_nonneg.2 hbd
  set σ : ℝ → ℝ := TauCeti.linearCutoff (.id ℝ ℝ) (b - c)⁻¹ c
  have hσ : ContDiff ℝ ∞ σ := TauCeti.contDiff_linearCutoff _ _ _
  have hσm : Monotone σ := TauCeti.monotone_linearCutoff_id (inv_nonneg.2 hbc.le) c
  set g : ℝ → ℝ := fun x ↦ x + (d - b) * σ x with hgdef
  have hg : ContDiff ℝ ∞ g := contDiff_id.add (contDiff_const.mul hσ)
  refine ⟨φ ∘ g, hφ.comp hg, hφm.comp fun x y hxy ↦ add_le_add hxy
    (mul_le_mul_of_nonneg_left (hσm hxy) hdb), fun x hx ↦ ?_, fun x hx ↦ ?_,
    fun x ↦ hφle _, fun x hx ↦ ?_⟩
  · have hσx : σ x = 0 := TauCeti.linearCutoff_eq_zero_of_le (inv_nonneg.2 hbc.le) hx
    have hgx : g x = x := by rw [hgdef]; simp [hσx]
    simpa [hgx] using hφc (show g x ∈ Iic c by rw [hgx]; exact hx)
  · have hσx : σ x = 1 :=
      TauCeti.linearCutoff_inv_eq_one_of_add_le hbc (by linarith [mem_Ici.1 hx] : c + (b - c) ≤ x)
    rw [mem_Ici] at hx
    exact hφd (show d ≤ g x by rw [hgdef]; simp only [hσx]; linarith)
  · have hgx : g x < d := by
      have : (d - b) * σ x ≤ d - b :=
        mul_le_of_le_one_right hdb (TauCeti.linearCutoff_le_one _ _ _ x)
      rw [hgdef]
      linarith
    have hgd : HasDerivAt g (1 + (d - b) * deriv σ x) x :=
      (hasDerivAt_id x).add (((hσ.differentiable (by simp)) x).hasDerivAt.const_mul (d - b))
    have hφd' : HasDerivAt φ (deriv φ (g x)) (g x) :=
      ((hφ.differentiable (by simp)) (g x)).hasDerivAt
    rw [(hφd'.comp x hgd).deriv]
    exact mul_pos (hφ' _ hgx) (by nlinarith [hσm.deriv_nonneg (x := x)])

/-- For `p < q` and `0 < κ` there is a smooth monotone function `f : ℝ → ℝ` with values in
`[0, κ]` that is `0` on `(-∞, p]`, `κ` on `[q, ∞)` and positive on `(p, ∞)`, and whose
derivative is positive on `(p, q)`. It is `x ↦ κ * smoothTransition ((x - p) / (q - p))`. -/
theorem exists_contDiff_monotone_eqOn_zero_Iic_deriv_pos_Ioo {p q κ : ℝ} (hpq : p < q)
    (hκ : 0 < κ) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Monotone f ∧ (∀ x, f x ∈ Icc 0 κ) ∧
      EqOn f (fun _ ↦ 0) (Iic p) ∧ EqOn f (fun _ ↦ κ) (Ici q) ∧ (∀ x, p < x → 0 < f x) ∧
      ∀ x ∈ Ioo p q, 0 < deriv f x := by
  have hpq' : 0 < q - p := sub_pos.2 hpq
  set σ : ℝ → ℝ := TauCeti.linearCutoff (.id ℝ ℝ) (q - p)⁻¹ p
  have hσ : ContDiff ℝ ∞ σ := TauCeti.contDiff_linearCutoff _ _ _
  refine ⟨fun x ↦ κ * σ x, contDiff_const.mul hσ, fun x y hxy ↦ mul_le_mul_of_nonneg_left
      (TauCeti.monotone_linearCutoff_id (inv_nonneg.2 hpq'.le) p hxy) hκ.le,
    fun x ↦ ⟨mul_nonneg hκ.le (TauCeti.linearCutoff_nonneg _ _ _ x),
      mul_le_of_le_one_right hκ.le (TauCeti.linearCutoff_le_one _ _ _ x)⟩,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have h0 : σ x = 0 := TauCeti.linearCutoff_eq_zero_of_le (inv_nonneg.2 hpq'.le) hx
    simp [h0]
  · have h1 : σ x = 1 :=
      TauCeti.linearCutoff_inv_eq_one_of_add_le hpq' (by linarith [mem_Ici.1 hx] : p + (q - p) ≤ x)
    simp [h1]
  · exact mul_pos hκ ((Real.smoothTransition.pos_of_pos (div_pos (sub_pos.2 hx) hpq')).trans_eq
      (TauCeti.linearCutoff_id_inv_apply _ _ x).symm)
  · rw [deriv_const_mul _ ((hσ.differentiable (by simp)) x)]
    refine mul_pos hκ (TauCeti.deriv_linearCutoff_id_pos (inv_pos.2 hpq') ?_ ?_) <;>
      rw [inv_mul_eq_div]
    · exact div_pos (sub_pos.2 hx.1) hpq'
    · exact (div_lt_one hpq').2 (sub_lt_sub_right hx.2 p)

section concaveTruncationRamp

/-- The ramp `x ↦ s (x - TauCeti.concaveTruncation a b x)` built from Tau Ceti's concave
truncation. Its slope is `s τ((x - a) / (b - a))`, for `τ = Real.smoothTransition`; for `a < b`
it is `0` up to `a` and affine of slope `s` from `b` on. -/
noncomputable def concaveTruncationRamp (a b s x : ℝ) : ℝ :=
  s * (x - TauCeti.concaveTruncation a b x)

open TauCeti

variable {a b s x : ℝ}

/-- The definition of `Real.concaveTruncationRamp`. -/
theorem concaveTruncationRamp_def (a b s x : ℝ) :
    concaveTruncationRamp a b s x = s * (x - concaveTruncation a b x) :=
  (rfl)

/-- The slope of the concave-truncation ramp is `s τ((x - a) / (b - a))`. -/
theorem hasDerivAt_concaveTruncationRamp (a b s x : ℝ) :
    HasDerivAt (concaveTruncationRamp a b s) (s * smoothTransition ((x - a) / (b - a))) x := by
  rw [funext (concaveTruncationRamp_def a b s)]
  convert ((hasDerivAt_id' x).sub (hasDerivAt_concaveTruncation a b x)).const_mul s using 1
  ring

/-- The slope of the concave-truncation ramp is `s τ((x - a) / (b - a))`. -/
theorem deriv_concaveTruncationRamp (a b s x : ℝ) :
    deriv (concaveTruncationRamp a b s) x = s * smoothTransition ((x - a) / (b - a)) :=
  (hasDerivAt_concaveTruncationRamp a b s x).deriv

/-- The concave-truncation ramp is differentiable. -/
theorem differentiable_concaveTruncationRamp (a b s : ℝ) :
    Differentiable ℝ (concaveTruncationRamp a b s) :=
  fun x ↦ (hasDerivAt_concaveTruncationRamp a b s x).differentiableAt

/-- The concave-truncation ramp is smooth: it is `C^n` for every `n : ℕ∞`. -/
theorem contDiff_concaveTruncationRamp {n : ℕ∞} (a b s : ℝ) :
    ContDiff ℝ n (concaveTruncationRamp a b s) := by
  rw [funext (concaveTruncationRamp_def a b s)]
  exact contDiff_const.mul (contDiff_id.sub (contDiff_concaveTruncation a b))

/-- The second derivative of the concave-truncation ramp is
`s τ'((x - a) / (b - a)) / (b - a)`. -/
theorem hasDerivAt_deriv_concaveTruncationRamp (a b s x : ℝ) :
    HasDerivAt (deriv (concaveTruncationRamp a b s))
      (s * (deriv smoothTransition ((x - a) / (b - a)) / (b - a))) x := by
  rw [funext (deriv_concaveTruncationRamp a b s)]
  convert ((((hasDerivAt_id' x).sub_const a).div_const (b - a)).smoothTransition).const_mul s
    using 1
  ring

/-- The second derivative of the concave-truncation ramp is
`s τ'((x - a) / (b - a)) / (b - a)`. -/
theorem deriv_deriv_concaveTruncationRamp (a b s x : ℝ) :
    deriv (deriv (concaveTruncationRamp a b s)) x =
      s * (deriv smoothTransition ((x - a) / (b - a)) / (b - a)) :=
  (hasDerivAt_deriv_concaveTruncationRamp a b s x).deriv

/-- For `a ≤ b`, the concave-truncation ramp is `0` on `(-∞, a]`. -/
theorem concaveTruncationRamp_of_le_left (hab : a ≤ b) (hx : x ≤ a) :
    concaveTruncationRamp a b s x = 0 := by
  rw [concaveTruncationRamp_def, concaveTruncation_of_le_left hab hx, sub_self, mul_zero]

/-- For `a < b`, the concave-truncation ramp is affine of slope `s` on `[b, ∞)`. -/
theorem concaveTruncationRamp_of_right_le (hab : a < b) (hx : b ≤ x) :
    concaveTruncationRamp a b s x = concaveTruncationRamp a b s b + s * (x - b) := by
  rw [concaveTruncationRamp_def, concaveTruncationRamp_def, concaveTruncation_of_right_le hab hx]
  ring

/-- For `a ≤ b`, the slope of the concave-truncation ramp is `0` on `(-∞, a]`. -/
theorem deriv_concaveTruncationRamp_of_le_left (hab : a ≤ b) (hx : x ≤ a) :
    deriv (concaveTruncationRamp a b s) x = 0 := by
  rw [deriv_concaveTruncationRamp, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_nonneg.2 hab)), mul_zero]

/-- For `a < b`, the slope of the concave-truncation ramp is `s` on `[b, ∞)`. -/
theorem deriv_concaveTruncationRamp_of_right_le (hab : a < b) (hx : b ≤ x) :
    deriv (concaveTruncationRamp a b s) x = s := by
  rw [deriv_concaveTruncationRamp, smoothTransition.one_of_one_le
    ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right hx a)), mul_one]

/-- For `0 ≤ s`, the slope of the concave-truncation ramp lies in `[0, s]`. -/
theorem deriv_concaveTruncationRamp_mem_Icc (hs : 0 ≤ s) (a b x : ℝ) :
    deriv (concaveTruncationRamp a b s) x ∈ Icc 0 s := by
  rw [deriv_concaveTruncationRamp]
  exact ⟨mul_nonneg hs (smoothTransition.nonneg _),
    mul_le_of_le_one_right hs (smoothTransition.le_one _)⟩

/-- For `a ≤ b` and `0 ≤ s`, the slope of the concave-truncation ramp is monotone. -/
theorem monotone_deriv_concaveTruncationRamp (hab : a ≤ b) (hs : 0 ≤ s) :
    Monotone (deriv (concaveTruncationRamp a b s)) := fun x y hxy ↦ by
  simp only [deriv_concaveTruncationRamp]
  exact mul_le_mul_of_nonneg_left (smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hxy a) (sub_nonneg.2 hab))) hs

/-- For `a ≤ b` and `0 ≤ s`, the second derivative of the concave-truncation ramp is
nonnegative. -/
theorem deriv_deriv_concaveTruncationRamp_nonneg (hab : a ≤ b) (hs : 0 ≤ s) (x : ℝ) :
    0 ≤ deriv (deriv (concaveTruncationRamp a b s)) x :=
  (monotone_deriv_concaveTruncationRamp hab hs).deriv_nonneg

/-- For `a ≤ b` and `0 ≤ s`, the second derivative of the concave-truncation ramp is at most
`2 s / (b - a)`. -/
theorem deriv_deriv_concaveTruncationRamp_le (hab : a ≤ b) (hs : 0 ≤ s) (x : ℝ) :
    deriv (deriv (concaveTruncationRamp a b s)) x ≤ 2 * s / (b - a) := by
  rw [deriv_deriv_concaveTruncationRamp, mul_comm 2 s, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (smoothTransition.deriv_le_two _) (sub_nonneg.2 hab)) hs

/-- For `a ≤ b` and `0 ≤ s`, the concave-truncation ramp is nonnegative. -/
theorem concaveTruncationRamp_nonneg (hab : a ≤ b) (hs : 0 ≤ s) (x : ℝ) :
    0 ≤ concaveTruncationRamp a b s x :=
  mul_nonneg hs (sub_nonneg.2 (concaveTruncation_le_self hab x))

/-- For `a ≤ b` and `0 ≤ s`, the concave-truncation ramp is at most `s (x - a) ^ 2 / (b - a)`. -/
theorem concaveTruncationRamp_le_mul_sub_sq_div (hab : a ≤ b) (hs : 0 ≤ s) (x : ℝ) :
    concaveTruncationRamp a b s x ≤ s * (x - a) ^ 2 / (b - a) := by
  rw [concaveTruncationRamp_def, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [sub_sq_div_le_concaveTruncation hab x]) hs

/-- For `a < b` and `0 ≤ s`, the concave-truncation ramp is at least `s (x - b)`. -/
theorem mul_sub_le_concaveTruncationRamp (hab : a < b) (hs : 0 ≤ s) (x : ℝ) :
    s * (x - b) ≤ concaveTruncationRamp a b s x := by
  rw [concaveTruncationRamp_def]
  exact mul_le_mul_of_nonneg_left (by linarith [concaveTruncation_le_right hab x]) hs

/-- For `0 ≤ s` and `a ≤ x`, the concave-truncation ramp is at most `s (x - a)`. -/
theorem concaveTruncationRamp_le_mul_sub (hs : 0 ≤ s) (hx : a ≤ x) :
    concaveTruncationRamp a b s x ≤ s * (x - a) := by
  rw [concaveTruncationRamp_def]
  refine mul_le_mul_of_nonneg_left ?_ hs
  linarith [min_eq_right hx ▸ min_le_concaveTruncation a b x]

end concaveTruncationRamp

end Real

namespace SymplecticGeometry

open Filter Topology
open scoped ContDiff

/-- A smooth map `ℝ → ℝ` that is the identity on the closed interval `[a, b]`, takes its values
in the open interval `(a - ε, b + ε)`, and is equal to the midpoint `(a + b) / 2` outside that
interval, for any `a ≤ b` and `ε > 0`. -/
theorem exists_contDiff_eqOn_id_Icc_mem_Ioo {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    ∃ c : ℝ → ℝ, ContDiff ℝ ∞ c ∧ Set.EqOn c id (Set.Icc a b) ∧
      (∀ t, c t ∈ Set.Ioo (a - ε) (b + ε)) ∧
      ∀ t ∉ Set.Ioo (a - ε) (b + ε), c t = (a + b) / 2 := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (a + b) / 2 := ⟨_, rfl⟩
  -- A cut-off `f` equal to `1` on `[a, b]` and `0` outside `(a - ε, b + ε)`.
  obtain ⟨f, hf, hf01, hf1, hfs, -⟩ :=
    exists_contDiff_cutoff_cthickening (Set.Icc a b) (by positivity : 0 < ε / 4)
  rw [Real.cthickening_Icc hab (by positivity)] at hfs
  have hf0 (t : ℝ) (ht : t ∉ Set.Ioo (a - ε) (b + ε)) : f t = 0 :=
    image_eq_zero_of_notMem_tsupport fun h ↦
      ht ⟨by linarith [(hfs h).1], by linarith [(hfs h).2]⟩
  refine ⟨fun t ↦ m + f t * (t - m), contDiff_const.add (hf.mul (contDiff_id.sub
    contDiff_const)), fun t ht ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · have : f t = 1 := hf1 (Metric.self_subset_cthickening _ ht)
    simp [this]
  · by_cases ht : t ∈ Set.Ioo (a - ε) (b + ε)
    · have htm : |t - m| < (b - a) / 2 + ε := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      suffices |f t * (t - m)| < (b - a) / 2 + ε by
        rw [abs_lt] at this
        dsimp only
        constructor <;> linarith [this.1, this.2]
      rw [abs_mul, abs_of_nonneg (hf01 t).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf01 t).2).trans_lt htm
    · simp only [hf0 t ht, zero_mul, add_zero]
      constructor <;> linarith
  · simp [hf0 t ht, hm]

/-- For a differentiable `ν` with values in `[0, 1]`, equal to `1` on `(-∞, r]` for some
`0 ≤ r ≤ R ≤ 1`, with `|ν'| ≤ τ` everywhere and `ν' = 0` outside `(r, R)`, the derivative of
`t ↦ ν t * ν (-t) * t + ν (-t) - ν t` at each `t ≥ 0` is at most `1 + τ (1 - r)` in absolute
value. -/
private theorem abs_deriv_clip_le {ν : ℝ → ℝ} {r R τ : ℝ} (hν : Differentiable ℝ ν) (hr : 0 ≤ r)
    (hrR : r ≤ R) (hR : R ≤ 1) (hν0 : ∀ t, 0 ≤ ν t) (hν1 : ∀ t, ν t ≤ 1) (hνr : ∀ t ≤ r, ν t = 1)
    (hντ : ∀ t, |deriv ν t| ≤ τ) (hν' : ∀ t ∉ Set.Ioo r R, deriv ν t = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    |deriv (fun s ↦ ν s * ν (-s) * s + ν (-s) - ν s) t| ≤ 1 + τ * (1 - r) := by
  -- At `t ≥ 0` the derivative is `ν t - ν' t * (1 - t)`, and `ν'` vanishes outside `(r, R)`.
  have hd (s : ℝ) : HasDerivAt ν (deriv ν s) s := (hν s).hasDerivAt
  have hdn : HasDerivAt (fun s ↦ ν (-s)) (-deriv ν (-t)) t := by
    simpa [Function.comp_def] using (hd (-t)).comp t (hasDerivAt_neg t)
  have h : deriv (fun s ↦ ν s * ν (-s) * s + ν (-s) - ν s) t = ν t - deriv ν t * (1 - t) := by
    have hD : HasDerivAt (fun s ↦ ν s * ν (-s) * s + ν (-s) - ν s) _ t :=
      (((hd t).mul hdn).mul (hasDerivAt_id' t)).add hdn |>.sub (hd t)
    rw [hD.deriv, Pi.mul_apply, hνr (-t) (by linarith), hν' (-t) fun h ↦ by linarith [h.1]]
    ring
  rw [h]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (hν0 t), abs_mul]
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (hντ 0)
  by_cases htI : t ∈ Set.Ioo r R
  · have h₁ : |1 - t| ≤ 1 - r := by
      rw [abs_of_nonneg (by linarith [htI.2, hR])]; linarith [htI.1]
    linarith [hν1 t, mul_le_mul (hντ t) h₁ (abs_nonneg _) hτ]
  · rw [hν' t htI, abs_zero, zero_mul, add_zero]
    nlinarith [hν1 t, hrR.trans hR]

/-- A smooth odd function `ℝ → ℝ` that is the identity on `[-r, r]`, `1` on `[R, ∞)`, bounded
by `1` in absolute value, at least `t` at every `t ∈ [0, 1]`, and with derivative bounded by
`1 + 2 (1 - r) / (R - r)` in absolute value, for any `0 ≤ r < R ≤ 1`. By oddness it is `-1` on
`(-∞, -R]` and at most `t` at every `t ∈ [-1, 0]`, so it moves no point of `[-1, 1]` away from
the end `±1` of its sign. -/
theorem exists_contDiff_odd_clip {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R) (hR : R ≤ 1) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ Function.Odd f ∧ (∀ t, |t| ≤ r → f t = t) ∧
      (∀ t, R ≤ t → f t = 1) ∧ (∀ t, |f t| ≤ 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, t ≤ f t) ∧
      ∀ t, |deriv f t| ≤ 1 + 2 * (1 - r) / (R - r) := by
  have hRr : 0 < R - r := by linarith
  obtain ⟨ν, hν, hνa, hν0, hνR, hνr, hντ, hν'⟩ :=
    TauCeti.exists_contDiff_antitone_cutoff_abs_deriv_le (τ := 2 / (R - r)) hrR zero_le_one
      (by rw [div_mul_cancel₀ _ hRr.ne']; norm_num)
  have hν1 : ∀ t, ν t ≤ 1 := hνa.ge_of_eqOn_Iic fun t ht ↦ hνr t (Set.mem_Iic.1 ht)
  -- For `t ≥ 0` the function below is `1 - ν t * (1 - t)`.
  set f : ℝ → ℝ := fun t ↦ ν t * ν (-t) * t + ν (-t) - ν t
  have hodd : Function.Odd f := fun t ↦ by simp only [f, neg_neg]; ring
  have hpos {t : ℝ} (ht : 0 ≤ t) : f t = 1 - ν t * (1 - t) := by
    simp only [f, hνr (-t) (by linarith)]
    ring
  have hle (t : ℝ) (ht : 0 ≤ t) : |f t| ≤ 1 := by
    rcases le_total R t with htR | htR
    · rw [hpos ht, hνR t htR]; simp
    · rw [hpos ht, abs_le]
      have : 0 ≤ ν t * (1 - t) := mul_nonneg (hν0 t) (by linarith)
      have : ν t * (1 - t) ≤ 1 := by nlinarith [hν1 t, hν0 t]
      constructor <;> linarith
  have hdle (t : ℝ) (ht : 0 ≤ t) : |deriv f t| ≤ 1 + 2 * (1 - r) / (R - r) := by
    rw [← div_mul_eq_mul_div]
    exact abs_deriv_clip_le (hν.differentiable (by simp)) hr hrR.le hR hν0 hν1 hνr hντ hν' ht
  refine ⟨f, by fun_prop, hodd, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_,
    fun t ↦ ?_⟩
  · obtain ⟨h₁, h₂⟩ := abs_le.1 ht
    simp only [f, hνr t h₂, hνr (-t) (by linarith)]
    ring
  · rw [hpos (hr.trans (hrR.le.trans ht)), hνR t ht]
    ring
  · rcases le_total 0 t with ht | ht
    · exact hle t ht
    · have := hle (-t) (by linarith)
      rwa [hodd, abs_neg] at this
  · rw [hpos ht.1]
    nlinarith [hν1 t, ht.2]
  · rcases le_total 0 t with ht | ht
    · exact hdle t ht
    · rw [← TauCeti.deriv_neg_eq_of_eventually_odd (.of_forall hodd)]
      exact hdle (-t) (by linarith)

/-- A smooth odd function `ℝ → ℝ` that is the identity on `[-1/4, 1/4]`, `1` on `[1/2, ∞)` and
`-1` on `(-∞, -1/2]`, bounded by `1` in absolute value, and with the sign of its argument: the
function that `SymplecticGeometry.exists_contDiff_odd_clip` gives for `r = 1/4` and
`R = 1/2`. -/
noncomputable def smoothSign : ℝ → ℝ :=
  (exists_contDiff_odd_clip (r := 1 / 4) (R := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)).choose

private theorem smoothSign_spec :
    ContDiff ℝ ∞ smoothSign ∧ Function.Odd smoothSign ∧
      (∀ t, |t| ≤ 1 / 4 → smoothSign t = t) ∧ (∀ t, 1 / 2 ≤ t → smoothSign t = 1) ∧
      (∀ t, t ≤ -(1 / 2) → smoothSign t = -1) ∧ (∀ t, 0 < t → 0 < smoothSign t) ∧
      (∀ t, t < 0 → smoothSign t < 0) ∧ ∀ t, |smoothSign t| ≤ 1 := by
  obtain ⟨hc, hodd, hid, hone, habs, hge, -⟩ :
      ContDiff ℝ ∞ smoothSign ∧ Function.Odd smoothSign ∧
      (∀ t, |t| ≤ 1 / 4 → smoothSign t = t) ∧ (∀ t, 1 / 2 ≤ t → smoothSign t = 1) ∧
      (∀ t, |smoothSign t| ≤ 1) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, t ≤ smoothSign t) ∧
      ∀ t, |deriv smoothSign t| ≤ 1 + 2 * (1 - 1 / 4) / (1 / 2 - 1 / 4) :=
    (exists_contDiff_odd_clip (r := 1 / 4) (R := 1 / 2) (by norm_num) (by norm_num)
      (by norm_num)).choose_spec
  -- Positive on `(0, 1]` since it is at least `t` there, and `1` from `1/2` on.
  have hpos (t : ℝ) (ht : 0 < t) : 0 < smoothSign t := by
    rcases le_total t 1 with ht₁ | ht₁
    · exact ht.trans_le (hge t ⟨ht.le, ht₁⟩)
    · exact one_pos.trans_eq (hone t (by linarith)).symm
  refine ⟨hc, hodd, hid, hone, fun t ht ↦ ?_, hpos, fun t ht ↦ ?_, habs⟩
  · rw [← neg_neg t, hodd (-t), hone (-t) (by linarith)]
  · rw [← neg_neg t, hodd (-t), neg_lt_zero]
    exact hpos (-t) (by linarith)

/-- `smoothSign` is smooth. -/
theorem contDiff_smoothSign : ContDiff ℝ ∞ smoothSign :=
  smoothSign_spec.1

/-- `smoothSign` is the identity on `[-1/4, 1/4]`. -/
theorem smoothSign_of_abs_le {s : ℝ} (hs : |s| ≤ 1 / 4) : smoothSign s = s :=
  smoothSign_spec.2.2.1 s hs

/-- `smoothSign` is `1` on `[1/2, ∞)`. -/
theorem smoothSign_of_le {s : ℝ} (hs : 1 / 2 ≤ s) : smoothSign s = 1 :=
  smoothSign_spec.2.2.2.1 s hs

/-- `smoothSign` is `-1` on `(-∞, -1/2]`. -/
theorem smoothSign_of_le_neg {s : ℝ} (hs : s ≤ -(1 / 2)) : smoothSign s = -1 :=
  smoothSign_spec.2.2.2.2.1 s hs

/-- `smoothSign` takes its values in `[-1, 1]`. -/
theorem abs_smoothSign_le_one (s : ℝ) : |smoothSign s| ≤ 1 :=
  smoothSign_spec.2.2.2.2.2.2.2 s

/-- `smoothSign` is odd. -/
@[simp]
theorem smoothSign_neg (s : ℝ) : smoothSign (-s) = -smoothSign s :=
  smoothSign_spec.2.1 s

@[simp]
theorem smoothSign_zero : smoothSign 0 = 0 :=
  smoothSign_of_abs_le (by norm_num)

@[simp]
theorem smoothSign_pos_iff {s : ℝ} : 0 < smoothSign s ↔ 0 < s := by
  refine ⟨fun h ↦ lt_of_not_ge fun hs ↦ ?_, smoothSign_spec.2.2.2.2.2.1 s⟩
  rcases hs.lt_or_eq with hs | rfl
  · exact (smoothSign_spec.2.2.2.2.2.2.1 s hs).not_gt h
  · simp at h

@[simp]
theorem smoothSign_lt_zero_iff {s : ℝ} : smoothSign s < 0 ↔ s < 0 := by
  rw [← neg_pos, ← smoothSign_neg, smoothSign_pos_iff, neg_pos]

@[simp]
theorem smoothSign_eq_zero_iff {s : ℝ} : smoothSign s = 0 ↔ s = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ smoothSign_zero⟩
  rcases lt_trichotomy s 0 with hs | hs | hs
  · exact absurd h (smoothSign_lt_zero_iff.2 hs).ne
  · exact hs
  · exact absurd h (smoothSign_pos_iff.2 hs).ne'

@[simp]
theorem smoothSign_nonpos_iff {s : ℝ} : smoothSign s ≤ 0 ↔ s ≤ 0 := by
  rw [← not_lt, smoothSign_pos_iff, not_lt]

@[simp]
theorem smoothSign_nonneg_iff {s : ℝ} : 0 ≤ smoothSign s ↔ 0 ≤ s := by
  rw [← not_lt, smoothSign_lt_zero_iff, not_lt]

/-- A smooth antitone cutoff `β : ℝ → [0, 1]` that is `1` on `(-∞, a]`, `0` on `[b, ∞)` and
positive on `(-∞, b)`, for any `a < b`, with derivative `0` on `(-∞, a]` and on `[b, ∞)`, and
whose second derivative dominates any multiple of its first derivative near `b`: for every `K`
there is `0 < s < (b - a) / 2` with `K |β' r| ≤ β'' r` for all `r ∈ [b - s, b)`. Near `b` it is
`exp (-1 / (b - r))` up to a constant factor. -/
theorem exists_contDiff_antitone_cutoff_mul_abs_deriv_le_deriv_deriv {a b : ℝ} (hab : a < b) :
    ∃ β : ℝ → ℝ, ContDiff ℝ ∞ β ∧ (∀ r, β r ∈ Set.Icc 0 1) ∧ Antitone β ∧
      Set.EqOn β 1 (Set.Iic a) ∧ Set.EqOn β 0 (Set.Ici b) ∧ Set.EqOn (deriv β) 0 (Set.Iic a) ∧
      Set.EqOn (deriv β) 0 (Set.Ici b) ∧ (∀ r < b, 0 < β r) ∧
      ∀ K : ℝ, ∃ s, 0 < s ∧ s < (b - a) / 2 ∧
        ∀ r ∈ Set.Ico (b - s) b, K * |deriv β r| ≤ deriv (deriv β) r := by
  set f := expNegInvGlue
  set m := (a + b) / 2
  have ham : a < m := by simp only [m]; linarith
  have hmb : m < b := by simp only [m]; linarith
  obtain ⟨χ, hχ, hχa, hχ0, hχm, hχ1, -⟩ := TauCeti.exists_contDiff_antitone_cutoff ham zero_le_one
  have hχle : ∀ r, χ r ≤ 1 := hχa.ge_of_eqOn_Iic fun r hr ↦ hχ1 r (Set.mem_Iic.1 hr)
  -- `g r = f (b - r) / f (b - a)` is the profile near `b`; `β` interpolates from `1` to it.
  have hc : 0 < f (b - a) := expNegInvGlue.pos_of_pos (sub_pos.2 hab)
  set g : ℝ → ℝ := fun r ↦ f (b - r) / f (b - a)
  have hg0 (r : ℝ) : 0 ≤ g r := div_nonneg (expNegInvGlue.nonneg _) hc.le
  have hga : Antitone g := fun r s hrs ↦
    div_le_div_of_nonneg_right (expNegInvGlue.monotone (by linarith)) hc.le
  have hg1 {r : ℝ} (hr : a ≤ r) : g r ≤ 1 :=
    (div_le_one hc).2 (expNegInvGlue.monotone (by linarith))
  have hgb {r : ℝ} (hr : b ≤ r) : g r = 0 := by
    simp [g, f, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hr)]
  have hgpos {r : ℝ} (hr : r < b) : 0 < g r :=
    div_pos (expNegInvGlue.pos_of_pos (sub_pos.2 hr)) hc
  set β : ℝ → ℝ := fun r ↦ χ r + (1 - χ r) * g r
  have hβa {r : ℝ} (hr : r ≤ a) : β r = 1 := by simp [β, hχ1 r hr]
  have hβm {r : ℝ} (hr : m ≤ r) : β r = g r := by simp [β, hχm r hr]
  have hβ1 (r : ℝ) : 1 - β r = (1 - χ r) * (1 - g r) := by simp only [β]; ring
  have hβnn (r : ℝ) : 0 ≤ β r := add_nonneg (hχ0 r) (mul_nonneg (sub_nonneg.2 (hχle r)) (hg0 r))
  have hβle (r : ℝ) : β r ≤ 1 := by
    rcases le_total r a with hr | hr
    · exact (hβa hr).le
    · linarith [hβ1 r, mul_nonneg (sub_nonneg.2 (hχle r)) (sub_nonneg.2 (hg1 hr))]
  have hβb {r : ℝ} (hr : b ≤ r) : β r = 0 := by rw [hβm (hmb.le.trans hr), hgb hr]
  refine ⟨β, ?_, fun r ↦ ⟨hβnn r, hβle r⟩, fun r s hrs ↦ ?_, fun r hr ↦ hβa hr,
    fun r hr ↦ hβb hr, fun r hr ↦ ?_, fun r hr ↦ ?_, fun r hr ↦ ?_, fun K ↦ ?_⟩
  · exact hχ.add ((contDiff_const.sub hχ).mul
      ((expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).div_const _))
  · rcases le_total s a with hs | hs
    · rw [hβa hs, hβa (hrs.trans hs)]
    rcases le_total r a with hr | hr
    · rw [hβa hr]; linarith [hβ1 s, mul_nonneg (sub_nonneg.2 (hχle s)) (sub_nonneg.2 (hg1 hs))]
    have := mul_le_mul (sub_le_sub_left (hχa hrs) 1) (sub_le_sub_left (hga hrs) 1)
      (sub_nonneg.2 (hg1 hr)) (sub_nonneg.2 (hχle s))
    linarith [hβ1 r, hβ1 s]
  · -- `β` attains its maximum `1` at `r ≤ a` and its minimum `0` at `r ≥ b`.
    exact IsLocalMax.deriv_eq_zero (.of_forall fun u ↦ (hβle u).trans_eq (hβa hr).symm)
  · exact IsLocalMin.deriv_eq_zero (.of_forall fun u ↦ (hβb hr).trans_le (hβnn u))
  · rcases (hχ0 r).lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg h (mul_nonneg (sub_nonneg.2 (hχle r)) (hg0 r))
    · simp only [β, ← h, zero_add, sub_zero, one_mul]
      exact hgpos hr
  -- Near `b`, `β = g`, whose derivatives are those of `f` at `b - r`, up to sign and the factor.
  obtain ⟨ε, hε, hεs⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.1 (expNegInvGlue.eventually_mul_deriv_le_deriv_deriv K)
  set s := min ((b - a) / 4) (ε / 2)
  have hs0 : 0 < s := lt_min (by linarith) (half_pos hε)
  have hsab : s < (b - a) / 2 := (min_le_left _ _).trans_lt (by linarith)
  refine ⟨s, hs0, hsab, fun r hr ↦ ?_⟩
  have hdg : deriv g = fun t ↦ -deriv f (b - t) / f (b - a) :=
    funext fun t ↦ by simp only [g, deriv_div_const, deriv_comp_const_sub]
  have hddg : deriv (deriv g) r = deriv (deriv f) (b - r) / f (b - a) := by
    rw [hdg]; simp only [neg_div, deriv.fun_neg, deriv_div_const, deriv_comp_const_sub, neg_neg]
  have hs₁ : s ≤ (b - a) / 4 := min_le_left _ _
  have hs₂ : s ≤ ε / 2 := min_le_right _ _
  have hmr : m < r := by simp only [m]; linarith [hr.1]
  have hβg : β =ᶠ[𝓝 r] g := by
    filter_upwards [Ioi_mem_nhds hmr] with t ht using hβm ht.le
  have hx : b - r ∈ Set.Ioo 0 ε := ⟨sub_pos.2 hr.2, by linarith [hr.1]⟩
  rw [hβg.deriv_eq, hβg.deriv.deriv_eq, hddg, congrFun hdg r, abs_div, abs_neg, abs_of_pos hc,
    abs_of_nonneg expNegInvGlue.monotone.deriv_nonneg, mul_div_assoc']
  exact div_le_div_of_nonneg_right (hεs hx) hc.le

end SymplecticGeometry

end
