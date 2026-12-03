/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import TauCeti.Analysis.Calculus.Deriv.Second
import TauCeti.Analysis.Real.Sqrt

/-!
# Derivatives of the square root

* `differentiableAt_sqrt_iff`: where `f x > 0`, the map `y ↦ √(f y)` is differentiable at `x`
  if and only if `f` is.
* `deriv_sqrt'`: the `deriv` of `y ↦ √(f y)` at `x` is `deriv f x / (2 √(f x))` for every
  `f : ℝ → ℝ` and every `x`, which is Mathlib's `deriv_sqrt` without its hypotheses
  `DifferentiableAt ℝ f x` and `f x ≠ 0`.
* `continuousOn_Ici_of_sq_eq_comp_sq`: a function `f ≥ 0` on `[0, ∞)`, continuous on
  `(0, ∞)`, with `f R ^ 2 = T (R ^ 2)` for small `R ≥ 0` and `T` continuous at `0`, is
  continuous on `[0, ∞)`, since near `0` it is `√(T (R ^ 2))`.
* `Real.hasDerivAt_sqrt_mul_sq_add`: the map `r ↦ √(a r² + c)` has derivative
  `a r / √(a r² + c)` at each `r` with `a r² + c ≠ 0`, and `Real.deriv_sqrt_mul_sq_add`: its
  `deriv` is `a r / √(a r² + c)` at every `r`. `Real.hasDerivAt_sqrt_sub` and
  `Real.deriv_sqrt_sub` are their forms for `r ↦ √(a r² - c)`.
* `Real.contDiff_sqrt_mul_sq_add`: for `0 ≤ a` and `0 < c`, the map `r ↦ √(a r² + c)` is
  smooth.
* `Real.deriv_sqrt_mul_sq_add_le`: for `0 ≤ a` and `0 ≤ c`, the slope of `r ↦ √(a r² + c)` is at
  most `√a` at every `r`, and `Real.sqrt_div_two_le_deriv_sqrt_mul_sq_add`: for `0 ≤ a` it is
  at least `√a / 2` at each `r ≥ 0` with `0 < a r² + c` and `c ≤ 3 a r²`.
* `Real.eight_mul_le_sqrt_sixtyFour_mul_sq_add`: `8 r ≤ √(64 r² + ℓ²)`;
  `Real.sqrt_sixtyFour_mul_sq_add_le`: `√(64 r² + ℓ²) ≤ 8 r + ℓ` for `ℓ, r ≥ 0`; and
  `Real.deriv_sqrt_sixtyFour_mul_sq_add_le`: the slope of `r ↦ √(64 r² + ℓ²)` is at most `8`,
  the case `a = 64`, `c = ℓ²` of `Real.deriv_sqrt_mul_sq_add_le`.
* `Real.iteratedDeriv_two_sqrt_mul_sq_add`: the second derivative of `r ↦ √(a r² + c)` is
  `a c / √(a r² + c)³` at each `r` with `a r² + c ≠ 0`; where `a r² + c > 0` it is the case
  `b = 0` of Tau Ceti's `TauCeti.deriv_deriv_sqrt_quadratic`.
  `Real.iteratedDeriv_two_sqrt_mul_sq_add_nonneg`: for `0 ≤ a` and `0 < c` it is nonnegative
  at every `r`.
* `Real.iteratedDeriv_two_sqrt`: the second derivative of `√·` at `x > 0` is
  `-1 / (4 x √x)`. It is the case `a = c = 0`, `b = 1` of Tau Ceti's
  `TauCeti.deriv_deriv_sqrt_quadratic`.
* `Real.iteratedDeriv_two_comp_sqrt`: the second derivative of `f ∘ √·` at `t > 0`, for `f`
  that is `C²` at `√t`, by the chain rule `iteratedDeriv_comp_two`.
* `Real.deriv_sq_comp_sqrt`, `Real.iteratedDeriv_two_sq_comp_sqrt`: the first two derivatives
  of `t ↦ f (√t) ^ 2` at `t > 0`, for `f` that is differentiable, or `C²`, at `√t`.
* `Real.tendsto_deriv_sqrt_sub`: for `0 < a` and `0 < δ`, the slope of `r ↦ √(a r² - a δ²)`
  tends to `+∞` at `δ`, by `Real.deriv_sqrt_sub`.
* `Real.sqrt_sixtyFour_mul_sub_sixtyFour_mul`: `√(64 x - 64 y) = 8 √(x - y)` for all real `x`
  and `y`, from Tau Ceti's `Real.sqrt_sq_mul`.
* `Real.abs_sqrt_sub_sqrt_div_mul_le`: for `a` and `b` at least `c > 0`,
  `|√a - √b| / (√a √b) ≤ |a - b| / (2 c √c)`, from Tau Ceti's
  `Real.abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt`.
* `Real.tendsto_atTop_of_eq_sqrt_mul_sq_add`: for `0 < a`, a function equal to `√(a r² + c)` at
  every `r ≥ γ` tends to `+∞` at `+∞`.
* `Real.inv_sqrt_natCast_le_one`: `(√k)⁻¹ ≤ 1` for every natural number `k`, the case `k = 0`
  included, since `(√0)⁻¹ = 0`.
-/

public section

open Filter Topology in
/-- Where `f x > 0`, the map `y ↦ √(f y)` is differentiable at `x` if and only if `f` is. -/
theorem differentiableAt_sqrt_iff {f : ℝ → ℝ} {x : ℝ} (hx : 0 < f x) :
    DifferentiableAt ℝ (fun y ↦ √(f y)) x ↔ DifferentiableAt ℝ f x := by
  refine ⟨fun hs ↦ ?_, fun hf ↦ hf.sqrt hx.ne'⟩
  have hev : (fun y ↦ √(f y) ^ 2) =ᶠ[𝓝 x] f := by
    filter_upwards [hs.continuousAt.eventually (lt_mem_nhds (Real.sqrt_pos.2 hx))] with y hy
    exact Real.sq_sqrt (Real.sqrt_pos.1 hy).le
  exact (hs.pow 2).congr_of_eventuallyEq hev.symm

open Filter in
/-- The derivative of `y ↦ √(f y)` at `x` is `f'(x) / (2 √(f x))`, for every `f : ℝ → ℝ` and
every `x`. This is Mathlib's `deriv_sqrt` without its hypotheses: both sides are `0` where
`f x ≤ 0`, and where `f` is not differentiable at `x`. -/
theorem deriv_sqrt' (f : ℝ → ℝ) (x : ℝ) :
    deriv (fun y ↦ √(f y)) x = deriv f x / (2 * √(f x)) := by
  rcases le_or_gt (f x) 0 with h | h
  · have hmin : IsLocalMin (fun y ↦ √(f y)) x :=
      Eventually.of_forall fun y ↦ by simp only [Real.sqrt_eq_zero'.2 h, Real.sqrt_nonneg]
    rw [hmin.deriv_eq_zero, Real.sqrt_eq_zero'.2 h, mul_zero, div_zero]
  by_cases hf : DifferentiableAt ℝ f x
  · exact deriv_sqrt hf h.ne'
  rw [deriv_zero_of_not_differentiableAt (mt (differentiableAt_sqrt_iff h).1 hf),
    deriv_zero_of_not_differentiableAt hf, zero_div]

open Filter Topology Set in
/-- A function `f` that is nonnegative on `[0, ∞)` and continuous on `(0, ∞)`, with
`f R ^ 2 = T (R ^ 2)` for `0 ≤ R` and `R ^ 2 < σ`, where `0 < σ` and `T` is continuous at `0`,
is continuous on `[0, ∞)`: near `0` it is `R ↦ √(T (R ^ 2))`. -/
theorem continuousOn_Ici_of_sq_eq_comp_sq {f T : ℝ → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hf : ContinuousOn f (Ioi 0)) (hT : ContinuousAt T 0)
    (hfT : ∀ R, 0 ≤ R → R ^ 2 < σ → f R ^ 2 = T (R ^ 2)) (hf₀ : ∀ R, 0 ≤ R → 0 ≤ f R) :
    ContinuousOn f (Ici 0) := by
  intro R hR
  rcases (mem_Ici.1 hR).eq_or_lt with rfl | hR
  · have hT' : ContinuousAt (fun R ↦ √(T (R ^ 2))) 0 :=
      (hT.comp_of_eq (continuous_pow 2).continuousAt (by simp)).sqrt
    have hev : ∀ᶠ R in 𝓝[Ici 0] (0 : ℝ), f R = √(T (R ^ 2)) := by
      have h2 : ∀ᶠ R in 𝓝 (0 : ℝ), R ^ 2 < σ :=
        (continuous_pow 2).continuousAt.eventually (gt_mem_nhds (by simpa using hσ))
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h2] with R hR hR₂
      rw [← hfT R hR hR₂, Real.sqrt_sq (hf₀ R hR)]
    refine hT'.continuousWithinAt.congr_of_eventuallyEq hev ?_
    rw [← hfT 0 le_rfl (by simpa using hσ), Real.sqrt_sq (hf₀ 0 le_rfl)]
  · exact (hf.continuousAt (Ioi_mem_nhds hR)).continuousWithinAt

namespace Real

open TauCeti

/-- The map `r ↦ √(a r² + c)` has derivative `a r / √(a r² + c)` at each `r` with
`a r² + c ≠ 0`. -/
theorem hasDerivAt_sqrt_mul_sq_add {a c r : ℝ} (h : a * r ^ 2 + c ≠ 0) :
    HasDerivAt (fun r ↦ √(a * r ^ 2 + c)) (a * r / √(a * r ^ 2 + c)) r := by
  have hq : HasDerivAt (fun r ↦ a * r ^ 2 + c) (a * (2 * r)) r := by
    simpa using ((hasDerivAt_pow 2 r).const_mul a).add_const c
  convert hq.sqrt h using 1
  rcases h.lt_or_gt with h | h
  · simp [sqrt_eq_zero'.2 h.le]
  · field_simp

/-- For `0 ≤ a` and `0 < c`, the map `r ↦ √(a r² + c)` is smooth, as `a r² + c > 0`
everywhere. -/
theorem contDiff_sqrt_mul_sq_add {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun r : ℝ ↦ √(a * r ^ 2 + c) :=
  ContDiff.sqrt (by fun_prop) fun r ↦ (by positivity : 0 < a * r ^ 2 + c).ne'

/-- The derivative of `r ↦ √(a r² + c)` at each `r` is `a r / √(a r² + c)`; where
`a r² + c ≤ 0` both sides are `0`. -/
theorem deriv_sqrt_mul_sq_add (a c r : ℝ) :
    deriv (fun r ↦ √(a * r ^ 2 + c)) r = a * r / √(a * r ^ 2 + c) := by
  simp [deriv_sqrt']
  ring

/-- The map `r ↦ √(a r² - c)` has derivative `a r / √(a r² - c)` at each `r` with
`a r² - c ≠ 0`. -/
theorem hasDerivAt_sqrt_sub {a c r : ℝ} (h : a * r ^ 2 - c ≠ 0) :
    HasDerivAt (fun r ↦ √(a * r ^ 2 - c)) (a * r / √(a * r ^ 2 - c)) r := by
  simpa only [← sub_eq_add_neg] using
    hasDerivAt_sqrt_mul_sq_add (c := -c) (by rwa [← sub_eq_add_neg])

/-- The derivative of `r ↦ √(a r² - c)` at each `r` is `a r / √(a r² - c)`; where
`a r² - c = 0` both sides are `0`. -/
theorem deriv_sqrt_sub (a c r : ℝ) :
    deriv (fun r ↦ √(a * r ^ 2 - c)) r = a * r / √(a * r ^ 2 - c) := by
  simpa only [← sub_eq_add_neg] using deriv_sqrt_mul_sq_add a (-c) r

/-- For `0 ≤ a` and `0 ≤ c`, the slope of `r ↦ √(a r² + c)` at each `r` is at most `√a`. -/
theorem deriv_sqrt_mul_sq_add_le {a c r : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    deriv (fun r ↦ √(a * r ^ 2 + c)) r ≤ √a := by
  rw [deriv_sqrt_mul_sq_add]
  rcases (add_nonneg (mul_nonneg ha (sq_nonneg r)) hc).lt_or_eq with h | h
  · rw [div_le_iff₀ (sqrt_pos.2 h), ← sqrt_mul ha]
    exact le_sqrt_of_sq_le (by nlinarith [mul_nonneg ha hc])
  · rw [← h, sqrt_zero, div_zero]
    exact sqrt_nonneg a

/-- `√(64 r² + ℓ²)` is at least `8 r`. -/
theorem eight_mul_le_sqrt_sixtyFour_mul_sq_add (ℓ r : ℝ) : 8 * r ≤ √(64 * r ^ 2 + ℓ ^ 2) :=
  le_sqrt_of_sq_le (by nlinarith [sq_nonneg ℓ])

/-- The slope of `r ↦ √(64 r² + ℓ²)` is at most `8` at every `r`. -/
theorem deriv_sqrt_sixtyFour_mul_sq_add_le (ℓ r : ℝ) :
    deriv (fun x ↦ √(64 * x ^ 2 + ℓ ^ 2)) r ≤ 8 :=
  (deriv_sqrt_mul_sq_add_le (by norm_num) (sq_nonneg ℓ)).trans_eq
    (by rw [show (64 : ℝ) = 8 ^ 2 by norm_num]; exact sqrt_sq (by norm_num))

/-- For `ℓ, r ≥ 0`, `√(64 r² + ℓ²)` is at most `8 r + ℓ`. -/
theorem sqrt_sixtyFour_mul_sq_add_le {ℓ r : ℝ} (hℓ : 0 ≤ ℓ) (hr : 0 ≤ r) :
    √(64 * r ^ 2 + ℓ ^ 2) ≤ 8 * r + ℓ :=
  (sqrt_le_left (by positivity)).2 (by nlinarith)

/-- For `0 ≤ a`, the slope of `r ↦ √(a r² + c)` is at least `√a / 2` at each `r ≥ 0` with
`0 < a r² + c` and `c ≤ 3 a r²`. -/
theorem sqrt_div_two_le_deriv_sqrt_mul_sq_add {a c r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hpos : 0 < a * r ^ 2 + c) (hc : c ≤ 3 * a * r ^ 2) :
    √a / 2 ≤ deriv (fun r ↦ √(a * r ^ 2 + c)) r := by
  rw [deriv_sqrt_mul_sq_add, le_div_iff₀ (sqrt_pos.2 hpos), div_mul_eq_mul_div,
    div_le_iff₀ two_pos, ← sqrt_mul ha]
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  nlinarith [mul_nonneg ha (sub_nonneg.2 hc)]

open Filter Topology in
/-- The second derivative of `r ↦ √(a r² + c)` at each `r` with `a r² + c ≠ 0` is
`a c / √(a r² + c)³`. Where `a r² + c < 0` both sides are `0`: the map is `0` near `r`. -/
theorem iteratedDeriv_two_sqrt_mul_sq_add {a c r : ℝ} (h : a * r ^ 2 + c ≠ 0) :
    iteratedDeriv 2 (fun r ↦ √(a * r ^ 2 + c)) r = a * c / √(a * r ^ 2 + c) ^ 3 := by
  rcases h.lt_or_gt with h | h
  · have hev : (fun r ↦ √(a * r ^ 2 + c)) =ᶠ[𝓝 r] fun _ ↦ 0 := by
      filter_upwards [(by fun_prop : Continuous fun r : ℝ ↦ a * r ^ 2 + c).continuousAt
        (gt_mem_nhds h)] with s hs
      exact sqrt_eq_zero'.2 hs.le
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv.deriv_eq, sqrt_eq_zero'.2 h.le]
    simp
  have e (s : ℝ) : a * s ^ 2 + c = c + 0 * s + a * s ^ 2 := by ring
  simp only [e, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [deriv_deriv_sqrt_quadratic (by linarith [e r]), ← e, pow_succ _ 2, sq_sqrt h.le]
  field_simp
  ring

/-- For `0 ≤ a` and `0 < c`, the second derivative of `r ↦ √(a r² + c)` is nonnegative at
every `r`. -/
theorem iteratedDeriv_two_sqrt_mul_sq_add_nonneg {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (r : ℝ) :
    0 ≤ iteratedDeriv 2 (fun r ↦ √(a * r ^ 2 + c)) r := by
  rw [iteratedDeriv_two_sqrt_mul_sq_add (by positivity)]
  positivity

/-- For `0 ≤ a` and `0 < c`, the second derivative of `r ↦ √(a r² + c)` is at most `a / √c`
at every `r`. -/
theorem iteratedDeriv_two_sqrt_mul_sq_add_le {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (r : ℝ) :
    iteratedDeriv 2 (fun r ↦ √(a * r ^ 2 + c)) r ≤ a / √c := by
  have hs : √c ^ 3 ≤ √(a * r ^ 2 + c) ^ 3 :=
    pow_le_pow_left₀ (sqrt_nonneg c) (sqrt_le_sqrt (by nlinarith [mul_nonneg ha (sq_nonneg r)])) 3
  rw [iteratedDeriv_two_sqrt_mul_sq_add (by positivity),
    div_le_div_iff₀ (by positivity) (sqrt_pos.2 hc), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ hs) ha
  rw [pow_succ, sq_sqrt hc.le]

/-- The second derivative of `√·` at `x > 0` is `-1 / (4 x √x)`. -/
theorem iteratedDeriv_two_sqrt {x : ℝ} (hx : 0 < x) :
    iteratedDeriv 2 (√·) x = -1 / (4 * x * √x) := by
  simpa [iteratedDeriv_succ] using
    deriv_deriv_sqrt_quadratic (a := 0) (b := 1) (c := 0) (t := x) (by simpa using hx)

/-- The second derivative of `f ∘ √·` at `t > 0`, for `f` that is `C²` at `√t`:
`f''(√t) / (4 t) - f'(√t) / (4 t √t)`. -/
theorem iteratedDeriv_two_comp_sqrt {f : ℝ → ℝ} {t : ℝ}
    (hf : ContDiffAt ℝ 2 f (√t)) (ht : 0 < t) :
    iteratedDeriv 2 (f ∘ fun t ↦ √t) t =
      iteratedDeriv 2 f (√t) / (4 * t) - deriv f (√t) / (4 * t * √t) := by
  rw [iteratedDeriv_comp_two hf (contDiffAt_sqrt ht.ne'), iteratedDeriv_two_sqrt ht,
    (hasDerivAt_sqrt ht.ne').deriv]
  have hsq : √t ^ 2 = t := sq_sqrt ht.le
  have : 0 < √t := sqrt_pos.2 ht
  field_simp
  linear_combination (-4 * iteratedDeriv 2 f (√t)) * hsq

/-- The derivative of `t ↦ f (√t) ^ 2` at `t > 0`, for `f` differentiable at `√t`:
`f (√t) f'(√t) / √t`. -/
theorem deriv_sq_comp_sqrt {f : ℝ → ℝ} {t : ℝ} (hf : DifferentiableAt ℝ f (√t)) (ht : 0 < t) :
    deriv (fun t ↦ f (√t) ^ 2) t = f (√t) * deriv f (√t) / √t := by
  refine ((hf.hasDerivAt.comp t (hasDerivAt_sqrt ht.ne')).fun_pow 2).deriv.trans ?_
  have : 0 < √t := sqrt_pos.2 ht
  simp only [Function.comp_apply, Nat.cast_ofNat]
  field_simp
  ring

/-- The second derivative of `t ↦ f (√t) ^ 2` at `t > 0`, for `f` that is `C²` at `√t`:
`(2 f'(√t)² + 2 f (√t) f''(√t)) / (4 t) - 2 f (√t) f'(√t) / (4 t √t)`, by
`Real.iteratedDeriv_two_comp_sqrt` for `f ^ 2`. -/
theorem iteratedDeriv_two_sq_comp_sqrt {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f (√t))
    (ht : 0 < t) :
    iteratedDeriv 2 (fun t ↦ f (√t) ^ 2) t =
      (2 * deriv f (√t) ^ 2 + 2 * f (√t) * iteratedDeriv 2 f (√t)) / (4 * t) -
        2 * f (√t) * deriv f (√t) / (4 * t * √t) := by
  have hsq : ContDiffAt ℝ 2 (fun y : ℝ ↦ y ^ 2) (f (√t)) := (contDiff_id.pow 2).contDiffAt
  have hdg : deriv ((fun y : ℝ ↦ y ^ 2) ∘ f) (√t) = 2 * f (√t) * deriv f (√t) := by
    rw [deriv_comp _ (by fun_prop) (hf.differentiableAt two_ne_zero)]
    simp
  have hd2g : iteratedDeriv 2 ((fun y : ℝ ↦ y ^ 2) ∘ f) (√t) =
      2 * deriv f (√t) ^ 2 + 2 * f (√t) * iteratedDeriv 2 f (√t) := by
    rw [iteratedDeriv_comp_two hsq hf]
    simp [iteratedDeriv_succ]
  rw [show (fun t ↦ f (√t) ^ 2) = ((fun y : ℝ ↦ y ^ 2) ∘ f) ∘ fun t ↦ √t from rfl,
    iteratedDeriv_two_comp_sqrt (hsq.comp _ hf) ht, hdg, hd2g]

/-- `√(64 x - 64 y) = 8 √(x - y)` for all real `x` and `y`. -/
theorem sqrt_sixtyFour_mul_sub_sixtyFour_mul (x y : ℝ) :
    √(64 * x - 64 * y) = 8 * √(x - y) := by
  rw [← mul_sub, show (64 : ℝ) = 8 ^ 2 by norm_num, sqrt_sq_mul, abs_of_pos (by norm_num)]

open Filter Set Topology in
/-- The slope of `r ↦ √(a r² - a δ²)` tends to `+∞` at `δ`, for `0 < a` and `0 < δ`: the
shape has a vertical tangent at `δ`. -/
theorem tendsto_deriv_sqrt_sub {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Tendsto (deriv fun r ↦ √(a * r ^ 2 - a * δ ^ 2)) (𝓝[>] δ) atTop := by
  have hpos : ∀ r ∈ Ioi δ, 0 < a * r ^ 2 - a * δ ^ 2 := fun r (hr : δ < r) ↦ by
    have : δ ^ 2 < r ^ 2 := by gcongr
    nlinarith
  have hc : Continuous fun r ↦ a * r ^ 2 - a * δ ^ 2 := by fun_prop
  have h₀ : Tendsto (fun r ↦ √(a * r ^ 2 - a * δ ^ 2)) (𝓝[>] δ) (𝓝[>] 0) :=
    tendsto_sqrt_nhdsGT_zero.comp <| tendsto_nhdsWithin_iff.2
      ⟨(hc.tendsto' δ 0 (sub_self _)).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall hpos⟩
  have h₁ : Tendsto (fun r ↦ a * r) (𝓝[>] δ) (𝓝 (a * δ)) :=
    ((continuous_const.mul continuous_id).tendsto δ).mono_left nhdsWithin_le_nhds
  refine (h₁.pos_mul_atTop (mul_pos ha hδ) (tendsto_inv_nhdsGT_zero.comp h₀)).congr fun r ↦ ?_
  rw [deriv_sqrt_sub, Function.comp_apply, div_eq_mul_inv]

/-- If `a` and `b` are at least `c > 0`, then `|√a - √b| / (√a √b) ≤ |a - b| / (2 c √c)`. -/
theorem abs_sqrt_sub_sqrt_div_mul_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) :
    |√a - √b| / (√a * √b) ≤ |a - b| / (2 * c * √c) := by
  have hca : √c ≤ √a := sqrt_le_sqrt ha
  have hcb : √c ≤ √b := sqrt_le_sqrt hb
  have hc0 : 0 < √c := sqrt_pos.2 hc
  have hab : c ≤ √a * √b := by
    rw [← mul_self_sqrt hc.le]
    exact mul_le_mul hca hcb hc0.le (hc0.le.trans hca)
  rw [← abs_sqrt_sub_sqrt_mul_sqrt_add_sqrt a b (hc.le.trans ha) (hc.le.trans hb),
    div_le_div_iff₀ (mul_pos (hc0.trans_le hca) (hc0.trans_le hcb)) (by positivity)]
  have : 2 * c * √c ≤ (√a + √b) * (√a * √b) := by
    rw [show 2 * c * √c = 2 * √c * c by ring]
    exact mul_le_mul (by linarith) hab (by positivity) (by positivity)
  calc |√a - √b| * (2 * c * √c) ≤ |√a - √b| * ((√a + √b) * (√a * √b)) := by gcongr
    _ = |√a - √b| * (√a + √b) * (√a * √b) := by ring

/-- For every natural number `k`, `(√k)⁻¹ ≤ 1`, also at `k = 0`, where `(√0)⁻¹ = 0`. -/
theorem inv_sqrt_natCast_le_one (k : ℕ) : (√(k : ℝ))⁻¹ ≤ 1 := by
  rw [← Real.sqrt_inv]
  exact Real.sqrt_le_one.mpr (Nat.cast_inv_le_one k)

open Filter in
/-- For `0 < a`, a function that equals `√(a r² + c)` at every `r ≥ γ` tends to `+∞` at
`+∞`. -/
theorem tendsto_atTop_of_eq_sqrt_mul_sq_add {f : ℝ → ℝ} {a c γ : ℝ} (ha : 0 < a)
    (h : ∀ r, γ ≤ r → f r = √(a * r ^ 2 + c)) : Tendsto f atTop atTop :=
  (tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ c
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop ha))).congr'
    ((eventually_ge_atTop γ).mono fun r hr ↦ (h r hr).symm)

end Real

end
