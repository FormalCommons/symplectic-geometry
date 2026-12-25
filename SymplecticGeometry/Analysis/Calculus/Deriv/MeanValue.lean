/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import SymplecticGeometry.Order.Monotone.Basic
import TauCeti.Analysis.Real.Sqrt

/-!
# Consequences of the mean value theorem on the real line

A real function `f` with `0 < deriv f x` at every point of a convex set `D ⊆ ℝ` is strictly
increasing on `D` (`StrictMonoOn.of_forall_deriv_pos`), and one with `deriv f x < 0` there is
strictly decreasing (`StrictAntiOn.of_forall_deriv_neg`). These are Mathlib's mean value theorems
`strictMonoOn_of_deriv_pos` and `strictAntiOn_of_deriv_neg`, without their continuity hypothesis:
a nonzero `deriv f x` already makes `f` differentiable at `x`
(`differentiableAt_of_deriv_ne_zero`).

As corollaries, the same holds when the derivative is given pointwise, as
`∃ d, 0 < d ∧ HasDerivAt f d x` (`StrictMonoOn.of_forall_hasDerivAt_pos`) or
`∃ d < 0, HasDerivAt f d x` (`StrictAntiOn.of_forall_hasDerivAt_neg`), which is the form in which
constructions by the chain rule usually give it: `HasDerivAt.deriv` turns it into a statement
about `deriv f x`.

A real function that is bounded below on `[a, ∞)`, and whose derivative there is at most `c`,
has `0 ≤ c` (`nonneg_of_bddBelow_of_hasDerivAt_le`): for `c < 0`, Mathlib's
`Convex.image_sub_le_mul_sub_of_deriv_le` makes it fall below every bound.

A differentiable real function that is equal to `c` on `(-∞, a]` and has a monotone derivative
is nondecreasing (`monotone_of_eqOn_Iic_of_monotone_deriv`), hence at least `c` everywhere
(`le_of_eqOn_Iic_of_monotone_deriv`). It is enough that the derivative vanishes on `(-∞, a]`
(`monotone_of_deriv_eqOn_Iic_of_monotone_deriv`): by monotonicity it is then nonnegative
everywhere, and Mathlib's `monotone_of_deriv_nonneg` applies.

If `f` and `g` are continuous on a convex set `D ⊆ ℝ` and differentiable on its interior, where
the slope of `g` is at most that of `f`, then `f - g` is monotone on `D`
(`monotoneOn_sub_of_deriv_le`), by Mathlib's `monotoneOn_of_deriv_nonneg`.

A real function, continuous on `[a, ∞)` and differentiable on `(a, ∞)` with derivative at least
`C` there, is at least `f a + C (x - a)` at every `x ≥ a` (`add_mul_sub_le_of_le_deriv_Ioi`), by
Mathlib's `Convex.mul_sub_le_image_sub_of_le_deriv` on `[a, ∞)`. If the slope bound holds only
on `(x₀, x₁)`, but `f` is nondecreasing on `[x₁, ∞)`, then `f x₀ + m (x₁ - x₀) ≤ f x` at every
`x ≥ x₁` (`add_mul_sub_le_of_le_deriv_of_monotoneOn`). If the slope is equal to `C` on
`(a, ∞)`, then `f` is affine on `[a, ∞)`: `f x = f a + C (x - a)`
(`eq_add_mul_sub_of_deriv_eq_Ioi`), by the bound above and the same bound for `-f`.

A differentiable `f : ℝ → ℝ` whose slope is at most `δ ≥ 0` on `[R, ∞)` and at least `-δ` on
`(-∞, -R]` grows at most linearly: `f s ≤ δ |s| + c` for some `c` and every `s`
(`exists_le_mul_abs_add_of_deriv_le`), by Mathlib's `Convex.image_sub_le_mul_sub_of_deriv_le` and
`Convex.mul_sub_le_image_sub_of_le_deriv` on the two ends and compactness of `[-R, R]`.

A function `f : ℝ → ℝ`, nonnegative on `[a, b]`, whose derivative there is at most `2 * K * √f`,
with `0 ≤ K`, has a square root that grows on `[a, b]` at most like `K` times the elapsed time
(`Real.sqrt_le_sqrt_add_mul_of_hasDerivAt_le`). Away from the zeros of `f` this is the chain
rule for `√f`; the proof applies the mean value theorem to `√(f + ε)` and lets `ε` tend to `0`.

A function continuous on `[x₀, x₁]` whose slope on `(x₀, x₁)` is at least `m > 0` takes every
value `y` in `(f x₀, f x₀ + m (x₁ - x₀)]`, at a point at most `(y - f x₀) / m` past `x₀`
(`exists_mem_Ioc_eq_and_le_add_div`), by the intermediate value theorem and Mathlib's
`Convex.mul_sub_le_image_sub_of_le_deriv`.
-/

public section

/-- A function `f : ℝ → ℝ` with `0 < deriv f x` at every point `x` of a convex set `D` is
strictly increasing on `D`. -/
theorem StrictMonoOn.of_forall_deriv_pos {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hf' : ∀ x ∈ D, 0 < deriv f x) : StrictMonoOn f D :=
  strictMonoOn_of_deriv_pos hD
    (fun x hx ↦ (differentiableAt_of_deriv_ne_zero (hf' x hx).ne').continuousAt.continuousWithinAt)
    fun x hx ↦ hf' x (interior_subset hx)

/-- A function `f : ℝ → ℝ` with `deriv f x < 0` at every point `x` of a convex set `D` is
strictly decreasing on `D`. -/
theorem StrictAntiOn.of_forall_deriv_neg {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hf' : ∀ x ∈ D, deriv f x < 0) : StrictAntiOn f D :=
  strictAntiOn_of_deriv_neg hD
    (fun x hx ↦ (differentiableAt_of_deriv_ne_zero (hf' x hx).ne).continuousAt.continuousWithinAt)
    fun x hx ↦ hf' x (interior_subset hx)

/-- A function `f : ℝ → ℝ` that has a positive derivative at every point of a convex set `D` is
strictly increasing on `D`. -/
theorem StrictMonoOn.of_forall_hasDerivAt_pos {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (h : ∀ x ∈ D, ∃ d, 0 < d ∧ HasDerivAt f d x) : StrictMonoOn f D :=
  .of_forall_deriv_pos hD fun x hx ↦ let ⟨_, hd0, hd⟩ := h x hx; hd.deriv ▸ hd0

/-- A function `f : ℝ → ℝ` that has a negative derivative at every point of a convex set `D` is
strictly decreasing on `D`. -/
theorem StrictAntiOn.of_forall_hasDerivAt_neg {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (h : ∀ x ∈ D, ∃ d < 0, HasDerivAt f d x) : StrictAntiOn f D :=
  .of_forall_deriv_neg hD fun x hx ↦ let ⟨_, hd0, hd⟩ := h x hx; hd.deriv ▸ hd0

open Set in
/-- If `f : ℝ → ℝ` is bounded below on `[a, ∞)` and has a derivative `f' t ≤ c` at every
`t ≥ a`, then `0 ≤ c`. -/
theorem nonneg_of_bddBelow_of_hasDerivAt_le {f f' : ℝ → ℝ} {a c : ℝ}
    (hb : BddBelow (f '' Ici a)) (hf : ∀ t ∈ Ici a, HasDerivAt f (f' t) t)
    (hle : ∀ t ∈ Ici a, f' t ≤ c) : 0 ≤ c := by
  by_contra! hc
  obtain ⟨m, hm⟩ := hb
  -- On `[a, ∞)`, `f t ≤ f a + c * (t - a)`, which falls below `m` at the time `t` below.
  have hdec (t : ℝ) (ht : a ≤ t) : f t - f a ≤ c * (t - a) :=
    (convex_Ici a).image_sub_le_mul_sub_of_deriv_le
      (fun s hs ↦ (hf s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hf s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hf s (interior_subset hs)).deriv ▸ hle s (interior_subset hs))
      a self_mem_Ici t ht ht
  have hma : m ≤ f a := hm (mem_image_of_mem f self_mem_Ici)
  set t := a + (f a - m + 1) / -c
  have hta : a ≤ t := le_add_of_nonneg_right (div_nonneg (by linarith) (by linarith))
  have hmt : m ≤ f t := hm (mem_image_of_mem f hta)
  have hct : c * (t - a) = -(f a - m + 1) := by
    simp only [t, add_sub_cancel_left]
    field_simp [hc.ne]
  linarith [hdec t hta]

open Set in
/-- A differentiable function `f : ℝ → ℝ` whose derivative is monotone and vanishes on `(-∞, a]`
is monotone. -/
theorem monotone_of_deriv_eqOn_Iic_of_monotone_deriv {f : ℝ → ℝ} {a : ℝ}
    (hf : Differentiable ℝ f) (hfa : EqOn (deriv f) (fun _ ↦ 0) (Iic a))
    (hdf : Monotone (deriv f)) : Monotone f :=
  monotone_of_deriv_nonneg hf (hdf.le_of_eqOn_Iic hfa)

open Set Filter Topology in
/-- A differentiable function `f : ℝ → ℝ` that is equal to `c` on `(-∞, a]` and has a monotone
derivative is monotone. -/
theorem monotone_of_eqOn_Iic_of_monotone_deriv {f : ℝ → ℝ} {a c : ℝ} (hf : Differentiable ℝ f)
    (hfa : EqOn f (fun _ ↦ c) (Iic a)) (hdf : Monotone (deriv f)) : Monotone f := by
  refine monotone_of_deriv_eqOn_Iic_of_monotone_deriv (a := a - 1) hf (fun x hx ↦ ?_) hdf
  -- Below `a`, `f` is locally constant, so its derivative vanishes on `(-∞, a - 1]`.
  have : f =ᶠ[𝓝 x] fun _ ↦ c := (eventually_lt_nhds (by linarith [mem_Iic.1 hx])).mono
    fun y (hy : y < a) ↦ hfa (mem_Iic.2 hy.le)
  rw [this.deriv_eq, deriv_const]

open Set in
/-- A differentiable function `f : ℝ → ℝ` that is equal to `c` on `(-∞, a]` and has a monotone
derivative is at least `c` everywhere. -/
theorem le_of_eqOn_Iic_of_monotone_deriv {f : ℝ → ℝ} {a c : ℝ} (hf : Differentiable ℝ f)
    (hfa : EqOn f (fun _ ↦ c) (Iic a)) (hdf : Monotone (deriv f)) (x : ℝ) : c ≤ f x :=
  (monotone_of_eqOn_Iic_of_monotone_deriv hf hfa hdf).le_of_eqOn_Iic hfa x

/-- If `f g : ℝ → ℝ` are continuous on a convex set `D ⊆ ℝ` and differentiable on its interior,
with `deriv g x ≤ deriv f x` there, then `f - g` is monotone on `D`. -/
theorem monotoneOn_sub_of_deriv_le {D : Set ℝ} (hD : Convex ℝ D) {f g : ℝ → ℝ}
    (hf : ContinuousOn f D) (hf' : DifferentiableOn ℝ f (interior D))
    (hg : ContinuousOn g D) (hg' : DifferentiableOn ℝ g (interior D))
    (hfg : ∀ x ∈ interior D, deriv g x ≤ deriv f x) :
    MonotoneOn (fun x ↦ f x - g x) D :=
  monotoneOn_of_deriv_nonneg hD (hf.sub hg) (hf'.sub hg') fun x hx ↦ by
    have hx' := isOpen_interior.mem_nhds hx
    rw [deriv_fun_sub (hf'.differentiableAt hx') (hg'.differentiableAt hx')]
    exact sub_nonneg.2 (hfg x hx)

open Set in
/-- A function `f : ℝ → ℝ`, continuous on `[a, ∞)` and differentiable on `(a, ∞)` with slope at
least `C` there, lies above the line of slope `C` through `(a, f a)` on `[a, ∞)`:
`f a + C (x - a) ≤ f x` for `a ≤ x`. -/
theorem add_mul_sub_le_of_le_deriv_Ioi {f : ℝ → ℝ} {a C x : ℝ} (hf : ContinuousOn f (Ici a))
    (hf' : DifferentiableOn ℝ f (Ioi a)) (hC : ∀ y ∈ Ioi a, C ≤ deriv f y) (hx : a ≤ x) :
    f a + C * (x - a) ≤ f x := by
  have := (convex_Ici a).mul_sub_le_image_sub_of_le_deriv hf (by rwa [interior_Ici])
    (fun y hy ↦ hC y (by rwa [interior_Ici] at hy)) a self_mem_Ici x hx hx
  linarith

open Set in
/-- A function `f : ℝ → ℝ`, continuous on `[a, ∞)` and differentiable on `(a, ∞)` with slope `C`
there, is affine on `[a, ∞)`: `f x = f a + C (x - a)` for `a ≤ x`. -/
theorem eq_add_mul_sub_of_deriv_eq_Ioi {f : ℝ → ℝ} {a C x : ℝ} (hf : ContinuousOn f (Ici a))
    (hf' : DifferentiableOn ℝ f (Ioi a)) (hC : ∀ y ∈ Ioi a, deriv f y = C) (hx : a ≤ x) :
    f x = f a + C * (x - a) := by
  have h₁ := add_mul_sub_le_of_le_deriv_Ioi hf hf' (fun y hy ↦ (hC y hy).ge) hx
  have h₂ := add_mul_sub_le_of_le_deriv_Ioi hf.neg hf'.neg
    (fun y hy ↦ by rw [deriv.neg, hC y hy]) hx
  simp only [Pi.neg_apply] at h₂
  linarith

open Set in
/-- A differentiable function `f : ℝ → ℝ` whose derivative is at most `δ` on `[R, ∞)` and at least
`-δ` on `(-∞, -R]`, with `0 ≤ δ`, grows at most linearly: `f s ≤ δ |s| + c` for some `c` and
every `s`. -/
theorem exists_le_mul_abs_add_of_deriv_le {f : ℝ → ℝ} {δ R : ℝ} (hf : Differentiable ℝ f)
    (hδ : 0 ≤ δ) (hbot : ∀ s ≤ -R, -δ ≤ deriv f s) (htop : ∀ s, R ≤ s → deriv f s ≤ δ) :
    ∃ c, ∀ s, f s ≤ δ * |s| + c := by
  wlog hR : 0 ≤ R generalizing R
  · exact this (fun s hs ↦ hbot s (by linarith)) (fun s hs ↦ htop s (by linarith)) le_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -R) (b := R)).bddAbove_image hf.continuous.continuousOn
  refine ⟨max (max (f R - δ * R) (f (-R) - δ * R)) K, fun s ↦ ?_⟩
  have h₁ := le_max_left (max (f R - δ * R) (f (-R) - δ * R)) K
  have h₂ := le_max_right (max (f R - δ * R) (f (-R) - δ * R)) K
  rcases le_or_gt R s with hs | hs
  · have := (convex_Ici R).image_sub_le_mul_sub_of_deriv_le hf.continuous.continuousOn
      hf.differentiableOn (fun x hx ↦ htop x (by rw [interior_Ici] at hx; exact hx.le))
      R self_mem_Ici s hs hs
    rw [abs_of_nonneg (hR.trans hs)]
    linarith [le_max_left (f R - δ * R) (f (-R) - δ * R)]
  rcases le_or_gt s (-R) with hs' | hs'
  · have := (convex_Iic (-R)).mul_sub_le_image_sub_of_le_deriv hf.continuous.continuousOn
      hf.differentiableOn (fun x hx ↦ hbot x (by rw [interior_Iic] at hx; exact hx.le))
      s hs' (-R) self_mem_Iic hs'
    rw [abs_of_nonpos (by linarith)]
    linarith [le_max_right (f R - δ * R) (f (-R) - δ * R)]
  · linarith [hK (mem_image_of_mem f ⟨hs'.le, hs.le⟩), mul_nonneg hδ (abs_nonneg s)]

open Set in
/-- A function `f : ℝ → ℝ`, continuous on `[x₀, x₁]` with slope at least `m` on `(x₀, x₁)`, and
nondecreasing on `[x₁, ∞)`, is at least `f x₀ + m (x₁ - x₀)` at every `x ≥ x₁`. -/
theorem add_mul_sub_le_of_le_deriv_of_monotoneOn {f : ℝ → ℝ} {x₀ x₁ m x : ℝ} (hx₁ : x₀ ≤ x₁)
    (hf : ContinuousOn f (Icc x₀ x₁)) (hd : DifferentiableOn ℝ f (Ioo x₀ x₁))
    (hf' : ∀ y ∈ Ioo x₀ x₁, m ≤ deriv f y) (hmono : MonotoneOn f (Ici x₁)) (hx : x₁ ≤ x) :
    f x₀ + m * (x₁ - x₀) ≤ f x := by
  have := (convex_Icc x₀ x₁).mul_sub_le_image_sub_of_le_deriv hf (by rwa [interior_Icc])
    (fun y hy ↦ hf' y (by rwa [interior_Icc] at hy)) x₀ (left_mem_Icc.2 hx₁) x₁
    (right_mem_Icc.2 hx₁) hx₁
  linarith [hmono self_mem_Ici hx hx]

open Set in
/-- If `f : ℝ → ℝ` is nonnegative on `[a, b]`, has a derivative `f' s` at every `s ∈ [a, b]`,
and `f' s ≤ 2 * K * √(f s)` there, with `0 ≤ K` and `a ≤ b`, then
`√(f b) ≤ √(f a) + K * (b - a)`. -/
theorem Real.sqrt_le_sqrt_add_mul_of_hasDerivAt_le {f f' : ℝ → ℝ} {K a b : ℝ}
    (hf : ∀ s ∈ Icc a b, 0 ≤ f s) (hd : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hle : ∀ s ∈ Icc a b, f' s ≤ 2 * K * √(f s)) (hK : 0 ≤ K) (hab : a ≤ b) :
    √(f b) ≤ √(f a) + K * (b - a) := by
  -- For `ε > 0`, `√(f + ε)` is differentiable on `[a, b]`, with derivative at most `K`.
  have key (ε : ℝ) (hε : 0 < ε) : √(f b + ε) ≤ √(f a + ε) + K * (b - a) := by
    have hpos (s : ℝ) (hs : s ∈ Icc a b) : 0 < f s + ε := add_pos_of_nonneg_of_pos (hf s hs) hε
    have hdε (s : ℝ) (hs : s ∈ Icc a b) :
        HasDerivAt (fun s ↦ √(f s + ε)) (f' s / (2 * √(f s + ε))) s :=
      ((hd s hs).add_const ε).sqrt (hpos s hs).ne'
    have hleε (s : ℝ) (hs : s ∈ Icc a b) : deriv (fun s ↦ √(f s + ε)) s ≤ K := by
      have h2 := Real.sqrt_pos.2 (hpos s hs)
      rw [(hdε s hs).deriv, div_le_iff₀ (by positivity)]
      have h1 : √(f s) ≤ √(f s + ε) := Real.sqrt_le_sqrt (by linarith)
      nlinarith [hle s hs]
    have := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le
      (fun s hs ↦ (hdε s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hdε s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ hleε s (interior_subset hs)) a (left_mem_Icc.2 hab) b (right_mem_Icc.2 hab) hab
    linarith
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  calc √(f b) ≤ √(f b + δ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ ≤ √(f a + δ ^ 2) + K * (b - a) := key _ (by positivity)
    _ ≤ √(f a) + δ + K * (b - a) := by
      gcongr
      exact (Real.sqrt_add_le_add_sqrt _ _).trans_eq (by rw [Real.sqrt_sq hδ.le])
    _ = √(f a) + K * (b - a) + δ := by ring

open Set in
/-- **A value of a function of slope at least `m`.** Let `f` be continuous on `[x₀, x₁]`, with
`m ≤ f'` on `(x₀, x₁)` for some `m > 0`. Then every `y ∈ (f x₀, f x₀ + m (x₁ - x₀)]` is the value
of `f` at some `x ∈ (x₀, x₁]` with `x ≤ x₀ + (y - f x₀) / m`. -/
theorem exists_mem_Ioc_eq_and_le_add_div {f : ℝ → ℝ} {x₀ x₁ m y : ℝ} (hm : 0 < m)
    (hf : ContinuousOn f (Icc x₀ x₁)) (hf' : ∀ x ∈ Ioo x₀ x₁, m ≤ deriv f x)
    (hy : y ∈ Ioc (f x₀) (f x₀ + m * (x₁ - x₀))) :
    ∃ x ∈ Ioc x₀ x₁, f x = y ∧ x ≤ x₀ + (y - f x₀) / m := by
  have hx : x₀ ≤ x₁ := by
    by_contra h
    linarith [mul_neg_of_pos_of_neg hm (sub_neg.2 (not_le.1 h)), hy.1, hy.2]
  -- A slope at least `m > 0` makes `f` differentiable, so the mean value theorem applies.
  have hmv := (convex_Icc x₀ x₁).mul_sub_le_image_sub_of_le_deriv hf
    (fun x hx ↦ (differentiableAt_of_deriv_ne_zero
      (hm.trans_le (hf' x (by rwa [interior_Icc] at hx))).ne').differentiableWithinAt)
    (fun x hx ↦ hf' x (by rwa [interior_Icc] at hx))
  obtain ⟨x, hxI, rfl⟩ := intermediate_value_Icc hx hf
    ⟨hy.1.le, hy.2.trans (by linarith [hmv x₀ ⟨le_rfl, hx⟩ x₁ ⟨hx, le_rfl⟩ hx])⟩
  refine ⟨x, ⟨lt_of_le_of_ne hxI.1 ?_, hxI.2⟩, rfl, ?_⟩
  · rintro rfl
    exact lt_irrefl _ hy.1
  · have : x - x₀ ≤ (f x - f x₀) / m := by
      rw [le_div_iff₀ hm]
      linarith [hmv x₀ ⟨le_rfl, hx⟩ x hxI hxI.1]
    linarith

end
