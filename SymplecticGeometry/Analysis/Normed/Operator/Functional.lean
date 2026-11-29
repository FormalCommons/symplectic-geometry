/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Norm bounds from a lower bound on a real functional

Let `ℓ` be a continuous real linear functional on a seminormed space and `v` a vector with
`c (‖v‖² + ‖ℓ‖²) ≤ ℓ v`. Since `ℓ v ≤ ‖ℓ‖ ‖v‖`, this compares the two norms. Such inequalities
are what a gradient-like vector field `v` for a function with differential `ℓ` satisfies, as in the
proof of Proposition 9.23 of [CieliebakEliashberg2012].

The file also shows that the inequality survives a convex combination of two functionals or of
two vectors that satisfy it, with the same constant, and, with half the constant, the addition
of a small error to such a vector or combination.

## Main results

* `ContinuousLinearMap.mul_norm_le_opNorm_of_mul_le_apply`: `c ‖v‖ ≤ ‖ℓ‖`.
* `ContinuousLinearMap.mul_opNorm_le_norm_of_mul_le_apply`: `c ‖ℓ‖ ≤ ‖v‖`.
* `ContinuousLinearMap.eq_zero_iff_eq_zero_of_mul_le_apply`: if `c > 0`, then `ℓ = 0` exactly
  when `v = 0`.
* `ContinuousLinearMap.mul_norm_sq_add_opNorm_sq_le_of_forall_norm_le_one`: a bound
  `κ * (‖a‖² + (ℓ e)²) ≤ r` for every `e` with `‖e‖ ≤ 1` gives `κ * (‖a‖² + ‖ℓ‖²) ≤ r`.
* `ContinuousLinearMap.mul_norm_sq_add_sq_apply_le_of_mul_norm_sq_add_opNorm_sq_le`: the
  converse, for `0 ≤ κ`.
* `ContinuousLinearMap.norm_sub_le_of_mul_le_apply`: if `ℓ` and `ℓ'` both satisfy the inequality
  for the same `v` and `c > 0`, then `‖ℓ' - ℓ‖ ≤ (1 + 1 / c²) ‖ℓ‖`.
* `ContinuousLinearMap.norm_sub_le_div_mul_opNorm_of_mul_le_apply`: if `v` and `v'` both
  satisfy the inequality for the same `ℓ` and `c > 0`, then `‖v' - v‖ ≤ 2 / c * ‖ℓ‖`.
* `SymplecticGeometry.mul_le_apply_one_sub_smul_add_smul_of_le`: for a real linear functional
  `φ`, not necessarily continuous, a convex combination of two vectors that satisfy an
  inequality of this shape satisfies it with the same constant.
* `SymplecticGeometry.mul_le_apply_add_of_le`: for a real linear functional `φ`, not necessarily
  continuous, a vector that satisfies an inequality of this shape, plus a small error, satisfies
  it with the constant `c / 2`.
* `ContinuousLinearMap.mul_le_one_sub_smul_add_smul_apply`: a convex combination of two
  functionals that satisfy the inequality for the same `v` satisfies it with the same constant.
* `ContinuousLinearMap.mul_le_add_apply`: a functional that satisfies the inequality for `v`,
  plus an error `e` with `c ‖e‖` small relative to `‖v‖`, satisfies it with the constant `c / 2`.
* `ContinuousLinearMap.mul_le_one_sub_smul_add_smul_add_apply`: a convex combination of two
  functionals that satisfy the inequality for the same `v`, plus an error small relative to the
  first, satisfies it with the constant `c / 2`.
* `ContinuousLinearMap.mul_le_apply_add`: a vector that satisfies the inequality for `ℓ`, plus an
  error small relative to `ℓ`, satisfies it with the constant `c / 2`.
* `ContinuousLinearMap.mul_le_apply_one_sub_smul_add_smul_add`: the same for a convex
  combination of two vectors that satisfy the inequality for the same `ℓ`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 9.23
-/

public section

namespace SymplecticGeometry

section LinearMapClass

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The gradient-like inequality for a convex combination, abstractly.** Let `φ` be a real
linear functional on `E`, not necessarily continuous, let `c ≥ 0` and `Z : ℝ`, and let `x y : E`
satisfy `c (‖x‖² + Z²) ≤ φ x` and `c (‖y‖² + Z²) ≤ φ y`. Then for `s ∈ [0, 1]` the vector
`u = (1 - s) • x + s • y` satisfies `c (‖u‖² + Z²) ≤ φ u`. -/
theorem mul_le_apply_one_sub_smul_add_smul_of_le {F : Type*} [FunLike F E ℝ]
    [LinearMapClass F ℝ E ℝ] {φ : F} {x y : E} {c s Z : ℝ}
    (hc : 0 ≤ c) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hx : c * (‖x‖ ^ 2 + Z ^ 2) ≤ φ x)
    (hy : c * (‖y‖ ^ 2 + Z ^ 2) ≤ φ y) :
    c * (‖(1 - s) • x + s • y‖ ^ 2 + Z ^ 2) ≤ φ ((1 - s) • x + s • y) := by
  obtain ⟨hs0, hs1⟩ := hs
  have hφu : φ ((1 - s) • x + s • y) = (1 - s) * φ x + s * φ y := by simp
  -- Convexity of `‖·‖²`.
  have hsq : ‖(1 - s) • x + s • y‖ ^ 2 ≤ (1 - s) * ‖x‖ ^ 2 + s * ‖y‖ ^ 2 := by
    have hconv : ConvexOn ℝ Set.univ fun x : E ↦ ‖x‖ ^ 2 :=
      (convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2
    simpa using hconv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.2 hs1) hs0 (by ring)
  rw [hφu]
  nlinarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.2 hs1), mul_le_mul_of_nonneg_left hy hs0]

/-- **The gradient-like inequality for a perturbed vector, abstractly.** Let `φ` be a real
linear functional on `E`, not necessarily continuous, let `c ≥ 0` and `Z : ℝ`, and let `x : E`
satisfy `c (‖x‖² + Z²) ≤ φ x`. Let `e : E` be an error with `-(‖e‖ Z) ≤ φ e` and
`c ‖e‖² + ‖e‖ Z ≤ c / 2 * Z²`. Then `x + e` satisfies `c / 2 * (‖x + e‖² + Z²) ≤ φ (x + e)`. -/
theorem mul_le_apply_add_of_le {F : Type*} [FunLike F E ℝ] [LinearMapClass F ℝ E ℝ] {φ : F}
    {x e : E} {c Z : ℝ} (hc : 0 ≤ c) (hx : c * (‖x‖ ^ 2 + Z ^ 2) ≤ φ x)
    (he : -(‖e‖ * Z) ≤ φ e) (he' : c * ‖e‖ ^ 2 + ‖e‖ * Z ≤ c / 2 * Z ^ 2) :
    c / 2 * (‖x + e‖ ^ 2 + Z ^ 2) ≤ φ (x + e) := by
  -- The error costs at most half of the constant.
  have hn : ‖x + e‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖e‖ ^ 2) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x e) 2).trans (add_sq_le ..)
  rw [map_add]
  nlinarith [mul_le_mul_of_nonneg_left hn hc]

end LinearMapClass

end SymplecticGeometry

namespace ContinuousLinearMap

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {ℓ ℓ' : E →L[ℝ] ℝ} {v : E}
  {c : ℝ}

/-- If `c (‖v‖² + ‖ℓ‖²) ≤ ℓ v`, then `c ‖v‖ ≤ ‖ℓ‖`. -/
theorem mul_norm_le_opNorm_of_mul_le_apply (h : c * (‖v‖ ^ 2 + ‖ℓ‖ ^ 2) ≤ ℓ v) :
    c * ‖v‖ ≤ ‖ℓ‖ := by
  rcases le_or_gt c 0 with hc | hc
  · nlinarith [norm_nonneg v, norm_nonneg ℓ]
  have h1 : ℓ v ≤ ‖ℓ‖ * ‖v‖ := (le_abs_self _).trans (ℓ.le_opNorm v)
  rcases (norm_nonneg v).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg ℓ
  · refine le_of_mul_le_mul_right ?_ h0
    nlinarith [sq_nonneg ‖ℓ‖]

/-- If `c (‖v‖² + ‖ℓ‖²) ≤ ℓ v`, then `c ‖ℓ‖ ≤ ‖v‖`. -/
theorem mul_opNorm_le_norm_of_mul_le_apply (h : c * (‖v‖ ^ 2 + ‖ℓ‖ ^ 2) ≤ ℓ v) :
    c * ‖ℓ‖ ≤ ‖v‖ := by
  rcases le_or_gt c 0 with hc | hc
  · nlinarith [norm_nonneg v, norm_nonneg ℓ]
  have h1 : ℓ v ≤ ‖ℓ‖ * ‖v‖ := (le_abs_self _).trans (ℓ.le_opNorm v)
  rcases (norm_nonneg ℓ).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg v
  · refine le_of_mul_le_mul_right ?_ h0
    nlinarith [sq_nonneg ‖v‖]

/-- If `c (‖v‖² + ‖ℓ‖²) ≤ ℓ v` with `c > 0`, then `ℓ = 0` if and only if `v = 0`. -/
theorem eq_zero_iff_eq_zero_of_mul_le_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {ℓ : V →L[ℝ] ℝ} {v : V} (hc : 0 < c) (h : c * (‖v‖ ^ 2 + ‖ℓ‖ ^ 2) ≤ ℓ v) :
    ℓ = 0 ↔ v = 0 :=
  ⟨fun hℓ ↦ (norm_le_zero_iff (a := v)).1 <| nonpos_of_mul_nonpos_right
      (by simpa [hℓ] using mul_norm_le_opNorm_of_mul_le_apply h) hc,
    fun hv ↦ (norm_le_zero_iff (a := ℓ)).1 <| nonpos_of_mul_nonpos_right
      (by simpa [hv] using mul_opNorm_le_norm_of_mul_le_apply h) hc⟩

/-- If `κ * (‖a‖² + (ℓ e)²) ≤ r` for every `e` with `‖e‖ ≤ 1`, then
`κ * (‖a‖² + ‖ℓ‖²) ≤ r`. -/
theorem mul_norm_sq_add_opNorm_sq_le_of_forall_norm_le_one {V F : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [SeminormedAddCommGroup F] {ℓ : V →L[ℝ] ℝ} {a : F} {κ r : ℝ}
    (h : ∀ e : V, ‖e‖ ≤ 1 → κ * (‖a‖ ^ 2 + ℓ e ^ 2) ≤ r) :
    κ * (‖a‖ ^ 2 + ‖ℓ‖ ^ 2) ≤ r := by
  rcases le_or_gt κ 0 with hκ | hκ
  · have := h 0 (by simp)
    simp only [map_zero] at this
    nlinarith [sq_nonneg ‖ℓ‖]
  have hr : ‖a‖ ^ 2 ≤ r / κ := by
    rw [le_div_iff₀ hκ, mul_comm]
    simpa using h 0 (by simp)
  -- Each value of `ℓ` on the unit sphere is at most `√(r / κ - ‖a‖²)` in absolute value.
  have hℓ : ‖ℓ‖ ≤ √(r / κ - ‖a‖ ^ 2) := by
    refine ℓ.opNorm_le_of_unit_norm (Real.sqrt_nonneg _) fun e he ↦ ?_
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    rw [le_sub_iff_add_le, add_comm, le_div_iff₀ hκ, mul_comm]
    exact h e he.le
  have := pow_le_pow_left₀ (norm_nonneg ℓ) hℓ 2
  rw [Real.sq_sqrt (sub_nonneg.2 hr), le_sub_iff_add_le, le_div_iff₀ hκ] at this
  linarith

/-- If `0 ≤ κ` and `κ * (‖a‖² + ‖ℓ‖²) ≤ r`, then `κ * (‖a‖² + (ℓ e)²) ≤ r` for every `e` with
`‖e‖ ≤ 1`. This is a converse of `mul_norm_sq_add_opNorm_sq_le_of_forall_norm_le_one`. -/
theorem mul_norm_sq_add_sq_apply_le_of_mul_norm_sq_add_opNorm_sq_le {V F : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] [SeminormedAddCommGroup F] {ℓ : V →L[ℝ] ℝ}
    {a : F} {κ r : ℝ} (hκ : 0 ≤ κ) (h : κ * (‖a‖ ^ 2 + ‖ℓ‖ ^ 2) ≤ r) {e : V} (he : ‖e‖ ≤ 1) :
    κ * (‖a‖ ^ 2 + ℓ e ^ 2) ≤ r := by
  refine le_trans ?_ h
  have : ℓ e ^ 2 ≤ ‖ℓ‖ ^ 2 := by
    rw [← sq_abs, ← Real.norm_eq_abs]
    gcongr
    exact ℓ.unit_le_opNorm e he
  gcongr

/-- If `ℓ` and `ℓ'` both satisfy `c (‖v‖² + ‖·‖²) ≤ · v` for the same vector `v`, with `c > 0`,
then `‖ℓ' - ℓ‖ ≤ (1 + 1 / c²) ‖ℓ‖`. -/
theorem norm_sub_le_of_mul_le_apply (hc : 0 < c) (h : c * (‖v‖ ^ 2 + ‖ℓ‖ ^ 2) ≤ ℓ v)
    (h' : c * (‖v‖ ^ 2 + ‖ℓ'‖ ^ 2) ≤ ℓ' v) : ‖ℓ' - ℓ‖ ≤ (1 + 1 / c ^ 2) * ‖ℓ‖ := by
  have h₁ := mul_norm_le_opNorm_of_mul_le_apply h
  have h₂ := mul_opNorm_le_norm_of_mul_le_apply h'
  have h₃ : ‖ℓ'‖ ≤ 1 / c ^ 2 * ‖ℓ‖ := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  calc ‖ℓ' - ℓ‖ ≤ ‖ℓ'‖ + ‖ℓ‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- If `v` and `v'` both satisfy `c (‖·‖² + ‖ℓ‖²) ≤ ℓ ·` for the same covector `ℓ`, with `c > 0`,
then `‖v' - v‖ ≤ 2 / c * ‖ℓ‖`. This is the counterpart of `norm_sub_le_of_mul_le_apply` for two
vectors and one covector: both bound the difference by the norm of the covector, here with the
constant `2 / c` instead of `1 + 1 / c²`. -/
theorem norm_sub_le_div_mul_opNorm_of_mul_le_apply {v' : E} (hc : 0 < c)
    (h : c * (‖v‖ ^ 2 + ‖ℓ‖ ^ 2) ≤ ℓ v) (h' : c * (‖v'‖ ^ 2 + ‖ℓ‖ ^ 2) ≤ ℓ v') :
    ‖v' - v‖ ≤ 2 / c * ‖ℓ‖ := by
  have h₁ := mul_norm_le_opNorm_of_mul_le_apply h
  have h₂ := mul_norm_le_opNorm_of_mul_le_apply h'
  calc ‖v' - v‖ ≤ ‖v'‖ + ‖v‖ := norm_sub_le _ _
    _ ≤ 2 / c * ‖ℓ‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      linarith

/-- **The gradient-like inequality for a convex combination of functionals.** Let
`a b : E →L[ℝ] ℝ` satisfy `c (‖v‖² + ‖a‖²) ≤ a v` and `c (‖v‖² + ‖b‖²) ≤ b v` with `c ≥ 0`, and
let `s ∈ [0, 1]`. Then `ℓ = (1 - s) • a + s • b` satisfies `c (‖v‖² + ‖ℓ‖²) ≤ ℓ v`. -/
theorem mul_le_one_sub_smul_add_smul_apply {a b : E →L[ℝ] ℝ} {s : ℝ}
    (hc : 0 ≤ c) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ha : c * (‖v‖ ^ 2 + ‖a‖ ^ 2) ≤ a v)
    (hb : c * (‖v‖ ^ 2 + ‖b‖ ^ 2) ≤ b v) :
    c * (‖v‖ ^ 2 + ‖(1 - s) • a + s • b‖ ^ 2) ≤ ((1 - s) • a + s • b) v := by
  have h := SymplecticGeometry.mul_le_apply_one_sub_smul_add_smul_of_le (φ := apply ℝ ℝ v)
    hc hs (by simpa [add_comm] using ha) (by simpa [add_comm] using hb)
  simpa [add_comm] using h

/-- **The gradient-like inequality for a perturbed functional.** Let `ℓ` be a covector and `v` a
vector with `c (‖v‖² + ‖ℓ‖²) ≤ ℓ v`, where `c > 0`, and let `e` be an error with
`c ‖e‖ ≤ η ‖v‖`, where `2 (η + η²) ≤ c²`. Then `c / 2 * (‖v‖² + ‖ℓ + e‖²) ≤ (ℓ + e) v`. -/
theorem mul_le_add_apply {e : E →L[ℝ] ℝ} {η : ℝ} (hc : 0 < c)
    (h : c * (‖v‖ ^ 2 + ‖ℓ‖ ^ 2) ≤ ℓ v) (hη : 2 * (η + η ^ 2) ≤ c ^ 2)
    (he : c * ‖e‖ ≤ η * ‖v‖) :
    c / 2 * (‖v‖ ^ 2 + ‖ℓ + e‖ ^ 2) ≤ (ℓ + e) v := by
  -- The error estimate.
  have hkey : c * (c * ‖e‖ ^ 2 + ‖e‖ * ‖v‖) ≤ c * (c / 2 * ‖v‖ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg v), sq_nonneg ‖v‖,
      pow_le_pow_left₀ (by positivity) he 2]
  have h' := SymplecticGeometry.mul_le_apply_add_of_le (φ := apply ℝ ℝ v) (x := ℓ)
    hc.le (by simpa [add_comm] using h) (abs_le.1 (e.le_opNorm v)).1
    (le_of_mul_le_mul_left hkey hc)
  simpa [add_comm] using h'

/-- **The gradient-like inequality for a perturbed convex combination.** Let `a b : E →L[ℝ] ℝ`
satisfy `c (‖v‖² + ‖a‖²) ≤ a v` and `c (‖v‖² + ‖b‖²) ≤ b v` with `c ≥ 0`, let `s ∈ [0, 1]`,
and let `e` be an error with `‖e‖ ≤ η ‖a‖`, where `2 (η + η²) ≤ c²`. Then
`ℓ = (1 - s) • a + s • b + e` satisfies `c / 2 * (‖v‖² + ‖ℓ‖²) ≤ ℓ v`. -/
theorem mul_le_one_sub_smul_add_smul_add_apply {a b e : E →L[ℝ] ℝ} {s η : ℝ}
    (hc : 0 ≤ c) (hs : s ∈ Set.Icc (0 : ℝ) 1) (ha : c * (‖v‖ ^ 2 + ‖a‖ ^ 2) ≤ a v)
    (hb : c * (‖v‖ ^ 2 + ‖b‖ ^ 2) ≤ b v) (hη : 2 * (η + η ^ 2) ≤ c ^ 2)
    (he : ‖e‖ ≤ η * ‖a‖) :
    c / 2 * (‖v‖ ^ 2 + ‖(1 - s) • a + s • b + e‖ ^ 2) ≤ ((1 - s) • a + s • b + e) v := by
  -- Only `max η 0` matters: for `η < 0` the hypothesis `he` forces `a = 0` and `e = 0`.
  obtain ⟨η, hη0, hη, he⟩ : ∃ η' : ℝ, 0 ≤ η' ∧ 2 * (η' + η' ^ 2) ≤ c ^ 2 ∧ ‖e‖ ≤ η' * ‖a‖ :=
    ⟨max η 0, le_max_right _ _, by
      rcases le_total η 0 with h | h
      · rw [max_eq_right h]; nlinarith [sq_nonneg c]
      · rwa [max_eq_left h],
      he.trans (by gcongr; exact le_max_left _ _)⟩
  have hconv := mul_le_one_sub_smul_add_smul_apply hc hs ha hb
  rcases hc.eq_or_lt with rfl | hc
  · -- For `c = 0`, `hη` forces `η = 0`, hence `‖e‖ = 0`, and the convex combination suffices.
    obtain rfl : η = 0 := by nlinarith
    have hev := (abs_le.1 (e.le_opNorm v)).1
    rw [zero_mul] at he hconv
    rw [add_apply, zero_div, zero_mul]
    nlinarith [mul_le_mul_of_nonneg_right he (norm_nonneg v)]
  refine mul_le_add_apply hc hconv hη ?_
  calc c * ‖e‖ ≤ c * (η * ‖a‖) := by gcongr
    _ = η * (c * ‖a‖) := by ring
    _ ≤ η * ‖v‖ := by gcongr; exact mul_opNorm_le_norm_of_mul_le_apply ha

/-- **The gradient-like inequality for a perturbed vector.** Let `a` be a covector and `v` a
vector with `c (‖v‖² + ‖a‖²) ≤ a v`, where `c ≥ 0`, and let `e` be an error with
`‖e‖ ≤ η ‖a‖`, where `2 (η + η²) ≤ c²`. Then `c / 2 * (‖v + e‖² + ‖a‖²) ≤ a (v + e)`. -/
theorem mul_le_apply_add {a : E →L[ℝ] ℝ} {e : E} {η : ℝ} (hc : 0 ≤ c)
    (hv : c * (‖v‖ ^ 2 + ‖a‖ ^ 2) ≤ a v) (hη : 2 * (η + η ^ 2) ≤ c ^ 2)
    (he : ‖e‖ ≤ η * ‖a‖) :
    c / 2 * (‖v + e‖ ^ 2 + ‖a‖ ^ 2) ≤ a (v + e) := by
  refine SymplecticGeometry.mul_le_apply_add_of_le hc hv
    (by simpa [mul_comm] using (abs_le.1 (a.le_opNorm e)).1) ?_
  -- The error estimate: trivial if `a = 0`; otherwise `c ≤ 1 / 2`, so `‖e‖ ≤ c / 4 * ‖a‖`.
  rcases (norm_nonneg a).eq_or_lt with h0 | h0
  · have he0 : ‖e‖ = 0 := le_antisymm (by simpa [← h0] using he) (norm_nonneg e)
    rw [he0]; nlinarith [sq_nonneg ‖a‖]
  have hc2 : c ≤ 1 / 2 := by
    have : c * (‖v‖ ^ 2 + ‖a‖ ^ 2) ≤ 1 / 2 * (‖v‖ ^ 2 + ‖a‖ ^ 2) := by
      nlinarith [sq_nonneg (‖v‖ - ‖a‖), (abs_le.1 (a.le_opNorm v)).2]
    exact le_of_mul_le_mul_right this (by positivity)
  have hηc : η ≤ c / 4 := by nlinarith [sq_nonneg η]
  have hec : ‖e‖ ≤ c / 4 * ‖a‖ := he.trans (by gcongr)
  have h1 : c * ‖e‖ ^ 2 ≤ c / 4 * ‖a‖ ^ 2 := by
    calc c * ‖e‖ ^ 2 ≤ c * (c / 4 * ‖a‖) ^ 2 := by gcongr
      _ = c * (c ^ 2 / 4) * ‖a‖ ^ 2 / 4 := by ring
      _ ≤ c * 1 * ‖a‖ ^ 2 / 4 := by gcongr; nlinarith
      _ = c / 4 * ‖a‖ ^ 2 := by ring
  nlinarith [mul_le_mul_of_nonneg_right hec (norm_nonneg a)]

/-- **The gradient-like inequality for a perturbed convex combination of vectors.** Let `a` be a
covector and `v w : E` vectors with `c (‖v‖² + ‖a‖²) ≤ a v` and `c (‖w‖² + ‖a‖²) ≤ a w`, where
`c ≥ 0`; let `s ∈ [0, 1]`, and let `e` be an error with `‖e‖ ≤ η ‖a‖`, where
`2 (η + η²) ≤ c²`. Then `u = (1 - s) • v + s • w + e` satisfies
`c / 2 * (‖u‖² + ‖a‖²) ≤ a u`. It follows from `mul_le_apply_add`, as
`mul_le_one_sub_smul_add_smul_add_apply` follows from its covector-side counterpart
`mul_le_add_apply`. -/
theorem mul_le_apply_one_sub_smul_add_smul_add {a : E →L[ℝ] ℝ} {w e : E} {s η : ℝ}
    (hc : 0 ≤ c) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hv : c * (‖v‖ ^ 2 + ‖a‖ ^ 2) ≤ a v)
    (hw : c * (‖w‖ ^ 2 + ‖a‖ ^ 2) ≤ a w) (hη : 2 * (η + η ^ 2) ≤ c ^ 2)
    (he : ‖e‖ ≤ η * ‖a‖) :
    c / 2 * (‖(1 - s) • v + s • w + e‖ ^ 2 + ‖a‖ ^ 2) ≤ a ((1 - s) • v + s • w + e) :=
  mul_le_apply_add hc
    (SymplecticGeometry.mul_le_apply_one_sub_smul_add_smul_of_le hc hs hv hw) hη he

end ContinuousLinearMap

end
