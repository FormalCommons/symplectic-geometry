/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The signed square root

The signed square root `signedSqrt u = √u - √(-u)` is `√u` for `u ≥ 0` and `-√(-u)` for
`u ≤ 0`, since `√·` vanishes on `(-∞, 0]`. It is the inverse of `ℓ ↦ ℓ * |ℓ|`.

* `SymplecticGeometry.signedSqrt_mul_abs`, `SymplecticGeometry.signedSqrt_mul_abs_signedSqrt`:
  it is a two-sided inverse of `ℓ ↦ ℓ * |ℓ|`.
* `SymplecticGeometry.continuous_signedSqrt`, `SymplecticGeometry.strictMono_signedSqrt`: it is
  continuous and strictly increasing.
* `SymplecticGeometry.contDiffAt_signedSqrt`, `SymplecticGeometry.hasDerivAt_signedSqrt`: away
  from `0` it is smooth, with derivative `1 / (2 √|u|)`, which is positive
  (`SymplecticGeometry.deriv_signedSqrt_pos`).
* `SymplecticGeometry.signedSqrt_mem_Icc`: it maps `[a |a|, b |b|]` into `[a, b]`.
-/

public section

open Set

namespace SymplecticGeometry

/-- The signed square root `u ↦ √u - √(-u)`: it is `√u` for `u ≥ 0` and `-√(-u)` for `u ≤ 0`,
and it is the inverse of `ℓ ↦ ℓ * |ℓ|`. -/
noncomputable def signedSqrt (u : ℝ) : ℝ := √u - √(-u)

theorem signedSqrt_def (u : ℝ) : signedSqrt u = √u - √(-u) := (rfl)

theorem signedSqrt_of_nonneg {u : ℝ} (hu : 0 ≤ u) : signedSqrt u = √u := by
  simp [signedSqrt_def, Real.sqrt_eq_zero'.2 (neg_nonpos.2 hu)]

theorem signedSqrt_of_nonpos {u : ℝ} (hu : u ≤ 0) : signedSqrt u = -√(-u) := by
  simp [signedSqrt_def, Real.sqrt_eq_zero'.2 hu]

@[simp]
theorem signedSqrt_neg (u : ℝ) : signedSqrt (-u) = -signedSqrt u := by
  simp [signedSqrt_def]

@[simp]
theorem signedSqrt_zero : signedSqrt 0 = 0 := by simp [signedSqrt_def]

@[simp]
theorem signedSqrt_one : signedSqrt 1 = 1 := by simp [signedSqrt_of_nonneg]

/-- `signedSqrt` is a left inverse of `ℓ ↦ ℓ * |ℓ|`. -/
@[simp]
theorem signedSqrt_mul_abs (ℓ : ℝ) : signedSqrt (ℓ * |ℓ|) = ℓ := by
  rcases le_total 0 ℓ with h | h
  · rw [abs_of_nonneg h, signedSqrt_of_nonneg (mul_nonneg h h), Real.sqrt_mul_self h]
  · rw [abs_of_nonpos h, signedSqrt_of_nonpos (by nlinarith), mul_neg, neg_neg,
      Real.sqrt_mul_self_eq_abs, abs_of_nonpos h, neg_neg]

/-- `signedSqrt` is a right inverse of `ℓ ↦ ℓ * |ℓ|`. -/
@[simp]
theorem signedSqrt_mul_abs_signedSqrt (u : ℝ) : signedSqrt u * |signedSqrt u| = u := by
  rcases le_total 0 u with h | h
  · rw [signedSqrt_of_nonneg h, abs_of_nonneg (Real.sqrt_nonneg u), Real.mul_self_sqrt h]
  · rw [signedSqrt_of_nonpos h, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _), neg_mul,
      Real.mul_self_sqrt (neg_nonneg.2 h), neg_neg]

@[continuity, fun_prop]
theorem continuous_signedSqrt : Continuous signedSqrt := by
  have : signedSqrt = fun u ↦ √u - √(-u) := funext signedSqrt_def
  rw [this]
  fun_prop

theorem strictMono_signedSqrt : StrictMono signedSqrt := by
  intro u v huv
  rcases le_total 0 u with hu | hu
  · rw [signedSqrt_of_nonneg hu, signedSqrt_of_nonneg (hu.trans huv.le)]
    exact Real.sqrt_lt_sqrt hu huv
  rcases le_total v 0 with hv | hv
  · rw [signedSqrt_of_nonpos hu, signedSqrt_of_nonpos hv, neg_lt_neg_iff]
    exact Real.sqrt_lt_sqrt (neg_nonneg.2 hv) (neg_lt_neg huv)
  · rw [signedSqrt_of_nonpos hu, signedSqrt_of_nonneg hv]
    have : 0 < √(-u) ∨ 0 < √v := by
      rcases hu.lt_or_eq with hu' | rfl
      · exact .inl (Real.sqrt_pos.2 (neg_pos.2 hu'))
      · exact .inr (Real.sqrt_pos.2 huv)
    rcases this with h | h <;> linarith [Real.sqrt_nonneg (-u), Real.sqrt_nonneg v]

/-- `signedSqrt` maps `[a |a|, b |b|]` into `[a, b]`. -/
theorem signedSqrt_mem_Icc {a b u : ℝ} (hu : u ∈ Icc (a * |a|) (b * |b|)) :
    signedSqrt u ∈ Icc a b := by
  have h := strictMono_signedSqrt.monotone
  exact ⟨signedSqrt_mul_abs a ▸ h hu.1, signedSqrt_mul_abs b ▸ h hu.2⟩

/-- Away from `0`, `signedSqrt` is smooth. -/
@[fun_prop]
theorem contDiffAt_signedSqrt {n : WithTop ℕ∞} {u : ℝ} (hu : u ≠ 0) :
    ContDiffAt ℝ n signedSqrt u := by
  have : signedSqrt = fun u ↦ √u - √(-u) := funext signedSqrt_def
  rw [this]
  exact (Real.contDiffAt_sqrt hu).sub
    ((Real.contDiffAt_sqrt (neg_ne_zero.2 hu)).comp u contDiff_neg.contDiffAt)

/-- Away from `0`, `signedSqrt` has derivative `1 / (2 √|u|)`. -/
theorem hasDerivAt_signedSqrt {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt signedSqrt (1 / (2 * √|u|)) u := by
  have : signedSqrt = fun u ↦ √u - √(-u) := funext signedSqrt_def
  rw [this]
  have h := ((hasDerivAt_id' u).sqrt hu).sub ((hasDerivAt_neg u).sqrt (neg_ne_zero.2 hu))
  convert h using 1
  rcases hu.lt_or_gt with hu' | hu'
  · simp [abs_of_neg hu', Real.sqrt_eq_zero'.2 hu'.le, neg_div, mul_comm]
  · simp [abs_of_pos hu', Real.sqrt_eq_zero'.2 (neg_nonpos.2 hu'.le)]

/-- Away from `0`, the derivative of `signedSqrt` is positive. -/
theorem deriv_signedSqrt_pos {u : ℝ} (hu : u ≠ 0) : 0 < deriv signedSqrt u := by
  rw [(hasDerivAt_signedSqrt hu).deriv]
  have := Real.sqrt_pos.2 (abs_pos.2 hu)
  positivity


end SymplecticGeometry

end
