/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.QuadraticCorrection
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# A unique zero in a ball

Let `f : E → F` be a map between real normed spaces, `E` complete, differentiable at every point
of the closed ball `closedBall a ρ`, and suppose that its derivative there stays close to the
derivative at the centre, `‖Df(x) - Df(a)‖ ≤ c ‖x - a‖`. Suppose that `Df(a)` is onto and
bounded below, `δ ‖v‖ ≤ ‖Df(a) v‖`. If `‖f a‖ ≤ δ ρ / 2` and `c ρ < δ`, then `f` has exactly one
zero in `closedBall a ρ`, and that zero lies within `2 δ⁻¹ ‖f a‖` of `a`.

This is the case of Giroux's Lemma 16 [Giroux2017, Section B] in which the Newton map
`x ↦ x - Df(a)⁻¹ (f x)` is a strict contraction of the ball. Mathlib's `ApproximatesLinearOn`
API, which approximates `f` by `Df(a)` with the uniform constant `c ρ` on the whole ball, only
covers `2 c ρ ≤ δ`
(Tau Ceti's `ApproximatesLinearOn.exists_eq_zero_of_two_mul_norm_le`); the bound `c ‖x - a‖`,
which vanishes at the centre, gives the full range `c ρ < δ`.

The boundary case `c ρ = δ`, also allowed by Giroux, is Kantorovich's case `h = 1 / 2`: there the
Newton map is only non-expanding near the boundary sphere. When `E` is proper, the conclusion
still holds for `c ρ ≤ δ`. A zero exists by compactness, as a limit of the zeros of
`x ↦ f x - s • f a` for `0 < s < 1`, which fall under the strict case on smaller balls. Uniqueness
holds without properness: every zero is compared with the iterates of `0` under the Newton map.

## Main results

* `exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le`: the statement above, with the zero in
  `closedBall a (2 δ⁻¹ ‖f a‖)` and unique in `closedBall a ρ`.
* `existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le`: its consequence
  `∃! x ∈ closedBall a ρ, f x = 0`.
* `exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq` and
  `existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq`: the same, for `E`
  and `F` finite-dimensional of the same dimension, where `Df(a)` is onto as soon as it is
  bounded below.
* `eq_of_isFixedPt_of_two_mul_mul_norm_sub_le`: a self-map `g` with
  `2 ρ ‖g x - g y‖ ≤ (‖x‖ + ‖y‖) ‖x - y‖` on `closedBall 0 ρ` and `2 ‖g 0‖ ≤ ρ` has at most one
  fixed point in that ball.
* `eq_of_apply_eq_zero_of_norm_fderiv_sub_le`: uniqueness of the zero for `c ρ ≤ δ`.
* `exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_mul_le`,
  `existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_mul_le` and their
  `_of_finrank_eq_of_mul_le` forms: the four statements above for `c ρ ≤ δ`, with `E` proper.

## Implementation notes

The inverse of `Df(a)` has norm at most `δ⁻¹` (Tau Ceti's
`ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le` and
`ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le`). The rest is Tau Ceti's Newton step
for a map near an approximate zero at the origin, applied to `x ↦ f (a + x)`:
`TauCeti.exists_mem_range_norm_le_apply_eq_zero_of_norm_hasFDerivWithin_sub_le` gives the zero,
with `2 δ⁻¹ ‖f a‖ ≤ ρ` and `2 δ⁻² c ‖f a‖ ≤ c ρ / δ < 1`, and
`TauCeti.eq_of_apply_eq_zero_of_norm_hasFDerivWithin_sub_le` its uniqueness on the ball of radius
`ρ`, with `δ⁻¹ c ρ < 1`.

In the boundary case the same remainder estimate,
`TauCeti.norm_sub_sub_sub_le_of_norm_hasFDerivWithin_sub_le`, makes the Newton map
`w ↦ w - Df(a)⁻¹ (f (a + w))` satisfy the hypotheses of
`eq_of_isFixedPt_of_two_mul_mul_norm_sub_le`.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017]
-/

public section

open Metric Set Function Module Filter
open scoped NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Let `E` be complete and `f : E → F` differentiable at every point of `closedBall a ρ`, with
`‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If `Df(a)` is onto with `δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`,
where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ < δ`, then `f` has a zero `x` with
`‖x - a‖ ≤ 2 δ⁻¹ ‖f a‖`, and every zero of `f` in `closedBall a ρ` is `x`. -/
theorem exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le [CompleteSpace E] {f : E → F}
    {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hsurj : Surjective (fderiv ℝ f a))
    (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ < δ) :
    ∃ x ∈ closedBall a (2 * δ⁻¹ * ‖f a‖), f x = 0 ∧ ∀ y ∈ closedBall a ρ, f y = 0 → y = x := by
  set A := fderiv ℝ f a
  set C : ℝ≥0 := δ⁻¹.toNNReal
  set L : ℝ≥0 := c.toNNReal
  have hC : (C : ℝ) = δ⁻¹ := Real.coe_toNNReal _ (inv_nonneg.2 hδ.le)
  have hL : (L : ℝ) = c := Real.coe_toNNReal _ hc
  have hle (v : E) : ‖v‖ ≤ C * ‖A v‖ := by
    rw [hC, inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]
    exact hbelow v
  -- `A` has an inverse `Q`, of norm at most `δ⁻¹`.
  have hA := ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le hsurj hle
  set Q := A.inverse
  have hQ := ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le hsurj hle
  have hrange (x : E) : x ∈ range Q := ⟨A x, hA.inverse_apply_self x⟩
  -- The map `f` in the coordinate `x ↦ a + x`, and its derivative.
  set g : E → F := fun x ↦ f (a + x)
  set g' : E → E →L[ℝ] F := fun w ↦ fderiv ℝ f (a + w)
  have hball (x : E) (hx : x ∈ closedBall (0 : E) ρ) : a + x ∈ closedBall a ρ := by
    simpa [dist_eq_norm] using hx
  have hg (w : E) (hw : w ∈ closedBall (0 : E) ρ) :
      HasFDerivWithinAt g (g' w) (closedBall 0 ρ) w := by
    simpa [g, g', Function.comp_def] using
      ((hf _ (hball w hw)).hasFDerivAt.comp w ((hasFDerivAt_id w).const_add a)).hasFDerivWithinAt
  have hg' (w : E) (hw : w ∈ closedBall (0 : E) ρ) : ‖g' w - g' 0‖ ≤ L * ‖w‖ := by
    simpa [g', hL] using hf' _ (hball w hw)
  have hDQ (y : F) : g' 0 (Q y) = y := by
    simpa [g'] using hA.self_apply_inverse y
  have hCLρ : C * L * ρ < 1 := by
    rw [hC, hL, mul_assoc, inv_mul_lt_one₀ hδ]
    exact hcρ
  have h2C : 2 * C * ‖f a‖ ≤ ρ := by
    rw [hC]
    calc 2 * δ⁻¹ * ‖f a‖ ≤ 2 * δ⁻¹ * (δ * ρ / 2) := by gcongr
      _ = ρ := by field_simp
  obtain ⟨x, -, hxρ, hx⟩ :=
    TauCeti.exists_mem_range_norm_le_apply_eq_zero_of_norm_hasFDerivWithin_sub_le hg hg' hDQ hQ
      (by simpa [g] using h2C) (by
        simp only [g, add_zero]
        calc 2 * (C : ℝ) ^ 2 * L * ‖f a‖ = 2 * C * ‖f a‖ * (C * L) := by ring
          _ ≤ ρ * (C * L) := by gcongr
          _ < 1 := by linarith)
  simp only [g, add_zero] at hxρ hx
  refine ⟨a + x, by simpa [dist_eq_norm, ← hC] using hxρ, hx, fun y hy hy0 ↦ ?_⟩
  have hyρ : ‖y - a‖ ≤ ρ := by simpa [dist_eq_norm] using hy
  have := TauCeti.eq_of_apply_eq_zero_of_norm_hasFDerivWithin_sub_le hg hg' hDQ hQ le_rfl hCLρ
    hyρ (hxρ.trans h2C) (hrange (y - a)) (by simpa [g] using hy0) (hrange x) hx
  rw [← this, add_sub_cancel]

/-- Let `E` be complete and `f : E → F` differentiable at every point of `closedBall a ρ`, with
`‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If `Df(a)` is onto with `δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`,
where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ < δ`, then `f` has a unique zero in
`closedBall a ρ`. -/
theorem existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le [CompleteSpace E] {f : E → F}
    {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hsurj : Surjective (fderiv ℝ f a))
    (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ < δ) :
    ∃! x ∈ closedBall a ρ, f x = 0 := by
  obtain ⟨x, hx, hx0, huniq⟩ :=
    exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le hc hδ hsurj hbelow hf hf' hfa hcρ
  refine ⟨x, ⟨closedBall_subset_closedBall ?_ hx, hx0⟩, fun y hy ↦ huniq y hy.1 hy.2⟩
  rw [mul_comm 2, mul_assoc, inv_mul_le_iff₀ hδ]
  linarith

/-- Let `E` and `F` be finite-dimensional of the same dimension and `f : E → F` differentiable at
every point of `closedBall a ρ`, with `‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If
`δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`, where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ < δ`, then `f` has a
zero `x` with `‖x - a‖ ≤ 2 δ⁻¹ ‖f a‖`, and every zero of `f` in `closedBall a ρ` is `x`.

The hypothesis that `F` is finite-dimensional cannot be dropped: for `E = 0` the ball is `{a}`,
and `f a` need not vanish when `F` is infinite-dimensional, although `finrank ℝ F = 0` then. -/
theorem exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hEF : finrank ℝ E = finrank ℝ F) {f : E → F}
    {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ < δ) :
    ∃ x ∈ closedBall a (2 * δ⁻¹ * ‖f a‖), f x = 0 ∧ ∀ y ∈ closedBall a ρ, f y = 0 → y = x := by
  have := FiniteDimensional.completeSpace ℝ E
  -- In equal finite dimension, the injective map `Df(a)` is onto.
  have hsurj : Surjective (fderiv ℝ f a) := by
    simpa only [ContinuousLinearMap.coe_coe] using
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEF).1
        (LinearMap.ker_eq_bot.1 (ContinuousLinearMap.ker_eq_bot_of_forall_mul_norm_le hδ hbelow))
  exact exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le hc hδ hsurj hbelow hf hf' hfa hcρ

/-- Let `E` and `F` be finite-dimensional of the same dimension and `f : E → F` differentiable at
every point of `closedBall a ρ`, with `‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If
`δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`, where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ < δ`, then `f` has a
unique zero in `closedBall a ρ`.

The hypothesis that `F` is finite-dimensional cannot be dropped: for `E = 0` the ball is `{a}`,
and `f a` need not vanish when `F` is infinite-dimensional, although `finrank ℝ F = 0` then. -/
theorem existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hEF : finrank ℝ E = finrank ℝ F) {f : E → F}
    {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ < δ) :
    ∃! x ∈ closedBall a ρ, f x = 0 := by
  obtain ⟨x, hx, hx0, huniq⟩ := exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq
    hEF hc hδ hbelow hf hf' hfa hcρ
  refine ⟨x, ⟨closedBall_subset_closedBall ?_ hx, hx0⟩, fun y hy ↦ huniq y hy.1 hy.2⟩
  rw [mul_comm 2, mul_assoc, inv_mul_le_iff₀ hδ]
  linarith

/-! ### The boundary case `c ρ = δ` -/

omit [NormedSpace ℝ E] in
/-- The step of `eq_of_isFixedPt_of_two_mul_mul_norm_sub_le`: the iterates `g^[k] 0` satisfy
`‖g^[k] 0‖ ≤ ρ k / (k + 1)`, and a fixed point `z` of `g` in `closedBall 0 ρ` satisfies
`‖z - g^[k] 0‖² ≤ ρ² / (k + 1)`. -/
private lemma norm_iterate_mul_le_and_norm_sub_iterate_sq_mul_le {g : E → E} {ρ : ℝ}
    (hg : ∀ x ∈ closedBall (0 : E) ρ, ∀ y ∈ closedBall (0 : E) ρ,
      2 * ρ * ‖g x - g y‖ ≤ (‖x‖ + ‖y‖) * ‖x - y‖)
    (hg0 : 2 * ‖g 0‖ ≤ ρ) (hρ : 0 < ρ) {z : E} (hz : ‖z‖ ≤ ρ) (hgz : IsFixedPt g z) (k : ℕ) :
    ‖g^[k] 0‖ * (k + 1) ≤ ρ * k ∧ ‖z - g^[k] 0‖ ^ 2 * (k + 1) ≤ ρ ^ 2 := by
  induction k with
  | zero => simpa using pow_le_pow_left₀ (norm_nonneg z) hz 2
  | succ k ih =>
    obtain ⟨hn, he⟩ := ih
    rw [iterate_succ_apply']
    set p := g^[k] 0
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have hn0 := norm_nonneg p
    have hpρ : ‖p‖ ≤ ρ := by nlinarith
    have hp : p ∈ closedBall (0 : E) ρ := mem_closedBall_zero_iff.2 hpρ
    push_cast
    constructor
    · -- `‖g p‖ ≤ ‖g 0‖ + ‖g p - g 0‖ ≤ ρ / 2 + ‖p‖² / (2 ρ)`.
      have h1 := hg p hp 0 (mem_closedBall_self hρ.le)
      simp only [norm_zero, add_zero, sub_zero] at h1
      have h2 : ‖g p‖ ≤ ‖g 0‖ + ‖g p - g 0‖ := norm_le_insert' _ _
      have h3 : ‖p‖ ^ 2 * (k + 2) * k ≤ (ρ * k) ^ 2 := by
        calc ‖p‖ ^ 2 * (k + 2) * k ≤ ‖p‖ ^ 2 * (k + 1) ^ 2 := by
              rw [mul_assoc]; gcongr; nlinarith
          _ = (‖p‖ * (k + 1)) ^ 2 := by ring
          _ ≤ (ρ * k) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
      have h4 : ‖p‖ ^ 2 * (k + 2) ≤ ρ ^ 2 * k := by
        rcases hk.eq_or_lt with hk0 | _
        · rw [← hk0] at hn ⊢
          have : ‖p‖ = 0 := by nlinarith
          simp [this]
        · nlinarith
      have h5 : 2 * ρ * ‖g p‖ ≤ ρ ^ 2 + ‖p‖ ^ 2 := by nlinarith
      have h6 : ρ * (‖g p‖ * (k + 1 + 1)) ≤ ρ * (ρ * (k + 1)) := by nlinarith
      exact le_of_mul_le_mul_left h6 hρ
    · -- `‖z - g p‖ = ‖g z - g p‖ ≤ (ρ + ‖p‖) / (2 ρ) ‖z - p‖`.
      have h1 := hg z (mem_closedBall_zero_iff.2 hz) p hp
      rw [hgz.eq] at h1
      have he0 := norm_nonneg (z - p)
      have h2 : 2 * (k + 1) * ‖z - g p‖ ≤ (2 * k + 1) * ‖z - p‖ := by
        have : (‖z‖ + ‖p‖) * (k + 1) ≤ ρ * (2 * k + 1) := by nlinarith
        have : ρ * (2 * (k + 1) * ‖z - g p‖) ≤ ρ * ((2 * k + 1) * ‖z - p‖) := by nlinarith
        exact le_of_mul_le_mul_left this hρ
      have h3 : (2 * (k + 1) * ‖z - g p‖) ^ 2 ≤ ((2 * k + 1) * ‖z - p‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h2 2
      have h4 : (2 * (k : ℝ) + 1) ^ 2 * (k + 2) ≤ 4 * (k + 1) ^ 3 := by nlinarith
      have h5 : ((2 * k + 1) * ‖z - p‖) ^ 2 * (k + 2) ≤ 4 * (k + 1) ^ 2 * ρ ^ 2 := by
        calc ((2 * k + 1) * ‖z - p‖) ^ 2 * (k + 2)
            = (2 * k + 1) ^ 2 * (k + 2) * ‖z - p‖ ^ 2 := by ring
          _ ≤ 4 * (k + 1) ^ 3 * ‖z - p‖ ^ 2 := mul_le_mul_of_nonneg_right h4 (by positivity)
          _ = 4 * (k + 1) ^ 2 * (‖z - p‖ ^ 2 * (k + 1)) := by ring
          _ ≤ 4 * (k + 1) ^ 2 * ρ ^ 2 := by gcongr
      have h6 : 4 * (k + 1) ^ 2 * (‖z - g p‖ ^ 2 * (k + 1 + 1)) ≤ 4 * (k + 1) ^ 2 * ρ ^ 2 := by
        nlinarith
      exact le_of_mul_le_mul_left h6 (by positivity)

omit [NormedSpace ℝ E] in
/-- Let `g` be a self-map of a normed space such that `2 ρ ‖g x - g y‖ ≤ (‖x‖ + ‖y‖) ‖x - y‖` on
`closedBall 0 ρ` and `2 ‖g 0‖ ≤ ρ`. Then `g` has at most one fixed point in `closedBall 0 ρ`.

The Lipschitz constant `(‖x‖ + ‖y‖) / (2 ρ)` reaches `1` on the boundary sphere, so Banach's fixed
point theorem does not apply. Instead, every fixed point `z` is compared with the iterates
`g^[k] 0`, which satisfy `‖g^[k] 0‖ ≤ ρ k / (k + 1)` and `‖z - g^[k] 0‖² ≤ ρ² / (k + 1)`. -/
theorem eq_of_isFixedPt_of_two_mul_mul_norm_sub_le {g : E → E} {ρ : ℝ}
    (hg : ∀ x ∈ closedBall (0 : E) ρ, ∀ y ∈ closedBall (0 : E) ρ,
      2 * ρ * ‖g x - g y‖ ≤ (‖x‖ + ‖y‖) * ‖x - y‖)
    (hg0 : 2 * ‖g 0‖ ≤ ρ) {x y : E} (hx : x ∈ closedBall 0 ρ) (hy : y ∈ closedBall 0 ρ)
    (hgx : IsFixedPt g x) (hgy : IsFixedPt g y) : x = y := by
  rw [mem_closedBall_zero_iff] at hx hy
  have hρ : 0 ≤ ρ := (norm_nonneg x).trans hx
  rcases hρ.eq_or_lt with rfl | hρ
  · rw [← sub_eq_zero, ← norm_le_zero_iff]
    exact (norm_sub_le x y).trans (by linarith)
  -- Both fixed points lie within `ρ / √(k + 1)` of `g^[k] 0`, for every `k`.
  have hxy (k : ℕ) : ‖x - y‖ ^ 2 * (k + 1) ≤ 4 * ρ ^ 2 := by
    have h1 := (norm_iterate_mul_le_and_norm_sub_iterate_sq_mul_le hg hg0 hρ hx hgx k).2
    have h2 := (norm_iterate_mul_le_and_norm_sub_iterate_sq_mul_le hg hg0 hρ hy hgy k).2
    have h3 : ‖x - y‖ ≤ ‖x - g^[k] 0‖ + ‖y - g^[k] 0‖ := by
      rw [norm_sub_rev y]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h4 : ‖x - y‖ ^ 2 ≤ 2 * (‖x - g^[k] 0‖ ^ 2 + ‖y - g^[k] 0‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x - g^[k] 0‖ - ‖y - g^[k] 0‖), norm_nonneg (x - y)]
    nlinarith
  by_contra hne
  have ht : 0 < ‖x - y‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * ρ ^ 2 / ‖x - y‖ ^ 2)
  rw [div_lt_iff₀ ht] at hk
  nlinarith [hxy k]

/-- Let `f : E → F` be differentiable at every point of `closedBall a ρ`, with
`‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If `Df(a)` is onto with `δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`,
where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has at most one zero in
`closedBall a ρ`.

The zeros are the fixed points of the Newton map `x ↦ x - Df(a)⁻¹ (f x)`, to which
`eq_of_isFixedPt_of_two_mul_mul_norm_sub_le` applies. -/
theorem eq_of_apply_eq_zero_of_norm_fderiv_sub_le {f : E → F} {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c)
    (hδ : 0 < δ) (hsurj : Surjective (fderiv ℝ f a)) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) {x y : E} (hx : x ∈ closedBall a ρ)
    (hy : y ∈ closedBall a ρ) (hfx : f x = 0) (hfy : f y = 0) : x = y := by
  set A := fderiv ℝ f a
  set L : ℝ≥0 := c.toNNReal
  have hL : (L : ℝ) = c := Real.coe_toNNReal _ hc
  have hle (v : E) : ‖v‖ ≤ δ⁻¹ * ‖A v‖ := by
    rw [inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]
    exact hbelow v
  -- `A` has an inverse `Q`, of norm at most `δ⁻¹`.
  have hA := ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le hsurj hle
  set Q := A.inverse
  have hQ := ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le hsurj hle
  -- The map `f` in the coordinate `x ↦ a + x`, and its derivative.
  set g : E → F := fun x ↦ f (a + x)
  set g' : E → E →L[ℝ] F := fun w ↦ fderiv ℝ f (a + w)
  have hball (x : E) (hx : x ∈ closedBall (0 : E) ρ) : a + x ∈ closedBall a ρ := by
    simpa [dist_eq_norm] using hx
  have hg (w : E) (hw : w ∈ closedBall (0 : E) ρ) :
      HasFDerivWithinAt g (g' w) (closedBall 0 ρ) w := by
    simpa [g, g', Function.comp_def] using
      ((hf _ (hball w hw)).hasFDerivAt.comp w ((hasFDerivAt_id w).const_add a)).hasFDerivWithinAt
  have hg' (w : E) (hw : w ∈ closedBall (0 : E) ρ) : ‖g' w - g' 0‖ ≤ L * ‖w‖ := by
    simpa [g', hL] using hf' _ (hball w hw)
  have hN := TauCeti.norm_sub_sub_sub_le_of_norm_hasFDerivWithin_sub_le hg hg'
  -- The Newton map `G w = w - Q (g w)`, whose fixed points are the zeros of `g`.
  set G : E → E := fun w ↦ w - Q (g w)
  have hG (u v : E) : G u - G v = -Q ((g u - g 0 - g' 0 u) - (g v - g 0 - g' 0 v)) := by
    have hQA (w : E) : Q (g' 0 w) = w := by simpa [g'] using hA.inverse_apply_self w
    simp only [G, map_sub, hQA]
    abel
  refine sub_left_injective (b := a) (eq_of_isFixedPt_of_two_mul_mul_norm_sub_le (g := G)
    (fun u hu v hv ↦ ?_) ?_ (by simpa [dist_eq_norm] using hx) (by simpa [dist_eq_norm] using hy)
    (by simp [IsFixedPt, G, g, hfx]) (by simp [IsFixedPt, G, g, hfy]))
  · rw [hG, norm_neg]
    calc 2 * ρ * ‖Q _‖ ≤ 2 * ρ * (δ⁻¹ * (L / 2 * (‖u‖ + ‖v‖) * ‖u - v‖)) :=
          mul_le_mul_of_nonneg_left ((hQ _).trans (mul_le_mul_of_nonneg_left (hN u hu v hv)
            (by positivity))) (by linarith [norm_nonneg u, mem_closedBall_zero_iff.1 hu])
      _ = δ⁻¹ * (c * ρ) * ((‖u‖ + ‖v‖) * ‖u - v‖) := by rw [hL]; ring
      _ ≤ δ⁻¹ * δ * ((‖u‖ + ‖v‖) * ‖u - v‖) := by gcongr
      _ = (‖u‖ + ‖v‖) * ‖u - v‖ := by rw [inv_mul_cancel₀ hδ.ne', one_mul]
  · simp only [G, g, add_zero, zero_sub, norm_neg]
    calc 2 * ‖Q (f a)‖ ≤ 2 * (δ⁻¹ * ‖f a‖) := by gcongr; exact hQ _
      _ ≤ 2 * (δ⁻¹ * (δ * ρ / 2)) := by gcongr
      _ = ρ := by field_simp

/-- Let `E` be proper (for instance finite-dimensional) and `f : E → F` differentiable at every
point of `closedBall a ρ`, with `‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If `Df(a)` is onto with
`δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`, where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has
a zero `x` with `‖x - a‖ ≤ 2 δ⁻¹ ‖f a‖`, and every zero of `f` in `closedBall a ρ` is `x`.

This extends `exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le` to the boundary case
`c ρ = δ`, Kantorovich's case `h = 1 / 2`. The maps `x ↦ f x - s • f a`, `0 < s < 1`, fall under
that theorem on the ball of radius `(1 - s) ρ`, and their zeros give approximate zeros of `f` in
the compact ball `closedBall a (2 δ⁻¹ ‖f a‖)`. -/
theorem exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_mul_le [ProperSpace E]
    {f : E → F} {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hsurj : Surjective (fderiv ℝ f a)) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) :
    ∃ x ∈ closedBall a (2 * δ⁻¹ * ‖f a‖), f x = 0 ∧ ∀ y ∈ closedBall a ρ, f y = 0 → y = x := by
  have hρ : 0 ≤ ρ := by
    have := norm_nonneg (f a)
    by_contra h
    nlinarith
  set K := closedBall a (2 * δ⁻¹ * ‖f a‖)
  have hKρ : K ⊆ closedBall a ρ := closedBall_subset_closedBall <| by
    calc 2 * δ⁻¹ * ‖f a‖ ≤ 2 * δ⁻¹ * (δ * ρ / 2) := by gcongr
      _ = ρ := by field_simp
  -- For `0 < s < 1`, the map `f` takes the value `s • f a` at a point of `K`.
  have happrox (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : ∃ x ∈ K, ‖f x‖ ≤ s * ‖f a‖ := by
    have ht : 0 ≤ 1 - s := by linarith [hs.2]
    have hsub : closedBall a ((1 - s) * ρ) ⊆ closedBall a ρ :=
      closedBall_subset_closedBall (by nlinarith [hs.1])
    have hfs : f a - s • f a = (1 - s) • f a := by rw [sub_smul, one_smul]
    obtain ⟨x, hx, hx0, -⟩ := exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le
      (f := fun x ↦ f x - s • f a) (ρ := (1 - s) * ρ) hc hδ (by simpa [fderiv_sub_const])
      (by simpa [fderiv_sub_const]) (fun x hx ↦ (hf x (hsub hx)).sub_const _)
      (fun x hx ↦ by simpa [fderiv_sub_const] using hf' x (hsub hx))
      (by
        rw [hfs, norm_smul, Real.norm_of_nonneg ht]
        calc (1 - s) * ‖f a‖ ≤ (1 - s) * (δ * ρ / 2) := by gcongr
          _ = δ * ((1 - s) * ρ) / 2 := by ring)
      (by nlinarith [hs.1, mul_le_mul_of_nonneg_left hcρ ht])
    refine ⟨x, closedBall_subset_closedBall ?_ hx, ?_⟩
    · rw [hfs, norm_smul, Real.norm_of_nonneg ht]
      have : 0 ≤ 2 * δ⁻¹ * ‖f a‖ := by positivity
      nlinarith [hs.1]
    · rw [sub_eq_zero.1 hx0, norm_smul, Real.norm_of_nonneg hs.1.le]
  -- A point of `K` where `‖f‖` is least is a zero.
  obtain ⟨x, hxK, hmin⟩ := (isCompact_closedBall a _).exists_isMinOn
    ⟨a, mem_closedBall_self (by positivity)⟩
    (fun x hx ↦ (hf x (hKρ hx)).continuousAt.continuousWithinAt.norm)
  have hx0 : ‖f x‖ ≤ 0 := by
    have hlim : Tendsto (fun s : ℝ ↦ s * ‖f a‖) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const ‖f a‖
    refine ge_of_tendsto hlim (eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun s hs ↦ ?_)
    obtain ⟨y, hyK, hy⟩ := happrox s hs
    exact (hmin hyK).trans hy
  have hfx : f x = 0 := norm_le_zero_iff.1 hx0
  exact ⟨x, hxK, hfx, fun y hy hfy ↦ eq_of_apply_eq_zero_of_norm_fderiv_sub_le hc hδ hsurj hbelow
    hf hf' hfa hcρ hy (hKρ hxK) hfy hfx⟩

/-- Let `E` be proper (for instance finite-dimensional) and `f : E → F` differentiable at every
point of `closedBall a ρ`, with `‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If `Df(a)` is onto with
`δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`, where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has
a unique zero in `closedBall a ρ`. -/
theorem existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_mul_le [ProperSpace E]
    {f : E → F} {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hsurj : Surjective (fderiv ℝ f a)) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) :
    ∃! x ∈ closedBall a ρ, f x = 0 := by
  obtain ⟨x, hx, hx0, huniq⟩ :=
    exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_mul_le hc hδ hsurj hbelow hf hf' hfa hcρ
  refine ⟨x, ⟨closedBall_subset_closedBall ?_ hx, hx0⟩, fun y hy ↦ huniq y hy.1 hy.2⟩
  rw [mul_comm 2, mul_assoc, inv_mul_le_iff₀ hδ]
  linarith

/-- Let `E` and `F` be finite-dimensional of the same dimension and `f : E → F` differentiable at
every point of `closedBall a ρ`, with `‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If
`δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`, where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has a
zero `x` with `‖x - a‖ ≤ 2 δ⁻¹ ‖f a‖`, and every zero of `f` in `closedBall a ρ` is `x`. -/
theorem exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq_of_mul_le
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hEF : finrank ℝ E = finrank ℝ F) {f : E → F}
    {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) :
    ∃ x ∈ closedBall a (2 * δ⁻¹ * ‖f a‖), f x = 0 ∧ ∀ y ∈ closedBall a ρ, f y = 0 → y = x := by
  -- In equal finite dimension, the injective map `Df(a)` is onto.
  have hsurj : Surjective (fderiv ℝ f a) := by
    simpa only [ContinuousLinearMap.coe_coe] using
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEF).1
        (LinearMap.ker_eq_bot.1 (ContinuousLinearMap.ker_eq_bot_of_forall_mul_norm_le hδ hbelow))
  exact exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_mul_le hc hδ hsurj hbelow hf hf'
    hfa hcρ

/-- Let `E` and `F` be finite-dimensional of the same dimension and `f : E → F` differentiable at
every point of `closedBall a ρ`, with `‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If
`δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`, where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has a
unique zero in `closedBall a ρ`. -/
theorem existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq_of_mul_le
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hEF : finrank ℝ E = finrank ℝ F) {f : E → F}
    {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) :
    ∃! x ∈ closedBall a ρ, f x = 0 := by
  obtain ⟨x, hx, hx0, huniq⟩ :=
    exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq_of_mul_le hEF hc hδ hbelow
      hf hf' hfa hcρ
  refine ⟨x, ⟨closedBall_subset_closedBall ?_ hx, hx0⟩, fun y hy ↦ huniq y hy.1 hy.2⟩
  rw [mul_comm 2, mul_assoc, inv_mul_le_iff₀ hδ]
  linarith

end
