/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import SymplecticGeometry.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.QuadraticCorrection
import TauCeti.Analysis.Normed.Operator.Basic

/-!
# A unique zero in a ball

Let `f : E → F` be a map between real normed spaces, `E` complete, differentiable at every point
of the closed ball `closedBall a ρ`, and suppose that its derivative there stays close to the
derivative at the centre, `‖Df(x) - Df(a)‖ ≤ c ‖x - a‖`. Suppose that `Df(a)` is onto and
bounded below, `δ ‖v‖ ≤ ‖Df(a) v‖`. If `‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has exactly one
zero in `closedBall a ρ`, and that zero lies within `2 δ⁻¹ ‖f a‖` of `a`.

This is Giroux's Lemma 16 [Giroux2017, Section B], boundary case `c ρ = δ` included; that case
is Kantorovich's critical case `h = 1 / 2`, in which the Newton map `x ↦ x - Df(a)⁻¹ (f x)` is
only non-expanding near the boundary sphere. Mathlib's `ApproximatesLinearOn` API, which
approximates `f` by `Df(a)` with the uniform constant `c ρ` on the whole ball, only covers
`2 c ρ ≤ δ` (Tau Ceti's `ApproximatesLinearOn.exists_eq_zero_of_two_mul_norm_le`); the bound
`c ‖x - a‖`, which vanishes at the centre, gives the full range `c ρ ≤ δ`.

## Main results

* `exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le`: the statement above, with the zero in
  `closedBall a (2 δ⁻¹ ‖f a‖)` and unique in `closedBall a ρ`.
* `existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le`: its consequence
  `∃! x ∈ closedBall a ρ, f x = 0`.
* `exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq` and
  `existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq`: the same, for `E`
  and `F` finite-dimensional of the same dimension, where `Df(a)` is onto as soon as it is
  bounded below.
* `eq_of_apply_eq_zero_of_norm_fderiv_sub_le`: the uniqueness alone, without completeness.

## Implementation notes

The inverse of `Df(a)` has norm at most `δ⁻¹` (Tau Ceti's
`ContinuousLinearMap.isInvertible_of_surjective_of_forall_norm_le` and
`ContinuousLinearMap.norm_inverse_apply_le_of_forall_norm_le`). Tau Ceti's remainder estimate
`TauCeti.norm_sub_sub_sub_le_of_norm_hasFDerivWithin_sub_le`, applied to `x ↦ f (a + x)`, shows
that the Newton map `G x = x - Df(a)⁻¹ (f x)` satisfies
`2 ρ ‖G x - G y‖ ≤ (‖x - a‖ + ‖y - a‖) ‖x - y‖` on the ball, and `2 ‖G a - a‖ ≤ 2 δ⁻¹ ‖f a‖ ≤ ρ`.
The zeros of `f` are the fixed points of `G`, so
`SymplecticGeometry.exists_isFixedPt_mem_closedBall_of_two_mul_mul_dist_le` and
`Function.IsFixedPt.eq_of_two_mul_mul_dist_le` give existence and uniqueness. Those follow the
classical majorant and uniqueness arguments for Kantorovich's theorem [Ortega–Rheinboldt,
Chapter 12; Gragg–Tapia 1974].

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017]
* J. M. Ortega, W. C. Rheinboldt, *Iterative Solution of Nonlinear Equations in Several
  Variables*, Academic Press, 1970, Chapter 12.
* W. B. Gragg, R. A. Tapia, *Optimal error bounds for the Newton–Kantorovich theorem*,
  SIAM J. Numer. Anal. 11 (1974), 10–13.
-/

public section

namespace SymplecticGeometry

open Metric Set Function Module
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The setup of the theorems below: the Newton map `G x = x - Df(a)⁻¹ (f x)` satisfies the
hypotheses of `Function.IsFixedPt.eq_of_two_mul_mul_dist_le` and
`SymplecticGeometry.exists_isFixedPt_mem_closedBall_of_two_mul_mul_dist_le` on
`closedBall a ρ`, with `2 d(G a, a) ≤ 2 δ⁻¹ ‖f a‖ ≤ ρ`, and its fixed points are the zeros of
`f`. -/
private lemma exists_newton_map {f : E → F} {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hsurj : Surjective (fderiv ℝ f a)) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) :
    ∃ G : E → E, (∀ x ∈ closedBall a ρ, ∀ y ∈ closedBall a ρ,
      2 * ρ * dist (G x) (G y) ≤ (dist x a + dist y a) * dist x y) ∧
      2 * dist (G a) a ≤ 2 * δ⁻¹ * ‖f a‖ ∧ 2 * δ⁻¹ * ‖f a‖ ≤ ρ ∧
      ∀ x, IsFixedPt G x ↔ f x = 0 := by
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
  have hQA (w : E) : Q (A w) = w := hA.inverse_apply_self w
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
  have h2 : 2 * δ⁻¹ * ‖f a‖ ≤ ρ := by
    calc 2 * δ⁻¹ * ‖f a‖ ≤ 2 * δ⁻¹ * (δ * ρ / 2) := by gcongr
      _ = ρ := by field_simp
  refine ⟨fun x ↦ x - Q (f x), fun x hx y hy ↦ ?_, ?_, h2, fun x ↦ ?_⟩
  · have hu : x - a ∈ closedBall (0 : E) ρ := by simpa [dist_eq_norm] using hx
    have hv : y - a ∈ closedBall (0 : E) ρ := by simpa [dist_eq_norm] using hy
    have h := hN _ hu _ hv
    simp only [g, g', add_sub_cancel, add_zero, sub_sub_sub_cancel_right] at h
    have hG : x - Q (f x) - (y - Q (f y)) =
        -Q ((f x - f a - A (x - a)) - (f y - f a - A (y - a))) := by
      simp only [map_sub, hQA]
      abel
    rw [dist_eq_norm, hG, norm_neg, dist_eq_norm, dist_eq_norm, dist_eq_norm]
    have hρ : 0 ≤ 2 * ρ := by linarith [norm_nonneg (x - a), mem_closedBall_iff_norm.1 hx]
    calc 2 * ρ * ‖Q _‖ ≤ 2 * ρ * (δ⁻¹ * (L / 2 * (‖x - a‖ + ‖y - a‖) * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left ((hQ _).trans (mul_le_mul_of_nonneg_left h
            (by positivity))) hρ
      _ = δ⁻¹ * (c * ρ) * ((‖x - a‖ + ‖y - a‖) * ‖x - y‖) := by rw [hL]; ring
      _ ≤ δ⁻¹ * δ * ((‖x - a‖ + ‖y - a‖) * ‖x - y‖) := by gcongr
      _ = (‖x - a‖ + ‖y - a‖) * ‖x - y‖ := by rw [inv_mul_cancel₀ hδ.ne', one_mul]
  · rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, mul_assoc]
    gcongr
    exact hQ _
  · rw [IsFixedPt, sub_eq_self]
    exact ⟨fun h ↦ by rw [← hA.self_apply_inverse (f x), h, map_zero], fun h ↦ by rw [h, map_zero]⟩

/-- Let `f : E → F` be differentiable at every point of `closedBall a ρ`, with
`‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If `Df(a)` is onto with `δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`,
where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has at most one zero in
`closedBall a ρ`. -/
theorem eq_of_apply_eq_zero_of_norm_fderiv_sub_le {f : E → F} {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c)
    (hδ : 0 < δ) (hsurj : Surjective (fderiv ℝ f a)) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) {x y : E} (hx : x ∈ closedBall a ρ)
    (hy : y ∈ closedBall a ρ) (hfx : f x = 0) (hfy : f y = 0) : x = y := by
  obtain ⟨G, hG, hGa, h2, hfix⟩ := exists_newton_map hc hδ hsurj hbelow hf hf' hfa hcρ
  exact ((hfix x).2 hfx).eq_of_two_mul_mul_dist_le ((hfix y).2 hfy) hG (hGa.trans h2) hx hy

/-- Let `E` be complete and `f : E → F` differentiable at every point of `closedBall a ρ`, with
`‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If `Df(a)` is onto with `δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`,
where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has a zero `x` with
`‖x - a‖ ≤ 2 δ⁻¹ ‖f a‖`, and every zero of `f` in `closedBall a ρ` is `x`. -/
theorem exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le [CompleteSpace E] {f : E → F}
    {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hsurj : Surjective (fderiv ℝ f a))
    (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) :
    ∃ x ∈ closedBall a (2 * δ⁻¹ * ‖f a‖), f x = 0 ∧ ∀ y ∈ closedBall a ρ, f y = 0 → y = x := by
  obtain ⟨G, hG, hGa, h2, hfix⟩ := exists_newton_map hc hδ hsurj hbelow hf hf' hfa hcρ
  obtain ⟨x, hx, hGx⟩ :=
    exists_isFixedPt_mem_closedBall_of_two_mul_mul_dist_le hG (hGa.trans h2)
  refine ⟨x, closedBall_subset_closedBall hGa hx, (hfix x).1 hGx, fun y hy hfy ↦ ?_⟩
  exact ((hfix y).2 hfy).eq_of_two_mul_mul_dist_le hGx hG (hGa.trans h2) hy
    (closedBall_subset_closedBall (hGa.trans h2) hx)

/-- Let `E` be complete and `f : E → F` differentiable at every point of `closedBall a ρ`, with
`‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If `Df(a)` is onto with `δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`,
where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has a unique zero in
`closedBall a ρ`. -/
theorem existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le [CompleteSpace E] {f : E → F}
    {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hsurj : Surjective (fderiv ℝ f a))
    (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) :
    ∃! x ∈ closedBall a ρ, f x = 0 := by
  obtain ⟨x, hx, hx0, huniq⟩ :=
    exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le hc hδ hsurj hbelow hf hf' hfa hcρ
  refine ⟨x, ⟨closedBall_subset_closedBall ?_ hx, hx0⟩, fun y hy ↦ huniq y hy.1 hy.2⟩
  rw [mul_comm 2, mul_assoc, inv_mul_le_iff₀ hδ]
  linarith

/-- Let `E` and `F` be finite-dimensional of the same dimension and `f : E → F` differentiable at
every point of `closedBall a ρ`, with `‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there. If
`δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`, where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has a
zero `x` with `‖x - a‖ ≤ 2 δ⁻¹ ‖f a‖`, and every zero of `f` in `closedBall a ρ` is `x`.

The hypothesis that `F` is finite-dimensional cannot be dropped: for `E = 0` the ball is `{a}`,
and `f a` need not vanish when `F` is infinite-dimensional, although `finrank ℝ F = 0` then. -/
theorem exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hEF : finrank ℝ E = finrank ℝ F) {f : E → F}
    {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) :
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
`δ ‖v‖ ≤ ‖Df(a) v‖` for all `v`, where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has a
unique zero in `closedBall a ρ`.

The hypothesis that `F` is finite-dimensional cannot be dropped: for `E = 0` the ball is `{a}`,
and `f a` need not vanish when `F` is infinite-dimensional, although `finrank ℝ F = 0` then. -/
theorem existsUnique_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hEF : finrank ℝ E = finrank ℝ F) {f : E → F}
    {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖)
    (hf : ∀ x ∈ closedBall a ρ, DifferentiableAt ℝ f x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) :
    ∃! x ∈ closedBall a ρ, f x = 0 := by
  obtain ⟨x, hx, hx0, huniq⟩ := exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq
    hEF hc hδ hbelow hf hf' hfa hcρ
  refine ⟨x, ⟨closedBall_subset_closedBall ?_ hx, hx0⟩, fun y hy ↦ huniq y hy.1 hy.2⟩
  rw [mul_comm 2, mul_assoc, inv_mul_le_iff₀ hδ]
  linarith

end SymplecticGeometry

end
