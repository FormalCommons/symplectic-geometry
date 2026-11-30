/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import SymplecticGeometry.Analysis.Calculus.MeanValue
import SymplecticGeometry.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.QuadraticCorrection
import TauCeti.Analysis.Calculus.TangentCone.Basic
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
* `exists_pos_forall_exists_mem_closedBall_eq_zero_of_finrank_eq`: in the same setting, a
  radius `r` that depends only on `c`, `δ` and the radius of the ball where the bounds hold, and
  serves every such `f` at once; this is the form a family of maps with uniform bounds uses.
* `exists_pos_forall_exists_mem_closedBall_of_eq_zero_iff_of_finrank_eq`: the same, read
  through a predicate that agrees with the vanishing of `f` on the ball of radius `r`.
* `eq_of_apply_eq_zero_of_norm_fderiv_sub_le`: the uniqueness alone, without completeness.
* `SymplecticGeometry.exists_mem_closedBall_eq_zero_of_hasFDerivWithinAt`,
  `SymplecticGeometry.existsUnique_mem_closedBall_eq_zero_of_hasFDerivWithinAt` and their
  `_of_finrank_eq` forms: the four statements above for a derivative `f'` of `f` within the
  ball, which need not be the derivative of `f` on its boundary sphere.
* `SymplecticGeometry.existsUnique_mem_closedBall_eq_zero_of_exists`: the step from each
  `exists_` statement of the file to its `existsUnique_` form.
* `SymplecticGeometry.exists_mem_closedBall_eq_zero_of_norm_iteratedFDerivWithin_two_le` and
  `SymplecticGeometry.existsUnique_mem_closedBall_eq_zero_of_norm_iteratedFDerivWithin_two_le`:
  Giroux's form, for `f` of class `C²` on the closed unit ball with `‖D²f‖ ≤ c` there and
  `ρ ≤ 1`; by `Convex.norm_fderivWithin_sub_le_of_norm_iteratedFDerivWithin_two_le`, the bound
  on `D²f` gives the bound on `Df(x) - Df(0)`.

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

/-- The setup of the theorems below: if `f'` is a derivative of `f` within `closedBall a ρ`, the
Newton map `G x = x - f'(a)⁻¹ (f x)` satisfies the hypotheses of
`Function.IsFixedPt.eq_of_two_mul_mul_dist_le` and
`SymplecticGeometry.exists_isFixedPt_mem_closedBall_of_two_mul_mul_dist_le` on
`closedBall a ρ`, with `2 d(G a, a) ≤ 2 δ⁻¹ ‖f a‖ ≤ ρ`, and its fixed points are the zeros of
`f`. -/
private lemma exists_newton_map {f : E → F} {f' : E → E →L[ℝ] F} {a : E} {ρ c δ : ℝ}
    (hc : 0 ≤ c) (hδ : 0 < δ) (hsurj : Surjective (f' a)) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖f' a v‖)
    (hf : ∀ x ∈ closedBall a ρ, HasFDerivWithinAt f (f' x) (closedBall a ρ) x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖f' x - f' a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) :
    ∃ G : E → E, (∀ x ∈ closedBall a ρ, ∀ y ∈ closedBall a ρ,
      2 * ρ * dist (G x) (G y) ≤ (dist x a + dist y a) * dist x y) ∧
      2 * dist (G a) a ≤ 2 * δ⁻¹ * ‖f a‖ ∧ 2 * δ⁻¹ * ‖f a‖ ≤ ρ ∧
      ∀ x, IsFixedPt G x ↔ f x = 0 := by
  set A := f' a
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
  set g' : E → E →L[ℝ] F := fun w ↦ f' (a + w)
  have hball (x : E) (hx : x ∈ closedBall (0 : E) ρ) : a + x ∈ closedBall a ρ := by
    simpa [dist_eq_norm] using hx
  have hg (w : E) (hw : w ∈ closedBall (0 : E) ρ) :
      HasFDerivWithinAt g (g' w) (closedBall 0 ρ) w := by
    simpa [g, g', Function.comp_def] using (hf _ (hball w hw)).comp w
      ((hasFDerivAt_id w).const_add a).hasFDerivWithinAt (fun x hx ↦ hball x hx)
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
  obtain ⟨G, hG, hGa, h2, hfix⟩ := exists_newton_map (f' := fderiv ℝ f) hc hδ hsurj hbelow
    (fun x hx ↦ (hf x hx).hasFDerivAt.hasFDerivWithinAt) hf' hfa hcρ
  exact ((hfix x).2 hfx).eq_of_two_mul_mul_dist_le ((hfix y).2 hfy) hG (hGa.trans h2) hx hy

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- If `‖f a‖ ≤ δ ρ / 2` with `δ > 0`, and `f` has a zero `x` with `‖x - a‖ ≤ 2 δ⁻¹ ‖f a‖` such
that every zero of `f` in `closedBall a ρ` is `x`, then `f` has a unique zero in
`closedBall a ρ`. This turns each `exists_` theorem of this file into its `existsUnique_` form. -/
theorem existsUnique_mem_closedBall_eq_zero_of_exists {f : E → F} {a : E} {ρ δ : ℝ} (hδ : 0 < δ)
    (hfa : ‖f a‖ ≤ δ * ρ / 2)
    (h : ∃ x ∈ closedBall a (2 * δ⁻¹ * ‖f a‖), f x = 0 ∧ ∀ y ∈ closedBall a ρ, f y = 0 → y = x) :
    ∃! x ∈ closedBall a ρ, f x = 0 := by
  obtain ⟨x, hx, hx0, huniq⟩ := h
  refine ⟨x, ⟨closedBall_subset_closedBall ?_ hx, hx0⟩, fun y hy ↦ huniq y hy.1 hy.2⟩
  rw [mul_comm 2, mul_assoc, inv_mul_le_iff₀ hδ]
  linarith

/-- Let `E` be complete and let `f' x` be a derivative of `f : E → F` within `closedBall a ρ` at
each point `x` of that ball, with `‖f' x - f' a‖ ≤ c ‖x - a‖` there. If `f' a` is onto with
`δ ‖v‖ ≤ ‖f' a v‖` for all `v`, where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has a
zero `x` with `‖x - a‖ ≤ 2 δ⁻¹ ‖f a‖`, and every zero of `f` in `closedBall a ρ` is `x`. -/
theorem exists_mem_closedBall_eq_zero_of_hasFDerivWithinAt [CompleteSpace E] {f : E → F}
    {f' : E → E →L[ℝ] F} {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hsurj : Surjective (f' a)) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖f' a v‖)
    (hf : ∀ x ∈ closedBall a ρ, HasFDerivWithinAt f (f' x) (closedBall a ρ) x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖f' x - f' a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) :
    ∃ x ∈ closedBall a (2 * δ⁻¹ * ‖f a‖), f x = 0 ∧ ∀ y ∈ closedBall a ρ, f y = 0 → y = x := by
  obtain ⟨G, hG, hGa, h2, hfix⟩ := exists_newton_map hc hδ hsurj hbelow hf hf' hfa hcρ
  obtain ⟨x, hx, hGx⟩ := exists_isFixedPt_mem_closedBall_of_two_mul_mul_dist_le hG (hGa.trans h2)
  refine ⟨x, closedBall_subset_closedBall hGa hx, (hfix x).1 hGx, fun y hy hfy ↦ ?_⟩
  exact ((hfix y).2 hfy).eq_of_two_mul_mul_dist_le hGx hG (hGa.trans h2) hy
    (closedBall_subset_closedBall (hGa.trans h2) hx)

/-- Let `E` be complete and let `f' x` be a derivative of `f : E → F` within `closedBall a ρ` at
each point `x` of that ball, with `‖f' x - f' a‖ ≤ c ‖x - a‖` there. If `f' a` is onto with
`δ ‖v‖ ≤ ‖f' a v‖` for all `v`, where `δ > 0`, and `‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has a
unique zero in `closedBall a ρ`. -/
theorem existsUnique_mem_closedBall_eq_zero_of_hasFDerivWithinAt [CompleteSpace E] {f : E → F}
    {f' : E → E →L[ℝ] F} {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hsurj : Surjective (f' a)) (hbelow : ∀ v, δ * ‖v‖ ≤ ‖f' a v‖)
    (hf : ∀ x ∈ closedBall a ρ, HasFDerivWithinAt f (f' x) (closedBall a ρ) x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖f' x - f' a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) :
    ∃! x ∈ closedBall a ρ, f x = 0 :=
  existsUnique_mem_closedBall_eq_zero_of_exists hδ hfa
    (exists_mem_closedBall_eq_zero_of_hasFDerivWithinAt hc hδ hsurj hbelow hf hf' hfa hcρ)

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
    ∃ x ∈ closedBall a (2 * δ⁻¹ * ‖f a‖), f x = 0 ∧ ∀ y ∈ closedBall a ρ, f y = 0 → y = x :=
  exists_mem_closedBall_eq_zero_of_hasFDerivWithinAt (f' := fderiv ℝ f) hc hδ
    hsurj hbelow (fun x hx ↦ (hf x hx).hasFDerivAt.hasFDerivWithinAt) hf' hfa hcρ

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
    ∃! x ∈ closedBall a ρ, f x = 0 :=
  existsUnique_mem_closedBall_eq_zero_of_hasFDerivWithinAt (f' := fderiv ℝ f)
    hc hδ hsurj hbelow (fun x hx ↦ (hf x hx).hasFDerivAt.hasFDerivWithinAt) hf' hfa hcρ

/-- Let `E` and `F` be finite-dimensional of the same dimension, and let `f' x` be a derivative
of `f : E → F` within `closedBall a ρ` at each point `x` of that ball, with
`‖f' x - f' a‖ ≤ c ‖x - a‖` there. If `δ ‖v‖ ≤ ‖f' a v‖` for all `v`, where `δ > 0`, and
`‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has a zero `x` with `‖x - a‖ ≤ 2 δ⁻¹ ‖f a‖`, and every
zero of `f` in `closedBall a ρ` is `x`. -/
theorem exists_mem_closedBall_eq_zero_of_hasFDerivWithinAt_of_finrank_eq
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hEF : finrank ℝ E = finrank ℝ F) {f : E → F}
    {f' : E → E →L[ℝ] F} {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hbelow : ∀ v, δ * ‖v‖ ≤ ‖f' a v‖)
    (hf : ∀ x ∈ closedBall a ρ, HasFDerivWithinAt f (f' x) (closedBall a ρ) x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖f' x - f' a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) :
    ∃ x ∈ closedBall a (2 * δ⁻¹ * ‖f a‖), f x = 0 ∧ ∀ y ∈ closedBall a ρ, f y = 0 → y = x := by
  have := FiniteDimensional.completeSpace ℝ E
  -- In equal finite dimension, the injective map `f' a` is onto.
  have hsurj : Surjective (f' a) := by
    simpa only [ContinuousLinearMap.coe_coe] using
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEF).1
        (LinearMap.ker_eq_bot.1 (ContinuousLinearMap.ker_eq_bot_of_forall_mul_norm_le hδ hbelow))
  exact exists_mem_closedBall_eq_zero_of_hasFDerivWithinAt hc hδ hsurj hbelow hf hf' hfa hcρ

/-- Let `E` and `F` be finite-dimensional of the same dimension, and let `f' x` be a derivative
of `f : E → F` within `closedBall a ρ` at each point `x` of that ball, with
`‖f' x - f' a‖ ≤ c ‖x - a‖` there. If `δ ‖v‖ ≤ ‖f' a v‖` for all `v`, where `δ > 0`, and
`‖f a‖ ≤ δ ρ / 2` and `c ρ ≤ δ`, then `f` has a unique zero in `closedBall a ρ`. -/
theorem existsUnique_mem_closedBall_eq_zero_of_hasFDerivWithinAt_of_finrank_eq
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hEF : finrank ℝ E = finrank ℝ F) {f : E → F}
    {f' : E → E →L[ℝ] F} {a : E} {ρ c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hbelow : ∀ v, δ * ‖v‖ ≤ ‖f' a v‖)
    (hf : ∀ x ∈ closedBall a ρ, HasFDerivWithinAt f (f' x) (closedBall a ρ) x)
    (hf' : ∀ x ∈ closedBall a ρ, ‖f' x - f' a‖ ≤ c * ‖x - a‖)
    (hfa : ‖f a‖ ≤ δ * ρ / 2) (hcρ : c * ρ ≤ δ) :
    ∃! x ∈ closedBall a ρ, f x = 0 :=
  existsUnique_mem_closedBall_eq_zero_of_exists hδ hfa
    (exists_mem_closedBall_eq_zero_of_hasFDerivWithinAt_of_finrank_eq hEF hc hδ hbelow hf hf' hfa
      hcρ)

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
    ∃ x ∈ closedBall a (2 * δ⁻¹ * ‖f a‖), f x = 0 ∧ ∀ y ∈ closedBall a ρ, f y = 0 → y = x :=
  exists_mem_closedBall_eq_zero_of_hasFDerivWithinAt_of_finrank_eq
    (f' := fderiv ℝ f) hEF hc hδ hbelow (fun x hx ↦ (hf x hx).hasFDerivAt.hasFDerivWithinAt) hf'
    hfa hcρ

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
    ∃! x ∈ closedBall a ρ, f x = 0 :=
  existsUnique_mem_closedBall_eq_zero_of_hasFDerivWithinAt_of_finrank_eq
    (f' := fderiv ℝ f) hEF hc hδ hbelow (fun x hx ↦ (hf x hx).hasFDerivAt.hasFDerivWithinAt) hf'
    hfa hcρ

/-- **A radius of uniqueness that depends only on the constants.** Let `E` and `F` be
finite-dimensional of the same dimension, and let `R > 0`, `c ≥ 0` and `δ > 0`. There is a
radius `0 < r ≤ R` such that every `f : E → F` that is differentiable at every point of
`closedBall a R`, with `‖Df(x) - Df(a)‖ ≤ c ‖x - a‖` there, `δ ‖v‖ ≤ ‖Df(a) v‖` for all `v` and
`‖f a‖ ≤ δ r / 2`, has a zero `x` with `‖x - a‖ ≤ 2 δ⁻¹ ‖f a‖`, and every zero of `f` in
`closedBall a r` is `x`. -/
theorem exists_pos_forall_exists_mem_closedBall_eq_zero_of_finrank_eq
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hEF : finrank ℝ E = finrank ℝ F)
    {R c δ : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ r > 0, r ≤ R ∧ ∀ (f : E → F) (a : E), (∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖) →
      (∀ x ∈ closedBall a R, DifferentiableAt ℝ f x) →
      (∀ x ∈ closedBall a R, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖) →
      ‖f a‖ ≤ δ * r / 2 →
      ∃ x ∈ closedBall a (2 * δ⁻¹ * ‖f a‖), f x = 0 ∧
        ∀ y ∈ closedBall a r, f y = 0 → y = x := by
  set r := min R (δ / (c + 1))
  have hr : 0 < r := lt_min hR (by positivity)
  have hcr : c * r ≤ δ :=
    calc c * r ≤ (c + 1) * (δ / (c + 1)) :=
          mul_le_mul (by linarith) (min_le_right _ _) hr.le (by positivity)
      _ = δ := by field_simp
  refine ⟨r, hr, min_le_left _ _, fun f a hbelow hf hf' hfa ↦ ?_⟩
  have hrR : closedBall a r ⊆ closedBall a R := closedBall_subset_closedBall (min_le_left _ _)
  exact exists_mem_closedBall_eq_zero_of_norm_fderiv_sub_le_of_finrank_eq hEF hc hδ hbelow
    (fun x hx ↦ hf x (hrR hx)) (fun x hx ↦ hf' x (hrR hx)) hfa hcr

/-- `exists_pos_forall_exists_mem_closedBall_eq_zero_of_finrank_eq`, read through a predicate
`p`, such as the vanishing of a section at the point that `x` stands for in a chart. With `R`,
`c` and `δ` as there, there is `0 < r ≤ R` such that every `f` with the same bounds and
`‖f a‖ ≤ δ r / 2`, and every `p` that agrees with `f x = 0` on `closedBall a r`, give a point
`x` with `‖x - a‖ ≤ 2 δ⁻¹ ‖f a‖` where `p` holds, and every point of `closedBall a r` where `p`
holds is `x`. -/
theorem exists_pos_forall_exists_mem_closedBall_of_eq_zero_iff_of_finrank_eq
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hEF : finrank ℝ E = finrank ℝ F)
    {R c δ : ℝ} (hR : 0 < R) (hc : 0 ≤ c) (hδ : 0 < δ) :
    ∃ r > 0, r ≤ R ∧ ∀ (f : E → F) (a : E) (p : E → Prop),
      (∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f a v‖) →
      (∀ x ∈ closedBall a R, DifferentiableAt ℝ f x) →
      (∀ x ∈ closedBall a R, ‖fderiv ℝ f x - fderiv ℝ f a‖ ≤ c * ‖x - a‖) →
      ‖f a‖ ≤ δ * r / 2 → (∀ x ∈ closedBall a r, f x = 0 ↔ p x) →
      ∃ x ∈ closedBall a (2 * δ⁻¹ * ‖f a‖), p x ∧ ∀ y ∈ closedBall a r, p y → y = x := by
  obtain ⟨r, hr, hrR, hball⟩ :=
    exists_pos_forall_exists_mem_closedBall_eq_zero_of_finrank_eq hEF hR hc hδ
  refine ⟨r, hr, hrR, fun f a p hbelow hf hf' hfa hp ↦ ?_⟩
  obtain ⟨x, hx, hx0, huniq⟩ := hball f a hbelow hf hf' hfa
  -- The zero `x` lies in `closedBall a r`, where `p` is the vanishing of `f`.
  obtain ⟨x', ⟨hx'r, hx'0⟩, -⟩ :=
    existsUnique_mem_closedBall_eq_zero_of_exists hδ hfa ⟨x, hx, hx0, huniq⟩
  have hxr : x ∈ closedBall a r := huniq x' hx'r hx'0 ▸ hx'r
  exact ⟨x, hx, (hp x hxr).1 hx0, fun y hy hpy ↦ huniq y hy ((hp y hy).2 hpy)⟩

/-- Let `E` and `F` be finite-dimensional of the same dimension, and let `f : E → F` be `C²` on
the closed unit ball `B = closedBall 0 1`, with second derivative within `B` bounded by `c` on
`B`. If `δ ‖v‖ ≤ ‖Df(0) v‖` for all `v`, where `δ > 0`, and `‖f 0‖ ≤ δ ρ / 2` with `ρ ≤ 1` and
`c ρ ≤ δ`, then `f` has a zero `x` with `‖x‖ ≤ 2 δ⁻¹ ‖f 0‖`, and every zero of `f` in
`closedBall 0 ρ` is `x`. -/
theorem exists_mem_closedBall_eq_zero_of_norm_iteratedFDerivWithin_two_le
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hEF : finrank ℝ E = finrank ℝ F) {f : E → F}
    {ρ c δ : ℝ} (hδ : 0 < δ) (hf : ContDiffOn ℝ 2 f (closedBall 0 1))
    (hf₂ : ∀ x ∈ closedBall (0 : E) 1, ‖iteratedFDerivWithin ℝ 2 f (closedBall 0 1) x‖ ≤ c)
    (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f 0 v‖) (hf0 : ‖f 0‖ ≤ δ * ρ / 2) (hρ : ρ ≤ 1)
    (hcρ : c * ρ ≤ δ) :
    ∃ x ∈ closedBall 0 (2 * δ⁻¹ * ‖f 0‖), f x = 0 ∧ ∀ y ∈ closedBall 0 ρ, f y = 0 → y = x := by
  set B : Set E := closedBall 0 1
  have hBc : Convex ℝ B := convex_closedBall 0 1
  have hB : UniqueDiffOn ℝ B := TauCeti.uniqueDiffOn_closedBall 0 zero_lt_one
  have h0B : (0 : E) ∈ B := mem_closedBall_self zero_le_one
  have hc : 0 ≤ c := (norm_nonneg _).trans (hf₂ 0 h0B)
  have hρB : closedBall (0 : E) ρ ⊆ B := closedBall_subset_closedBall hρ
  -- At the centre, the derivative within `B` is the derivative.
  have h0 : fderivWithin ℝ f B 0 = fderiv ℝ f 0 :=
    fderivWithin_of_mem_nhds (closedBall_mem_nhds 0 zero_lt_one)
  exact exists_mem_closedBall_eq_zero_of_hasFDerivWithinAt_of_finrank_eq
    (f' := fderivWithin ℝ f B) hEF hc hδ (by simpa [h0] using hbelow)
    (fun x hx ↦ ((hf.differentiableOn two_ne_zero x (hρB hx)).hasFDerivWithinAt).mono hρB)
    (fun x hx ↦ hBc.norm_fderivWithin_sub_le_of_norm_iteratedFDerivWithin_two_le
      hB hf hf₂ h0B (hρB hx))
    hf0 hcρ

/-- Let `E` and `F` be finite-dimensional of the same dimension, and let `f : E → F` be `C²` on
the closed unit ball `B = closedBall 0 1`, with second derivative within `B` bounded by `c` on
`B`. If `δ ‖v‖ ≤ ‖Df(0) v‖` for all `v`, where `δ > 0`, and `‖f 0‖ ≤ δ ρ / 2` with `ρ ≤ 1` and
`c ρ ≤ δ`, then `f` has a unique zero in `closedBall 0 ρ`.

This is Giroux's Lemma 16 [Giroux2017, Section B], with `c ρ ≤ δ` in place of `ρ ≤ δ / c`, which
also covers `c = 0`. The hypothesis `ρ ≤ 1` keeps the ball of radius `ρ` inside `B`, the only
place where `f` is controlled. -/
theorem existsUnique_mem_closedBall_eq_zero_of_norm_iteratedFDerivWithin_two_le
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hEF : finrank ℝ E = finrank ℝ F) {f : E → F}
    {ρ c δ : ℝ} (hδ : 0 < δ) (hf : ContDiffOn ℝ 2 f (closedBall 0 1))
    (hf₂ : ∀ x ∈ closedBall (0 : E) 1, ‖iteratedFDerivWithin ℝ 2 f (closedBall 0 1) x‖ ≤ c)
    (hbelow : ∀ v, δ * ‖v‖ ≤ ‖fderiv ℝ f 0 v‖) (hf0 : ‖f 0‖ ≤ δ * ρ / 2) (hρ : ρ ≤ 1)
    (hcρ : c * ρ ≤ δ) :
    ∃! x ∈ closedBall 0 ρ, f x = 0 :=
  existsUnique_mem_closedBall_eq_zero_of_exists hδ hf0
    (exists_mem_closedBall_eq_zero_of_norm_iteratedFDerivWithin_two_le hEF hδ hf hf₂ hbelow hf0 hρ
      hcρ)

end SymplecticGeometry

end
