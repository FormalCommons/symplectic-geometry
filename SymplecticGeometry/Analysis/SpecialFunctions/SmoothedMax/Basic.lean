/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.SmoothedAbs
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

/-!
# A smoothed maximum of two real numbers

`SymplecticGeometry.smoothedMax δ a b = (a + b + smoothedAbs δ (a - b)) / 2`, with the smoothed
absolute value of `SmoothedMax/SmoothedAbs.lean`, is a smooth function of `(a, b)` that is equal
to `max a b` wherever `δ ≤ |a - b|`, and lies between `max a b` and `max a b + δ / 2`. The
convexity of `smoothedAbs δ` and the bound on its slope are what
`Geometry/Manifold/Complex/JConvex/Smoothing.lean` uses to show that the smoothed maximum of two
strictly plurisubharmonic functions is strictly plurisubharmonic.

## Main declarations

* `SymplecticGeometry.smoothedMax`: the smoothed maximum, with `contDiff_smoothedMax`,
  `hasDerivAt_smoothedMax_left`, `hasDerivAt_smoothedMax_right`, monotonicity in each argument
  (`monotone_smoothedMax_left`, `monotone_smoothedMax_right`, `smoothedMax_le_smoothedMax`), its
  smoothness and monotonicity along smooth or monotone arguments (`ContDiff.smoothedMax`,
  `ContDiffAt.smoothedMax`, `ContDiffWithinAt.smoothedMax`, `ContDiffOn.smoothedMax`,
  `ContinuousOn.smoothedMax`, `Monotone.smoothedMax`), its differentiability along differentiable
  arguments (`DifferentiableAt.smoothedMax`, `Differentiable.smoothedMax`), the Fréchet derivative
  of the smoothed maximum of two functions on a normed space as a weighted average
  (`hasFDerivAt_smoothedMax_weighted`, with the weight in `[0, 1]` by
  `one_add_smoothedSign_div_two_mem_Icc`), which in each direction is at least the smaller of the
  two derivatives (`min_le_fderiv_smoothedMax_apply`, `fderiv_smoothedMax_apply_pos`) and at
  most the larger (`fderiv_smoothedMax_apply_le_max`, `fderiv_smoothedMax_apply_nonpos`), which
  give the signs of the partial derivatives of `smoothedMax δ (a t - s) (g (H (s, t)))` in the
  plane of `(s, t)` (`fderiv_smoothedMax_mul_snd_sub_fst_apply_one_zero_nonpos`,
  `fderiv_smoothedMax_mul_snd_sub_fst_apply_zero_one_pos`), and from which follow the first and
  second derivatives `hasDerivAt_smoothedMax`, `deriv_smoothedMax` and
  `iteratedDeriv_two_smoothedMax` of the smoothed maximum of two functions of one variable (the
  second one nonnegative where theirs are, `iteratedDeriv_two_smoothedMax_nonneg`, and at least
  the smaller of theirs,
  `min_iteratedDeriv_two_le_iteratedDeriv_two_smoothedMax`), the first one also as a weighted
  average (`hasDerivAt_smoothedMax_weighted`, `deriv_smoothedMax_weighted`), the bounds
  `min_deriv_le_deriv_smoothedMax` and `deriv_smoothedMax_le_max`, its positivity where the
  larger argument increases and the other does not decrease (`deriv_smoothedMax_pos_left`,
  `deriv_smoothedMax_pos_right`), `smoothedMax_eq_max`, `smoothedMax_eq_left`,
  `smoothedMax_eq_right`, their versions near a set (`smoothedMax_eventuallyEq_left`,
  `smoothedMax_eventuallyEq_right`) and near a point for arguments continuous there
  (`smoothedMax_eventuallyEq_left_of_continuousAt`,
  `smoothedMax_eventuallyEq_right_of_continuousAt`), near a point within a set for arguments
  continuous there within it (`smoothedMax_eventuallyEq_left_of_continuousWithinAt`,
  `smoothedMax_eventuallyEq_right_of_continuousWithinAt`), on an interval `[a, u)` for arguments
  continuous at `a` within `[a, ∞)` (`exists_eqOn_smoothedMax_right`), its gluing to the second
  argument off a set across whose frontier the second argument dominates
  (`piecewise_smoothedMax_eventuallyEq_right`), the open set on which that gluing is the first
  argument (`exists_isOpen_eqOn_piecewise_smoothedMax_left`), the bound of that gluing below by
  the second argument (`le_piecewise_smoothedMax_right`), the compactness of its sublevel sets
  (`isCompact_piecewise_smoothedMax_le`), `max_le_smoothedMax`,
  `le_smoothedMax_left`, `le_smoothedMax_right`, `smoothedMax_le_max_add`,
  `smoothedMax_le_of_le_sub` and `one_div_smoothedMax_le`.
* `SymplecticGeometry.smoothedMax_eq_mul_smoothedMax_one`: for `δ ≠ 0`, `smoothedMax δ` is
  `smoothedMax 1` rescaled by `δ`. With `monotoneOn_smoothedAbs_width` this gives
  `SymplecticGeometry.monotoneOn_smoothedMax_width`: it grows with the width `δ > 0`. It also
  makes the smoothed maximum smooth in a varying nonzero width
  (`SymplecticGeometry.contDiffAt_smoothedMax`).
* `SymplecticGeometry.smoothedMax_add_add_right`: a common shift of the two arguments shifts the
  smoothed maximum.
* `SymplecticGeometry.abs_smoothedMax_sub_le`, `SymplecticGeometry.abs_deriv_smoothedMax_sub_le`
  and `SymplecticGeometry.abs_iteratedDeriv_two_smoothedMax_sub_le`: the value and the first two
  derivatives of the smoothed maximum of two functions are as close to any target as the farther
  of the two functions is, up to `δ / 2` for the value and `C (f' - g')² / (2 δ)` for the second
  derivative, where `C / δ` bounds the curvature of `smoothedAbs δ`. From above alone, the
  second derivative is at most the larger of the two second derivatives plus the same term
  (`SymplecticGeometry.iteratedDeriv_two_smoothedMax_le`).

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 3, smoothing of maxima.
-/

public section

noncomputable section

open Set Filter Topology

namespace SymplecticGeometry

variable {δ : ℝ}

/-- The **smoothed maximum** `(a + b + smoothedAbs δ (a - b)) / 2` of two real numbers. For
`δ > 0` it is `max a b` wherever `δ ≤ |a - b|` (`smoothedMax_eq_max`), and a smooth function of
`(a, b)` (`contDiff_smoothedMax`). -/
def smoothedMax (δ a b : ℝ) : ℝ :=
  (a + b + smoothedAbs δ (a - b)) / 2

theorem smoothedMax_def (δ a b : ℝ) : smoothedMax δ a b = (a + b + smoothedAbs δ (a - b)) / 2 :=
  (rfl)

/-- The smoothed maximum is a smooth function of its two arguments. -/
theorem contDiff_smoothedMax {n : ℕ∞} (δ : ℝ) :
    ContDiff ℝ n fun p : ℝ × ℝ ↦ smoothedMax δ p.1 p.2 := by
  simp only [smoothedMax_def]
  exact ((contDiff_fst.add contDiff_snd).add
    ((contDiff_smoothedAbs δ).comp (contDiff_fst.sub contDiff_snd))).div_const _

/-- The weight `(1 + smoothedSign δ t) / 2` of the derivative of the smoothed maximum lies in
`[0, 1]`. -/
theorem one_add_smoothedSign_div_two_mem_Icc (δ t : ℝ) :
    (1 + smoothedSign δ t) / 2 ∈ Icc (0 : ℝ) 1 := by
  have hs := abs_le.1 (abs_smoothedSign_le_one δ t)
  constructor <;> linarith

/-- The Fréchet derivative of the smoothed maximum of two functions on a normed space, as a
weighted average: with `w = (1 + smoothedSign δ (f x - g x)) / 2`, which lies in `[0, 1]`
(`one_add_smoothedSign_div_two_mem_Icc`), it is `w • f' + (1 - w) • g'`. -/
theorem hasFDerivAt_smoothedMax_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ smoothedMax δ (f y) (g y))
      (((1 + smoothedSign δ (f x - g x)) / 2) • f' +
        (1 - (1 + smoothedSign δ (f x - g x)) / 2) • g') x := by
  convert ((hf.add hg).add ((hasDerivAt_smoothedAbs δ (f x - g x)).comp_hasFDerivAt x
    (hf.sub hg))).mul_const (1 / 2 : ℝ) using 1
  · funext y; simp only [smoothedMax_def, Pi.add_apply, Pi.sub_apply, Function.comp_apply]; ring
  · ext v; simp; ring

/-- The derivative of the smoothed maximum of two functions: at `x`, it is the convex combination
`(f' + g' + smoothedSign δ (f x - g x) * (f' - g')) / 2` of their derivatives. -/
theorem hasDerivAt_smoothedMax {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x ↦ smoothedMax δ (f x) (g x))
      ((f' + g' + smoothedSign δ (f x - g x) * (f' - g')) / 2) x := by
  convert (hasFDerivAt_smoothedMax_weighted (δ := δ) hf.hasFDerivAt hg.hasFDerivAt).hasDerivAt
    using 1
  simp
  ring

/-- The derivative of the smoothed maximum in its first argument: at `a`, it is
`(1 + smoothedSign δ (a - b)) / 2`. -/
theorem hasDerivAt_smoothedMax_left (δ b a : ℝ) :
    HasDerivAt (fun a ↦ smoothedMax δ a b) ((1 + smoothedSign δ (a - b)) / 2) a := by
  simpa using hasDerivAt_smoothedMax (δ := δ) (hasDerivAt_id a) (hasDerivAt_const a b)

/-- The derivative of the smoothed maximum in its second argument: at `b`, it is
`(1 - smoothedSign δ (a - b)) / 2`. -/
theorem hasDerivAt_smoothedMax_right (δ a b : ℝ) :
    HasDerivAt (fun b ↦ smoothedMax δ a b) ((1 - smoothedSign δ (a - b)) / 2) b := by
  convert hasDerivAt_smoothedMax (δ := δ) (hasDerivAt_const b a) (hasDerivAt_id' b) using 1
  ring

/-- The smoothed maximum is monotone in its first argument, since its partial derivative
`(1 + smoothedSign δ (a - b)) / 2` is nonnegative. -/
theorem monotone_smoothedMax_left (δ b : ℝ) : Monotone fun a ↦ smoothedMax δ a b :=
  monotone_of_hasDerivAt_nonneg (hasDerivAt_smoothedMax_left δ b) fun a ↦ by
    rw [Pi.zero_apply]; linarith [(abs_le.1 (abs_smoothedSign_le_one δ (a - b))).1]

/-- The smoothed maximum is monotone in its second argument, since its partial derivative
`(1 - smoothedSign δ (a - b)) / 2` is nonnegative. -/
theorem monotone_smoothedMax_right (δ a : ℝ) : Monotone fun b ↦ smoothedMax δ a b :=
  monotone_of_hasDerivAt_nonneg (hasDerivAt_smoothedMax_right δ a) fun b ↦ by
    rw [Pi.zero_apply]; linarith [(abs_le.1 (abs_smoothedSign_le_one δ (a - b))).2]

/-- The smoothed maximum is monotone in both arguments together. -/
@[gcongr]
theorem smoothedMax_le_smoothedMax {a a' b b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    smoothedMax δ a b ≤ smoothedMax δ a' b' :=
  (monotone_smoothedMax_left δ b ha).trans (monotone_smoothedMax_right δ a' hb)

/-- The smoothed maximum of two `Cⁿ` functions is `Cⁿ`. -/
theorem _root_.ContDiff.smoothedMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {f g : E → ℝ} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (δ : ℝ) :
    ContDiff ℝ n fun x ↦ smoothedMax δ (f x) (g x) :=
  (contDiff_smoothedMax δ).comp (hf.prodMk hg)

/-- The smoothed maximum of two functions that are `Cⁿ` within `s` at `x` is `Cⁿ` within `s` at
`x`. -/
theorem _root_.ContDiffWithinAt.smoothedMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {f g : E → ℝ} {s : Set E} {x : E} (hf : ContDiffWithinAt ℝ n f s x)
    (hg : ContDiffWithinAt ℝ n g s x) (δ : ℝ) :
    ContDiffWithinAt ℝ n (fun y ↦ smoothedMax δ (f y) (g y)) s x :=
  (contDiff_smoothedMax δ).comp_contDiffWithinAt (hf.prodMk hg)

/-- The smoothed maximum of two functions that are `Cⁿ` at `x` is `Cⁿ` at `x`. -/
theorem _root_.ContDiffAt.smoothedMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x)
    (δ : ℝ) : ContDiffAt ℝ n (fun y ↦ smoothedMax δ (f y) (g y)) x :=
  (contDiff_smoothedMax δ).contDiffAt.comp x (hf.prodMk hg)

/-- The smoothed maximum of two functions that are `Cⁿ` on `s` is `Cⁿ` on `s`. -/
theorem _root_.ContDiffOn.smoothedMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {f g : E → ℝ} {s : Set E} (hf : ContDiffOn ℝ n f s) (hg : ContDiffOn ℝ n g s)
    (δ : ℝ) : ContDiffOn ℝ n (fun y ↦ smoothedMax δ (f y) (g y)) s :=
  (contDiff_smoothedMax δ).comp_contDiffOn (hf.prodMk hg)

/-- The smoothed maximum of two functions that are continuous on `s` is continuous on `s`. -/
theorem _root_.ContinuousOn.smoothedMax {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    {s : Set α} (hf : ContinuousOn f s) (hg : ContinuousOn g s) (δ : ℝ) :
    ContinuousOn (fun y ↦ smoothedMax δ (f y) (g y)) s :=
  (contDiff_smoothedMax (n := 0) δ).continuous.comp_continuousOn (hf.prodMk hg)

/-- The smoothed maximum of two functions differentiable at `x` is differentiable at `x`. -/
theorem _root_.DifferentiableAt.smoothedMax {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (δ : ℝ) :
    DifferentiableAt ℝ (fun y ↦ smoothedMax δ (f y) (g y)) x :=
  (hasFDerivAt_smoothedMax_weighted hf.hasFDerivAt hg.hasFDerivAt).differentiableAt

/-- The smoothed maximum of two differentiable functions is differentiable. -/
theorem _root_.Differentiable.smoothedMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (δ : ℝ) :
    Differentiable ℝ fun y ↦ smoothedMax δ (f y) (g y) := fun x ↦
  (hf x).smoothedMax (hg x) δ

/-- The smoothed maximum of two monotone functions is monotone. -/
theorem _root_.Monotone.smoothedMax {α : Type*} [Preorder α] {f g : α → ℝ} (hf : Monotone f)
    (hg : Monotone g) (δ : ℝ) : Monotone fun x ↦ smoothedMax δ (f x) (g x) := fun _ _ hxy ↦
  smoothedMax_le_smoothedMax (hf hxy) (hg hxy)

/-- The derivative of the smoothed maximum of two functions differentiable at `x`. -/
theorem deriv_smoothedMax {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    deriv (fun x ↦ smoothedMax δ (f x) (g x)) x =
      (deriv f x + deriv g x + smoothedSign δ (f x - g x) * (deriv f x - deriv g x)) / 2 :=
  (hasDerivAt_smoothedMax hf.hasDerivAt hg.hasDerivAt).deriv

/-- The derivative of the smoothed maximum of two functions, as a weighted average: with
`w = (1 + smoothedSign δ (f x - g x)) / 2`, which lies in `[0, 1]`
(`one_add_smoothedSign_div_two_mem_Icc`), it is `w * f' + (1 - w) * g'`. -/
theorem hasDerivAt_smoothedMax_weighted {f g : ℝ → ℝ} {f' g' x : ℝ} (hf : HasDerivAt f f' x)
    (hg : HasDerivAt g g' x) :
    HasDerivAt (fun x ↦ smoothedMax δ (f x) (g x))
      ((1 + smoothedSign δ (f x - g x)) / 2 * f' +
        (1 - (1 + smoothedSign δ (f x - g x)) / 2) * g') x := by
  convert hasDerivAt_smoothedMax hf hg using 1
  ring

/-- The derivative of the smoothed maximum of two functions differentiable at `x`, as a weighted
average: with `w = (1 + smoothedSign δ (f x - g x)) / 2`, which lies in `[0, 1]`
(`one_add_smoothedSign_div_two_mem_Icc`), it is `w * f'(x) + (1 - w) * g'(x)`. -/
theorem deriv_smoothedMax_weighted {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    deriv (fun x ↦ smoothedMax δ (f x) (g x)) x =
      (1 + smoothedSign δ (f x - g x)) / 2 * deriv f x +
        (1 - (1 + smoothedSign δ (f x - g x)) / 2) * deriv g x :=
  (hasDerivAt_smoothedMax_weighted hf.hasDerivAt hg.hasDerivAt).deriv

/-- If `f` and `g` have Fréchet derivatives `f'` and `g'` at `x`, the Fréchet derivative of
their smoothed maximum at `x`, applied to a vector `v`, is at least `min (f' v) (g' v)`. -/
theorem min_le_fderiv_smoothedMax_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (v : E) :
    min (f' v) (g' v) ≤ fderiv ℝ (fun y ↦ smoothedMax δ (f y) (g y)) x v := by
  have hw := one_add_smoothedSign_div_two_mem_Icc δ (f x - g x)
  rw [(hasFDerivAt_smoothedMax_weighted hf hg).fderiv, add_apply, smul_apply, smul_apply]
  exact Convex.min_le_combo _ _ hw.1 (sub_nonneg.2 hw.2) (add_sub_cancel _ _)

/-- If `f` and `g` have Fréchet derivatives `f'` and `g'` at `x` with `f' v > 0` and `g' v > 0`,
the Fréchet derivative of their smoothed maximum at `x` is positive at `v`. -/
theorem fderiv_smoothedMax_apply_pos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x v : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (hf' : 0 < f' v) (hg' : 0 < g' v) :
    0 < fderiv ℝ (fun y ↦ smoothedMax δ (f y) (g y)) x v :=
  (lt_min hf' hg').trans_le (min_le_fderiv_smoothedMax_apply hf hg v)

/-- If `f` and `g` have Fréchet derivatives `f'` and `g'` at `x`, the Fréchet derivative of
their smoothed maximum at `x`, applied to a vector `v`, is at most `max (f' v) (g' v)`. -/
theorem fderiv_smoothedMax_apply_le_max {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (v : E) :
    fderiv ℝ (fun y ↦ smoothedMax δ (f y) (g y)) x v ≤ max (f' v) (g' v) := by
  have hw := one_add_smoothedSign_div_two_mem_Icc δ (f x - g x)
  rw [(hasFDerivAt_smoothedMax_weighted hf hg).fderiv, add_apply, smul_apply, smul_apply]
  exact Convex.combo_le_max _ _ hw.1 (sub_nonneg.2 hw.2) (add_sub_cancel _ _)

/-- If `f` and `g` have Fréchet derivatives `f'` and `g'` at `x` with `f' v ≤ 0` and `g' v ≤ 0`,
the Fréchet derivative of their smoothed maximum at `x` is nonpositive at `v`. -/
theorem fderiv_smoothedMax_apply_nonpos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {f' g' : E →L[ℝ] ℝ} {x v : E} (hf : HasFDerivAt f f' x)
    (hg : HasFDerivAt g g' x) (hf' : f' v ≤ 0) (hg' : g' v ≤ 0) :
    fderiv ℝ (fun y ↦ smoothedMax δ (f y) (g y)) x v ≤ 0 :=
  (fderiv_smoothedMax_apply_le_max hf hg v).trans (max_le hf' hg')

/-- In the plane of the coordinates `q = (s, t)`, the smoothed maximum of `a t - s` and
`g (H q)` does not increase in `s` at `q` if `g` is differentiable at `H q` with `0 ≤ g' (H q)`
and `H` is differentiable at `q` with `∂H/∂s ≤ 0` there. -/
theorem fderiv_smoothedMax_mul_snd_sub_fst_apply_one_zero_nonpos {a : ℝ} {g : ℝ → ℝ}
    {H : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hg : DifferentiableAt ℝ g (H q)) (hH : DifferentiableAt ℝ H q)
    (hg' : 0 ≤ deriv g (H q)) (hHs : fderiv ℝ H q (1, 0) ≤ 0) :
    fderiv ℝ (fun q : ℝ × ℝ ↦ smoothedMax δ (a * q.2 - q.1) (g (H q))) q (1, 0) ≤ 0 := by
  refine fderiv_smoothedMax_apply_nonpos ((hasFDerivAt_snd.const_mul a).sub hasFDerivAt_fst)
    (hg.hasDerivAt.comp_hasFDerivAt q hH.hasFDerivAt) (by simp) ?_
  simpa only [smul_apply, smul_eq_mul] using mul_nonpos_of_nonneg_of_nonpos hg' hHs

/-- In the plane of the coordinates `q = (s, t)`, the smoothed maximum of `a t - s` and
`g (H q)` increases in `t` at `q` if `0 < a`, `g` is differentiable at `H q` with
`0 < g' (H q)`, and `H` is differentiable at `q` with `0 < ∂H/∂t` there. -/
theorem fderiv_smoothedMax_mul_snd_sub_fst_apply_zero_one_pos {a : ℝ} {g : ℝ → ℝ}
    {H : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (ha : 0 < a) (hg : DifferentiableAt ℝ g (H q))
    (hH : DifferentiableAt ℝ H q) (hg' : 0 < deriv g (H q)) (hHt : 0 < fderiv ℝ H q (0, 1)) :
    0 < fderiv ℝ (fun q : ℝ × ℝ ↦ smoothedMax δ (a * q.2 - q.1) (g (H q))) q (0, 1) := by
  refine fderiv_smoothedMax_apply_pos ((hasFDerivAt_snd.const_mul a).sub hasFDerivAt_fst)
    (hg.hasDerivAt.comp_hasFDerivAt q hH.hasFDerivAt) (by simpa using ha) ?_
  simpa only [smul_apply, smul_eq_mul] using mul_pos hg' hHt

/-- The derivative of the smoothed maximum of two functions differentiable at `x` is at least
the smaller of their derivatives. -/
theorem min_deriv_le_deriv_smoothedMax {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    min (deriv f x) (deriv g x) ≤ deriv (fun x ↦ smoothedMax δ (f x) (g x)) x := by
  simpa only [fderiv_apply_one_eq_deriv] using
    min_le_fderiv_smoothedMax_apply (δ := δ) hf.hasFDerivAt hg.hasFDerivAt 1

/-- The derivative of the smoothed maximum of two functions differentiable at `x` is at most
the larger of their derivatives. -/
theorem deriv_smoothedMax_le_max {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    deriv (fun x ↦ smoothedMax δ (f x) (g x)) x ≤ max (deriv f x) (deriv g x) := by
  simpa only [fderiv_apply_one_eq_deriv] using
    fderiv_smoothedMax_apply_le_max (δ := δ) hf.hasFDerivAt hg.hasFDerivAt 1

/-- For `δ > 0`, if `g x ≤ f x`, `f' > 0` and `g' ≥ 0`, then the smoothed maximum of `f` and `g`
has positive derivative at `x`: the weight of `f'` in `hasDerivAt_smoothedMax_weighted` is at
least `1 / 2`. -/
theorem deriv_smoothedMax_pos_left {f g : ℝ → ℝ} {f' g' x : ℝ} (hδ : 0 < δ)
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hle : g x ≤ f x) (hf' : 0 < f')
    (hg' : 0 ≤ g') : 0 < deriv (fun x ↦ smoothedMax δ (f x) (g x)) x := by
  rw [(hasDerivAt_smoothedMax_weighted hf hg).deriv]
  have hs := smoothedSign_nonneg hδ (sub_nonneg.2 hle)
  have hw := one_add_smoothedSign_div_two_mem_Icc δ (f x - g x)
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hf') (mul_nonneg (sub_nonneg.2 hw.2) hg')

/-- For `δ > 0`, if `f x ≤ g x`, `f' ≥ 0` and `g' > 0`, then the smoothed maximum of `f` and `g`
has positive derivative at `x`: the weight of `g'` in `hasDerivAt_smoothedMax_weighted` is at
least `1 / 2`. -/
theorem deriv_smoothedMax_pos_right {f g : ℝ → ℝ} {f' g' x : ℝ} (hδ : 0 < δ)
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) (hle : f x ≤ g x) (hf' : 0 ≤ f')
    (hg' : 0 < g') : 0 < deriv (fun x ↦ smoothedMax δ (f x) (g x)) x := by
  rw [(hasDerivAt_smoothedMax_weighted hf hg).deriv]
  have hs := smoothedSign_nonpos hδ (sub_nonpos.2 hle)
  have hw := one_add_smoothedSign_div_two_mem_Icc δ (f x - g x)
  exact add_pos_of_nonneg_of_pos (mul_nonneg hw.1 hf') (mul_pos (by linarith) hg')

/-- The second derivative at `x` of the smoothed maximum of two functions `f` and `g` that are
`C²` at `x`: with `s = smoothedSign δ (f x - g x)`, it is
`(f'' + g'' + s (f'' - g'') + (smoothedAbs δ)'' (f x - g x) (f' - g')²) / 2`. -/
theorem iteratedDeriv_two_smoothedMax {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    iteratedDeriv 2 (fun x ↦ smoothedMax δ (f x) (g x)) x =
      (iteratedDeriv 2 f x + iteratedDeriv 2 g x +
        smoothedSign δ (f x - g x) * (iteratedDeriv 2 f x - iteratedDeriv 2 g x) +
        iteratedDeriv 2 (smoothedAbs δ) (f x - g x) * (deriv f x - deriv g x) ^ 2) / 2 := by
  have h : (fun x ↦ smoothedMax δ (f x) (g x)) =
      fun x ↦ (f x + g x + (smoothedAbs δ ∘ (f - g)) x) / 2 := by
    funext y
    simp only [smoothedMax_def, Function.comp_apply, Pi.sub_apply]
  have hh := (contDiff_smoothedAbs (n := 2) δ).contDiffAt (x := (f - g) x)
  have hfg := hf.sub hg
  rw [h, iteratedDeriv_div_const, iteratedDeriv_fun_add (hf.add hg) (hh.comp x hfg),
    iteratedDeriv_fun_add hf hg, iteratedDeriv_comp_two hh hfg, iteratedDeriv_sub hf hg,
    deriv_smoothedAbs, deriv_sub (hf.differentiableAt two_ne_zero)
      (hg.differentiableAt two_ne_zero)]
  simp only [Pi.sub_apply]
  ring

/-- For `δ ≥ 0`, the second derivative at `x` of the smoothed maximum of two functions `f` and
`g` that are `C²` at `x` is at least the smaller of those of `f` and `g`. -/
theorem min_iteratedDeriv_two_le_iteratedDeriv_two_smoothedMax {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hδ : 0 ≤ δ) :
    min (iteratedDeriv 2 f x) (iteratedDeriv 2 g x) ≤
      iteratedDeriv 2 (fun x ↦ smoothedMax δ (f x) (g x)) x := by
  rw [iteratedDeriv_two_smoothedMax hf hg]
  have hw := one_add_smoothedSign_div_two_mem_Icc δ (f x - g x)
  have h := Convex.min_le_combo (iteratedDeriv 2 f x) (iteratedDeriv 2 g x) hw.1
    (sub_nonneg.2 hw.2) (add_sub_cancel _ _)
  simp only [smul_eq_mul] at h
  linarith [mul_nonneg (iteratedDeriv_two_smoothedAbs_nonneg hδ (f x - g x))
    (sq_nonneg (deriv f x - deriv g x))]

/-- For `δ ≥ 0`, the second derivative at `x` of the smoothed maximum of two functions `f` and
`g` that are `C²` at `x` is nonnegative if those of `f` and `g` are. -/
theorem iteratedDeriv_two_smoothedMax_nonneg {f g : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (hδ : 0 ≤ δ) (hf₂ : 0 ≤ iteratedDeriv 2 f x)
    (hg₂ : 0 ≤ iteratedDeriv 2 g x) :
    0 ≤ iteratedDeriv 2 (fun x ↦ smoothedMax δ (f x) (g x)) x :=
  (le_min hf₂ hg₂).trans (min_iteratedDeriv_two_le_iteratedDeriv_two_smoothedMax hf hg hδ)

/-- For `δ ≠ 0`, `smoothedMax δ` is `smoothedMax 1` rescaled by `δ`. -/
theorem smoothedMax_eq_mul_smoothedMax_one (hδ : δ ≠ 0) (a b : ℝ) :
    smoothedMax δ a b = δ * smoothedMax 1 (a / δ) (b / δ) := by
  rw [smoothedMax_def, smoothedMax_def, smoothedAbs_eq_mul_smoothedAbs_one hδ, ← sub_div]
  field_simp

/-- The smoothed maximum is smooth jointly in its width and its two arguments where the width
does not vanish: if `η`, `f` and `g` are `Cⁿ` at `x` and `η x ≠ 0`, then
`y ↦ smoothedMax (η y) (f y) (g y)` is `Cⁿ` at `x`. -/
theorem contDiffAt_smoothedMax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞}
    {η f g : E → ℝ} {x : E} (hη : ContDiffAt ℝ n η x) (hη₀ : η x ≠ 0)
    (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun y ↦ smoothedMax (η y) (f y) (g y)) x := by
  -- Near `x` the width does not vanish, and the smoothed maximum is rescaled to width `1`.
  refine (hη.mul ((hf.div hη hη₀).smoothedMax (hg.div hη hη₀) 1)).congr_of_eventuallyEq ?_
  filter_upwards [hη.continuousAt.eventually_ne hη₀] with y hy
  exact smoothedMax_eq_mul_smoothedMax_one hy _ _

/-- Adding the same number to both arguments of the smoothed maximum adds it to the value. -/
theorem smoothedMax_add_add_right (δ a b c : ℝ) :
    smoothedMax δ (a + c) (b + c) = smoothedMax δ a b + c := by
  rw [smoothedMax_def, smoothedMax_def, add_sub_add_right_eq_sub]
  ring

/-- The smoothed maximum of two numbers does not decrease as the width `δ > 0` grows. -/
theorem monotoneOn_smoothedMax_width (a b : ℝ) :
    MonotoneOn (fun δ ↦ smoothedMax δ a b) (Ioi 0) := fun δ hδ δ' hδ' hle ↦ by
  simp only [smoothedMax_def]
  linarith [monotoneOn_smoothedAbs_width (a - b) hδ hδ' hle]

theorem smoothedMax_comm (hδ : 0 < δ) (a b : ℝ) : smoothedMax δ a b = smoothedMax δ b a := by
  rw [smoothedMax_def, smoothedMax_def, ← neg_sub, smoothedAbs_neg hδ, add_comm a]

/-- For `δ > 0`, the smoothed maximum is the maximum wherever `δ ≤ |a - b|`. -/
theorem smoothedMax_eq_max (hδ : 0 < δ) {a b : ℝ} (h : δ ≤ |a - b|) :
    smoothedMax δ a b = max a b := by
  rw [smoothedMax_def, smoothedAbs_eq_abs hδ h]
  linarith [max_sub_min_eq_abs' a b, min_add_max a b]

/-- For `δ > 0`, the smoothed maximum of `a` and `b` is `a` when `b + δ ≤ a`. -/
theorem smoothedMax_eq_left (hδ : 0 < δ) {a b : ℝ} (h : b + δ ≤ a) : smoothedMax δ a b = a := by
  rw [smoothedMax_eq_max hδ (by rw [abs_of_nonneg (by linarith)]; linarith),
    max_eq_left (by linarith)]

/-- For `δ > 0`, the smoothed maximum of `a` and `b` is `b` when `a + δ ≤ b`. -/
theorem smoothedMax_eq_right (hδ : 0 < δ) {a b : ℝ} (h : a + δ ≤ b) : smoothedMax δ a b = b := by
  rw [smoothedMax_comm hδ, smoothedMax_eq_left hδ h]

/-- For `δ > 0` and continuous `f` and `g` with `g + δ < f` on `s`, the smoothed maximum of `f`
and `g` equals `f` on a neighbourhood of `s`. -/
theorem smoothedMax_eventuallyEq_left {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    {s : Set X} (hδ : 0 < δ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ s, g x + δ < f x) : (fun x ↦ smoothedMax δ (f x) (g x)) =ᶠ[𝓝ˢ s] f := by
  filter_upwards [(isOpen_lt (hg.add continuous_const) hf).mem_nhdsSet.2 h] with x hx
  exact smoothedMax_eq_left hδ hx.le

/-- For `δ > 0` and continuous `f` and `g` with `f + δ < g` on `s`, the smoothed maximum of `f`
and `g` equals `g` on a neighbourhood of `s`. -/
theorem smoothedMax_eventuallyEq_right {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    {s : Set X} (hδ : 0 < δ) (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ s, f x + δ < g x) : (fun x ↦ smoothedMax δ (f x) (g x)) =ᶠ[𝓝ˢ s] g := by
  filter_upwards [(isOpen_lt (hf.add continuous_const) hg).mem_nhdsSet.2 h] with x hx
  exact smoothedMax_eq_right hδ hx.le

/-- For `δ > 0` and `f` and `g` continuous at `x` with `g x + δ < f x`, the smoothed maximum
of `f` and `g` equals `f` near `x`. -/
theorem smoothedMax_eventuallyEq_left_of_continuousAt {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {x : X} (hδ : 0 < δ) (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : g x + δ < f x) : (fun y ↦ smoothedMax δ (f y) (g y)) =ᶠ[𝓝 x] f := by
  filter_upwards [(hg.add continuousAt_const).eventually_lt hf h] with y hy
  exact smoothedMax_eq_left hδ hy.le

/-- For `δ > 0` and `f` and `g` continuous at `x` with `f x + δ < g x`, the smoothed maximum
of `f` and `g` equals `g` near `x`. -/
theorem smoothedMax_eventuallyEq_right_of_continuousAt {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {x : X} (hδ : 0 < δ) (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : f x + δ < g x) : (fun y ↦ smoothedMax δ (f y) (g y)) =ᶠ[𝓝 x] g := by
  filter_upwards [(hf.add continuousAt_const).eventually_lt hg h] with y hy
  exact smoothedMax_eq_right hδ hy.le

/-- For `δ > 0` and `f` and `g` continuous at `x` within `s` with `g x + δ < f x`, the
smoothed maximum of `f` and `g` equals `f` near `x` within `s`. -/
theorem smoothedMax_eventuallyEq_left_of_continuousWithinAt {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {s : Set X} {x : X} (hδ : 0 < δ) (hf : ContinuousWithinAt f s x)
    (hg : ContinuousWithinAt g s x) (h : g x + δ < f x) :
    (fun y ↦ smoothedMax δ (f y) (g y)) =ᶠ[𝓝[s] x] f := by
  filter_upwards [(hg.add continuousWithinAt_const).eventually_lt hf h] with y hy
  exact smoothedMax_eq_left hδ hy.le

/-- For `δ > 0` and `f` and `g` continuous at `x` within `s` with `f x + δ < g x`, the
smoothed maximum of `f` and `g` equals `g` near `x` within `s`. -/
theorem smoothedMax_eventuallyEq_right_of_continuousWithinAt {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {s : Set X} {x : X} (hδ : 0 < δ) (hf : ContinuousWithinAt f s x)
    (hg : ContinuousWithinAt g s x) (h : f x + δ < g x) :
    (fun y ↦ smoothedMax δ (f y) (g y)) =ᶠ[𝓝[s] x] g := by
  filter_upwards [(hf.add continuousWithinAt_const).eventually_lt hg h] with y hy
  exact smoothedMax_eq_right hδ hy.le

/-- For `δ > 0` and `f` and `g` continuous at `a` within `[a, ∞)` with `f a + δ < g a`, the
smoothed maximum of `f` and `g` equals `g` on some interval `[a, u)` with `a < u`. -/
theorem exists_eqOn_smoothedMax_right {a : ℝ} {f g : ℝ → ℝ} (hδ : 0 < δ)
    (hf : ContinuousWithinAt f (Ici a) a) (hg : ContinuousWithinAt g (Ici a) a)
    (h : f a + δ < g a) :
    ∃ u, a < u ∧ EqOn (fun r ↦ smoothedMax δ (f r) (g r)) g (Ico a u) :=
  mem_nhdsGE_iff_exists_Ico_subset.1
    (smoothedMax_eventuallyEq_right_of_continuousWithinAt hδ hf hg h)

/-- Let `δ > 0`, and let `f` and `g` be continuous at each point of the frontier of `s`, with
`f + δ < g` there. Then the function equal to the smoothed maximum of `f` and `g` on `s` and to
`g` off `s` equals `g` near every point outside `s`. -/
theorem piecewise_smoothedMax_eventuallyEq_right {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    {s : Set X} {x : X} [∀ y, Decidable (y ∈ s)] (hδ : 0 < δ)
    (hf : ∀ y ∈ frontier s, ContinuousAt f y) (hg : ∀ y ∈ frontier s, ContinuousAt g y)
    (h : ∀ y ∈ frontier s, f y + δ < g y) (hx : x ∉ s) :
    s.piecewise (fun y ↦ smoothedMax δ (f y) (g y)) g =ᶠ[𝓝 x] g := by
  by_cases hxs : x ∈ closure s
  · have hxf : x ∈ frontier s := ⟨hxs, fun h' ↦ hx (interior_subset h')⟩
    filter_upwards [smoothedMax_eventuallyEq_right_of_continuousAt hδ (hf x hxf) (hg x hxf)
      (h x hxf)] with y hy
    by_cases hys : y ∈ s <;> simp [hys, hy]
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxs] with y hy
    simp [notMem_of_notMem_closure hy]

/-- Let `s` be open, `δ > 0`, and `f` and `g` be continuous on `s`. Then the function equal to
`smoothedMax δ f g` on `s` and to `g` off `s` agrees with `f` on an open set that contains every
point of `s` at which `g + δ < f`. -/
theorem exists_isOpen_eqOn_piecewise_smoothedMax_left {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {s : Set X} [∀ y, Decidable (y ∈ s)] (hδ : 0 < δ) (hs : IsOpen s)
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ∃ V : Set X, IsOpen V ∧ EqOn (s.piecewise (fun y ↦ smoothedMax δ (f y) (g y)) g) f V ∧
      {x | x ∈ s ∧ g x + δ < f x} ⊆ V := by
  refine ⟨s ∩ (fun y ↦ f y - g y) ⁻¹' Ioi δ, (hf.sub hg).isOpen_inter_preimage hs isOpen_Ioi,
    fun y hy ↦ ?_, fun y hy ↦ ⟨hy.1, by simp only [mem_preimage, mem_Ioi]; linarith [hy.2]⟩⟩
  have hy' : g y + δ ≤ f y := by have := hy.2; simp only [mem_preimage, mem_Ioi] at this; linarith
  simp [hy.1, smoothedMax_eq_left hδ hy']

/-- For `δ > 0`, the smoothed maximum lies above the maximum. -/
theorem max_le_smoothedMax (hδ : 0 < δ) (a b : ℝ) : max a b ≤ smoothedMax δ a b := by
  rw [smoothedMax_def]
  linarith [abs_le_smoothedAbs hδ (a - b), max_sub_min_eq_abs' a b, min_add_max a b]

/-- For `δ > 0`, the smoothed maximum of `a` and `b` lies above `a`. -/
theorem le_smoothedMax_left (hδ : 0 < δ) (a b : ℝ) : a ≤ smoothedMax δ a b :=
  (le_max_left a b).trans (max_le_smoothedMax hδ a b)

/-- For `δ > 0`, the smoothed maximum of `a` and `b` lies above `b`. -/
theorem le_smoothedMax_right (hδ : 0 < δ) (a b : ℝ) : b ≤ smoothedMax δ a b :=
  (le_max_right a b).trans (max_le_smoothedMax hδ a b)

/-- For `δ > 0`, the function equal to `smoothedMax δ f g` on `s` and to `g` off `s` lies above
`g`. -/
theorem le_piecewise_smoothedMax_right {X : Type*} {f g : X → ℝ} {s : Set X}
    [∀ y, Decidable (y ∈ s)] (hδ : 0 < δ) (x : X) :
    g x ≤ s.piecewise (fun y ↦ smoothedMax δ (f y) (g y)) g x :=
  Set.le_piecewise (fun _ _ ↦ le_smoothedMax_right hδ _ _) (fun _ _ ↦ le_rfl) x

/-- Let `δ > 0`, and let the function `ψ` equal to `smoothedMax δ f g` on `s` and to `g` off `s`
be continuous. If `{x | g x ≤ c}` is compact, then so is `{x | ψ x ≤ c}`. -/
theorem isCompact_piecewise_smoothedMax_le {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    {s : Set X} [∀ y, Decidable (y ∈ s)] (hδ : 0 < δ)
    (hψ : Continuous (s.piecewise (fun y ↦ smoothedMax δ (f y) (g y)) g)) {c : ℝ}
    (hg : IsCompact {x | g x ≤ c}) :
    IsCompact {x | s.piecewise (fun y ↦ smoothedMax δ (f y) (g y)) g x ≤ c} :=
  hg.of_isClosed_subset (isClosed_le hψ continuous_const)
    fun x hx ↦ (le_piecewise_smoothedMax_right hδ x).trans hx

/-- For `δ > 0`, the smoothed maximum lies below `max a b + δ / 2`. -/
theorem smoothedMax_le_max_add (hδ : 0 < δ) (a b : ℝ) :
    smoothedMax δ a b ≤ max a b + δ / 2 := by
  rw [smoothedMax_def]
  linarith [smoothedAbs_le_abs_add hδ (a - b), max_sub_min_eq_abs' a b, min_add_max a b]

/-- For `δ > 0`, the smoothed maximum of `a` and `b` is at most `c` when `a` and `b` are at most
`c - δ / 2`. -/
theorem smoothedMax_le_of_le_sub (hδ : 0 < δ) {a b c : ℝ} (ha : a ≤ c - δ / 2)
    (hb : b ≤ c - δ / 2) : smoothedMax δ a b ≤ c := by
  linarith [smoothedMax_le_max_add hδ a b, max_le ha hb]

/-- For `δ > 0`, the smoothed maximum of `a` and `b` is as close to any `c` as the farther of `a`
and `b`, up to `δ / 2`. -/
theorem abs_smoothedMax_sub_le (hδ : 0 < δ) (a b c : ℝ) :
    |smoothedMax δ a b - c| ≤ max |a - c| |b - c| + δ / 2 := by
  have h := abs_max_sub_max_le_max a b c c
  rw [max_self] at h
  rw [abs_le] at h ⊢
  constructor <;>
    linarith [max_le_smoothedMax hδ a b, smoothedMax_le_max_add hδ a b, h.1, h.2]

/-- The derivative of the smoothed maximum of two functions differentiable at `x` is as close to
any `φ` as the farther of their derivatives. -/
theorem abs_deriv_smoothedMax_sub_le {f g : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (φ : ℝ) :
    |deriv (fun x ↦ smoothedMax δ (f x) (g x)) x - φ| ≤
      max |deriv f x - φ| |deriv g x - φ| := by
  have hw := one_add_smoothedSign_div_two_mem_Icc δ (f x - g x)
  rw [deriv_smoothedMax_weighted hf hg]
  simpa [Real.dist_eq] using (convexOn_univ_dist φ).le_on_segment' (Set.mem_univ _)
    (Set.mem_univ _) hw.1 (sub_nonneg.2 hw.2) (add_sub_cancel _ _)

/-- The second derivative at `x` of the smoothed maximum of two functions `f` and `g` that are
`C²` at `x` is at most the larger of their second derivatives plus
`C (f' - g')² / (2 δ)`, where `C / δ` bounds the curvature of `smoothedAbs δ` at `f x - g x`
(`exists_forall_iteratedDeriv_two_smoothedAbs_le` gives such a `C` for all `δ > 0`). -/
theorem iteratedDeriv_two_smoothedMax_le {f g : ℝ → ℝ} {C x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hC : iteratedDeriv 2 (smoothedAbs δ) (f x - g x) ≤ C / δ) :
    iteratedDeriv 2 (fun x ↦ smoothedMax δ (f x) (g x)) x ≤
      max (iteratedDeriv 2 f x) (iteratedDeriv 2 g x) +
        C * (deriv f x - deriv g x) ^ 2 / (2 * δ) := by
  rw [iteratedDeriv_two_smoothedMax hf hg]
  have hw := one_add_smoothedSign_div_two_mem_Icc δ (f x - g x)
  have h := Convex.combo_le_max (iteratedDeriv 2 f x) (iteratedDeriv 2 g x) hw.1
    (sub_nonneg.2 hw.2) (add_sub_cancel _ _)
  simp only [smul_eq_mul] at h
  have hB : iteratedDeriv 2 (smoothedAbs δ) (f x - g x) * (deriv f x - deriv g x) ^ 2 / 2 ≤
      C * (deriv f x - deriv g x) ^ 2 / (2 * δ) := by
    rw [mul_comm (2 : ℝ), ← div_div, mul_div_right_comm C]
    gcongr
  linarith

/-- The second derivative at `x` of the smoothed maximum of two functions `f` and `g` that are
`C²` at `x` is as close to any `φ` as the farther of their second derivatives, up to
`C (f' - g')² / (2 δ)` where `C / δ` bounds the curvature of `smoothedAbs δ` at `f x - g x`
(`exists_forall_iteratedDeriv_two_smoothedAbs_le` gives such a `C` for all `δ > 0`). -/
theorem abs_iteratedDeriv_two_smoothedMax_sub_le {f g : ℝ → ℝ} {C x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hδ : 0 ≤ δ)
    (hC : iteratedDeriv 2 (smoothedAbs δ) (f x - g x) ≤ C / δ) (φ : ℝ) :
    |iteratedDeriv 2 (fun x ↦ smoothedMax δ (f x) (g x)) x - φ| ≤
      max |iteratedDeriv 2 f x - φ| |iteratedDeriv 2 g x - φ| +
        C * (deriv f x - deriv g x) ^ 2 / (2 * δ) := by
  have hup := iteratedDeriv_two_smoothedMax_le hf hg hC
  have hlo := min_iteratedDeriv_two_le_iteratedDeriv_two_smoothedMax hf hg hδ
  -- the curvature bound `0 ≤ (smoothedAbs δ)'' ≤ C / δ` makes the error term nonnegative
  have hE : 0 ≤ C * (deriv f x - deriv g x) ^ 2 / (2 * δ) := by
    have hC₀ := (iteratedDeriv_two_smoothedAbs_nonneg hδ (f x - g x)).trans hC
    rw [show C * (deriv f x - deriv g x) ^ 2 / (2 * δ) =
      C / δ * (deriv f x - deriv g x) ^ 2 / 2 by ring]
    positivity
  have h₁ := abs_max_sub_max_le_max (iteratedDeriv 2 f x) (iteratedDeriv 2 g x) φ φ
  have h₂ := abs_min_sub_min_le_max (iteratedDeriv 2 f x) (iteratedDeriv 2 g x) φ φ
  rw [max_self] at h₁
  rw [min_self] at h₂
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [h₁.2, h₂.1]

/-- For `δ > 0` and `a, b > 0`, the reciprocal of the smoothed maximum of `a` and `b` is at most
the convex combination of `1 / a` and `1 / b` with the weights `(1 ± smoothedSign δ (a - b)) / 2`
of the derivative of `smoothedMax δ`. -/
theorem one_div_smoothedMax_le (hδ : 0 < δ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / smoothedMax δ a b ≤
      (1 + smoothedSign δ (a - b)) / 2 * (1 / a) + (1 - smoothedSign δ (a - b)) / 2 * (1 / b) := by
  have hs := abs_le.1 (abs_smoothedSign_le_one δ (a - b))
  have h₁ : 1 / smoothedMax δ a b ≤ 1 / a :=
    one_div_le_one_div_of_le ha (le_smoothedMax_left hδ a b)
  have h₂ : 1 / smoothedMax δ a b ≤ 1 / b :=
    one_div_le_one_div_of_le hb (le_smoothedMax_right hδ a b)
  nlinarith [mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ (1 + smoothedSign δ (a - b)) / 2),
    mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ (1 - smoothedSign δ (a - b)) / 2)]

end SymplecticGeometry

end
