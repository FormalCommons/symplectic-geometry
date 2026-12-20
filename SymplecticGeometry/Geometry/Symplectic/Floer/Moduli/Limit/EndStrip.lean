/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.MeanValue
import SymplecticGeometry.Analysis.Calculus.FDeriv.LineMap
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Chart interpolations between a far loop and the limit loop on one strip

Let `u : ℝ × ℝ → M` be a cylinder whose loops `u (T, ·)` converge to a loop `x` in `C¹`, read in
the chart `e = extChartAt I p`, uniformly for `t` in a strip `[a, b]`; this is the form in which
`Limit/EndConvergence.lean` gives the convergence at the ends of a Floer trajectory. To join
`u (T, ·)` to `x` by a thin cylinder strip by strip, each strip is read in its own chart, and
neighbouring strips must agree at the cuts. This file builds the map on one strip and proves the
estimates on it.

On `[0, 1] × [a, b]`, `stripInterpolation I p p' u x a b T` is the linear interpolation
`(1 - r) • e (u (T, t)) + r • e (x t)` in `e`, plus the correction
`((t - a) / (b - a)) • (e (e'.symm ℓ'(r)) - ℓ(r, b))`, where `ℓ` is that interpolation and
`ℓ'(r) = (1 - r) • e' (u (T, b)) + r • e' (x b)` the interpolation in the chart
`e' = extChartAt I p'` of the next strip. The correction vanishes at `t = a`, and at `t = b` it
moves the value to the point given by the interpolation in `e'`.

## Main results

* `stripInterpolation_zero`, `stripInterpolation_one`, `stripInterpolation_left`,
  `extChartAt_symm_stripInterpolation_right`: the values on the four sides of the strip. At
  `r = 0` and `r = 1` the map is the far loop and the limit loop read in `e`; at `t = a` it is the
  interpolation in `e`; at `t = b`, read back on `M`, it is the interpolation in `e'`, read back
  on `M`.
* `eventually_extChartAt_symm_stripInterpolation_right`: if `u (T, b) → x b`, then for `T` large
  the hypotheses of the first and the last of these hold.
* `exists_isCompact_eventually_stripInterpolation`: for `T` large the map is smooth near each
  point of the strip and takes values in a fixed compact subset of the target of `e`; its
  derivative along `t` is bounded uniformly in `T`, and its derivative along `r` and its distance
  to `e ∘ x` tend to zero uniformly on the strip.
* `eventually_extChartAt_symm_stripInterpolation_mem`: read back on `M`, the maps converge to `x`
  uniformly on the strip, in the sense of neighbourhoods of the diagonal.

The only hypotheses at the cut are that `x b` lies in the source of `e'`: the convergence of
`u (T, b)` to `x b` in `M` follows from that in `e`, and the transition map `e ∘ e'.symm` is
smooth near `e' (x b)`, with derivative bounded there. Since `ℓ'(r)` lies on the segment from
`e' (u (T, b))` to `e' (x b)`, which shrinks to a point, the correction and its derivative along
`r` tend to zero uniformly in `r`.

The estimates of the derivatives follow those that Tau Ceti proves, for a blend along `s` towards
the limit loop through one chart, in the private lemmas `norm_fderiv_blendCoord_fst_le` and
`norm_fderiv_blendCoord_snd_le` of `TauCeti.Geometry.Symplectic.Floer.Cap.Asymptotic.Area`: the
derivative along the interpolation parameter is controlled by the `C⁰` distance, and the one
along `t` by the derivative of the limit loop and the `C¹` distance. Here the interpolation
parameter is `r` itself rather than a cut-off in `s`, and the correction adds the terms of the
transition map.

## The blended strip map

The map `stripInterpolation` meets the next strip's map only along the line `t = b`, so its
derivative along `t` jumps there. The second map of this file avoids that. Given a smooth weight
`w` with values in `[0, 1]` that is `0` for `t ≤ c`, `stripBlend I p p' u x w T` is
`(1 - w t) • ℓ(r, t) + w t • e (e'.symm ℓ'(r, t))`, where now `ℓ'(r, t)` is the interpolation in
`e'` at the same `t`. Where `w = 1` it agrees, read back on `M`, with the interpolation in
`e'`, so it can be glued to the next strip's map on a whole interval of `t`. Such a weight is
`t ↦ Real.smoothTransition ((t - c) / (c' - c))`, which is `1` for `t ≥ c'`, or the one given by
Mathlib's `exists_contDiff_zero_iff_one_iff_of_isClosed`.

* `stripBlend_zero`, `stripBlend_one`, `stripBlend_of_eq_zero`,
  `extChartAt_symm_stripBlend_of_eq_one`: its values at `r = 0` and `r = 1`, where the weight
  vanishes, and, read back on `M`, where the weight is `1`; `eventually_stripBlend_sides` says
  that for `T` large their hypotheses hold.
* `exists_isCompact_eventually_stripBlend`, `eventually_extChartAt_symm_stripBlend_mem`: the
  analogues of the estimates above, if moreover the loops `u (T, ·)` converge to `x` in `C¹` in
  the chart `e'` on `[c, b]`.

Both families of estimates come from pointwise bounds in a normed space. For the blended map,
on `[c, b]` the segment `ℓ'(r, t)` lies in a ball around `e' (x t)` of a fixed radius on which the
transition map `e ∘ e'.symm` is smooth with bounded derivative, so the mean value theorem
bounds its distance to `e (x t)`; for `t < c` the weight vanishes near `t`.

The steps shared by both maps are public:
`TendstoUniformlyOn.eventually_norm_sub_le_and_norm_apply_sub_le` unpacks the `C¹` convergence,
and `eventually_extChartAt_symm_mem_of_norm_sub_le` turns convergence in a chart into uniform
convergence on `M`. Both read the limit loop in a chart by Tau Ceti's
`ContMDiff.contDiffOn_extChartAt_comp`.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1 (finite-energy Floer
  trajectories and their ends)
-/

public section

open Filter Function Metric Set Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry.Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]

variable (I) in
/-- On the strip `[0, 1] × [a, b]`, the interpolation, read in the chart `e = extChartAt I p`,
between the loop `t ↦ u (T, t)` at `r = 0` and the loop `x` at `r = 1`,
`(1 - r) • e (u (T, t)) + r • e (x t)`, corrected by a term affine in `t` that vanishes at `t = a`
and makes the value at `t = b` the point `e (e'.symm ((1 - r) • e' (u (T, b)) + r • e' (x b)))`
given by the interpolation in a second chart `e' = extChartAt I p'`. -/
noncomputable def stripInterpolation (p p' : M) (u : ℝ × ℝ → M) (x : ℝ → M) (a b T : ℝ)
    (z : ℝ × ℝ) : E :=
  (1 - z.1) • extChartAt I p (u (T, z.2)) + z.1 • extChartAt I p (x z.2) +
    ((z.2 - a) / (b - a)) • (extChartAt I p ((extChartAt I p').symm
      ((1 - z.1) • extChartAt I p' (u (T, b)) + z.1 • extChartAt I p' (x b))) -
      ((1 - z.1) • extChartAt I p (u (T, b)) + z.1 • extChartAt I p (x b)))

variable {p p' : M} {u : ℝ × ℝ → M} {x : ℝ → M} {a b T : ℝ}

theorem stripInterpolation_def (z : ℝ × ℝ) :
    stripInterpolation I p p' u x a b T z =
      (1 - z.1) • extChartAt I p (u (T, z.2)) + z.1 • extChartAt I p (x z.2) +
        ((z.2 - a) / (b - a)) • (extChartAt I p ((extChartAt I p').symm
          ((1 - z.1) • extChartAt I p' (u (T, b)) + z.1 • extChartAt I p' (x b))) -
          ((1 - z.1) • extChartAt I p (u (T, b)) + z.1 • extChartAt I p (x b))) := (rfl)

/-- At `r = 0` the strip map is the loop `u (T, ·)` read in the first chart. -/
theorem stripInterpolation_zero (hu : u (T, b) ∈ (extChartAt I p').source) (t : ℝ) :
    stripInterpolation I p p' u x a b T (0, t) = extChartAt I p (u (T, t)) := by
  simp only [stripInterpolation_def, sub_zero, one_smul, zero_smul, add_zero,
    (extChartAt I p').left_inv hu, sub_self, smul_zero]

/-- At `r = 1` the strip map is the loop `x` read in the first chart. -/
theorem stripInterpolation_one (hx : x b ∈ (extChartAt I p').source) (t : ℝ) :
    stripInterpolation I p p' u x a b T (1, t) = extChartAt I p (x t) := by
  simp only [stripInterpolation_def, sub_self, one_smul, zero_smul, add_zero, zero_add,
    (extChartAt I p').left_inv hx, smul_zero]

/-- At `t = a` the strip map is the interpolation in the first chart. -/
theorem stripInterpolation_left (r : ℝ) :
    stripInterpolation I p p' u x a b T (r, a) =
      (1 - r) • extChartAt I p (u (T, a)) + r • extChartAt I p (x a) := by
  simp [stripInterpolation_def]

/-- At `t = b` the strip map, read back on `M`, is the interpolation in the second chart, read
back on `M`. -/
theorem extChartAt_symm_stripInterpolation_right (hab : a ≠ b) {r : ℝ}
    (hr : (extChartAt I p').symm
      ((1 - r) • extChartAt I p' (u (T, b)) + r • extChartAt I p' (x b)) ∈
        (extChartAt I p).source) :
    (extChartAt I p).symm (stripInterpolation I p p' u x a b T (r, b)) =
      (extChartAt I p').symm
        ((1 - r) • extChartAt I p' (u (T, b)) + r • extChartAt I p' (x b)) := by
  rw [stripInterpolation_def, div_self (sub_ne_zero.2 hab.symm), one_smul, add_sub_cancel]
  exact (extChartAt I p).left_inv hr

/-! ### The interpolation in a normed space -/

/-- The strip map with the loops, the transition map and the two end points at the cut given in
one normed space. -/
private noncomputable def corrInterp (A X : ℝ → E) (τ : E → E) (A' X' : E) (a b : ℝ)
    (z : ℝ × ℝ) : E :=
  (1 - z.1) • A z.2 + z.1 • X z.2 +
    ((z.2 - a) / (b - a)) • (τ ((1 - z.1) • A' + z.1 • X') - ((1 - z.1) • A b + z.1 • X b))

variable {A X : ℝ → E} {τ : E → E} {A' X' : E}

/-- The linear interpolation `(1 - r) • A t + r • X t` between two loops in a normed space. -/
private noncomputable def linInterp (A X : ℝ → E) (z : ℝ × ℝ) : E :=
  (1 - z.1) • A z.2 + z.1 • X z.2

private theorem hasDerivAt_linInterp_fst {r t : ℝ} :
    HasDerivAt (fun r ↦ linInterp A X (r, t)) (X t - A t) r := by
  have h := AffineMap.hasDerivAt_lineMap (a := A t) (b := X t) (x := r)
  simp only [funext (AffineMap.lineMap_apply_module (A t) (X t))] at h
  exact h

private theorem hasDerivAt_linInterp_snd {r t : ℝ} {dA dX : E} (hA : HasDerivAt A dA t)
    (hX : HasDerivAt X dX t) :
    HasDerivAt (fun t ↦ linInterp A X (r, t)) ((1 - r) • dA + r • dX) t :=
  (hA.const_smul (1 - r)).add (hX.const_smul r)

private theorem contDiffAt_linInterp {n : WithTop ℕ∞} {z : ℝ × ℝ} (hA : ContDiffAt ℝ n A z.2)
    (hX : ContDiffAt ℝ n X z.2) : ContDiffAt ℝ n (linInterp A X) z := by
  unfold linInterp
  fun_prop

private theorem fderiv_linInterp_fst {z : ℝ × ℝ} (hd : DifferentiableAt ℝ (linInterp A X) z) :
    fderiv ℝ (linInterp A X) z (1, 0) = X z.2 - A z.2 := by
  rw [TauCeti.fderiv_apply_mk_one_zero hd, hasDerivAt_linInterp_fst.deriv]

private theorem fderiv_linInterp_snd {z : ℝ × ℝ} (hd : DifferentiableAt ℝ (linInterp A X) z)
    {dA dX : E} (hA : HasDerivAt A dA z.2) (hX : HasDerivAt X dX z.2) :
    fderiv ℝ (linInterp A X) z (0, 1) = (1 - z.1) • dA + z.1 • dX := by
  rw [(TauCeti.hasDerivAt_slice_right hd).deriv.symm, (hasDerivAt_linInterp_snd hA hX).deriv]

private theorem norm_linInterp_sub_le {z : ℝ × ℝ} (hr : z.1 ∈ Icc (0 : ℝ) 1) :
    ‖linInterp A X z - X z.2‖ ≤ ‖A z.2 - X z.2‖ := by
  have h : linInterp A X z - X z.2 = (1 - z.1) • (A z.2 - X z.2) := by
    simp only [linInterp]; module
  rw [h, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hr.1])

private theorem norm_smul_linInterp_snd_le {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (dA dX : E) :
    ‖(1 - r) • dA + r • dX‖ ≤ ‖dX‖ + ‖dA - dX‖ := by
  have h : (1 - r) • dA + r • dX = dX + (1 - r) • (dA - dX) := by module
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hr.1])


private theorem contDiffAt_corrInterp {n : WithTop ℕ∞} {z : ℝ × ℝ} (hA : ContDiffAt ℝ n A z.2)
    (hX : ContDiffAt ℝ n X z.2) (hτ : ContDiffAt ℝ n τ ((1 - z.1) • A' + z.1 • X')) :
    ContDiffAt ℝ n (corrInterp A X τ A' X' a b) z := by
  unfold corrInterp
  fun_prop

private theorem hasDerivAt_corrInterp_fst {r t : ℝ}
    (hτ : DifferentiableAt ℝ τ ((1 - r) • A' + r • X')) :
    HasDerivAt (fun r ↦ corrInterp A X τ A' X' a b (r, t))
      (X t - A t + ((t - a) / (b - a)) •
        (fderiv ℝ τ ((1 - r) • A' + r • X') (X' - A') - (X b - A b))) r := by
  have hℓ (P Q : E) : HasDerivAt (fun r : ℝ ↦ (1 - r) • P + r • Q) (Q - P) r := by
    simpa only [linInterp] using hasDerivAt_linInterp_fst (A := fun _ ↦ P) (X := fun _ ↦ Q) (t := 0)
  simp only [corrInterp]
  exact (hℓ (A t) (X t)).add
    (((hτ.hasFDerivAt.comp_hasDerivAt r (hℓ A' X')).sub
      (hℓ (A b) (X b))).const_smul ((t - a) / (b - a)))

private theorem hasDerivAt_corrInterp_snd {r t : ℝ} {dA dX : E} (hA : HasDerivAt A dA t)
    (hX : HasDerivAt X dX t) :
    HasDerivAt (fun t ↦ corrInterp A X τ A' X' a b (r, t))
      ((1 - r) • dA + r • dX + (1 / (b - a)) •
        (τ ((1 - r) • A' + r • X') - ((1 - r) • A b + r • X b))) t := by
  have hw : HasDerivAt (fun t : ℝ ↦ (t - a) / (b - a)) (1 / (b - a)) t :=
    ((hasDerivAt_id t).sub_const a).div_const _
  simp only [corrInterp]
  exact ((hA.const_smul (1 - r)).add (hX.const_smul r)).add (hw.smul_const _)

/-- The weight `(t - a) / (b - a)` of the correction lies in `[0, 1]` on `[a, b]`. -/
private theorem weight_mem_Icc (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) :
    (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [ht.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [ht.2])⟩

private theorem norm_corrInterp_sub_le (hab : a < b) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b) :
    ‖corrInterp A X τ A' X' a b z - X z.2‖ ≤ ‖A z.2 - X z.2‖ +
      (‖τ ((1 - z.1) • A' + z.1 • X') - X b‖ + ‖A b - X b‖) := by
  obtain ⟨hr, ht⟩ := hz
  obtain ⟨hw₀, hw₁⟩ := weight_mem_Icc hab ht
  have h : corrInterp A X τ A' X' a b z - X z.2 = (linInterp A X z - X z.2) +
      ((z.2 - a) / (b - a)) •
        (τ ((1 - z.1) • A' + z.1 • X') - ((1 - z.1) • A b + z.1 • X b)) := by
    simp only [corrInterp, linInterp]; module
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add (norm_linInterp_sub_le hr) ?_)
  · rw [norm_smul, Real.norm_of_nonneg hw₀]
    refine (mul_le_of_le_one_left (norm_nonneg _) hw₁).trans
      ((norm_sub_le_norm_sub_add_norm_sub _ (X b) _).trans (add_le_add le_rfl ?_))
    rw [norm_sub_rev, ← AffineMap.lineMap_apply_module]
    simpa using norm_lineMap_sub_le_max (A b) (X b) (X b) hr.1 hr.2

private theorem norm_fderiv_corrInterp_fst_le (hab : a < b) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b) (hd : DifferentiableAt ℝ (corrInterp A X τ A' X' a b) z)
    (hτ : DifferentiableAt ℝ τ ((1 - z.1) • A' + z.1 • X')) {L : ℝ}
    (hL : ‖fderiv ℝ τ ((1 - z.1) • A' + z.1 • X')‖ ≤ L) :
    ‖fderiv ℝ (corrInterp A X τ A' X' a b) z (1, 0)‖ ≤
      ‖A z.2 - X z.2‖ + (L * ‖X' - A'‖ + ‖A b - X b‖) := by
  obtain ⟨hw₀, hw₁⟩ := weight_mem_Icc hab hz.2
  rw [TauCeti.fderiv_apply_mk_one_zero hd, (hasDerivAt_corrInterp_fst hτ).deriv]
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_rev _ _).le ?_)
  rw [norm_smul, Real.norm_of_nonneg hw₀]
  refine (mul_le_of_le_one_left (norm_nonneg _) hw₁).trans ((norm_sub_le _ _).trans
    (add_le_add ?_ (norm_sub_rev _ _).le))
  exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

private theorem norm_fderiv_corrInterp_snd_le (hab : a < b) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b) (hd : DifferentiableAt ℝ (corrInterp A X τ A' X' a b) z)
    {dA dX : E} (hA : HasDerivAt A dA z.2) (hX : HasDerivAt X dX z.2) :
    ‖fderiv ℝ (corrInterp A X τ A' X' a b) z (0, 1)‖ ≤ ‖dX‖ + ‖dA - dX‖ +
      (‖τ ((1 - z.1) • A' + z.1 • X') - X b‖ + ‖A b - X b‖) / (b - a) := by
  obtain ⟨hr, -⟩ := hz
  rw [(TauCeti.hasDerivAt_slice_right hd).deriv.symm, (hasDerivAt_corrInterp_snd hA hX).deriv]
  refine (norm_add_le _ _).trans (add_le_add (norm_smul_linInterp_snd_le hr _ _) ?_)
  · rw [norm_smul, Real.norm_of_nonneg (by have := sub_pos.2 hab; positivity), one_div,
      inv_mul_eq_div]
    refine div_le_div_of_nonneg_right
      ((norm_sub_le_norm_sub_add_norm_sub _ (X b) _).trans (add_le_add le_rfl ?_)) (by linarith)
    rw [norm_sub_rev, ← AffineMap.lineMap_apply_module]
    simpa using norm_lineMap_sub_le_max (A b) (X b) (X b) hr.1 hr.2

/-- If `f T → y` along `l` and `P` holds near `y`, then for `T` far out `P` holds at each point
`(1 - r) • f T + r • y`, `r ∈ [0, 1]`, of the segment from `f T` to `y`. -/
private theorem eventually_segment_of_tendsto {l : Filter ℝ} {f : ℝ → E} {y : E}
    (hf : Tendsto f l (𝓝 y)) {P : E → Prop} (hP : ∀ᶠ w in 𝓝 y, P w) :
    ∀ᶠ T in l, ∀ r ∈ Icc (0 : ℝ) 1, P ((1 - r) • f T + r • y) :=
  (Filter.Eventually.segment_of_prod_nhds (r := fun _ w ↦ P w) hf tendsto_const_nhds
    (hP.prod_inr l)).mono fun _ hT r hr ↦ hT _ ⟨1 - r, r, sub_nonneg.2 hr.2, hr.1, by ring, rfl⟩

/-! ### A blend of the interpolation into a second map, in a normed space -/

/-- The linear interpolation, blended along `t` into a second map `G` by a weight `w`. -/
private noncomputable def blendInterp (A X : ℝ → E) (G : ℝ × ℝ → E) (w : ℝ → ℝ)
    (z : ℝ × ℝ) : E :=
  (1 - w z.2) • linInterp A X z + w z.2 • G z

variable {G : ℝ × ℝ → E} {w : ℝ → ℝ}

/-- **Pointwise estimates for the blend.** If `g` agrees near `z` with the blend of the linear
interpolation into `G` by the weight `w`, and wherever the weight or its derivative at `z.2` is
nonzero, `G z` lies within `ρ₀` of `X z.2` and the two partial derivatives of `G` at `z` are at
most `ρ₁` and `ρ₂`, then `g` is smooth at `z`, and its distance to `X z.2` and its two partial
derivatives are bounded accordingly. -/
private theorem blendInterp_estimates {g : ℝ × ℝ → E} {z : ℝ × ℝ} (hr : z.1 ∈ Icc (0 : ℝ) 1)
    (hwI : w z.2 ∈ Icc (0 : ℝ) 1) (hg : g =ᶠ[𝓝 z] blendInterp A X G w)
    (hA : ContDiffAt ℝ ∞ A z.2) (hX : ContDiffAt ℝ ∞ X z.2) (hw : ContDiffAt ℝ ∞ w z.2)
    (hG : ContDiffAt ℝ ∞ G z) {dA dX : E} (hdA : HasDerivAt A dA z.2)
    (hdX : HasDerivAt X dX z.2) {ρ₀ ρ₁ ρ₂ W : ℝ} (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hW : |deriv w z.2| ≤ W)
    (hρ : (w z.2 = 0 ∧ deriv w z.2 = 0) ∨
      (‖G z - X z.2‖ ≤ ρ₀ ∧ ‖fderiv ℝ G z (1, 0)‖ ≤ ρ₁ ∧ ‖fderiv ℝ G z (0, 1)‖ ≤ ρ₂)) :
    ContDiffAt ℝ ∞ g z ∧ ‖g z - X z.2‖ ≤ ‖A z.2 - X z.2‖ + ρ₀ ∧
      ‖fderiv ℝ g z (1, 0)‖ ≤ ‖A z.2 - X z.2‖ + ρ₁ ∧
      ‖fderiv ℝ g z (0, 1)‖ ≤ W * (ρ₀ + ‖A z.2 - X z.2‖) + (‖dX‖ + ‖dA - dX‖) + ρ₂ := by
  obtain ⟨r, t⟩ := z
  simp only at hr hwI hA hX hw hdA hdX hW hρ ⊢
  have hℓ : ContDiffAt ℝ ∞ (linInterp A X) (r, t) := contDiffAt_linInterp hA hX
  have hc : ContDiffAt ℝ ∞ (blendInterp A X G w) (r, t) := by
    have hw' : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ ↦ w z.2) (r, t) := hw.comp (r, t) contDiffAt_snd
    exact ((contDiffAt_const.sub hw').smul hℓ).add (hw'.smul hG)
  have hd := hc.differentiableAt (by simp)
  have hdG := hG.differentiableAt (by simp)
  have hwa : |w t| ≤ 1 := abs_le.2 ⟨by linarith [hwI.1], hwI.2⟩
  -- The weight times a quantity bounded by `ρ` wherever the weight is nonzero.
  have hmul : ∀ {y ρ : ℝ}, 0 ≤ ρ → (w t = 0 ∨ y ≤ ρ) → 0 ≤ y → |w t| * y ≤ ρ := by
    rintro y ρ hρ (h | h) hy
    · simpa [h] using hρ
    · nlinarith [abs_nonneg (w t)]
  have hw1 : |1 - w t| ≤ 1 := abs_le.2 ⟨by linarith [hwI.2], by linarith [hwI.1]⟩
  have hρ' : (w t = 0 ∨ ‖G (r, t) - X t‖ ≤ ρ₀) ∧ (w t = 0 ∨ ‖fderiv ℝ G (r, t) (1, 0)‖ ≤ ρ₁) ∧
      (w t = 0 ∨ ‖fderiv ℝ G (r, t) (0, 1)‖ ≤ ρ₂) ∧
      (deriv w t = 0 ∨ ‖G (r, t) - X t‖ ≤ ρ₀) := by
    rcases hρ with ⟨h, h'⟩ | ⟨h₀, h₁, h₂⟩
    · exact ⟨.inl h, .inl h, .inl h, .inl h'⟩
    · exact ⟨.inr h₀, .inr h₁, .inr h₂, .inr h₀⟩
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hρ'
  -- The partial derivatives of the blend.
  have hfst : HasDerivAt (fun r ↦ blendInterp A X G w (r, t))
      ((1 - w t) • (X t - A t) + w t • fderiv ℝ G (r, t) (1, 0)) r :=
    (hasDerivAt_linInterp_fst.const_smul (1 - w t)).add
      ((TauCeti.hasDerivAt_slice_left hdG).const_smul (w t))
  have hdw : HasDerivAt w (deriv w t) t := (hw.differentiableAt (by simp)).hasDerivAt
  have hsnd : HasDerivAt (fun t ↦ blendInterp A X G w (r, t))
      ((1 - w t) • ((1 - r) • dA + r • dX) + (-deriv w t) • linInterp A X (r, t) +
        (w t • fderiv ℝ G (r, t) (0, 1) + deriv w t • G (r, t))) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub hdw).smul (hasDerivAt_linInterp_snd hdA hdX)
      |>.congr_deriv (by simp)).add (hdw.smul (TauCeti.hasDerivAt_slice_right hdG))
  have hval : blendInterp A X G w (r, t) - X t =
      (1 - w t) • (linInterp A X (r, t) - X t) + w t • (G (r, t) - X t) := by
    simp only [blendInterp]; module
  have hgr : g (r, t) = blendInterp A X G w (r, t) := hg.eq_of_nhds
  have hfd : fderiv ℝ g (r, t) = fderiv ℝ (blendInterp A X G w) (r, t) := hg.fderiv_eq
  have hlin := norm_linInterp_sub_le (A := A) (X := X) (z := (r, t)) hr
  simp only at hlin
  refine ⟨hc.congr_of_eventuallyEq hg, ?_, ?_, ?_⟩
  · rw [hgr, hval]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw1).trans hlin
    · rw [norm_smul, Real.norm_eq_abs]
      exact hmul hρ₀ h₀ (norm_nonneg _)
  · rw [hfd, TauCeti.fderiv_apply_mk_one_zero hd, hfst.deriv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) hw1
    · rw [norm_smul, Real.norm_eq_abs]
      exact hmul hρ₁ h₁ (norm_nonneg _)
  · rw [hfd, (TauCeti.hasDerivAt_slice_right hd).deriv.symm, hsnd.deriv]
    have h : (1 - w t) • ((1 - r) • dA + r • dX) + (-deriv w t) • linInterp A X (r, t) +
        (w t • fderiv ℝ G (r, t) (0, 1) + deriv w t • G (r, t)) =
        deriv w t • ((G (r, t) - X t) - (linInterp A X (r, t) - X t)) +
          (1 - w t) • ((1 - r) • dA + r • dX) + w t • fderiv ℝ G (r, t) (0, 1) := by module
    rw [h]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_smul, Real.norm_eq_abs]
      have hW0 : 0 ≤ W := (abs_nonneg _).trans hW
      rcases h₃ with h₃ | h₃
      · rw [h₃, abs_zero, zero_mul]; positivity
      · refine mul_le_mul hW ((norm_sub_le _ _).trans (add_le_add h₃ hlin)) (norm_nonneg _) hW0
    · rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) hw1).trans (norm_smul_linInterp_snd_le hr _ _)
    · rw [norm_smul, Real.norm_eq_abs]
      exact hmul hρ₂ h₂ (norm_nonneg _)

/-! ### The estimates on the strip -/

private theorem stripInterpolation_eq_corrInterp :
    stripInterpolation I p p' u x a b T = corrInterp (fun t ↦ extChartAt I p (u (T, t)))
      (extChartAt I p ∘ x) (extChartAt I p ∘ (extChartAt I p').symm)
      (extChartAt I p' (u (T, b))) (extChartAt I p' (x b)) a b := (rfl)

/-- If `u (T, b) → x b` along `l`, then for `T` far out `u (T, b)` lies in the source of the
second chart, so that the strip map at `r = 0` is `u (T, ·)` read in the first chart
(`stripInterpolation_zero`), and at the cut `t = b` the strip map, read back on `M`, is the
interpolation in the second chart, read back on `M`. -/
theorem eventually_extChartAt_symm_stripInterpolation_right (hab : a ≠ b) {l : Filter ℝ}
    (hxs : x b ∈ (extChartAt I p).source) (hxb : x b ∈ (extChartAt I p').source)
    (hub : Tendsto (fun T ↦ u (T, b)) l (𝓝 (x b))) :
    ∀ᶠ T in l, u (T, b) ∈ (extChartAt I p').source ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      (extChartAt I p).symm (stripInterpolation I p p' u x a b T (r, b)) =
        (extChartAt I p').symm
          ((1 - r) • extChartAt I p' (u (T, b)) + r • extChartAt I p' (x b)) := by
  filter_upwards [hub ((isOpen_extChartAt_source p').mem_nhds hxb),
    eventually_segment_of_tendsto ((continuousAt_extChartAt' hxb).tendsto.comp hub)
      (P := fun w ↦ (extChartAt I p').symm w ∈ (extChartAt I p).source)
      (extChartAt_preimage_mem_nhds' hxb ((isOpen_extChartAt_source p).mem_nhds hxs))]
    with T hT hT'
  exact ⟨hT, fun r hr ↦ extChartAt_symm_stripInterpolation_right hab (hT' r hr)⟩

/-- If `‖f s t - g t‖ + ‖D s t - dt ⊗ dg t‖ → 0` uniformly on `S`, then for every `ε > 0`, for `s`
far out, `‖f s t - g t‖ ≤ ε` and `‖D s t (0, 1) - dg t‖ ≤ ε` for all `t ∈ S`. -/
theorem _root_.TendstoUniformlyOn.eventually_norm_sub_le_and_norm_apply_sub_le {S : Set ℝ}
    {l : Filter ℝ} {f : ℝ → ℝ → E} {g dg : ℝ → E} {D : ℝ → ℝ → ℝ × ℝ →L[ℝ] E}
    (h : TendstoUniformlyOn (fun s t ↦ ‖f s t - g t‖ +
      ‖D s t - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dg t)‖) 0 l S) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t ∈ S, ‖f s t - g t‖ ≤ ε ∧ ‖D s t (0, 1) - dg t‖ ≤ ε := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h ε hε] with s hs t ht
  have h := hs t ht
  rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg (by positivity)] at h
  have hD : D s t (0, 1) - dg t =
      (D s t - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dg t)) (0, 1) := by simp
  have hn := (D s t - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dg t)).le_opNorm (0, 1)
  rw [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, mul_one] at hn
  exact ⟨by linarith [norm_nonneg (D s t - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (dg t))],
    by rw [hD]; linarith [norm_nonneg (f s t - g t)]⟩

/-- Let `x` be a continuous loop with `x t` in the source of `e = extChartAt I p` for `t` in a
compact set `S`, and let `g T` be maps on a set `Z` of points `(r, t)` with `t ∈ S` such that
`g T (r, t) → e (x t)` uniformly on `Z`. Then, read back on `M`, the maps converge to `x`
uniformly on `Z`: for every neighbourhood `W` of the diagonal of `M`, for `T` far out,
`(e.symm (g T z), x z.2) ∈ W` for all `z ∈ Z`. -/
theorem eventually_extChartAt_symm_mem_of_norm_sub_le [I.Boundaryless] (hx : Continuous x)
    {S : Set ℝ} (hS : IsCompact S) (hxs : ∀ t ∈ S, x t ∈ (extChartAt I p).source) {Z : Set (ℝ × ℝ)}
    (hZ : ∀ z ∈ Z, z.2 ∈ S) {l : Filter ℝ} {g : ℝ → ℝ × ℝ → E}
    (hg : ∀ ε > 0, ∀ᶠ T in l, ∀ z ∈ Z, ‖g T z - extChartAt I p (x z.2)‖ ≤ ε)
    {W : Set (M × M)} (hW : W ∈ 𝓝ˢ (diagonal M)) :
    ∀ᶠ T in l, ∀ z ∈ Z, ((extChartAt I p).symm (g T z), x z.2) ∈ W := by
  -- The map `(y, t) ↦ (e.symm y, x t)` sends the graph of `e ∘ x` over `S` into the diagonal.
  set F : E × ℝ → M × M := fun q ↦ ((extChartAt I p).symm q.1, x q.2)
  have hF : ContinuousOn F ((extChartAt I p).target ×ˢ univ) :=
    ((continuousOn_extChartAt_symm p).comp continuousOn_fst
      fun q (hq : q ∈ (extChartAt I p).target ×ˢ univ) ↦ hq.1).prodMk
      (hx.comp continuous_snd).continuousOn
  set O := (extChartAt I p).target ×ˢ univ ∩ F ⁻¹' interior W
  have hO : IsOpen O := hF.isOpen_inter_preimage ((isOpen_extChartAt_target p).prod isOpen_univ)
    isOpen_interior
  have hC : IsCompact ((fun t ↦ (extChartAt I p (x t), t)) '' S) := by
    refine hS.image_of_continuousOn (ContinuousOn.prodMk ?_ continuousOn_id)
    exact (continuousOn_extChartAt p).comp hx.continuousOn fun t ht ↦ hxs t ht
  obtain ⟨δ, hδ, hδO⟩ := hC.exists_thickening_subset_open hO (by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨(extChartAt I p).map_source (hxs t ht), mem_univ _⟩, ?_⟩
    simp only [mem_preimage, F, (extChartAt I p).left_inv (hxs t ht)]
    exact subset_interior_iff_mem_nhdsSet.2 hW (mem_diagonal _))
  filter_upwards [hg (δ / 2) (by positivity)] with T hT z hz
  have hmem : (g T z, z.2) ∈ O := by
    refine hδO (mem_thickening_iff.2 ⟨_, ⟨z.2, hZ z hz, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_left (norm_nonneg _)]
    linarith [hT z hz]
  exact interior_subset hmem.2

/-! ### The interpolation blended into the next chart's near the cut -/

variable (I) in
/-- On the strip `[0, 1] × [a, b]`, the interpolation `(1 - r) • e (u (T, t)) + r • e (x t)` in
the chart `e = extChartAt I p`, blended along `t` by the weight `w` into the interpolation
`(1 - r) • e' (u (T, t)) + r • e' (x t)` in a second chart `e' = extChartAt I p'`, read in `e`:
the value is `(1 - w t)` times the first plus `w t` times the image of the second under the
transition map `e ∘ e'.symm`. -/
noncomputable def stripBlend (p p' : M) (u : ℝ × ℝ → M) (x : ℝ → M) (w : ℝ → ℝ) (T : ℝ)
    (z : ℝ × ℝ) : E :=
  (1 - w z.2) • ((1 - z.1) • extChartAt I p (u (T, z.2)) + z.1 • extChartAt I p (x z.2)) +
    w z.2 • extChartAt I p ((extChartAt I p').symm
      ((1 - z.1) • extChartAt I p' (u (T, z.2)) + z.1 • extChartAt I p' (x z.2)))

theorem stripBlend_def (w : ℝ → ℝ) (z : ℝ × ℝ) :
    stripBlend I p p' u x w T z =
      (1 - w z.2) • ((1 - z.1) • extChartAt I p (u (T, z.2)) + z.1 • extChartAt I p (x z.2)) +
        w z.2 • extChartAt I p ((extChartAt I p').symm
          ((1 - z.1) • extChartAt I p' (u (T, z.2)) + z.1 • extChartAt I p' (x z.2))) := (rfl)

/-- Where the weight vanishes, the blended strip map is the interpolation in the first chart. -/
theorem stripBlend_of_eq_zero {w : ℝ → ℝ} {t : ℝ} (hw : w t = 0) (r : ℝ) :
    stripBlend I p p' u x w T (r, t) =
      (1 - r) • extChartAt I p (u (T, t)) + r • extChartAt I p (x t) := by
  simp [stripBlend_def, hw]

/-- Where the weight is `1`, the blended strip map, read back on `M`, is the interpolation in the
second chart, read back on `M`. -/
theorem extChartAt_symm_stripBlend_of_eq_one {w : ℝ → ℝ} {r t : ℝ} (hw : w t = 1)
    (hr : (extChartAt I p').symm
      ((1 - r) • extChartAt I p' (u (T, t)) + r • extChartAt I p' (x t)) ∈
        (extChartAt I p).source) :
    (extChartAt I p).symm (stripBlend I p p' u x w T (r, t)) =
      (extChartAt I p').symm
        ((1 - r) • extChartAt I p' (u (T, t)) + r • extChartAt I p' (x t)) := by
  simp only [stripBlend_def, hw, sub_self, zero_smul, one_smul, zero_add]
  exact (extChartAt I p).left_inv hr

/-- At `r = 0` the blended strip map is the loop `u (T, ·)` read in the first chart, at each `t`
where `u (T, t)` lies in the source of the second chart or the weight vanishes. -/
theorem stripBlend_zero {w : ℝ → ℝ} {t : ℝ}
    (h : u (T, t) ∈ (extChartAt I p').source ∨ w t = 0) :
    stripBlend I p p' u x w T (0, t) = extChartAt I p (u (T, t)) := by
  rcases h with h | h
  · simp only [stripBlend_def, sub_zero, one_smul, zero_smul, add_zero,
      (extChartAt I p').left_inv h]
    module
  · simp [stripBlend_def, h]

/-- At `r = 1` the blended strip map is the loop `x` read in the first chart, at each `t` where
`x t` lies in the source of the second chart or the weight vanishes. -/
theorem stripBlend_one {w : ℝ → ℝ} {t : ℝ} (h : x t ∈ (extChartAt I p').source ∨ w t = 0) :
    stripBlend I p p' u x w T (1, t) = extChartAt I p (x t) := by
  rcases h with h | h
  · simp only [stripBlend_def, sub_self, one_smul, zero_smul, zero_add,
      (extChartAt I p').left_inv h]
    module
  · simp [stripBlend_def, h]

private theorem stripBlend_eq_blendInterp (w : ℝ → ℝ) :
    stripBlend I p p' u x w T = blendInterp (fun t ↦ extChartAt I p (u (T, t)))
      (extChartAt I p ∘ x) (extChartAt I p ∘ (extChartAt I p').symm ∘
        linInterp (fun t ↦ extChartAt I p' (u (T, t))) (extChartAt I p' ∘ x)) w := (rfl)

variable [IsManifold I ∞ M] [I.Boundaryless]


/-- **Estimates for the strip map.** Let `a < b`, let `x` be a smooth loop with `x t` in the
source of `e = extChartAt I p` for `t ∈ [a, b]` and `x b` in the source of
`e' = extChartAt I p'`, and let `u` be smooth at the points of `{s} × [a, b]`, with `u (s, t)` in
the source of `e` there, for `s` far out along `l`, with
`‖e (u (s, t)) - e (x t)‖ + ‖d(e ∘ u)(s, t) - dt ⊗ (e ∘ x)'(t)‖ → 0` along `l`,
uniformly in `t ∈ [a, b]`. Then there are a compact set `K` inside the target of `e` and a constant
`C` such that, for `T` far out, the strip map `g T = stripInterpolation I p p' u x a b T` is
smooth at each point of `[0, 1] × [a, b]`, takes values in `K` there, and has derivative along `t`
of norm at most `C` there; and for every `ε > 0`, for `T` far out, its derivative along `r` has
norm at most `ε` on the strip, and `‖g T (r, t) - e (x t)‖ ≤ ε` there. -/
theorem exists_isCompact_eventually_stripInterpolation [FiniteDimensional ℝ E] (hab : a < b)
    {l : Filter ℝ} (hx : ContMDiff 𝓘(ℝ) I ∞ x)
    (hxs : ∀ t ∈ Icc a b, x t ∈ (extChartAt I p).source)
    (hxb : x b ∈ (extChartAt I p').source)
    (hu : ∀ᶠ s in l, ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ u (s, t))
    (hsrc : ∀ᶠ s in l, ∀ t ∈ Icc a b, u (s, t) ∈ (extChartAt I p).source)
    (hconv : TendstoUniformlyOn (fun s t ↦ ‖extChartAt I p (u (s, t)) - extChartAt I p (x t)‖ +
        ‖fderiv ℝ (extChartAt I p ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I p ∘ x) t)‖)
        0 l (Icc a b)) :
    ∃ K, IsCompact K ∧ K ⊆ (extChartAt I p).target ∧ ∃ C,
      (∀ᶠ T in l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
        ContDiffAt ℝ ∞ (stripInterpolation I p p' u x a b T) z ∧
        stripInterpolation I p p' u x a b T z ∈ K ∧
        ‖fderiv ℝ (stripInterpolation I p p' u x a b T) z (0, 1)‖ ≤ C) ∧
      ∀ ε > 0, ∀ᶠ T in l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
        ‖fderiv ℝ (stripInterpolation I p p' u x a b T) z (1, 0)‖ ≤ ε ∧
        ‖stripInterpolation I p p' u x a b T z - extChartAt I p (x z.2)‖ ≤ ε := by
  simp only [stripInterpolation_eq_corrInterp]
  set e := extChartAt I p
  set e' := extChartAt I p'
  set τ : E → E := e ∘ e'.symm
  set X' := e' (x b)
  set O := (e'.symm ≫ e).source with hOdef
  have hbI : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  -- The transition map is smooth near `X'`, and sends it to `e (x b)`.
  have hO : IsOpen O := by
    rw [hOdef, PartialEquiv.trans_source]
    exact (continuousOn_extChartAt_symm p').isOpen_inter_preimage (isOpen_extChartAt_target p')
      (isOpen_extChartAt_source p)
  have hX'O : X' ∈ O := by
    rw [hOdef, PartialEquiv.trans_source]
    exact ⟨e'.map_source hxb, by simp only [mem_preimage, X', e'.left_inv hxb]; exact hxs b hbI⟩
  have hτO : ContDiffOn ℝ ∞ τ O := contDiffOn_ext_coord_change p p'
  have hτX' : τ X' = e (x b) := by simp only [τ, X', comp_apply, e'.left_inv hxb]
  -- The `C¹` convergence, pointwise.
  -- The points `u (T, b)` tend to `x b`, so their images in `e'` tend to `X'`.
  have hub : Tendsto (fun T ↦ u (T, b)) l (𝓝 (x b)) :=
    ((chartAt HM p).tendsto_extend_comp_iff (I := I)
      (hsrc.mono fun _ h ↦ by rw [← extChartAt_source I]; exact h b hbI)
      (by rw [← extChartAt_source I]; exact hxs b hbI)).1
      (tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun _ ↦ le_add_of_nonneg_right (norm_nonneg _)) (hconv.tendsto_at hbI)))
  have hA'b : Tendsto (fun T ↦ e' (u (T, b))) l (𝓝 X') :=
    (continuousAt_extChartAt' hxb).tendsto.comp hub
  -- Near `X'`, the transition map is defined and smooth, with bounded derivative.
  set L := ‖fderiv ℝ τ X'‖ + 1
  have hnear : ∀ᶠ w in 𝓝 X', w ∈ O ∧ ‖fderiv ℝ τ w‖ ≤ L :=
    (hO.eventually_mem hX'O).and (((hτO.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
      (hO.mem_nhds hX'O)).norm.eventually (eventually_le_nhds (lt_add_one _)))
  have hτc : ContinuousAt τ X' := hτO.continuousOn.continuousAt (hO.mem_nhds hX'O)
  -- The loop `x` read in `e` is smooth near `[a, b]`.
  have hxO : IsOpen (x ⁻¹' e.source) := (isOpen_extChartAt_source p).preimage hx.continuous
  have hex : ContDiffOn ℝ ∞ (e ∘ x) (x ⁻¹' e.source) := hx.contDiffOn_extChartAt_comp p
  have hIcc : Icc a b ⊆ x ⁻¹' e.source := fun t ht ↦ hxs t ht
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hex.continuousOn_deriv_of_isOpen hxO (by simp)).mono hIcc)
  -- The compact set `K`.
  have hS : IsCompact ((e ∘ x) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn (hex.continuousOn.mono hIcc)
  obtain ⟨δ, hδ, hK⟩ := hS.exists_cthickening_subset_open (isOpen_extChartAt_target p)
    (by rintro _ ⟨t, ht, rfl⟩; exact e.map_source (hxs t ht))
  -- The smoothness of the pieces.
  have hsmooth : ∀ᶠ T in l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
      ContDiffAt ℝ ∞ (corrInterp (fun t ↦ e (u (T, t))) (e ∘ x) τ (e' (u (T, b))) X' a b) z ∧
      HasDerivAt (fun t ↦ e (u (T, t))) (fderiv ℝ (e ∘ u) (T, z.2) (0, 1)) z.2 ∧
      HasDerivAt (e ∘ x) (deriv (e ∘ x) z.2) z.2 ∧
      DifferentiableAt ℝ τ ((1 - z.1) • e' (u (T, b)) + z.1 • X') ∧
      ‖fderiv ℝ τ ((1 - z.1) • e' (u (T, b)) + z.1 • X')‖ ≤ L := by
    filter_upwards [hu, hsrc, eventually_segment_of_tendsto hA'b hnear] with T hTu hTs hTn z hz
    have hcu : ContDiffAt ℝ ∞ (e ∘ u) (T, z.2) := contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hTs _ hz.2)).comp _
        (hTu _ hz.2))
    have hcA : ContDiffAt ℝ ∞ (fun t ↦ e (u (T, t))) z.2 :=
      hcu.comp z.2 (contDiffAt_const.prodMk contDiffAt_id)
    have hcX : ContDiffAt ℝ ∞ (e ∘ x) z.2 := hex.contDiffAt (hxO.mem_nhds (hxs _ hz.2))
    have hcτ : ContDiffAt ℝ ∞ τ ((1 - z.1) • e' (u (T, b)) + z.1 • X') :=
      hτO.contDiffAt (hO.mem_nhds (hTn z.1 hz.1).1)
    refine ⟨contDiffAt_corrInterp hcA hcX hcτ, ?_, (hcX.differentiableAt (by simp)).hasDerivAt,
      hcτ.differentiableAt (by simp),
      (hTn z.1 hz.1).2⟩
    exact TauCeti.hasDerivAt_slice_right (hcu.differentiableAt (by simp))
  -- The smallness.
  have hsmall : ∀ η > 0, ∀ᶠ T in l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
      ‖e (u (T, z.2)) - e (x z.2)‖ ≤ η ∧
      ‖fderiv ℝ (e ∘ u) (T, z.2) (0, 1) - deriv (e ∘ x) z.2‖ ≤ η ∧
      ‖τ ((1 - z.1) • e' (u (T, b)) + z.1 • X') - e (x b)‖ ≤ η ∧
      ‖e (u (T, b)) - e (x b)‖ ≤ η ∧ ‖X' - e' (u (T, b))‖ ≤ η := by
    intro η hη
    have h₁ : ∀ᶠ w in 𝓝 X', ‖τ w - e (x b)‖ ≤ η := by
      rw [← hτX']
      exact hτc.eventually (Metric.closedBall_mem_nhds _ hη) |>.mono fun w hw ↦ by
        simpa [dist_eq_norm] using hw
    have h₂ : ∀ᶠ T in l, ‖X' - e' (u (T, b))‖ ≤ η :=
      (hA'b.eventually (Metric.closedBall_mem_nhds _ hη)).mono fun T hT ↦ by
        simpa [dist_comm, dist_eq_norm] using hT
    filter_upwards [hconv.eventually_norm_sub_le_and_norm_apply_sub_le hη,
      eventually_segment_of_tendsto hA'b h₁, h₂] with T hT hTτ hT₂ z hz
    exact ⟨(hT _ hz.2).1, (hT _ hz.2).2, hTτ z.1 hz.1, (hT b hbI).1, hT₂⟩
  have hδ₃ : 0 < δ / 3 := by positivity
  refine ⟨cthickening δ ((e ∘ x) '' Icc a b), hS.cthickening, hK,
    B + δ / 3 + 2 * (δ / 3) / (b - a), ?_, fun ε hε ↦ ?_⟩
  · filter_upwards [hsmooth, hsmall _ hδ₃] with T hT hT' z hz
    obtain ⟨hc, hdA, hdX, -, -⟩ := hT z hz
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hT' z hz
    have hd := hc.differentiableAt (by simp)
    refine ⟨hc, mem_cthickening_of_dist_le _ _ δ _ ⟨z.2, hz.2, rfl⟩ ?_, ?_⟩
    · rw [dist_eq_norm]
      refine (norm_corrInterp_sub_le hab hz).trans ?_
      simp only [comp_apply]; linarith
    · refine (norm_fderiv_corrInterp_snd_le hab hz hd hdA hdX).trans ?_
      gcongr
      · exact hB _ hz.2
      · simp only [comp_apply]; linarith
  · have hL : 0 < L := by positivity
    set η := ε / (3 + L) with hη_def
    have hη : 0 < η := by positivity
    have key : (3 + L) * η = ε := by rw [hη_def]; field_simp
    filter_upwards [hsmooth, hsmall _ hη] with T hT hT' z hz
    obtain ⟨hc, -, -, hdτ, hLz⟩ := hT z hz
    obtain ⟨h₁, -, h₃, h₄, h₅⟩ := hT' z hz
    have hd := hc.differentiableAt (by simp)
    have hLη : L * ‖X' - e' (u (T, b))‖ ≤ L * η := mul_le_mul_of_nonneg_left h₅ hL.le
    refine ⟨(norm_fderiv_corrInterp_fst_le hab hz hd hdτ hLz).trans ?_,
      (norm_corrInterp_sub_le hab hz).trans ?_⟩
    · simp only [comp_apply]; nlinarith
    · simp only [comp_apply]; nlinarith


/-- The strip maps, read back on `M`, converge to the loop `x` uniformly on the strip: for every
neighbourhood `W` of the diagonal of `M`, for `T` far out, `(e.symm (g T (r, t)), x t) ∈ W` for
all `(r, t) ∈ [0, 1] × [a, b]`. -/
theorem eventually_extChartAt_symm_stripInterpolation_mem [FiniteDimensional ℝ E] (hab : a < b)
    {l : Filter ℝ} (hx : ContMDiff 𝓘(ℝ) I ∞ x)
    (hxs : ∀ t ∈ Icc a b, x t ∈ (extChartAt I p).source)
    (hxb : x b ∈ (extChartAt I p').source)
    (hu : ∀ᶠ s in l, ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ u (s, t))
    (hsrc : ∀ᶠ s in l, ∀ t ∈ Icc a b, u (s, t) ∈ (extChartAt I p).source)
    (hconv : TendstoUniformlyOn (fun s t ↦ ‖extChartAt I p (u (s, t)) - extChartAt I p (x t)‖ +
        ‖fderiv ℝ (extChartAt I p ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I p ∘ x) t)‖)
        0 l (Icc a b))
    {W : Set (M × M)} (hW : W ∈ 𝓝ˢ (diagonal M)) :
    ∀ᶠ T in l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
      ((extChartAt I p).symm (stripInterpolation I p p' u x a b T z), x z.2) ∈ W := by
  obtain ⟨-, -, -, -, -, hε⟩ :=
    exists_isCompact_eventually_stripInterpolation hab hx hxs hxb hu hsrc hconv (p' := p')
  exact eventually_extChartAt_symm_mem_of_norm_sub_le (Z := Icc (0 : ℝ) 1 ×ˢ Icc a b)
    hx.continuous isCompact_Icc hxs
    (fun z hz ↦ hz.2) (fun ε hε' ↦ (hε ε hε').mono fun T hT z hz ↦ (hT z hz).2) hW

/-- The estimates for the blended strip map, with the distance to the limit loop and the
derivative along `r` bounded by a fixed multiple of the size of the convergence. -/
private theorem stripBlend_estimates [FiniteDimensional ℝ E] {c : ℝ} (hac : a ≤ c)
    {l : Filter ℝ} {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hwI : ∀ t ∈ Icc a b, w t ∈ Icc (0 : ℝ) 1)
    (hw0 : ∀ t ≤ c, w t = 0) (hx : ContMDiff 𝓘(ℝ) I ∞ x)
    (hxs : ∀ t ∈ Icc a b, x t ∈ (extChartAt I p).source)
    (hxs' : ∀ t ∈ Icc c b, x t ∈ (extChartAt I p').source)
    (hu : ∀ᶠ s in l, ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ u (s, t))
    (hsrc : ∀ᶠ s in l, ∀ t ∈ Icc a b, u (s, t) ∈ (extChartAt I p).source)
    (hconv : TendstoUniformlyOn (fun s t ↦ ‖extChartAt I p (u (s, t)) - extChartAt I p (x t)‖ +
        ‖fderiv ℝ (extChartAt I p ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I p ∘ x) t)‖)
        0 l (Icc a b))
    (hsrc' : ∀ᶠ s in l, ∀ t ∈ Icc c b, u (s, t) ∈ (extChartAt I p').source)
    (hconv' : TendstoUniformlyOn (fun s t ↦
        ‖extChartAt I p' (u (s, t)) - extChartAt I p' (x t)‖ +
        ‖fderiv ℝ (extChartAt I p' ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I p' ∘ x) t)‖)
        0 l (Icc c b)) :
    ∃ κ > 0, ∃ δ > 0, ∃ C, ∀ η ∈ Ioc 0 δ, ∀ᶠ T in l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
      ContDiffAt ℝ ∞ (stripBlend I p p' u x w T) z ∧
      ‖fderiv ℝ (stripBlend I p p' u x w T) z (0, 1)‖ ≤ C ∧
      ‖fderiv ℝ (stripBlend I p p' u x w T) z (1, 0)‖ ≤ κ * η ∧
      ‖stripBlend I p p' u x w T z - extChartAt I p (x z.2)‖ ≤ κ * η ∧
      (c ≤ z.2 → (extChartAt I p').symm ((1 - z.1) • extChartAt I p' (u (T, z.2)) +
        z.1 • extChartAt I p' (x z.2)) ∈ (extChartAt I p).source) := by
  set e := extChartAt I p
  set e' := extChartAt I p'
  set τ : E → E := e ∘ e'.symm
  set O := (e'.symm ≫ e).source with hOdef
  have hcab : ∀ t ∈ Icc c b, t ∈ Icc a b := fun t ht ↦ ⟨hac.trans ht.1, ht.2⟩
  -- The transition map is smooth on the open set `O`, which holds the loop `x` read in `e'`.
  have hO : IsOpen O := by
    rw [hOdef, PartialEquiv.trans_source]
    exact (continuousOn_extChartAt_symm p').isOpen_inter_preimage (isOpen_extChartAt_target p')
      (isOpen_extChartAt_source p)
  have hτO : ContDiffOn ℝ ∞ τ O := contDiffOn_ext_coord_change p p'
  have hτx : ∀ t ∈ Icc c b, τ (e' (x t)) = e (x t) := fun t ht ↦ by
    simp only [τ, comp_apply, e'.left_inv (hxs' t ht)]
  have hex := hx.contDiffOn_extChartAt_comp p
  have hex' := hx.contDiffOn_extChartAt_comp p'
  have hxO : IsOpen (x ⁻¹' e.source) := (isOpen_extChartAt_source p).preimage hx.continuous
  have hxO' : IsOpen (x ⁻¹' e'.source) := (isOpen_extChartAt_source p').preimage hx.continuous
  have hS' : IsCompact ((e' ∘ x) '' Icc c b) :=
    isCompact_Icc.image_of_continuousOn (hex'.continuousOn.mono hxs')
  obtain ⟨ρ, hρ, hρO⟩ := hS'.exists_cthickening_subset_open hO (by
    rintro _ ⟨t, ht, rfl⟩
    rw [hOdef, PartialEquiv.trans_source]
    exact ⟨e'.map_source (hxs' t ht), by
      simp only [mem_preimage, comp_apply, e'.left_inv (hxs' t ht)]; exact hxs t (hcab t ht)⟩)
  -- Bounds for the derivatives of the transition map, of the loop and of the weight.
  obtain ⟨L₀, hL₀⟩ := hS'.cthickening.exists_bound_of_continuousOn
    ((hτO.continuousOn_fderiv_of_isOpen hO (by simp)).mono hρO)
  set L := max L₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hex.continuousOn_deriv_of_isOpen hxO (by simp)).mono fun t ht ↦ hxs t ht)
  obtain ⟨B', hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hex'.continuousOn_deriv_of_isOpen hxO' (by simp)).mono hxs')
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    (hw.continuous_deriv (by simp)).continuousOn
  refine ⟨1 + L, by positivity, min 1 ρ, by positivity,
    max W 0 * (L + 1) + (max B 0 + 1) + L * (max B' 0 + 1), fun η hη ↦ ?_⟩
  have hη1 : η ≤ 1 := hη.2.trans (min_le_left _ _)
  have hηρ : η ≤ ρ := hη.2.trans (min_le_right _ _)
  filter_upwards [hu, hsrc, hsrc', hconv.eventually_norm_sub_le_and_norm_apply_sub_le hη.1,
    hconv'.eventually_norm_sub_le_and_norm_apply_sub_le hη.1] with T hTu hTs hTs' hT hT' z hz
  -- The smoothness of the loops read in the charts.
  have hcA : ContDiffAt ℝ ∞ (fun t ↦ e (u (T, t))) z.2 ∧
      HasDerivAt (fun t ↦ e (u (T, t))) (fderiv ℝ (e ∘ u) (T, z.2) (0, 1)) z.2 := by
    have hcu : ContDiffAt ℝ ∞ (e ∘ u) (T, z.2) := contMDiffAt_iff_contDiffAt.1
      ((contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hTs _ hz.2)).comp _
        (hTu _ hz.2))
    exact ⟨hcu.comp z.2 (contDiffAt_const.prodMk contDiffAt_id),
      TauCeti.hasDerivAt_slice_right (hcu.differentiableAt (by simp))⟩
  have hcX : ContDiffAt ℝ ∞ (e ∘ x) z.2 := hex.contDiffAt (hxO.mem_nhds (hxs _ hz.2))
  have hdX : HasDerivAt (e ∘ x) (deriv (e ∘ x) z.2) z.2 :=
    (hcX.differentiableAt (by simp)).hasDerivAt
  have hwz := hwI _ hz.2
  -- The map to blend into, and the bounds it satisfies.
  obtain ⟨G, hG, hg, hρG, hsrcz⟩ : ∃ G : ℝ × ℝ → E, ContDiffAt ℝ ∞ G z ∧
      stripBlend I p p' u x w T =ᶠ[𝓝 z]
        blendInterp (fun t ↦ e (u (T, t))) (e ∘ x) G w ∧
      ((w z.2 = 0 ∧ deriv w z.2 = 0) ∨ (‖G z - (e ∘ x) z.2‖ ≤ L * η ∧
        ‖fderiv ℝ G z (1, 0)‖ ≤ L * η ∧ ‖fderiv ℝ G z (0, 1)‖ ≤ L * (max B' 0 + 1))) ∧
      (c ≤ z.2 → e'.symm ((1 - z.1) • e' (u (T, z.2)) + z.1 • e' (x z.2)) ∈ e.source) := by
    by_cases hct : c ≤ z.2
    · have ht : z.2 ∈ Icc c b := ⟨hct, hz.2.2⟩
      set ℓ' := linInterp (fun t ↦ e' (u (T, t))) (e' ∘ x)
      have hcu' : ContDiffAt ℝ ∞ (e' ∘ u) (T, z.2) := contMDiffAt_iff_contDiffAt.1
        ((contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hTs' _ ht)).comp _
          (hTu _ hz.2))
      have hcA' : ContDiffAt ℝ ∞ (fun t ↦ e' (u (T, t))) z.2 :=
        hcu'.comp z.2 (contDiffAt_const.prodMk contDiffAt_id)
      have hdA' := TauCeti.hasDerivAt_slice_right (hcu'.differentiableAt (by simp))
      have hcX' : ContDiffAt ℝ ∞ (e' ∘ x) z.2 := hex'.contDiffAt (hxO'.mem_nhds (hxs' _ ht))
      have hdX' : HasDerivAt (e' ∘ x) (deriv (e' ∘ x) z.2) z.2 :=
        (hcX'.differentiableAt (by simp)).hasDerivAt
      have hcℓ : ContDiffAt ℝ ∞ ℓ' z := contDiffAt_linInterp hcA' hcX'
      have hdℓ := hcℓ.differentiableAt (by simp)
      -- The segment stays in a ball around `e' (x t)` on which the transition map is controlled.
      have hball : ℓ' z ∈ closedBall ((e' ∘ x) z.2) ρ := by
        rw [mem_closedBall, dist_eq_norm]
        exact (norm_linInterp_sub_le hz.1).trans (((hT' _ ht).1).trans hηρ)
      have hsub : closedBall ((e' ∘ x) z.2) ρ ⊆ cthickening ρ ((e' ∘ x) '' Icc c b) :=
        closedBall_subset_cthickening (mem_image_of_mem _ ht) ρ
      have hτc : ∀ y ∈ closedBall ((e' ∘ x) z.2) ρ, ContDiffAt ℝ ∞ τ y :=
        fun y hy ↦ hτO.contDiffAt (hO.mem_nhds (hρO (hsub hy)))
      have hτL : ∀ y ∈ closedBall ((e' ∘ x) z.2) ρ, ‖fderiv ℝ τ y‖ ≤ L :=
        fun y hy ↦ (hL₀ y (hsub hy)).trans (le_max_left _ _)
      have hτd := (hτc _ hball).differentiableAt (by simp)
      have hfG : fderiv ℝ (τ ∘ ℓ') z = (fderiv ℝ τ (ℓ' z)).comp (fderiv ℝ ℓ' z) :=
        fderiv_comp z hτd hdℓ
      have hAX' : ‖e' (u (T, z.2)) - e' (x z.2)‖ ≤ η := (hT' _ ht).1
      refine ⟨τ ∘ ℓ', (hτc _ hball).comp z hcℓ, .of_eq (stripBlend_eq_blendInterp w),
        .inr ⟨?_, ?_, ?_⟩, fun _ ↦ ?_⟩
      · rw [show (e ∘ x) z.2 = τ (e' (x z.2)) from (hτx _ ht).symm]
        refine (Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun y hy ↦ (hτc y hy).differentiableAt (by simp)) hτL (convex_closedBall _ _)
          (mem_closedBall_self hρ.le) hball).trans ?_
        exact mul_le_mul_of_nonneg_left ((norm_linInterp_sub_le hz.1).trans hAX') hL
      · rw [hfG, ContinuousLinearMap.comp_apply, fderiv_linInterp_fst hdℓ]
        refine ((fderiv ℝ τ (ℓ' z)).le_opNorm _).trans
          (mul_le_mul (hτL _ hball) ?_ (norm_nonneg _) hL)
        rw [norm_sub_rev]; exact hAX'
      · rw [hfG, ContinuousLinearMap.comp_apply, fderiv_linInterp_snd hdℓ hdA' hdX']
        refine ((fderiv ℝ τ (ℓ' z)).le_opNorm _).trans
          (mul_le_mul (hτL _ hball) ?_ (norm_nonneg _) hL)
        refine (norm_smul_linInterp_snd_le hz.1 _ _).trans (add_le_add ?_ ?_)
        · exact (hB' _ ht).trans (le_max_left _ _)
        · exact ((hT' _ ht).2).trans hη1
      · have h := hρO (hsub hball)
        rw [hOdef, PartialEquiv.trans_source] at h
        exact h.2
    · replace hct := not_le.1 hct
      have hw0' : w =ᶠ[𝓝 z.2] fun _ ↦ 0 :=
        Filter.eventually_of_mem (Iio_mem_nhds hct) fun t ht ↦ hw0 t (le_of_lt ht)
      refine ⟨0, contDiffAt_const, ?_, .inl ⟨hw0 _ hct.le, ?_⟩, fun h ↦ absurd h (not_le.2 hct)⟩
      · filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (Iio_mem_nhds hct)]
          with y hy
        simp only [stripBlend_eq_blendInterp, blendInterp, hw0 y.2 (le_of_lt hy), sub_zero,
          one_smul, zero_smul, add_zero]
        -- the two sides differ only by the local abbreviation `e` of `extChartAt I p`
        rfl
      · rw [hw0'.deriv_eq, deriv_const]
  obtain ⟨hc, h₀, h₁, h₂⟩ := blendInterp_estimates hz.1 hwz hg hcA.1 hcX
    (hw.contDiffAt) hG hcA.2 hdX (mul_nonneg hL hη.1.le) (mul_nonneg hL hη.1.le)
    (by positivity) ((Real.norm_eq_abs _ ▸ hW _ hz.2).trans (le_max_left W 0)) hρG
  have hAX : ‖e (u (T, z.2)) - e (x z.2)‖ ≤ η := (hT _ hz.2).1
  have hdd : ‖fderiv ℝ (e ∘ u) (T, z.2) (0, 1) - deriv (e ∘ x) z.2‖ ≤ η := (hT _ hz.2).2
  have hBz : ‖deriv (e ∘ x) z.2‖ ≤ max B 0 := (hB _ hz.2).trans (le_max_left _ _)
  refine ⟨hc, h₂.trans ?_, h₁.trans ?_, h₀.trans ?_, hsrcz⟩
  · simp only [comp_apply] at hAX ⊢
    have : 0 ≤ max W 0 := le_max_right _ _
    gcongr
    all_goals nlinarith
  · simp only [comp_apply] at hAX ⊢; nlinarith
  · simp only [comp_apply] at hAX ⊢; nlinarith

/-- **Estimates for the blended strip map.** Let `a ≤ c`, let `w` be a smooth weight with values
in `[0, 1]` on `[a, b]` that vanishes for `t ≤ c`, and let `x` and `u` be as in
`exists_isCompact_eventually_stripInterpolation` for the chart `e = extChartAt I p` on `[a, b]`,
and also for the chart `e' = extChartAt I p'` on `[c, b]`. Then there are a compact set `K` inside
the target of `e` and a constant `C` such that, for `T` far out, the blended strip map
`g T = stripBlend I p p' u x w T` is smooth at each point of `[0, 1] × [a, b]`, takes values in
`K` there, and has derivative along `t` of norm at most `C` there; and for every `ε > 0`, for `T`
far out, its derivative along `r` has norm at most `ε` on the strip, and
`‖g T (r, t) - e (x t)‖ ≤ ε` there. -/
theorem exists_isCompact_eventually_stripBlend [FiniteDimensional ℝ E] {c : ℝ} (hac : a ≤ c)
    {l : Filter ℝ} {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hwI : ∀ t ∈ Icc a b, w t ∈ Icc (0 : ℝ) 1)
    (hw0 : ∀ t ≤ c, w t = 0) (hx : ContMDiff 𝓘(ℝ) I ∞ x)
    (hxs : ∀ t ∈ Icc a b, x t ∈ (extChartAt I p).source)
    (hxs' : ∀ t ∈ Icc c b, x t ∈ (extChartAt I p').source)
    (hu : ∀ᶠ s in l, ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ u (s, t))
    (hsrc : ∀ᶠ s in l, ∀ t ∈ Icc a b, u (s, t) ∈ (extChartAt I p).source)
    (hconv : TendstoUniformlyOn (fun s t ↦ ‖extChartAt I p (u (s, t)) - extChartAt I p (x t)‖ +
        ‖fderiv ℝ (extChartAt I p ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I p ∘ x) t)‖)
        0 l (Icc a b))
    (hsrc' : ∀ᶠ s in l, ∀ t ∈ Icc c b, u (s, t) ∈ (extChartAt I p').source)
    (hconv' : TendstoUniformlyOn (fun s t ↦
        ‖extChartAt I p' (u (s, t)) - extChartAt I p' (x t)‖ +
        ‖fderiv ℝ (extChartAt I p' ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I p' ∘ x) t)‖)
        0 l (Icc c b)) :
    ∃ K, IsCompact K ∧ K ⊆ (extChartAt I p).target ∧ ∃ C,
      (∀ᶠ T in l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
        ContDiffAt ℝ ∞ (stripBlend I p p' u x w T) z ∧
        stripBlend I p p' u x w T z ∈ K ∧
        ‖fderiv ℝ (stripBlend I p p' u x w T) z (0, 1)‖ ≤ C) ∧
      ∀ ε > 0, ∀ᶠ T in l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
        ‖fderiv ℝ (stripBlend I p p' u x w T) z (1, 0)‖ ≤ ε ∧
        ‖stripBlend I p p' u x w T z - extChartAt I p (x z.2)‖ ≤ ε := by
  obtain ⟨κ, hκ, δ, hδ, C, hm⟩ :=
    stripBlend_estimates hac hw hwI hw0 hx hxs hxs' hu hsrc hconv hsrc' hconv'
  have hS : IsCompact ((extChartAt I p ∘ x) '' Icc a b) :=
    isCompact_Icc.image_of_continuousOn
      ((hx.contDiffOn_extChartAt_comp p).continuousOn.mono fun t ht ↦ hxs t ht)
  obtain ⟨θ, hθ, hK⟩ := hS.exists_cthickening_subset_open (isOpen_extChartAt_target p)
    (by rintro _ ⟨t, ht, rfl⟩; exact (extChartAt I p).map_source (hxs t ht))
  -- Run the estimates at a size `η ≤ δ` with `κ * η ≤ ε`.
  have hη : ∀ ε > 0, min δ (ε / κ) ∈ Ioc 0 δ ∧ κ * min δ (ε / κ) ≤ ε := fun ε hε ↦
    ⟨⟨lt_min hδ (by positivity), min_le_left _ _⟩, by
      rw [← le_div_iff₀' hκ]; exact min_le_right _ _⟩
  refine ⟨cthickening θ ((extChartAt I p ∘ x) '' Icc a b), hS.cthickening, hK, C, ?_,
    fun ε hε ↦ ?_⟩
  · filter_upwards [hm _ (hη θ hθ).1] with T hT z hz
    obtain ⟨hc, hC, -, h, -⟩ := hT z hz
    refine ⟨hc, mem_cthickening_of_dist_le _ _ θ _ ⟨z.2, hz.2, rfl⟩ ?_, hC⟩
    rw [dist_eq_norm]
    exact h.trans (hη θ hθ).2
  · filter_upwards [hm _ (hη ε hε).1] with T hT z hz
    obtain ⟨-, -, h₁, h₂, -⟩ := hT z hz
    exact ⟨h₁.trans (hη ε hε).2, h₂.trans (hη ε hε).2⟩

/-- **The sides of the blended strip map.** Under the hypotheses of
`exists_isCompact_eventually_stripBlend`, if moreover `c ≤ c'` and the weight is `1` for
`t ≥ c'`, then for `T` far out, the blended strip map is `u (T, ·)` read in `e = extChartAt I p`
at `r = 0` and `x` read in `e` at `r = 1`, for `t ∈ [a, b]`; and for `t ∈ [c', b]` and
`r ∈ [0, 1]`, read back on `M`, it is the interpolation in `e' = extChartAt I p'`, read back on
`M`. (For `t ≤ c` it is the interpolation in `e`, by `stripBlend_of_eq_zero`.) -/
theorem eventually_stripBlend_sides [FiniteDimensional ℝ E] {c c' : ℝ} (hac : a ≤ c)
    (hcc' : c ≤ c') {l : Filter ℝ} {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwI : ∀ t ∈ Icc a b, w t ∈ Icc (0 : ℝ) 1) (hw0 : ∀ t ≤ c, w t = 0)
    (hw1 : ∀ t, c' ≤ t → w t = 1) (hx : ContMDiff 𝓘(ℝ) I ∞ x)
    (hxs : ∀ t ∈ Icc a b, x t ∈ (extChartAt I p).source)
    (hxs' : ∀ t ∈ Icc c b, x t ∈ (extChartAt I p').source)
    (hu : ∀ᶠ s in l, ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ u (s, t))
    (hsrc : ∀ᶠ s in l, ∀ t ∈ Icc a b, u (s, t) ∈ (extChartAt I p).source)
    (hconv : TendstoUniformlyOn (fun s t ↦ ‖extChartAt I p (u (s, t)) - extChartAt I p (x t)‖ +
        ‖fderiv ℝ (extChartAt I p ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I p ∘ x) t)‖)
        0 l (Icc a b))
    (hsrc' : ∀ᶠ s in l, ∀ t ∈ Icc c b, u (s, t) ∈ (extChartAt I p').source)
    (hconv' : TendstoUniformlyOn (fun s t ↦
        ‖extChartAt I p' (u (s, t)) - extChartAt I p' (x t)‖ +
        ‖fderiv ℝ (extChartAt I p' ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I p' ∘ x) t)‖)
        0 l (Icc c b)) :
    ∀ᶠ T in l, (∀ t ∈ Icc a b, stripBlend I p p' u x w T (0, t) = extChartAt I p (u (T, t)) ∧
        stripBlend I p p' u x w T (1, t) = extChartAt I p (x t)) ∧
      ∀ t ∈ Icc c' b, ∀ r ∈ Icc (0 : ℝ) 1,
        (extChartAt I p).symm (stripBlend I p p' u x w T (r, t)) =
          (extChartAt I p').symm
            ((1 - r) • extChartAt I p' (u (T, t)) + r • extChartAt I p' (x t)) := by
  obtain ⟨_, _, δ, hδ, _, hm⟩ :=
    stripBlend_estimates hac hw hwI hw0 hx hxs hxs' hu hsrc hconv hsrc' hconv'
  filter_upwards [hm δ ⟨hδ, le_rfl⟩, hsrc'] with T hT hTs'
  refine ⟨fun t ht ↦ ⟨stripBlend_zero ?_, stripBlend_one ?_⟩, fun t ht r hr ↦ ?_⟩
  · by_cases hct : c ≤ t
    exacts [.inl (hTs' t ⟨hct, ht.2⟩), .inr (hw0 t (not_le.1 hct).le)]
  · by_cases hct : c ≤ t
    exacts [.inl (hxs' t ⟨hct, ht.2⟩), .inr (hw0 t (not_le.1 hct).le)]
  · exact extChartAt_symm_stripBlend_of_eq_one (hw1 t ht.1)
      ((hT (r, t) ⟨hr, hac.trans hcc' |>.trans ht.1, ht.2⟩).2.2.2.2 (hcc'.trans ht.1))

/-- Under the hypotheses of `exists_isCompact_eventually_stripBlend`, the blended strip maps, read
back on `M`, converge to the loop `x` uniformly on the strip: for every neighbourhood `W` of the
diagonal of `M`, for `T` far out, `(e.symm (g T (r, t)), x t) ∈ W` for all
`(r, t) ∈ [0, 1] × [a, b]`. -/
theorem eventually_extChartAt_symm_stripBlend_mem [FiniteDimensional ℝ E] {c : ℝ} (hac : a ≤ c)
    {l : Filter ℝ} {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hwI : ∀ t ∈ Icc a b, w t ∈ Icc (0 : ℝ) 1)
    (hw0 : ∀ t ≤ c, w t = 0) (hx : ContMDiff 𝓘(ℝ) I ∞ x)
    (hxs : ∀ t ∈ Icc a b, x t ∈ (extChartAt I p).source)
    (hxs' : ∀ t ∈ Icc c b, x t ∈ (extChartAt I p').source)
    (hu : ∀ᶠ s in l, ∀ t ∈ Icc a b, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ u (s, t))
    (hsrc : ∀ᶠ s in l, ∀ t ∈ Icc a b, u (s, t) ∈ (extChartAt I p).source)
    (hconv : TendstoUniformlyOn (fun s t ↦ ‖extChartAt I p (u (s, t)) - extChartAt I p (x t)‖ +
        ‖fderiv ℝ (extChartAt I p ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I p ∘ x) t)‖)
        0 l (Icc a b))
    (hsrc' : ∀ᶠ s in l, ∀ t ∈ Icc c b, u (s, t) ∈ (extChartAt I p').source)
    (hconv' : TendstoUniformlyOn (fun s t ↦
        ‖extChartAt I p' (u (s, t)) - extChartAt I p' (x t)‖ +
        ‖fderiv ℝ (extChartAt I p' ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I p' ∘ x) t)‖)
        0 l (Icc c b))
    {W : Set (M × M)} (hW : W ∈ 𝓝ˢ (diagonal M)) :
    ∀ᶠ T in l, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
      ((extChartAt I p).symm (stripBlend I p p' u x w T z), x z.2) ∈ W := by
  obtain ⟨-, -, -, -, -, hε⟩ :=
    exists_isCompact_eventually_stripBlend hac hw hwI hw0 hx hxs hxs' hu hsrc hconv hsrc' hconv'
  exact eventually_extChartAt_symm_mem_of_norm_sub_le (Z := Icc (0 : ℝ) 1 ×ˢ Icc a b)
    hx.continuous isCompact_Icc hxs
    (fun z hz ↦ hz.2) (fun ε hε' ↦ (hε ε hε').mono fun T hT z hz ↦ (hT z hz).2) hW

end SymplecticGeometry.Floer

end
