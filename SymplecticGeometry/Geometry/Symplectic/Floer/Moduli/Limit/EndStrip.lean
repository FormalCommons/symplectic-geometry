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
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import Mathlib.Analysis.Calculus.MeanValue
import SymplecticGeometry.Analysis.Calculus.FDeriv.LineMap
import SymplecticGeometry.Analysis.Normed.Operator.TendstoUniformlyOn
import SymplecticGeometry.Geometry.Manifold.TendstoInChart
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
  that for `T` large their hypotheses hold. It needs only that `e' (u (T, ·)) → e' (x)`
  uniformly on `[c, b]`, through `eventually_extChartAt_symm_segment_mem_source`: for `T`
  large, `e'.symm` sends the segment from `e' (u (T, t))` to `e' (x t)` into the source of `e`.
* `exists_isCompact_eventually_stripBlend`, `eventually_extChartAt_symm_stripBlend_mem`: the
  analogues of the estimates above, if moreover the loops `u (T, ·)` converge to `x` in `C¹` in
  the chart `e'` on `[c, b]`.

Both families of estimates come from pointwise bounds in a normed space. The blended map is
`lineMap ℓ(r, t) (e (e'.symm ℓ'(r, t))) (w t)`, so its smoothness, its distance to `e (x t)` and
its partial derivatives come from `ContDiffAt.lineMap_of_mem_tsupport`,
`norm_lineMap_sub_le_max` and `norm_fderiv_lineMap_sub_apply_le` of
`SymplecticGeometry/Analysis/Calculus/FDeriv/LineMap.lean`. The second map need only be
controlled on the closed support of `w`, which lies in `[c, b]`: there the segment `ℓ'(r, t)`
lies in a ball around `e' (x t)` of a fixed radius on which the transition map `e ∘ e'.symm` is
smooth with bounded derivative, so the mean value theorem bounds its distance to `e (x t)`.

Both maps use `TendstoUniformlyOn.eventually_norm_sub_le_and_norm_apply_sub_le` to unpack the
`C¹` convergence, and `SymplecticGeometry.eventually_extChartAt_symm_mem_of_norm_sub_le` to turn
convergence in a chart into uniform convergence on `M`. Both read the limit loop in a chart by
Tau Ceti's `ContMDiff.contDiffOn_extChartAt_comp`.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1 (finite-energy Floer
  trajectories and their ends)
-/

public section

open Filter Function Metric Set Topology
open AffineMap (lineMap)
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

/-- The linear interpolation `lineMap (A t) (X t) r` between two loops in a normed space. -/
private noncomputable def linInterp (A X : ℝ → E) (z : ℝ × ℝ) : E :=
  lineMap (A z.2) (X z.2) z.1

private theorem hasDerivAt_linInterp_snd {r t : ℝ} {dA dX : E} (hA : HasDerivAt A dA t)
    (hX : HasDerivAt X dX t) :
    HasDerivAt (fun t ↦ linInterp A X (r, t)) ((1 - r) • dA + r • dX) t := by
  simp only [linInterp, AffineMap.lineMap_apply_module]
  exact (hA.const_smul (1 - r)).add (hX.const_smul r)

private theorem contDiffAt_linInterp {n : WithTop ℕ∞} {z : ℝ × ℝ} (hA : ContDiffAt ℝ n A z.2)
    (hX : ContDiffAt ℝ n X z.2) : ContDiffAt ℝ n (linInterp A X) z :=
  ContDiffAt.lineMap (hA.comp z contDiffAt_snd) (hX.comp z contDiffAt_snd) contDiffAt_fst

private theorem fderiv_linInterp_fst {z : ℝ × ℝ} (hd : DifferentiableAt ℝ (linInterp A X) z) :
    fderiv ℝ (linInterp A X) z (1, 0) = X z.2 - A z.2 := by
  rw [TauCeti.fderiv_apply_mk_one_zero hd]
  exact (AffineMap.hasDerivAt_lineMap (a := A z.2) (b := X z.2) (x := z.1)).deriv

private theorem fderiv_linInterp_snd {z : ℝ × ℝ} (hd : DifferentiableAt ℝ (linInterp A X) z)
    {dA dX : E} (hA : HasDerivAt A dA z.2) (hX : HasDerivAt X dX z.2) :
    fderiv ℝ (linInterp A X) z (0, 1) = (1 - z.1) • dA + z.1 • dX := by
  rw [(TauCeti.hasDerivAt_slice_right hd).deriv.symm, (hasDerivAt_linInterp_snd hA hX).deriv]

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
    have h := AffineMap.hasDerivAt_lineMap (a := P) (b := Q) (x := r)
    simp only [funext (AffineMap.lineMap_apply_module P Q)] at h
    exact h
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
  have h : corrInterp A X τ A' X' a b z - X z.2 = (lineMap (A z.2) (X z.2) z.1 - X z.2) +
      ((z.2 - a) / (b - a)) •
        (τ ((1 - z.1) • A' + z.1 • X') - ((1 - z.1) • A b + z.1 • X b)) := by
    simp only [corrInterp, AffineMap.lineMap_apply_module]; module
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa using norm_lineMap_sub_le_max (A z.2) (X z.2) (X z.2) hr.1 hr.2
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

variable {G : ℝ × ℝ → E} {w : ℝ → ℝ}

/-- **Pointwise estimates for the blend.** Let `z = (r, t)` with `r ∈ [0, 1]` and
`w t ∈ [0, 1]`, and let `|w' t| ≤ W`. Suppose that, when `t` lies in the closed support of `w`,
the map `G` is smooth at `z`, `G z` lies within `ρ₀` of `X t`, and the partial derivatives of `G`
at `z` along `r` and `t` have norms at most `ρ₁` and `ρ₂`. Then the blend
`z ↦ lineMap (linInterp A X z) (G z) (w z.2)` is smooth at `z`, and its distance to `X t` and
its two partial derivatives at `z` are bounded as stated. -/
private theorem lineMap_linInterp_estimates {z : ℝ × ℝ} (hr : z.1 ∈ Icc (0 : ℝ) 1)
    (hwI : w z.2 ∈ Icc (0 : ℝ) 1) (hA : ContDiffAt ℝ ∞ A z.2) (hX : ContDiffAt ℝ ∞ X z.2)
    (hw : ContDiffAt ℝ ∞ w z.2) {dA dX : E} (hdA : HasDerivAt A dA z.2)
    (hdX : HasDerivAt X dX z.2) {ρ₀ ρ₁ ρ₂ W : ℝ} (hρ₀ : 0 ≤ ρ₀) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂)
    (hW : |deriv w z.2| ≤ W)
    (hG : z.2 ∈ tsupport w → ContDiffAt ℝ ∞ G z ∧ ‖G z - X z.2‖ ≤ ρ₀ ∧
      ‖fderiv ℝ G z (1, 0)‖ ≤ ρ₁ ∧ ‖fderiv ℝ G z (0, 1)‖ ≤ ρ₂) :
    ContDiffAt ℝ ∞ (fun z ↦ lineMap (linInterp A X z) (G z) (w z.2)) z ∧
      ‖lineMap (linInterp A X z) (G z) (w z.2) - X z.2‖ ≤ ‖A z.2 - X z.2‖ + ρ₀ ∧
      ‖fderiv ℝ (fun z ↦ lineMap (linInterp A X z) (G z) (w z.2)) z (1, 0)‖ ≤
        ‖A z.2 - X z.2‖ + ρ₁ + W * (ρ₀ + ‖A z.2 - X z.2‖) ∧
      ‖fderiv ℝ (fun z ↦ lineMap (linInterp A X z) (G z) (w z.2)) z (0, 1)‖ ≤
        ‖dX‖ + ‖dA - dX‖ + ρ₂ + W * (ρ₀ + ‖A z.2 - X z.2‖) := by
  have hℓ : ContDiffAt ℝ ∞ (linInterp A X) z := contDiffAt_linInterp hA hX
  have hℓd := hℓ.differentiableAt (by simp)
  -- The weight read on the strip, `(r, t) ↦ w t`, has derivative of norm at most `W`.
  have hc : HasFDerivAt (fun z : ℝ × ℝ ↦ w z.2)
      (deriv w z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (hw.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_snd
  have hcW : ‖fderiv ℝ (fun z : ℝ × ℝ ↦ w z.2) z‖ ≤ W := by
    rw [hc.fderiv, norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ ℝ)).trans hW
  have hW0 : 0 ≤ W := (abs_nonneg _).trans hW
  have hlin : ‖linInterp A X z - X z.2‖ ≤ ‖A z.2 - X z.2‖ := by
    simpa [linInterp] using norm_lineMap_sub_le_max (A z.2) (X z.2) (X z.2) hr.1 hr.2
  have hsupp (h : z ∈ tsupport fun z : ℝ × ℝ ↦ w z.2) : z.2 ∈ tsupport w :=
    tsupport_comp_subset_preimage w continuous_snd h
  have hsnd := norm_smul_linInterp_snd_le hr dA dX
  refine ⟨hℓ.lineMap_of_mem_tsupport (fun h ↦ (hG (hsupp h)).1) (hw.comp z contDiffAt_snd), ?_⟩
  by_cases hz : z ∈ tsupport fun z : ℝ × ℝ ↦ w z.2
  · obtain ⟨hGc, h₀, h₁, h₂⟩ := hG (hsupp hz)
    have hGℓ : ‖G z - linInterp A X z‖ ≤ ρ₀ + ‖A z.2 - X z.2‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ (X z.2) _).trans
        (add_le_add h₀ (by rw [norm_sub_rev]; exact hlin))
    have hd (v : ℝ × ℝ) := norm_fderiv_lineMap_sub_apply_le 0 hℓd
      (hGc.differentiableAt (by simp)) hc.differentiableAt hwI.1 hwI.2 hcW v
    simp only [sub_zero] at hd
    have hv₁ : ‖((1 : ℝ), (0 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    have hv₂ : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
    refine ⟨(norm_lineMap_sub_le_max _ _ _ hwI.1 hwI.2).trans
      (max_le (by linarith) (by linarith [norm_nonneg (A z.2 - X z.2)])),
      (hd (1, 0)).trans ?_, (hd (0, 1)).trans ?_⟩
    · rw [fderiv_linInterp_fst hℓd, norm_sub_rev, hv₁, mul_one]
      have := mul_le_mul_of_nonneg_left hGℓ hW0
      have := max_le_add_of_nonneg (norm_nonneg (A z.2 - X z.2)) (norm_nonneg (fderiv ℝ G z (1, 0)))
      linarith
    · rw [fderiv_linInterp_snd hℓd hdA hdX, hv₂, mul_one]
      have := mul_le_mul_of_nonneg_left hGℓ hW0
      have := max_le_add_of_nonneg (norm_nonneg ((1 - z.1) • dA + z.1 • dX))
        (norm_nonneg (fderiv ℝ G z (0, 1)))
      linarith
  · have h0 := notMem_tsupport_iff_eventuallyEq.1 hz
    have hcz : w z.2 = 0 := h0.eq_of_nhds
    have hf := (hℓd.hasFDerivAt.lineMap_of_eventuallyEq_zero (g := G) h0).fderiv
    have hρ : 0 ≤ W * (ρ₀ + ‖A z.2 - X z.2‖) := by positivity
    rw [hf, hcz, AffineMap.lineMap_apply_zero, fderiv_linInterp_fst hℓd,
      fderiv_linInterp_snd hℓd hdA hdX, norm_sub_rev (X z.2)]
    exact ⟨by linarith, by linarith, by linarith⟩

/-- **Estimates for a map composed with the interpolation.** Let `z = (r, t)` with `r ∈ [0, 1]`,
let `τ` be smooth, with derivative of norm at most `L`, on the closed ball of radius `ρ` around
`X t`, and let `‖A t - X t‖ ≤ η ≤ ρ`, `‖dX‖ ≤ B` and `‖dA - dX‖ ≤ 1`. Then
`τ ∘ linInterp A X` is smooth at `z`, its distance to `τ (X t)` and its derivative along `r`
there have norms at most `L * η`, and its derivative along `t` has norm at most `L * (B + 1)`. -/
private theorem comp_linInterp_estimates {z : ℝ × ℝ} (hr : z.1 ∈ Icc (0 : ℝ) 1) {ρ L η B : ℝ}
    (hL : 0 ≤ L) (hτc : ∀ y ∈ closedBall (X z.2) ρ, ContDiffAt ℝ ∞ τ y)
    (hτL : ∀ y ∈ closedBall (X z.2) ρ, ‖fderiv ℝ τ y‖ ≤ L) (hAX : ‖A z.2 - X z.2‖ ≤ η)
    (hηρ : η ≤ ρ) (hA : ContDiffAt ℝ ∞ A z.2) (hX : ContDiffAt ℝ ∞ X z.2) {dA dX : E}
    (hdA : HasDerivAt A dA z.2) (hdX : HasDerivAt X dX z.2) (hB : ‖dX‖ ≤ B)
    (hdAX : ‖dA - dX‖ ≤ 1) :
    ContDiffAt ℝ ∞ (τ ∘ linInterp A X) z ∧ ‖τ (linInterp A X z) - τ (X z.2)‖ ≤ L * η ∧
      ‖fderiv ℝ (τ ∘ linInterp A X) z (1, 0)‖ ≤ L * η ∧
      ‖fderiv ℝ (τ ∘ linInterp A X) z (0, 1)‖ ≤ L * (B + 1) := by
  have hcℓ : ContDiffAt ℝ ∞ (linInterp A X) z := contDiffAt_linInterp hA hX
  have hdℓ := hcℓ.differentiableAt (by simp)
  have hlin : ‖linInterp A X z - X z.2‖ ≤ ‖A z.2 - X z.2‖ := by
    simpa [linInterp] using norm_lineMap_sub_le_max (A z.2) (X z.2) (X z.2) hr.1 hr.2
  have hball : linInterp A X z ∈ closedBall (X z.2) ρ := by
    rw [mem_closedBall, dist_eq_norm]
    exact hlin.trans (hAX.trans hηρ)
  have hfG : fderiv ℝ (τ ∘ linInterp A X) z =
      (fderiv ℝ τ (linInterp A X z)).comp (fderiv ℝ (linInterp A X) z) :=
    fderiv_comp z ((hτc _ hball).differentiableAt (by simp)) hdℓ
  refine ⟨(hτc _ hball).comp z hcℓ, ?_, ?_, ?_⟩
  · exact (Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun y hy ↦ (hτc y hy).differentiableAt (by simp)) hτL (convex_closedBall _ _)
      (mem_closedBall_self ((norm_nonneg _).trans (hAX.trans hηρ))) hball).trans
      (mul_le_mul_of_nonneg_left (hlin.trans hAX) hL)
  · rw [hfG, ContinuousLinearMap.comp_apply, fderiv_linInterp_fst hdℓ]
    exact ((fderiv ℝ τ _).le_opNorm _).trans
      (mul_le_mul (hτL _ hball) (by rwa [norm_sub_rev]) (norm_nonneg _) hL)
  · rw [hfG, ContinuousLinearMap.comp_apply, fderiv_linInterp_snd hdℓ hdA hdX]
    exact ((fderiv ℝ τ _).le_opNorm _).trans (mul_le_mul (hτL _ hball)
      ((norm_smul_linInterp_snd_le hr _ _).trans (add_le_add hB hdAX)) (norm_nonneg _) hL)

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

private theorem stripBlend_eq_lineMap (w : ℝ → ℝ) :
    stripBlend I p p' u x w T = fun z ↦
      lineMap (linInterp (fun t ↦ extChartAt I p (u (T, t))) (extChartAt I p ∘ x) z)
        ((extChartAt I p ∘ (extChartAt I p').symm ∘
          linInterp (fun t ↦ extChartAt I p' (u (T, t))) (extChartAt I p' ∘ x)) z) (w z.2) := by
  funext z
  simp only [stripBlend_def, linInterp, AffineMap.lineMap_apply_module, comp_apply]

variable [I.Boundaryless]

/-- The curve `x` over `[c, b]`, read in `e' = extChartAt I p'`, has a closed thickening inside
the source of the transition map `e ∘ e'.symm`, `e = extChartAt I p`, which is open. -/
private theorem exists_cthickening_subset_trans_source {c : ℝ} (hx : Continuous x)
    (hxs : ∀ t ∈ Icc c b, x t ∈ (extChartAt I p).source)
    (hxs' : ∀ t ∈ Icc c b, x t ∈ (extChartAt I p').source) :
    IsOpen ((extChartAt I p').symm ≫ extChartAt I p).source ∧ ∃ ρ > 0,
      cthickening ρ ((extChartAt I p' ∘ x) '' Icc c b) ⊆
        ((extChartAt I p').symm ≫ extChartAt I p).source := by
  have hO : IsOpen ((extChartAt I p').symm ≫ extChartAt I p).source := by
    rw [PartialEquiv.trans_source]
    exact (continuousOn_extChartAt_symm p').isOpen_inter_preimage (isOpen_extChartAt_target p')
      (isOpen_extChartAt_source p)
  refine ⟨hO, (isCompact_Icc.image_of_continuousOn ((continuousOn_extChartAt p').comp
    hx.continuousOn fun t ht ↦ hxs' t ht)).exists_cthickening_subset_open hO ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rw [PartialEquiv.trans_source]
  exact ⟨(extChartAt I p').map_source (hxs' t ht), by
    simp only [mem_preimage, comp_apply, (extChartAt I p').left_inv (hxs' t ht)]; exact hxs t ht⟩

/-- Let `x` be continuous, with `x t` in the sources of `e = extChartAt I p` and
`e' = extChartAt I p'` for `t ∈ [c, b]`, and let `e' (u (T, t)) → e' (x t)` uniformly on
`[c, b]` along `l`. Then for `T` far out, `e'.symm` sends each point
`(1 - r) • e' (u (T, t)) + r • e' (x t)`, `r ∈ [0, 1]`, `t ∈ [c, b]`, into the source of `e`. -/
theorem eventually_extChartAt_symm_segment_mem_source {c : ℝ} {l : Filter ℝ} (hx : Continuous x)
    (hxs : ∀ t ∈ Icc c b, x t ∈ (extChartAt I p).source)
    (hxs' : ∀ t ∈ Icc c b, x t ∈ (extChartAt I p').source)
    (hconv : TendstoUniformlyOn (fun s t ↦ extChartAt I p' (u (s, t)))
      (fun t ↦ extChartAt I p' (x t)) l (Icc c b)) :
    ∀ᶠ T in l, ∀ t ∈ Icc c b, ∀ r ∈ Icc (0 : ℝ) 1,
      (extChartAt I p').symm ((1 - r) • extChartAt I p' (u (T, t)) + r • extChartAt I p' (x t)) ∈
        (extChartAt I p).source := by
  obtain ⟨-, ρ, hρ, hρO⟩ := exists_cthickening_subset_trans_source hx hxs hxs'
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv ρ hρ] with T hT t ht r hr
  have hball : (1 - r) • extChartAt I p' (u (T, t)) + r • extChartAt I p' (x t) ∈
      closedBall ((extChartAt I p' ∘ x) t) ρ := by
    have h := (hT t ht).le
    rw [dist_eq_norm, norm_sub_rev] at h
    rw [mem_closedBall, dist_eq_norm, ← AffineMap.lineMap_apply_module, comp_apply]
    exact (norm_lineMap_sub_le_max _ _ _ hr.1 hr.2).trans (by simpa using h)
  have h := hρO (closedBall_subset_cthickening (mem_image_of_mem _ ht) ρ hball)
  rw [PartialEquiv.trans_source] at h
  exact h.2

/-- **The sides of the blended strip map.** Let `c ≤ c'`, let the weight `w` vanish for `t ≤ c`
and be `1` on `[c', b]`, let `x` be continuous with `x t` in the sources of `e = extChartAt I p`
and `e' = extChartAt I p'` for `t ∈ [c, b]`, and for `s` far out along `l` let `u (s, t)` lie in
the source of `e'` for `t ∈ [c, b]`, with `e' (u (s, t)) → e' (x t)` uniformly on `[c, b]`. Then
for `T` far out, the blended strip map is `u (T, ·)` read in `e` at `r = 0` and `x` read in `e`
at `r = 1`, for `t ≤ b`; and for `t ∈ [c', b]` and `r ∈ [0, 1]`, read back on `M`, it is the
interpolation in `e'`, read back on `M`. (For `t ≤ c` it is the interpolation in `e`, by
`stripBlend_of_eq_zero`.) -/
theorem eventually_stripBlend_sides {c c' : ℝ} (hcc' : c ≤ c') {l : Filter ℝ} {w : ℝ → ℝ}
    (hw0 : ∀ t ≤ c, w t = 0) (hw1 : ∀ t ∈ Icc c' b, w t = 1) (hx : Continuous x)
    (hxs : ∀ t ∈ Icc c b, x t ∈ (extChartAt I p).source)
    (hxs' : ∀ t ∈ Icc c b, x t ∈ (extChartAt I p').source)
    (hsrc' : ∀ᶠ s in l, ∀ t ∈ Icc c b, u (s, t) ∈ (extChartAt I p').source)
    (hconv' : TendstoUniformlyOn (fun s t ↦ extChartAt I p' (u (s, t)))
      (fun t ↦ extChartAt I p' (x t)) l (Icc c b)) :
    ∀ᶠ T in l, (∀ t ≤ b, stripBlend I p p' u x w T (0, t) = extChartAt I p (u (T, t)) ∧
        stripBlend I p p' u x w T (1, t) = extChartAt I p (x t)) ∧
      ∀ t ∈ Icc c' b, ∀ r ∈ Icc (0 : ℝ) 1,
        (extChartAt I p).symm (stripBlend I p p' u x w T (r, t)) =
          (extChartAt I p').symm
            ((1 - r) • extChartAt I p' (u (T, t)) + r • extChartAt I p' (x t)) := by
  filter_upwards [eventually_extChartAt_symm_segment_mem_source hx hxs hxs' hconv', hsrc']
    with T hT hTs'
  refine ⟨fun t ht ↦ ⟨stripBlend_zero ?_, stripBlend_one ?_⟩, fun t ht r hr ↦ ?_⟩
  · by_cases hct : c ≤ t
    exacts [.inl (hTs' t ⟨hct, ht⟩), .inr (hw0 t (not_le.1 hct).le)]
  · by_cases hct : c ≤ t
    exacts [.inl (hxs' t ⟨hct, ht⟩), .inr (hw0 t (not_le.1 hct).le)]
  · exact extChartAt_symm_stripBlend_of_eq_one (hw1 t ht) (hT t ⟨hcc'.trans ht.1, ht.2⟩ r hr)

variable [IsManifold I ∞ M]

omit [I.Boundaryless] in
/-- If `u` is smooth at `(s, t)` with `u (s, t)` in the source of `e = extChartAt I q`, then
`t ↦ e (u (s, t))` is smooth at `t`, with derivative the partial derivative of `e ∘ u` along
`t`. -/
private theorem contDiffAt_extChartAt_comp_slice {q : M} {s t : ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ u (s, t)) (hs : u (s, t) ∈ (extChartAt I q).source) :
    ContDiffAt ℝ ∞ (fun t ↦ extChartAt I q (u (s, t))) t ∧
      HasDerivAt (fun t ↦ extChartAt I q (u (s, t)))
        (fderiv ℝ (extChartAt I q ∘ u) (s, t) (0, 1)) t := by
  have hcu : ContDiffAt ℝ ∞ (extChartAt I q ∘ u) (s, t) := contMDiffAt_iff_contDiffAt.1
    ((contMDiffAt_extChartAt' (by rw [← extChartAt_source I]; exact hs)).comp _ hu)
  exact ⟨hcu.comp t (contDiffAt_const.prodMk contDiffAt_id),
    TauCeti.hasDerivAt_slice_right (hcu.differentiableAt (by simp))⟩

/-- The transition map `τ = e ∘ e'.symm`, `e = extChartAt I p`, `e' = extChartAt I p'`, is
smooth with derivative of norm at most a constant `L ≥ 0` on the closed balls of some radius
`ρ > 0` around the points `e' (x t)`, `t ∈ [c, b]`. -/
private theorem exists_closedBall_transition_bound [FiniteDimensional ℝ E] {c : ℝ}
    (hx : Continuous x)
    (hxs : ∀ t ∈ Icc c b, x t ∈ (extChartAt I p).source)
    (hxs' : ∀ t ∈ Icc c b, x t ∈ (extChartAt I p').source) :
    ∃ ρ > 0, ∃ L ≥ 0, ∀ t ∈ Icc c b, ∀ y ∈ closedBall (extChartAt I p' (x t)) ρ,
      ContDiffAt ℝ ∞ (extChartAt I p ∘ (extChartAt I p').symm) y ∧
        ‖fderiv ℝ (extChartAt I p ∘ (extChartAt I p').symm) y‖ ≤ L := by
  obtain ⟨hO, ρ, hρ, hρO⟩ := exists_cthickening_subset_trans_source hx hxs hxs'
  have hτO : ContDiffOn ℝ ∞ (extChartAt I p ∘ (extChartAt I p').symm)
      ((extChartAt I p').symm ≫ extChartAt I p).source := contDiffOn_ext_coord_change p p'
  obtain ⟨L, hL⟩ := (isCompact_Icc.image_of_continuousOn ((continuousOn_extChartAt p').comp
    hx.continuousOn fun t ht ↦ hxs' t ht)).cthickening.exists_bound_of_continuousOn
    ((hτO.continuousOn_fderiv_of_isOpen hO (by simp)).mono hρO)
  refine ⟨ρ, hρ, max L 0, le_max_right _ _, fun t ht y hy ↦ ?_⟩
  have hy' := closedBall_subset_cthickening (mem_image_of_mem (extChartAt I p' ∘ x) ht) ρ hy
  exact ⟨hτO.contDiffAt (hO.mem_nhds (hρO hy')), (hL y hy').trans (le_max_left _ _)⟩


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
    obtain ⟨hcA, hdA⟩ := contDiffAt_extChartAt_comp_slice (hTu _ hz.2) (hTs _ hz.2)
    have hcX : ContDiffAt ℝ ∞ (e ∘ x) z.2 := hex.contDiffAt (hxO.mem_nhds (hxs _ hz.2))
    have hcτ : ContDiffAt ℝ ∞ τ ((1 - z.1) • e' (u (T, b)) + z.1 • X') :=
      hτO.contDiffAt (hO.mem_nhds (hTn z.1 hz.1).1)
    exact ⟨contDiffAt_corrInterp hcA hcX hcτ, hdA, (hcX.differentiableAt (by simp)).hasDerivAt,
      hcτ.differentiableAt (by simp), (hTn z.1 hz.1).2⟩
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
  exact eventually_extChartAt_symm_mem_of_norm_sub_le (π := Prod.snd)
    (s := Icc (0 : ℝ) 1 ×ˢ Icc a b)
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
      ‖stripBlend I p p' u x w T z - extChartAt I p (x z.2)‖ ≤ κ * η := by
  set e := extChartAt I p
  set e' := extChartAt I p'
  have hcab : ∀ t ∈ Icc c b, t ∈ Icc a b := fun t ht ↦ ⟨hac.trans ht.1, ht.2⟩
  -- The closed support of the weight lies in `[c, ∞)`.
  have hsupp : tsupport w ⊆ Ici c := closure_minimal
    (fun t ht ↦ le_of_not_gt fun h ↦ (mem_support.1 ht) (hw0 t h.le)) isClosed_Ici
  -- Bounds for the transition map, the derivatives of the loop in both charts and the weight.
  obtain ⟨ρ, hρ, L, hL, hτ⟩ := exists_closedBall_transition_bound hx.continuous
    (fun t ht ↦ hxs t (hcab t ht)) hxs'
  have hex := hx.contDiffOn_extChartAt_comp p
  have hex' := hx.contDiffOn_extChartAt_comp p'
  have hxO : IsOpen (x ⁻¹' e.source) := (isOpen_extChartAt_source p).preimage hx.continuous
  have hxO' : IsOpen (x ⁻¹' e'.source) := (isOpen_extChartAt_source p').preimage hx.continuous
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hex.continuousOn_deriv_of_isOpen hxO (by simp)).mono fun t ht ↦ hxs t ht)
  obtain ⟨B', hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hex'.continuousOn_deriv_of_isOpen hxO' (by simp)).mono hxs')
  obtain ⟨W, hW⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc a b)
    (hw.continuous_deriv (by simp)).continuousOn
  have hW0 : 0 ≤ max W 0 := le_max_right _ _
  refine ⟨1 + L + max W 0 * (L + 1), by positivity, min 1 ρ, by positivity,
    max B 0 + 1 + L * (max B' 0 + 1) + max W 0 * (L + 1), fun η hη ↦ ?_⟩
  have hη1 : η ≤ 1 := hη.2.trans (min_le_left _ _)
  have hηρ : η ≤ ρ := hη.2.trans (min_le_right _ _)
  filter_upwards [hu, hsrc, hsrc', hconv.eventually_norm_sub_le_and_norm_apply_sub_le hη.1,
    hconv'.eventually_norm_sub_le_and_norm_apply_sub_le hη.1] with T hTu hTs hTs' hT hT' z hz
  obtain ⟨hcA, hdA⟩ := contDiffAt_extChartAt_comp_slice (hTu _ hz.2) (hTs _ hz.2)
  have hcX : ContDiffAt ℝ ∞ (e ∘ x) z.2 := hex.contDiffAt (hxO.mem_nhds (hxs _ hz.2))
  -- Where the weight is not locally zero, the map blended into is controlled by `hτ`.
  set G := e ∘ e'.symm ∘ linInterp (fun t ↦ e' (u (T, t))) (e' ∘ x)
  have hG (hts : z.2 ∈ tsupport w) : ContDiffAt ℝ ∞ G z ∧ ‖G z - (e ∘ x) z.2‖ ≤ L * η ∧
      ‖fderiv ℝ G z (1, 0)‖ ≤ L * η ∧ ‖fderiv ℝ G z (0, 1)‖ ≤ L * (max B' 0 + 1) := by
    have ht : z.2 ∈ Icc c b := ⟨hsupp hts, hz.2.2⟩
    obtain ⟨hcA', hdA'⟩ := contDiffAt_extChartAt_comp_slice (hTu _ hz.2) (hTs' _ ht)
    have hcX' : ContDiffAt ℝ ∞ (e' ∘ x) z.2 := hex'.contDiffAt (hxO'.mem_nhds (hxs' _ ht))
    have h := comp_linInterp_estimates (τ := e ∘ e'.symm) hz.1 hL (fun y hy ↦ (hτ _ ht y hy).1)
      (fun y hy ↦ (hτ _ ht y hy).2) (hT' _ ht).1 hηρ hcA' hcX' hdA'
      (hcX'.differentiableAt (by simp)).hasDerivAt ((hB' _ ht).trans (le_max_left _ 0))
      ((hT' _ ht).2.trans hη1)
    rwa [comp_apply, comp_apply, comp_apply, e'.left_inv (hxs' _ ht)] at h
  obtain ⟨hc, h₀, h₁, h₂⟩ := lineMap_linInterp_estimates hz.1 (hwI _ hz.2) hcA hcX
    hw.contDiffAt hdA (hcX.differentiableAt (by simp)).hasDerivAt (mul_nonneg hL hη.1.le)
    (mul_nonneg hL hη.1.le) (by positivity)
    ((Real.norm_eq_abs _ ▸ hW _ hz.2).trans (le_max_left W 0)) hG
  rw [stripBlend_eq_lineMap]
  have hAX : ‖e (u (T, z.2)) - e (x z.2)‖ ≤ η := (hT _ hz.2).1
  have hdd : ‖fderiv ℝ (e ∘ u) (T, z.2) (0, 1) - deriv (e ∘ x) z.2‖ ≤ η := (hT _ hz.2).2
  have hBz : ‖deriv (e ∘ x) z.2‖ ≤ max B 0 := (hB _ hz.2).trans (le_max_left _ _)
  simp only [comp_apply] at h₀ h₁ h₂ hBz hdd ⊢
  have hWL : 0 ≤ max W 0 * (L + 1) := mul_nonneg hW0 (by linarith)
  have hW₁ := mul_le_mul_of_nonneg_left (by linarith : L * η + ‖e (u (T, z.2)) - e (x z.2)‖ ≤
    (L + 1) * η) hW0
  have hW₂ := mul_le_mul_of_nonneg_left hη1 hWL
  have hW₃ := mul_nonneg hWL hη.1.le
  refine ⟨hc, h₂.trans ?_, h₁.trans ?_, h₀.trans ?_⟩ <;> linarith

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
    obtain ⟨hc, hC, -, h⟩ := hT z hz
    refine ⟨hc, mem_cthickening_of_dist_le _ _ θ _ ⟨z.2, hz.2, rfl⟩ ?_, hC⟩
    rw [dist_eq_norm]
    exact h.trans (hη θ hθ).2
  · filter_upwards [hm _ (hη ε hε).1] with T hT z hz
    obtain ⟨-, -, h₁, h₂⟩ := hT z hz
    exact ⟨h₁.trans (hη ε hε).2, h₂.trans (hη ε hε).2⟩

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
  exact eventually_extChartAt_symm_mem_of_norm_sub_le (π := Prod.snd)
    (s := Icc (0 : ℝ) 1 ×ˢ Icc a b)
    hx.continuous isCompact_Icc hxs
    (fun z hz ↦ hz.2) (fun ε hε' ↦ (hε ε hε').mono fun T hT z hz ↦ (hT z hz).2) hW

end SymplecticGeometry.Floer

end
