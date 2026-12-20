/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# A corrected chart interpolation between a far loop and the limit loop on one strip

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
* `eventually_extChartAt_symm_stripInterpolation_right`: for `T` large, the hypotheses of the
  first and the last of these hold.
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

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999], Lecture 1 (finite-energy Floer
  trajectories and their ends)
-/

public section

open Filter Function Metric Set Topology TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry.Floer

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace HM]
  {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]

variable (I) in
/-- On the strip `[0, 1] × [a, b]`, the interpolation, read in the chart `e = extChartAt I p`,
between the loop `t ↦ u (T, t)` at `r = 0` and the loop `x` at `r = 1`,
`(1 - r) • e (u (T, t)) + r • e (x t)`, corrected by a term linear in `t` that vanishes at `t = a`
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

private theorem contDiffAt_corrInterp {n : WithTop ℕ∞} {z : ℝ × ℝ} (hA : ContDiffAt ℝ n A z.2)
    (hX : ContDiffAt ℝ n X z.2) (hτ : ContDiffAt ℝ n τ ((1 - z.1) • A' + z.1 • X')) :
    ContDiffAt ℝ n (corrInterp A X τ A' X' a b) z := by
  unfold corrInterp
  fun_prop

private theorem hasDerivAt_smul_add_smul (P Q : E) (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 - r) • P + r • Q) (Q - P) r := by
  have := ((hasDerivAt_id r).smul_const (Q - P)).const_add P
  convert this using 1
  · funext s; simp only [id]; module
  · simp

private theorem hasDerivAt_corrInterp_fst {r t : ℝ}
    (hτ : DifferentiableAt ℝ τ ((1 - r) • A' + r • X')) :
    HasDerivAt (fun r ↦ corrInterp A X τ A' X' a b (r, t))
      (X t - A t + ((t - a) / (b - a)) •
        (fderiv ℝ τ ((1 - r) • A' + r • X') (X' - A') - (X b - A b))) r := by
  simp only [corrInterp]
  exact (hasDerivAt_smul_add_smul (A t) (X t) r).add
    (((hτ.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_smul_add_smul A' X' r)).sub
      (hasDerivAt_smul_add_smul (A b) (X b) r)).const_smul ((t - a) / (b - a)))

private theorem hasDerivAt_corrInterp_snd {r t : ℝ} {dA dX : E} (hA : HasDerivAt A dA t)
    (hX : HasDerivAt X dX t) :
    HasDerivAt (fun t ↦ corrInterp A X τ A' X' a b (r, t))
      ((1 - r) • dA + r • dX + (1 / (b - a)) •
        (τ ((1 - r) • A' + r • X') - ((1 - r) • A b + r • X b))) t := by
  have hw : HasDerivAt (fun t : ℝ ↦ (t - a) / (b - a)) (1 / (b - a)) t :=
    ((hasDerivAt_id t).sub_const a).div_const _
  simp only [corrInterp]
  exact ((hA.const_smul (1 - r)).add (hX.const_smul r)).add (hw.smul_const _)

/-- The derivative along `r` of a map of `(r, t)` differentiable at `z`. -/
private theorem fderiv_apply_one_zero {f : ℝ × ℝ → E} {z : ℝ × ℝ} {v : E}
    (hf : DifferentiableAt ℝ f z) (hv : HasDerivAt (fun r ↦ f (r, z.2)) v z.1) :
    fderiv ℝ f z (1, 0) = v := by
  have h := fderiv_slice_left (f := f) (a := z.1) (b := z.2) hf
  rw [hv.hasFDerivAt.fderiv] at h
  simpa using (congrArg (fun L ↦ L 1) h).symm

/-- The derivative along `t` of a map of `(r, t)` differentiable at `z`. -/
private theorem fderiv_apply_zero_one {f : ℝ × ℝ → E} {z : ℝ × ℝ} {v : E}
    (hf : DifferentiableAt ℝ f z) (hv : HasDerivAt (fun t ↦ f (z.1, t)) v z.2) :
    fderiv ℝ f z (0, 1) = v := by
  have h := fderiv_slice_right (f := f) (a := z.1) (b := z.2) hf
  rw [hv.hasFDerivAt.fderiv] at h
  simpa using (congrArg (fun L ↦ L 1) h).symm

private theorem norm_sub_smul_add_smul_le {P Q Y : E} {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ‖Y - ((1 - r) • P + r • Q)‖ ≤ ‖Y - Q‖ + ‖P - Q‖ := by
  have h : Y - ((1 - r) • P + r • Q) = (Y - Q) - (1 - r) • (P - Q) := by module
  rw [h]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hr.1])

private theorem weight_mem_Icc (hab : a < b) {t : ℝ} (ht : t ∈ Icc a b) :
    (t - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (by linarith [ht.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [ht.2])⟩

private theorem norm_corrInterp_sub_le (hab : a < b) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b) :
    ‖corrInterp A X τ A' X' a b z - X z.2‖ ≤ ‖A z.2 - X z.2‖ +
      (‖τ ((1 - z.1) • A' + z.1 • X') - X b‖ + ‖A b - X b‖) := by
  obtain ⟨hr, ht⟩ := hz
  obtain ⟨hw₀, hw₁⟩ := weight_mem_Icc hab ht
  have h : corrInterp A X τ A' X' a b z - X z.2 = (1 - z.1) • (A z.2 - X z.2) +
      ((z.2 - a) / (b - a)) •
        (τ ((1 - z.1) • A' + z.1 • X') - ((1 - z.1) • A b + z.1 • X b)) := by
    simp only [corrInterp]; module
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hr.1])
  · rw [norm_smul, Real.norm_of_nonneg hw₀]
    exact (mul_le_of_le_one_left (norm_nonneg _) hw₁).trans (norm_sub_smul_add_smul_le hr)

private theorem norm_fderiv_corrInterp_fst_le (hab : a < b) {z : ℝ × ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b) (hd : DifferentiableAt ℝ (corrInterp A X τ A' X' a b) z)
    (hτ : DifferentiableAt ℝ τ ((1 - z.1) • A' + z.1 • X')) {L : ℝ}
    (hL : ‖fderiv ℝ τ ((1 - z.1) • A' + z.1 • X')‖ ≤ L) :
    ‖fderiv ℝ (corrInterp A X τ A' X' a b) z (1, 0)‖ ≤
      ‖A z.2 - X z.2‖ + (L * ‖X' - A'‖ + ‖A b - X b‖) := by
  obtain ⟨hw₀, hw₁⟩ := weight_mem_Icc hab hz.2
  rw [fderiv_apply_one_zero hd (hasDerivAt_corrInterp_fst hτ)]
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
  rw [fderiv_apply_zero_one hd (hasDerivAt_corrInterp_snd hA hX)]
  have h : (1 - z.1) • dA + z.1 • dX + (1 / (b - a)) •
      (τ ((1 - z.1) • A' + z.1 • X') - ((1 - z.1) • A b + z.1 • X b)) =
      dX + (1 - z.1) • (dA - dX) + (1 / (b - a)) •
        (τ ((1 - z.1) • A' + z.1 • X') - ((1 - z.1) • A b + z.1 • X b)) := by module
  rw [h]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
  · rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hr.1])
  · rw [norm_smul, Real.norm_of_nonneg (by have := sub_pos.2 hab; positivity), one_div,
      inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (norm_sub_smul_add_smul_le hr) (by linarith)

/-! ### The estimates on the strip -/

private theorem stripInterpolation_eq_corrInterp :
    stripInterpolation I p p' u x a b T = corrInterp (fun t ↦ extChartAt I p (u (T, t)))
      (extChartAt I p ∘ x) (extChartAt I p ∘ (extChartAt I p').symm)
      (extChartAt I p' (u (T, b))) (extChartAt I p' (x b)) a b := (rfl)

/-- Under `C⁰` convergence in the chart `extChartAt I p` at a point `t` where `x t` and,
eventually, `u (T, t)` lie in its source, the points `u (T, t)` tend to `x t`. -/
private theorem tendsto_apply_of_tendstoUniformlyOn {l : Filter ℝ} {s : Set ℝ} {t : ℝ}
    (ht : t ∈ s) (hxs : x t ∈ (extChartAt I p).source)
    (hsrc : ∀ᶠ T in l, u (T, t) ∈ (extChartAt I p).source)
    (hconv : TendstoUniformlyOn (fun s t ↦ ‖extChartAt I p (u (s, t)) - extChartAt I p (x t)‖ +
        ‖fderiv ℝ (extChartAt I p ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I p ∘ x) t)‖) 0 l s) :
    Tendsto (fun T ↦ u (T, t)) l (𝓝 (x t)) := by
  have hA : Tendsto (fun T ↦ extChartAt I p (u (T, t))) l (𝓝 (extChartAt I p (x t))) :=
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun _ ↦ le_add_of_nonneg_right (norm_nonneg _)) (hconv.tendsto_at ht))
  have h₁ := (continuousAt_extChartAt_symm'' ((extChartAt I p).map_source hxs)).tendsto.comp hA
  rw [(extChartAt I p).left_inv hxs] at h₁
  refine h₁.congr' ?_
  filter_upwards [hsrc] with T hT
  exact (extChartAt I p).left_inv hT

/-- For `T` far out, `u (T, b)` lies in the source of the second chart, so that the strip map at
`r = 0` is `u (T, ·)` read in the first chart (`stripInterpolation_zero`), and at the cut `t = b`
the strip map, read back on `M`, is the interpolation in the second chart, read back on `M`. -/
theorem eventually_extChartAt_symm_stripInterpolation_right (hab : a < b) {l : Filter ℝ}
    (hxs : x b ∈ (extChartAt I p).source) (hxb : x b ∈ (extChartAt I p').source)
    (hsrc : ∀ᶠ s in l, u (s, b) ∈ (extChartAt I p).source)
    (hconv : TendstoUniformlyOn (fun s t ↦ ‖extChartAt I p (u (s, t)) - extChartAt I p (x t)‖ +
        ‖fderiv ℝ (extChartAt I p ∘ u) (s, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (extChartAt I p ∘ x) t)‖)
        0 l (Icc a b)) :
    ∀ᶠ T in l, u (T, b) ∈ (extChartAt I p').source ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      (extChartAt I p).symm (stripInterpolation I p p' u x a b T (r, b)) =
        (extChartAt I p').symm
          ((1 - r) • extChartAt I p' (u (T, b)) + r • extChartAt I p' (x b)) := by
  have hub := tendsto_apply_of_tendstoUniformlyOn (s := Icc a b) ⟨hab.le, le_rfl⟩ hxs hsrc hconv
  have hP : ∀ᶠ w in 𝓝 (extChartAt I p' (x b)),
      (extChartAt I p').symm w ∈ (extChartAt I p).source :=
    (continuousAt_extChartAt_symm'' ((extChartAt I p').map_source hxb)).preimage_mem_nhds
      (by rw [(extChartAt I p').left_inv hxb]; exact (isOpen_extChartAt_source p).mem_nhds hxs)
  filter_upwards [hub ((isOpen_extChartAt_source p').mem_nhds hxb),
    Filter.Eventually.segment_of_prod_nhds
      (r := fun _ w ↦ (extChartAt I p').symm w ∈ (extChartAt I p).source)
      ((continuousAt_extChartAt' hxb).tendsto.comp hub) tendsto_const_nhds (hP.prod_inr l)]
    with T hT hT'
  exact ⟨hT, fun r hr ↦ extChartAt_symm_stripInterpolation_right hab.ne
    (hT' _ ⟨1 - r, r, sub_nonneg.2 hr.2, hr.1, by ring, rfl⟩)⟩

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
  have hconv' : ∀ ε > 0, ∀ᶠ T in l, ∀ t ∈ Icc a b, ‖e (u (T, t)) - e (x t)‖ ≤ ε ∧
      ‖fderiv ℝ (e ∘ u) (T, t) (0, 1) - deriv (e ∘ x) t‖ ≤ ε := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hconv ε hε] with T hT t ht
    have h := hT t ht
    rw [Pi.zero_apply, dist_zero_left, Real.norm_of_nonneg (by positivity)] at h
    have hD : fderiv ℝ (e ∘ u) (T, t) (0, 1) - deriv (e ∘ x) t =
        (fderiv ℝ (e ∘ u) (T, t) -
          (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (e ∘ x) t)) (0, 1) := by simp
    have hn := (fderiv ℝ (e ∘ u) (T, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (e ∘ x) t)).le_opNorm (0, 1)
    rw [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one, mul_one] at hn
    exact ⟨by linarith [norm_nonneg (fderiv ℝ (e ∘ u) (T, t) -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv (e ∘ x) t))], by
      rw [hD]; linarith [norm_nonneg (e (u (T, t)) - e (x t))]⟩
  -- The points `u (T, b)` tend to `x b`, so their images in `e'` tend to `X'`.
  have hub : Tendsto (fun T ↦ u (T, b)) l (𝓝 (x b)) :=
    tendsto_apply_of_tendstoUniformlyOn hbI (hxs b hbI) (hsrc.mono fun _ h ↦ h b hbI) hconv
  have hA'b : Tendsto (fun T ↦ e' (u (T, b))) l (𝓝 X') :=
    (continuousAt_extChartAt' hxb).tendsto.comp hub
  -- Near `X'`, the transition map is defined and smooth, with bounded derivative.
  set L := ‖fderiv ℝ τ X'‖ + 1
  have hnear : ∀ᶠ w in 𝓝 X', w ∈ O ∧ ‖fderiv ℝ τ w‖ ≤ L :=
    (hO.eventually_mem hX'O).and (((hτO.continuousOn_fderiv_of_isOpen hO (by simp)).continuousAt
      (hO.mem_nhds hX'O)).norm.eventually (eventually_le_nhds (lt_add_one _)))
  have hτc : ContinuousAt τ X' := hτO.continuousOn.continuousAt (hO.mem_nhds hX'O)
  have hseg : ∀ {P : E → Prop}, (∀ᶠ w in 𝓝 X', P w) → ∀ᶠ T in l, ∀ r ∈ Icc (0 : ℝ) 1,
      P ((1 - r) • e' (u (T, b)) + r • X') := fun {P} hP ↦
    (Filter.Eventually.segment_of_prod_nhds (r := fun _ w ↦ P w) hA'b tendsto_const_nhds
      (hP.prod_inr l)).mono fun T hT r hr ↦
        hT _ ⟨1 - r, r, sub_nonneg.2 hr.2, hr.1, by ring, rfl⟩
  -- The loop `x` read in `e` is smooth near `[a, b]`.
  have hxO : IsOpen (x ⁻¹' e.source) := (isOpen_extChartAt_source p).preimage hx.continuous
  have hex : ContDiffOn ℝ ∞ (e ∘ x) (x ⁻¹' e.source) := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_extChartAt (x := p)).comp hx.contMDiffOn fun t ht ↦ by
      rwa [← extChartAt_source I])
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
    filter_upwards [hu, hsrc, hseg hnear] with T hTu hTs hTn z hz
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
    exact (hcu.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 T).prodMk (hasDerivAt_id z.2))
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
    filter_upwards [hconv' η hη, hseg h₁, h₂] with T hT hTτ hT₂ z hz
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
  -- The map `(y, t) ↦ (e.symm y, x t)` sends the graph of `e ∘ x` over `[a, b]` into the diagonal.
  set F : E × ℝ → M × M := fun q ↦ ((extChartAt I p).symm q.1, x q.2)
  have hF : ContinuousOn F ((extChartAt I p).target ×ˢ univ) :=
    ((continuousOn_extChartAt_symm p).comp continuousOn_fst
      fun q (hq : q ∈ (extChartAt I p).target ×ˢ univ) ↦ hq.1).prodMk
      (hx.continuous.comp continuous_snd).continuousOn
  set O := (extChartAt I p).target ×ˢ univ ∩ F ⁻¹' interior W
  have hO : IsOpen O := hF.isOpen_inter_preimage ((isOpen_extChartAt_target p).prod isOpen_univ)
    isOpen_interior
  have hC : IsCompact ((fun t ↦ (extChartAt I p (x t), t)) '' Icc a b) := by
    refine isCompact_Icc.image_of_continuousOn (ContinuousOn.prodMk ?_ continuousOn_id)
    exact (continuousOn_extChartAt p).comp hx.continuous.continuousOn fun t ht ↦ hxs t ht
  obtain ⟨δ, hδ, hδO⟩ := hC.exists_thickening_subset_open hO (by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨⟨(extChartAt I p).map_source (hxs t ht), mem_univ _⟩, ?_⟩
    simp only [mem_preimage, F, (extChartAt I p).left_inv (hxs t ht)]
    exact subset_interior_iff_mem_nhdsSet.2 hW (mem_diagonal _))
  filter_upwards [hε (δ / 2) (by positivity)] with T hT z hz
  have hmem : (stripInterpolation I p p' u x a b T z, z.2) ∈ O := by
    refine hδO (mem_thickening_iff.2 ⟨_, ⟨z.2, hz.2, rfl⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, dist_eq_norm, max_eq_left (norm_nonneg _)]
    linarith [(hT z hz).2]
  exact interior_subset hmem.2

end SymplecticGeometry.Floer

end
