/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax
public import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.Shape.ModelLevel

/-!
# The glue of the model handle and the collar in the shape coordinates

In Cieliebak and Eliashberg's proof of their Corollary 4.4, the model handle function
`Ψst = a t - s` is glued by a smoothed maximum to `g₀ ∘ Hc`, where `Hc = H ∘ shape` is the
function of the collar of `SymplecticGeometry.exists_modelHandle_collar_level` on the open set
`shape ⁻¹' Ω₀`. This file works in the shape coordinates `q = (s, t)`.

## Main declarations

* `SymplecticGeometry.glueShape a d c₀ H g₀ Ω₀`: the function of the `(s, t)`-plane that is
  `smoothedMax d (a t - s) (g₀ (H q))` at the points `q ∈ Ω₀` with `c₀ < H q`, and `a t - s`
  elsewhere, with `glueShape_def` and the branch lemmas `glueShape_of_mem`,
  `glueShape_of_notMem` and `glueShape_of_le`.
* `SymplecticGeometry.contDiffAt_glueShape`: under the hypotheses on `H` and `Ω₀` that
  `exists_modelHandle_collar_level` provides (smoothness of `H` with `∂H/∂t > 0` and
  `∂H/∂s ≤ 0` at the points `shape p` of `Ω₀`, continuity of `H` on the closure of `Ω₀` in the
  quadrant and the value `-u₃ < c₀` on its frontier), for a smooth `g₀` with `g₀' > 0`, and if
  `g₀ c₀ + d < Ψst` at the points of `Ω₀` where `H = c₀`, the glued function is smooth at every
  point `shape p`, with `∂/∂t > 0` and `∂/∂s ≤ 0` there.

Near a point where `H < c₀`, or outside the closure of `Ω₀`, the glued function is `a t - s`; at
a point of `Ω₀` where `H = c₀` it is too, as the smoothed maximum is its first argument there
(`SymplecticGeometry.smoothedMax_eq_left`); and near a point of `Ω₀` where `c₀ < H`, which is
not on the frontier and so is interior to `Ω₀`, it is the smoothed maximum, whose slope is a
convex combination of the two slopes (`SymplecticGeometry.hasFDerivAt_smoothedMax_weighted`).
The smoothness is stated at the points `shape p` rather than on the quadrant, which `shape`
does not cover when `k = 0`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Set Filter Topology
open scoped ContDiff

namespace SymplecticGeometry

variable {k m : ℕ}

/-- The **glue of the model handle and the collar in the shape coordinates**: at `q = (s, t)`,
the smoothed maximum `smoothedMax d (a t - s) (g₀ (H q))` of width `d` if `q ∈ Ω₀` and
`c₀ < H q`, and `a t - s` otherwise. -/
noncomputable def glueShape (a d c₀ : ℝ) (H : ℝ × ℝ → ℝ) (g₀ : ℝ → ℝ) (Ω₀ : Set (ℝ × ℝ))
    (q : ℝ × ℝ) : ℝ :=
  open Classical in
  if q ∈ Ω₀ ∧ c₀ < H q then smoothedMax d (a * q.2 - q.1) (g₀ (H q)) else a * q.2 - q.1

theorem glueShape_def (a d c₀ : ℝ) (H : ℝ × ℝ → ℝ) (g₀ : ℝ → ℝ) (Ω₀ : Set (ℝ × ℝ))
    (q : ℝ × ℝ) :
    glueShape a d c₀ H g₀ Ω₀ q = open Classical in
      if q ∈ Ω₀ ∧ c₀ < H q then smoothedMax d (a * q.2 - q.1) (g₀ (H q)) else a * q.2 - q.1 :=
  (rfl)

variable {a d c₀ : ℝ} {H : ℝ × ℝ → ℝ} {g₀ : ℝ → ℝ} {Ω₀ : Set (ℝ × ℝ)} {q : ℝ × ℝ}

theorem glueShape_of_mem (hq : q ∈ Ω₀) (hH : c₀ < H q) :
    glueShape a d c₀ H g₀ Ω₀ q = smoothedMax d (a * q.2 - q.1) (g₀ (H q)) := by
  rw [glueShape_def, ite_eq_left ⟨hq, hH⟩]

theorem glueShape_of_notMem (hq : q ∉ Ω₀) : glueShape a d c₀ H g₀ Ω₀ q = a * q.2 - q.1 := by
  rw [glueShape_def, ite_eq_right fun h ↦ hq h.1]

theorem glueShape_of_le (hH : H q ≤ c₀) : glueShape a d c₀ H g₀ Ω₀ q = a * q.2 - q.1 := by
  rw [glueShape_def, ite_eq_right fun h ↦ (hH.trans_lt h.2).false]

/-- The linear function `a t - s` of the shape coordinates, the model handle function in them,
has Fréchet derivative `(v₁, v₂) ↦ a v₂ - v₁`. -/
private theorem hasFDerivAt_linear (a : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ a * q.2 - q.1)
      (a • ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
  ((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul a).sub
    (hasFDerivAt_fst (𝕜 := ℝ) (p := q))

/-- Where the glued function is `a t - s` near `q`, it is smooth at `q` with the slopes `a` in
`t` and `-1` in `s`. -/
private theorem contDiffAt_glueShape_of_eventuallyEq (ha : 0 < a)
    (h : glueShape a d c₀ H g₀ Ω₀ =ᶠ[𝓝 q] fun q ↦ a * q.2 - q.1) :
    ContDiffAt ℝ ∞ (glueShape a d c₀ H g₀ Ω₀) q ∧
      0 < fderiv ℝ (glueShape a d c₀ H g₀ Ω₀) q (0, 1) ∧
      fderiv ℝ (glueShape a d c₀ H g₀ Ω₀) q (1, 0) ≤ 0 := by
  refine ⟨ContDiffAt.congr_of_eventuallyEq (by fun_prop) h, ?_⟩
  rw [h.fderiv_eq, (hasFDerivAt_linear a q).fderiv]
  simp [ha]

/-- At an interior point of `Ω₀` where `c₀ < H`, `H` is smooth with `∂H/∂t > 0` and
`∂H/∂s ≤ 0`, and `g₀` is smooth with `g₀' > 0`, the glued function is smooth with `∂/∂t > 0`
and `∂/∂s ≤ 0`. -/
private theorem contDiffAt_glueShape_of_mem_interior (ha : 0 < a) (hg₀ : ContDiff ℝ ∞ g₀)
    (hg₀' : ∀ x, 0 < deriv g₀ x) (hq : q ∈ interior Ω₀) (hH : c₀ < H q)
    (hHs : ContDiffAt ℝ ∞ H q) (hHt : 0 < fderiv ℝ H q (0, 1))
    (hHs' : fderiv ℝ H q (1, 0) ≤ 0) :
    ContDiffAt ℝ ∞ (glueShape a d c₀ H g₀ Ω₀) q ∧
      0 < fderiv ℝ (glueShape a d c₀ H g₀ Ω₀) q (0, 1) ∧
      fderiv ℝ (glueShape a d c₀ H g₀ Ω₀) q (1, 0) ≤ 0 := by
  have hev : glueShape a d c₀ H g₀ Ω₀ =ᶠ[𝓝 q]
      fun q ↦ smoothedMax d (a * q.2 - q.1) (g₀ (H q)) := by
    filter_upwards [mem_interior_iff_mem_nhds.1 hq,
      hHs.continuousAt.eventually (lt_mem_nhds hH)] with q' hq' hH'
    exact glueShape_of_mem hq' hH'
  have hHd : HasFDerivAt H (fderiv ℝ H q) q :=
    (hHs.differentiableAt (by simp)).hasFDerivAt
  have hgd : HasFDerivAt (fun q ↦ g₀ (H q)) (deriv g₀ (H q) • fderiv ℝ H q) q :=
    ((hg₀.differentiable (by simp)) (H q)).hasDerivAt.comp_hasFDerivAt q hHd
  refine ⟨ContDiffAt.congr_of_eventuallyEq
    ((by fun_prop : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ a * q.2 - q.1) q).smoothedMax
      (hg₀.contDiffAt.comp q hHs) d) hev, ?_⟩
  rw [hev.fderiv_eq, (hasFDerivAt_smoothedMax_weighted (hasFDerivAt_linear a q) hgd).fderiv]
  obtain ⟨hw₀, hw₁⟩ := one_add_smoothedSign_div_two_mem_Icc d (a * q.2 - q.1 - g₀ (H q))
  set w := (1 + smoothedSign d (a * q.2 - q.1 - g₀ (H q))) / 2
  have hg := hg₀' (H q)
  simp only [add_apply, smul_apply, sub_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one, mul_zero, sub_zero, zero_sub]
  refine ⟨?_, add_nonpos (by linarith)
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hw₁) (mul_nonpos_of_nonneg_of_nonpos hg.le hHs'))⟩
  rcases hw₀.lt_or_eq with hw | hw
  · exact add_pos_of_pos_of_nonneg (mul_pos hw ha)
      (mul_nonneg (sub_nonneg.2 hw₁) (mul_pos hg hHt).le)
  · rw [← hw, zero_mul, zero_add, sub_zero, one_mul]
    exact mul_pos hg hHt

/-- **The glue of the model handle and the collar in the shape coordinates is smooth.** Let
`a, d > 0`, let `g₀` be smooth with `g₀' > 0`, and let `H` and `Ω₀` be such that `H` is smooth
with `∂H/∂t > 0` and `∂H/∂s ≤ 0` at every point `shape p ∈ Ω₀`, that on the quadrant `H` is
continuous at every point of the closure of `Ω₀` and equal to `-u₃` on its frontier, with
`-u₃ < c₀`, and that `g₀ c₀ + d < Ψst p = a t - s` wherever `shape p ∈ Ω₀` and `H (shape p) = c₀`.
Then `glueShape a d c₀ H g₀ Ω₀` is smooth at every point `shape p`, with `∂/∂t > 0` and
`∂/∂s ≤ 0` there. -/
theorem contDiffAt_glueShape {u₃ : ℝ} (ha : 0 < a) (hd : 0 < d) (hu₃ : -u₃ < c₀)
    (hg₀ : ContDiff ℝ ∞ g₀) (hg₀' : ∀ x, 0 < deriv g₀ x)
    (hH : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      ContDiffAt ℝ ∞ H (shape p) ∧ 0 < fderiv ℝ H (shape p) (0, 1) ∧
        fderiv ℝ H (shape p) (1, 0) ≤ 0)
    (hcl : ∀ q ∈ closure Ω₀, 0 ≤ q.1 → 0 ≤ q.2 →
      ContinuousAt H q ∧ (q ∈ frontier Ω₀ → H q = -u₃))
    (hc₀ : ∀ p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m), shape p ∈ Ω₀ →
      H (shape p) = c₀ → g₀ c₀ + d < modelHandle k m 1 a p)
    (p : EuclideanSpace ℂ (Fin k) × EuclideanSpace ℂ (Fin m)) :
    ContDiffAt ℝ ∞ (glueShape a d c₀ H g₀ Ω₀) (shape p) ∧
      0 < fderiv ℝ (glueShape a d c₀ H g₀ Ω₀) (shape p) (0, 1) ∧
      fderiv ℝ (glueShape a d c₀ H g₀ Ω₀) (shape p) (1, 0) ≤ 0 := by
  set q := shape p
  -- Outside the closure of `Ω₀` the glued function is `a t - s` nearby.
  by_cases hcq : q ∉ closure Ω₀
  · refine contDiffAt_glueShape_of_eventuallyEq ha ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hcq] with q' hq'
    exact glueShape_of_notMem fun h ↦ hq' (subset_closure h)
  rw [not_not] at hcq
  obtain ⟨hHc, hfr⟩ := hcl q hcq (shape_fst_nonneg p) (shape_snd_nonneg p)
  -- Where `H < c₀` it is `a t - s` nearby too.
  rcases lt_or_ge (H q) c₀ with hlt | hge
  · refine contDiffAt_glueShape_of_eventuallyEq ha ?_
    filter_upwards [hHc.eventually (gt_mem_nhds hlt)] with q' hq'
    exact glueShape_of_le hq'.le
  -- Otherwise `q` is not on the frontier, so it is an interior point of `Ω₀`.
  have hint : q ∈ interior Ω₀ := by
    rw [← closure_sdiff_frontier]
    exact ⟨hcq, fun h ↦ by linarith [hfr h]⟩
  obtain ⟨hHs, hHt, hHs'⟩ := hH p (interior_subset hint)
  rcases hge.lt_or_eq with hgt | heq
  · exact contDiffAt_glueShape_of_mem_interior ha hg₀ hg₀' hint hgt hHs hHt hHs'
  -- At the level `c₀` the smoothed maximum is its first argument nearby.
  refine contDiffAt_glueShape_of_eventuallyEq ha ?_
  have hlin : g₀ (H q) + d < a * q.2 - q.1 := by
    have := hc₀ p (interior_subset hint) heq.symm
    rw [modelHandle_def, one_mul] at this
    rw [← heq]
    exact this
  have hcont : ContinuousAt (fun q' : ℝ × ℝ ↦ a * q'.2 - q'.1 - (g₀ (H q') + d)) q :=
    (by fun_prop : Continuous fun q' : ℝ × ℝ ↦ a * q'.2 - q'.1).continuousAt.sub
      ((hg₀.continuous.continuousAt.comp hHc).add continuousAt_const)
  filter_upwards [hcont.eventually (lt_mem_nhds (sub_pos.2 hlin))] with q' hq'
  by_cases hq'Ω : q' ∈ Ω₀
  · rcases le_or_gt (H q') c₀ with hle | hgt
    · exact glueShape_of_le hle
    rw [glueShape_of_mem hq'Ω hgt]
    exact smoothedMax_eq_left hd (by linarith)
  · exact glueShape_of_notMem hq'Ω

end SymplecticGeometry

end
