/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# The flow along a radial core

Let `v` be a complete `C¹` vector field on a Hausdorff boundaryless manifold `M`, and let
`j : F → M` be a map from a real normed space, differentiable on the ball `ball 0 r₀`, that sends
the linear field `w ↦ -a • w` to `v` there: `v (j w) = dj_w (-a • w)` for `w ∈ ball 0 r₀`. Then
the curve `s ↦ j (e^{-a s} • w)` is an integral curve of `v` as long as `e^{-a s} • w` stays in
the ball, so it is the orbit of `j w`. When `0 < a` every orbit through `j '' ball 0 r₀` runs
along a ray into `j 0`, so this image lies in the stable set of `j 0`.

## Main declarations

* `TauCeti.globalFlow_apply_eq_apply_exp_smul`: the flow of `v` moves `j w` at time `t` to
  `j (e^{-a t} • w)`, whenever `e^{-a t} ‖w‖ < r₀`.
* `TauCeti.image_ball_subset_stableSet_globalFlow`: for `0 < a`, the image `j '' ball 0 r₀` lies
  in the stable set of `j 0`.
* `TauCeti.globalFlow_neg_log_div_apply_eq_apply_smul`: for `a ≠ 0`, `0 < s` and
  `s ‖w‖ < r₀`, the flow of `v` moves `j w` to `j (s • w)` at the time `-log s / a`.
* `TauCeti.exists_globalFlow_apply_eq_apply_smul_of_sub_lt_sq`: if `f (j w) = c - ‖w‖ ^ 2` on
  the ball, then for `w ≠ 0` and `ℓ < c` with `c - ℓ < r₀ ^ 2`, the orbit of `j w` passes
  through `j ((√(c - ℓ) / ‖w‖) • w)`, which lies on the level `f ⁻¹' {ℓ}`.

The ray is an integral curve of `w ↦ -a • w` by Tau Ceti's `TauCeti.isMIntegralCurve_dilation`,
it is pushed forward by `j` with Tau Ceti's `IsMIntegralCurveOn.map_of_mfderiv_eq`, and it is
identified with the orbit by the uniqueness of integral curves on an interval, Tau Ceti's
`IsMIntegralCurveOn.eqOn_of_isPreconnected`, applied as in
`TauCeti.MorseChart.globalFlow_toChart_symm_negativeExtend` (`Morse/UnstableSet.lean`).

## References

* [J. Milnor, *Morse Theory*], §3
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  the proof of Proposition 13.12
-/

public section

open Filter Metric Set
open scoped Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {j : F → M} {r₀ a : ℝ}

/-- **The flow along a radial core.** Let `v` be a complete `C¹` vector field, and `j : F → M`
differentiable on `ball 0 r₀`, with `v (j w)` the image under `dj_w` of `-a • w` for
`w ∈ ball 0 r₀`. For `w ∈ ball 0 r₀` and a time `t` with `e^{-a t} ‖w‖ < r₀`, the flow of `v`
moves `j w` at time `t` to `j (e^{-a t} • w)`. -/
theorem globalFlow_apply_eq_apply_exp_smul
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField v) (hj : MDifferentiableOn 𝓘(ℝ, F) I j (ball 0 r₀))
    (hjv : ∀ w ∈ ball (0 : F) r₀, v (j w) = mfderiv 𝓘(ℝ, F) I j w (-a • w))
    {w : F} (hw : w ∈ ball (0 : F) r₀) {t : ℝ} (ht : Real.exp (-a * t) * ‖w‖ < r₀) :
    globalFlow v hv hc t (j w) = j (Real.exp (-a * t) • w) := by
  have hmem : ∀ s ∈ uIcc 0 t, Real.exp (-a * s) • w ∈ ball (0 : F) r₀ := by
    intro s hs
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [mem_ball_zero_iff] at hw
    have h : -a * s ≤ 0 ∨ -a * s ≤ -a * t := by
      rcases mem_uIcc.1 hs with h | h <;> rcases le_total 0 a with ha | ha <;>
        first | (left; nlinarith) | (right; nlinarith)
    rcases h with h | h
    · exact (mul_le_of_le_one_left (norm_nonneg w) (Real.exp_le_one_iff.2 h)).trans_lt hw
    · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) (norm_nonneg w)).trans_lt ht
  have hδ : IsMIntegralCurveOn (fun s ↦ j (Real.exp (-a * s) • w)) v (uIcc 0 t) :=
    ((isMIntegralCurve_dilation (E := F) (-a) w).isMIntegralCurveOn _).map_of_mfderiv_eq
      (fun s hs ↦ hj.mdifferentiableAt (isOpen_ball.mem_nhds (hmem s hs)))
      fun s hs ↦ (hjv _ (hmem s hs)).symm
  have h := ((isMIntegralCurve_globalFlow hv hc (j w)).isMIntegralCurveOn _).eqOn_of_isPreconnected
    hδ isPreconnected_uIcc left_mem_uIcc (fun _ _ ↦ hv _) (by simp) right_mem_uIcc
  simpa using h

/-- **A radial core lies in the stable set.** Let `v` be a complete `C¹` vector field, and
`j : F → M` differentiable on `ball 0 r₀`, with `j 0 = p` and with `v (j w)` the image under
`dj_w` of `-a • w` for `w ∈ ball 0 r₀`, where `0 < a`. Then `j '' ball 0 r₀` lies in the stable
set of `p` for the flow of `v`. -/
theorem image_ball_subset_stableSet_globalFlow
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField v) (hj : MDifferentiableOn 𝓘(ℝ, F) I j (ball 0 r₀))
    (hjv : ∀ w ∈ ball (0 : F) r₀, v (j w) = mfderiv 𝓘(ℝ, F) I j w (-a • w))
    {p : M} (hjp : j 0 = p) (ha : 0 < a) :
    j '' ball 0 r₀ ⊆ (globalFlow v hv hc).stableSet p := by
  rintro _ ⟨w, hw, rfl⟩
  have hr₀ : 0 < r₀ := (norm_nonneg w).trans_lt (mem_ball_zero_iff.1 hw)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))
  have hlim : Tendsto (fun t : ℝ ↦ j (Real.exp (-a * t) • w)) atTop (𝓝 p) := by
    rw [← hjp]
    refine ((hj.continuousOn.continuousAt (ball_mem_nhds 0 hr₀)).tendsto).comp ?_
    simpa using hexp.smul_const w
  refine Flow.mem_stableSet.2 (hlim.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine (globalFlow_apply_eq_apply_exp_smul hv hc hj hjv hw ?_).symm
  refine (mul_le_of_le_one_left (norm_nonneg w) (Real.exp_le_one_iff.2 ?_)).trans_lt
    (mem_ball_zero_iff.1 hw)
  nlinarith

/-- **The orbit along a radial core passes through its ray.** Let `v` be a complete `C¹` vector
field, and `j : F → M` differentiable on `ball 0 r₀`, with `v (j w)` the image under `dj_w` of
`-a • w` for `w ∈ ball 0 r₀`, where `a ≠ 0`. For `w ∈ ball 0 r₀` and `0 < s` with
`s ‖w‖ < r₀`, the flow of `v` moves `j w` to `j (s • w)` at the time `-log s / a`. -/
theorem globalFlow_neg_log_div_apply_eq_apply_smul
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField v) (hj : MDifferentiableOn 𝓘(ℝ, F) I j (ball 0 r₀))
    (hjv : ∀ w ∈ ball (0 : F) r₀, v (j w) = mfderiv 𝓘(ℝ, F) I j w (-a • w))
    (ha : a ≠ 0) {w : F} (hw : w ∈ ball (0 : F) r₀) {s : ℝ} (hs : 0 < s)
    (hsw : s * ‖w‖ < r₀) :
    globalFlow v hv hc (-Real.log s / a) (j w) = j (s • w) := by
  have hexp : Real.exp (-a * (-Real.log s / a)) = s := by
    rw [show -a * (-Real.log s / a) = Real.log s by field_simp, Real.exp_log hs]
  rw [globalFlow_apply_eq_apply_exp_smul hv hc hj hjv hw (by rwa [hexp]), hexp]

/-- **The orbit along a radial core meets the levels near the top on the ray.** Let `v` be a
complete `C¹` vector field, and `j : F → M` differentiable on `ball 0 r₀`, with `v (j w)` the
image under `dj_w` of `-a • w` for `w ∈ ball 0 r₀`, where `a ≠ 0`, and let
`f (j w) = c - ‖w‖ ^ 2` there. For `w ∈ ball 0 r₀` with `w ≠ 0` and `ℓ < c` with
`c - ℓ < r₀ ^ 2`, the orbit of `j w` passes through the point `j ((√(c - ℓ) / ‖w‖) • w)` of
the ray of `w`, and that point lies on the level `f ⁻¹' {ℓ}`. -/
theorem exists_globalFlow_apply_eq_apply_smul_of_sub_lt_sq
    (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField v) (hj : MDifferentiableOn 𝓘(ℝ, F) I j (ball 0 r₀))
    (hjv : ∀ w ∈ ball (0 : F) r₀, v (j w) = mfderiv 𝓘(ℝ, F) I j w (-a • w))
    {f : M → ℝ} {c ℓ : ℝ} (hjf : ∀ w ∈ ball (0 : F) r₀, f (j w) = c - ‖w‖ ^ 2) (ha : a ≠ 0)
    {w : F} (hw : w ∈ ball (0 : F) r₀) (hw0 : w ≠ 0) (hℓ : ℓ < c) (hℓr : c - ℓ < r₀ ^ 2) :
    ∃ t, globalFlow v hv hc t (j w) = j ((√(c - ℓ) / ‖w‖) • w) ∧
      f (globalFlow v hv hc t (j w)) = ℓ := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hsqrt : √(c - ℓ) < r₀ := (Real.sqrt_lt' (hw'.trans (mem_ball_zero_iff.1 hw))).2 hℓr
  have hsw : √(c - ℓ) / ‖w‖ * ‖w‖ = √(c - ℓ) := div_mul_cancel₀ _ hw'.ne'
  have hnorm : ‖(√(c - ℓ) / ‖w‖) • w‖ = √(c - ℓ) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hsw]
  have hflow := globalFlow_neg_log_div_apply_eq_apply_smul hv hc hj hjv ha hw
    (div_pos (Real.sqrt_pos.2 (sub_pos.2 hℓ)) hw') (by rwa [hsw])
  refine ⟨_, hflow, ?_⟩
  rw [hflow, hjf _ (mem_ball_zero_iff.2 (by rwa [hnorm])), hnorm,
    Real.sq_sqrt (sub_nonneg.2 hℓ.le), sub_sub_cancel]

end TauCeti

end
