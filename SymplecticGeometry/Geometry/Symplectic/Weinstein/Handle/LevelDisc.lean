/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Handle.StableDisc
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# The stable disc of a Weinstein structure as the flow-out of a radial core

Let `(ω, X, f)` be a Weinstein structure on a Hausdorff manifold `M`, and let `j : F → M` be a
map from a real normed space, differentiable on the ball `ball 0 r₀`, along which the Liouville
field is the radial field `v ↦ -a • v` pushed forward by `j`: `X (j v) = dj_v (-a • v)` for
`v ∈ ball 0 r₀`. Then the curve `s ↦ j (e^{-a s} • v)` is an integral curve of `X` as long as
`e^{-a s} • v` stays in the ball, so it is the orbit of `j v`. When `0 < a` the orbit of every
point of `j '' ball 0 r₀` therefore runs along a ray into `j 0`, and the image lies in the stable
set of `j 0`.

## Main declarations

* `SymplecticGeometry.IsWeinsteinStructure.flow_apply_eq_apply_exp_smul`: the flow moves `j v`
  at time `t` to `j (e^{-a t} • v)`, whenever `e^{-a t} ‖v‖ < r₀`.
* `SymplecticGeometry.IsWeinsteinStructure.image_ball_subset_stableSet`: for `0 < a`, the image
  `j '' ball 0 r₀` lies in the stable set of `j 0`.

The uniqueness of integral curves on an interval is Tau Ceti's
`IsMIntegralCurveOn.eqOn_of_isPreconnected`, applied as in
`TauCeti.MorseChart.globalFlow_toChart_symm_negativeExtend` (`Morse/UnstableSet.lean`), and the
curve is pushed forward by `j` with Tau Ceti's `IsMIntegralCurveOn.map_of_mfderiv_eq`.

## References

* [J. Milnor, *Morse Theory*], §3: the flow of a vector field and its integral curves
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  the proof of Proposition 13.12
-/

public section

open Filter Function Metric Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace IsWeinsteinStructure

variable (hW : IsWeinsteinStructure ω X f) {j : F → M} {r₀ a : ℝ}

/-- **The flow along a radial core.** Let `j : F → M` be differentiable on `ball 0 r₀`, and let
the Liouville field at `j v` be the image under `dj_v` of `-a • v`, for `v ∈ ball 0 r₀`. For
`v ∈ ball 0 r₀` and a time `t` with `e^{-a t} ‖v‖ < r₀`, the flow moves `j v` at time `t` to
`j (e^{-a t} • v)`. -/
theorem flow_apply_eq_apply_exp_smul
    (hj : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    {v : F} (hv : v ∈ ball (0 : F) r₀) {t : ℝ} (ht : Real.exp (-a * t) * ‖v‖ < r₀) :
    hW.flow t (j v) = j (Real.exp (-a * t) • v) := by
  set δ : ℝ → M := fun s ↦ j (Real.exp (-a * s) • v) with hδ
  have hmem : ∀ s ∈ uIcc 0 t, Real.exp (-a * s) • v ∈ ball (0 : F) r₀ := by
    intro s hs
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [mem_ball_zero_iff] at hv
    have h : -a * s ≤ 0 ∨ -a * s ≤ -a * t := by
      rcases mem_uIcc.1 hs with h | h <;> rcases le_total 0 a with ha | ha <;>
        first | (left; nlinarith) | (right; nlinarith)
    rcases h with h | h
    · exact (mul_le_of_le_one_left (norm_nonneg v) (Real.exp_le_one_iff.2 h)).trans_lt hv
    · exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h) (norm_nonneg v)).trans_lt ht
  have hray : IsMIntegralCurveOn (I := 𝓘(ℝ, F)) (fun s : ℝ ↦ Real.exp (-a * s) • v)
      (fun w : F ↦ (-a • w : TangentSpace 𝓘(ℝ, F) w)) (uIcc 0 t) := by
    intro s _
    have hg : HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s) • v)
        ((-a * Real.exp (-a * s)) • v) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul (-a)).exp).smul_const v
    -- `smulRight 1 w` is `toSpanSingleton ℝ w` (`smulRight_one_eq_toSpanSingleton`, proved by
    -- `rfl`), and the tangent spaces of `F` are `F`; `rw` cannot see through the latter.
    exact hg.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt.congr_mfderiv
      (congrArg (ContinuousLinearMap.toSpanSingleton ℝ) (smul_smul _ _ v)).symm
  have hδc : IsMIntegralCurveOn δ X (uIcc 0 t) :=
    hray.map_of_mfderiv_eq (fun s hs ↦ hj.mdifferentiableAt (isOpen_ball.mem_nhds (hmem s hs)))
      fun s hs ↦ (hjX _ (hmem s hs)).symm
  have h := ((hW.isMIntegralCurve_flow (j v)).isMIntegralCurveOn _).eqOn_of_isPreconnected hδc
    isPreconnected_uIcc left_mem_uIcc (fun _ _ ↦ (hW.contMDiff_field _).of_le (by simp))
    (by simp [hδ]) right_mem_uIcc
  simpa [hδ] using h

/-- **A radial core lies in the stable set.** Let `j : F → M` be differentiable on `ball 0 r₀`,
with `j 0 = p`, and let the Liouville field at `j v` be the image under `dj_v` of `-a • v`, for
`v ∈ ball 0 r₀`, with `0 < a`. Then `j '' ball 0 r₀` lies in the stable set of `p`. -/
theorem image_ball_subset_stableSet
    (hj : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) j (ball 0 r₀))
    (hjX : ∀ v ∈ ball (0 : F) r₀, X (j v) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) j v (-a • v))
    {p : M} (hjp : j 0 = p) (ha : 0 < a) :
    j '' ball 0 r₀ ⊆ hW.flow.stableSet p := by
  rintro _ ⟨v, hv, rfl⟩
  have hr₀ : 0 < r₀ := (norm_nonneg v).trans_lt (mem_ball_zero_iff.1 hv)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-a * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha))
  have hlim : Tendsto (fun t : ℝ ↦ j (Real.exp (-a * t) • v)) atTop (𝓝 p) := by
    rw [← hjp]
    refine ((hj.continuousOn.continuousAt (ball_mem_nhds 0 hr₀)).tendsto).comp ?_
    simpa using hexp.smul_const v
  refine Flow.mem_stableSet.2 (hlim.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  refine (hW.flow_apply_eq_apply_exp_smul hj hjX hv ?_).symm
  refine (mul_le_of_le_one_left (norm_nonneg v) (Real.exp_le_one_iff.2 ?_)).trans_lt
    (mem_ball_zero_iff.1 hv)
  nlinarith

end IsWeinsteinStructure

end SymplecticGeometry

end
