/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import SymplecticGeometry.Analysis.Complex.Wirtinger.IntegrationByParts
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import TauCeti.Analysis.Distribution.TestFunction.Integral
import SymplecticGeometry.Analysis.Complex.MeanValue
import SymplecticGeometry.Analysis.Complex.Wirtinger.Pi.Mollification
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity
import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-!
# Weyl's lemma for `∂̄` in several variables

On the coordinate space `ι → ℂ`, with an additive Haar measure, this file proves Weyl's lemma for
`∂̄`: a function locally integrable on an open set `U` whose conjugate Wirtinger derivatives along
the coordinate directions vanish in the sense of distributions on `U` agrees almost everywhere on
`U` with a function complex differentiable on `U`. It also proves the case in which the function
is already `C¹`, where no change on a null set is needed.

The test functions are smooth, complex-valued and compactly supported in `U`, and the equation
is tested in each coordinate direction `Pi.single j 1` separately.
A corollary extends the general case to any finite-dimensional complex normed space `E`,
with the equation tested in every direction `v : E`.

## Main results

* `TauCeti.differentiableOn_of_integral_mul_conjWirtingerDeriv_eq_zero`: a `C¹` function on an
  open subset of `ι → ℂ` that satisfies `∂̄v = 0` in the sense of distributions is complex
  differentiable there.
* `TauCeti.exists_differentiableOn_ae_eq_of_integral_mul_conjWirtingerDeriv_eq_zero`: a locally
  integrable function on an open subset of `ι → ℂ` that satisfies `∂̄u = 0` in the sense of
  distributions agrees almost everywhere there with a complex differentiable function.
* `TauCeti.exists_differentiableOn_ae_eq_of_integral_mul_conjWirtingerDeriv_apply_eq_zero`: the
  same on an open subset of a finite-dimensional complex normed space.

## The arguments

The `C¹` case is the several-variable form of the forward direction of Tau Ceti's
`TauCeti.hasWeakConjWirtingerDerivOn_zero_iff_of_contDiffOn`
(`TauCeti/Analysis/Complex/Wirtinger/Weak.lean`), and its proof follows the same steps: the weak
and the classical derivative agree on `U` by the fundamental lemma of the calculus of variations
for continuous functions (Tau Ceti's `IsOpen.eqOn_zero_of_integral_contDiff_smul_eq_zero`), and
the vanishing of the classical derivatives characterizes complex differentiability. The
integration by parts is `TauCeti.integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul`.

The general case adapts the proof of Tau Ceti's Weyl lemma for weakly harmonic functions,
`TauCeti.WeaklyHarmonicOn.exists_harmonicOnNhd_ae_eq`
(`TauCeti/Analysis/InnerProductSpace/Harmonic/Weyl.lean`), with holomorphic functions in place of
harmonic ones. Near a point `x`, with `closedBall x (3 * R) ⊆ U` (a polydisc, for the sup norm),
cut `u` off to that ball and mollify it with shrinking normalized bumps. The mollifications are
holomorphic on `ball x (2 * R)` (`TauCeti.differentiableOn_convolution_right_of_integral_eq_zero`)
and tend to the cut-off function in `L¹`, so the mean value property
`DiffContOnCl.eq_setAverage_ball` makes them converge uniformly on `ball x R` to the ball averages
of `u`. This limit is holomorphic
(`TendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace`) and, by Lebesgue
differentiation, equal to `u` almost everywhere on `ball x R`. The global representative is
Tau Ceti's precise representative `TauCeti.MeasureTheory.preciseRepresentative μ u`, which agrees
with `u` almost everywhere on `U` and, near each point, with the local holomorphic representative
(`TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn`).

The case of a general space `E` reads `u` in the coordinates of a complex basis of `E`, a
complex-linear equivalence `e : E ≃L[ℂ] (Fin n → ℂ)`: the image of the Haar measure is a Haar
measure, and `∂̄(θ ∘ e)(v) = ∂̄θ(e v)` (`TauCeti.conjWirtingerDeriv_comp_continuousLinearEquiv`).

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990.
-/

public section

open Complex MeasureTheory
open scoped ContDiff

namespace TauCeti

/-- **The `C¹` case of Weyl's lemma for `∂̄` in several variables.** Let `U` be an open subset of
`ι → ℂ` with an additive Haar measure, and `v` a function that is `C¹` on `U` and satisfies
`∫ v * ∂̄θ(Pi.single j 1) = 0` for every coordinate `j` and every smooth complex-valued `θ` with
compact support in `U`. Then `v` is complex differentiable on `U`. -/
theorem differentiableOn_of_integral_mul_conjWirtingerDeriv_eq_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure] {U : Set (ι → ℂ)}
    (hU : IsOpen U) {v : (ι → ℂ) → ℂ} (hv : ContDiffOn ℝ 1 v U)
    (h : ∀ j (θ : (ι → ℂ) → ℂ), ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ U →
      ∫ z, v z * conjWirtingerDeriv θ z (Pi.single j 1) ∂μ = 0) :
    DifferentiableOn ℂ v U := by
  have hvU (z : ι → ℂ) (hz : z ∈ U) : ContDiffAt ℝ 1 v z := hv.contDiffAt (hU.mem_nhds hz)
  intro z hz
  refine (((differentiableAt_iff_forall_conjWirtingerDeriv_apply_single_eq_zero
    ((hvU z hz).differentiableAt one_ne_zero)).2 fun j ↦ ?_).differentiableWithinAt)
  -- The classical derivative `g` along the `j`-th coordinate is continuous on `U` and vanishes
  -- in the sense of distributions, hence on `U`.
  set g : (ι → ℂ) → ℂ := fun z ↦ conjWirtingerDeriv v z (Pi.single j 1) with hg_def
  have hg : ContinuousOn g U := fun z hz ↦
    ((hvU z hz).conjWirtingerDeriv_apply (m := 0) (by simp) _).continuousAt.continuousWithinAt
  refine hU.eqOn_zero_of_integral_contDiff_smul_eq_zero (μ := μ) hg (fun φ hφ hφc hφU ↦ ?_) hz
  have hθ : ContDiff ℝ ∞ (fun z ↦ (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
  have hθU : tsupport (fun z ↦ (φ z : ℂ)) ⊆ U :=
    (tsupport_comp_subset ofReal_zero φ).trans hφU
  have hibp := integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul (μ := μ)
    (fun x hx ↦ hvU x (hθU hx)) (hθ.of_le (by simp))
    (hφc.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero) (Pi.single j 1)
  rw [h j _ hθ (hφc.comp_left ofReal_zero) hθU, zero_eq_neg] at hibp
  simpa [hg_def, Complex.real_smul] using hibp

section Weyl

open Filter Metric Set ContinuousLinearMap
open scoped Convolution Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure (ι → ℂ)} [μ.IsAddHaarMeasure]
  {U : Set (ι → ℂ)} {u : (ι → ℂ) → ℂ}

/-- **Weyl's lemma for `∂̄` near a point.** If `u` satisfies `∂̄u = 0` weakly on `U` and
`closedBall x (3 * R) ⊆ U`, then `u` agrees almost everywhere on `ball x R` with a function
complex differentiable on `ball x R`. -/
private theorem exists_differentiableOn_ball_ae_eq (hu : LocallyIntegrableOn u U μ)
    (h : ∀ j (θ : (ι → ℂ) → ℂ), ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ U →
      ∫ z, u z * conjWirtingerDeriv θ z (Pi.single j 1) ∂μ = 0)
    {x : ι → ℂ} {R : ℝ} (hR : 0 < R) (hxU : closedBall x (3 * R) ⊆ U) :
    ∃ H : (ι → ℂ) → ℂ, DifferentiableOn ℂ H (ball x R) ∧ u =ᵐ[μ.restrict (ball x R)] H := by
  set K := closedBall x (3 * R)
  set f := K.indicator u
  have hf : Integrable f μ :=
    (hu.integrableOn_compact_subset hxU (isCompact_closedBall x _)).integrable_indicator
      measurableSet_closedBall
  -- `f` still solves the weak equation on `ball x (3 * R)`, where it agrees with `u`.
  have hfw : ∀ θ : (ι → ℂ) → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ ball x (3 * R) →
      ∀ j, ∫ z, f z * conjWirtingerDeriv θ z (Pi.single j 1) ∂μ = 0 := by
    intro θ hθ hθc hθB j
    rw [← h j θ hθ hθc (hθB.trans (ball_subset_closedBall.trans hxU))]
    congr 1 with z
    by_cases hz : z ∈ tsupport θ
    · rw [show f z = u z from indicator_of_mem (ball_subset_closedBall (hθB hz)) u]
    · simp [conjWirtingerDeriv_apply, fderiv_of_notMem_tsupport (𝕜 := ℝ) hz]
  set φ : ℕ → ContDiffBump (0 : ι → ℂ) := ContDiffBump.shrinking hR
  have hφR : ∀ n, (φ n).rOut ≤ R := ContDiffBump.rOut_shrinking_le hR
  have hφ0 : Tendsto (fun n ↦ (φ n).rOut) atTop (𝓝 0) := ContDiffBump.tendsto_rOut_shrinking hR
  set F : ℕ → (ι → ℂ) → ℂ := fun n ↦ (φ n).normed μ ⋆[lsmul ℝ ℝ, μ] f
  -- Each mollification is complex differentiable on `ball x (2 * R)`.
  have hFd : ∀ n, DifferentiableOn ℂ (F n) (ball x (2 * R)) := fun n ↦ by
    have := differentiableOn_convolution_right_of_integral_eq_zero hf.locallyIntegrable hfw
      ((φ n).contDiff_normed (μ := μ)) (φ n).hasCompactSupport_normed (S := ball x (2 * R))
      fun y hy z hz ↦ by
        rw [(φ n).tsupport_normed_eq (μ := μ), mem_closedBall_zero_iff] at hz
        rw [mem_ball] at hy ⊢
        have : dist (y - z) x ≤ dist y x + ‖z‖ := by
          rw [dist_eq_norm, dist_eq_norm, sub_right_comm]
          exact norm_sub_le _ _
        linarith [hφR n]
    rwa [convolution_flip] at this
  -- The mollifications converge to `f` in `L¹`, hence, by the mean value property, uniformly on
  -- `ball x R` to the averages `H y` of `f` over the balls `ball y R`.
  set H : (ι → ℂ) → ℂ := fun y ↦ ⨍ z in ball y R, f z ∂μ
  have hL1 : Tendsto (fun n ↦ (μ.real (ball (0 : ι → ℂ) R))⁻¹ * (eLpNorm (F n - f) 1 μ).toReal)
      atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top hφ0
        (memLp_one_iff_integrable.2 hf))).const_mul (μ.real (ball (0 : ι → ℂ) R))⁻¹
  have hunif : TendstoUniformlyOn F H atTop (ball x R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hL1.eventually (gt_mem_nhds hε)] with n hn y hy
    have hyB : closedBall y R ⊆ ball x (2 * R) := fun z hz ↦ by
      rw [mem_ball] at hy ⊢
      linarith [dist_triangle z y x, mem_closedBall.1 hz]
    have hFc : DiffContOnCl ℂ (F n) (ball y R) :=
      DifferentiableOn.diffContOnCl (by rw [closure_ball y hR.ne']; exact (hFd n).mono hyB)
    have hi := ((φ n).integrable_normed.integrable_convolution (lsmul ℝ ℝ) hf).sub hf
    refine ((hFc.dist_setAverage_ball_le hR hf.integrableOn).trans ?_).trans_lt hn
    gcongr
    calc ∫ z in ball y R, ‖F n z - f z‖ ∂μ ≤ ∫ z, ‖(F n - f) z‖ ∂μ :=
          setIntegral_le_integral hi.norm (ae_of_all _ fun _ ↦ norm_nonneg _)
      _ = (eLpNorm (F n - f) 1 μ).toReal := by
          rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
          exact integral_norm_eq_lintegral_eNorm hi.aestronglyMeasurable
  refine ⟨H, hunif.tendstoLocallyUniformlyOn.differentiableOn_of_locallyCompactSpace
    (Eventually.of_forall fun n ↦ (hFd n).mono (ball_subset_ball (by linarith))) isOpen_ball, ?_⟩
  -- By Lebesgue differentiation, `F n → f` almost everywhere, so `H = f = u` a.e. on `ball x R`.
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := μ) (K := 2) hφ0
    (Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn hR n).le)
    hf.locallyIntegrable
  rw [EventuallyEq, ae_restrict_iff' measurableSet_ball]
  filter_upwards [hae] with y hy hyx
  have hyK : y ∈ K := ball_subset_closedBall (ball_subset_ball (by linarith) hyx)
  rw [← indicator_of_mem hyK u]
  exact tendsto_nhds_unique hy (hunif.tendsto_at hyx)

/-- **Weyl's lemma for `∂̄` in several variables.** Let `U` be an open subset of `ι → ℂ` with an
additive Haar measure `μ`, and `u` locally integrable on `U` with
`∫ u * ∂̄θ(Pi.single j 1) = 0` for every coordinate `j` and every smooth complex-valued `θ` with
compact support in `U`. Then `u` agrees almost everywhere on `U` with a function complex
differentiable on `U`. -/
theorem exists_differentiableOn_ae_eq_of_integral_mul_conjWirtingerDeriv_eq_zero
    (hU : IsOpen U) (hu : LocallyIntegrableOn u U μ)
    (h : ∀ j (θ : (ι → ℂ) → ℂ), ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ U →
      ∫ z, u z * conjWirtingerDeriv θ z (Pi.single j 1) ∂μ = 0) :
    ∃ H : (ι → ℂ) → ℂ, DifferentiableOn ℂ H U ∧ u =ᵐ[μ.restrict U] H := by
  refine ⟨MeasureTheory.preciseRepresentative μ u, fun x hx ↦ ?_,
    MeasureTheory.ae_eq_restrict_preciseRepresentative hU hu⟩
  -- Near `x`, the precise representative is a local holomorphic representative of `u`.
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hx)
  have hR : 0 < r / 3 := by positivity
  obtain ⟨g, hg, hgu⟩ := exists_differentiableOn_ball_ae_eq hu h hR
    (by rwa [mul_div_cancel₀ _ three_ne_zero])
  have hsub : ball x (r / 3) ⊆ U :=
    ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith)).trans hrU)
  have hev : MeasureTheory.preciseRepresentative μ u =ᶠ[𝓝 x] g :=
    eventually_of_mem (ball_mem_nhds x hR)
      (MeasureTheory.eqOn_preciseRepresentative_of_continuousOn isOpen_ball (hu.mono_set hsub)
        hgu hg.continuousOn)
  exact ((hg.differentiableAt (ball_mem_nhds x hR)).congr_of_eventuallyEq
    hev).differentiableWithinAt

end Weyl

/-- **Weyl's lemma for `∂̄` on a finite-dimensional complex space.** Let `U` be an open subset of a
finite-dimensional complex normed space `E` with an additive Haar measure `μ`, and `u` locally
integrable on `U` with `∫ u * ∂̄θ(v) = 0` for every vector `v` and every smooth complex-valued `θ`
with compact support in `U`. Then `u` agrees almost everywhere on `U` with a function complex
differentiable on `U`. -/
theorem exists_differentiableOn_ae_eq_of_integral_mul_conjWirtingerDeriv_apply_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E}
    (hU : IsOpen U) {u : E → ℂ} (hu : LocallyIntegrableOn u U μ)
    (h : ∀ v (θ : E → ℂ), ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ U →
      ∫ z, u z * conjWirtingerDeriv θ z v ∂μ = 0) :
    ∃ H : E → ℂ, DifferentiableOn ℂ H U ∧ u =ᵐ[μ.restrict U] H := by
  -- Read `u` in the coordinates of a complex basis, where the coordinate case applies.
  set e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) := (Module.finBasis ℂ E).equivFunL
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have hpre : e ⁻¹' (e.symm ⁻¹' U) = U := by ext; simp
  obtain ⟨G, hG, hGu⟩ := exists_differentiableOn_ae_eq_of_integral_mul_conjWirtingerDeriv_eq_zero
    (μ := μ.map e) (U := e.symm ⁻¹' U) (u := u ∘ e.symm) (hU.preimage e.symm.continuous)
    (fun z hz ↦ by
      obtain ⟨s, hs, hus⟩ := hu (e.symm z) hz
      refine ⟨e.symm ⁻¹' s,
        e.symm.continuous.continuousWithinAt.tendsto_nhdsWithin (Set.mapsTo_preimage _ _) hs, ?_⟩
      rw [he.integrableOn_map_iff]
      convert hus using 1
      · ext; simp
      · ext; simp)
    (fun j θ hθ hθc hθU ↦ by
      have hθe : tsupport (θ ∘ e) ⊆ U := by
        rw [← e.coe_toHomeomorph, tsupport_comp_eq_preimage θ e.toHomeomorph]
        intro x hx
        simpa using hθU hx
      have := h (e.symm (Pi.single j 1)) (θ ∘ e) (hθ.comp (e.contDiff.restrict_scalars ℝ))
        (hθc.comp_homeomorph e.toHomeomorph) hθe
      rw [he.integral_map]
      simpa [conjWirtingerDeriv_comp_continuousLinearEquiv] using this)
  refine ⟨G ∘ e, hG.comp e.differentiableOn fun z hz ↦ by simpa using hz, ?_⟩
  rw [he.restrict_map, hpre, Filter.EventuallyEq, he.ae_map_iff] at hGu
  simpa [Filter.EventuallyEq] using hGu

end TauCeti

end
