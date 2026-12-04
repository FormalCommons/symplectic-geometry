/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.IntegrationByParts
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-!
# Weak conjugate Wirtinger derivatives in several variables: the `C¹` case

On the coordinate space `ι → ℂ`, this file proves the case of Weyl's lemma for `∂̄` in which the
function is already `C¹`: a function `C¹` on an open set `U` whose conjugate Wirtinger
derivatives along the coordinate directions vanish in the sense of distributions on `U` is
complex differentiable on `U`.

The test functions are smooth, complex-valued and compactly supported in `U`, and the equation
is tested in each coordinate direction `Pi.single j 1` separately; this is the form of the
hypothesis of Weyl's lemma for a locally integrable function.

## Main results

* `TauCeti.differentiableOn_of_integral_mul_conjWirtingerDeriv_eq_zero`: a `C¹` function on an
  open subset of `ι → ℂ` that satisfies `∂̄v = 0` in the sense of distributions is complex
  differentiable there.

This result is the several-variable form of the forward direction of Tau Ceti's
`TauCeti.hasWeakConjWirtingerDerivOn_zero_iff_of_contDiffOn`
(`TauCeti/Analysis/Complex/Wirtinger/Weak.lean`), and its proof follows the same steps: the weak
and the classical derivative agree almost everywhere by the fundamental lemma of the calculus of
variations, hence everywhere on `U` by continuity, and the vanishing of the classical
derivatives characterizes complex differentiability. The integration by parts is
`TauCeti.integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul`.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.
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
  -- in the sense of distributions, hence almost everywhere on `U`, hence on `U`.
  set g : (ι → ℂ) → ℂ := fun z ↦ conjWirtingerDeriv v z (Pi.single j 1) with hg_def
  have hg : ContinuousOn g U := fun z hz ↦
    ((hvU z hz).conjWirtingerDeriv_apply (m := 0) (by simp) _).continuousAt.continuousWithinAt
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ)
    (hg.locallyIntegrableOn hU.measurableSet) fun φ hφ hφc hφU ↦ by
      have hθ : ContDiff ℝ ∞ (fun z ↦ (φ z : ℂ)) := ofRealCLM.contDiff.comp hφ
      have hθU : tsupport (fun z ↦ (φ z : ℂ)) ⊆ U :=
        (tsupport_comp_subset ofReal_zero φ).trans hφU
      have hibp := integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul (μ := μ)
        (fun x hx ↦ hvU x (hθU hx)) (hθ.of_le (by simp))
        (hφc.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero) (Pi.single j 1)
      rw [h j _ hθ (hφc.comp_left ofReal_zero) hθU, zero_eq_neg] at hibp
      simpa [hg_def, Complex.real_smul] using hibp
  exact Measure.eqOn_open_of_ae_eq (μ := μ) ((ae_restrict_iff' hU.measurableSet).2 hae) hU hg
    continuousOn_const hz

end TauCeti

end
