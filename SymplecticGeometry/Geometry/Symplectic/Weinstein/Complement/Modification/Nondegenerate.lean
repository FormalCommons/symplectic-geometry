/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Local
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Basic
public import SymplecticGeometry.Analysis.Complex.GaussianDel.Basic
import SymplecticGeometry.Analysis.Complex.HolomorphicQuadratic
import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.ChartChange
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ModelDbar
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.PeakFunction

/-!
# The change near a zero of `∇′s`: the critical point at the centre

Let `s' = s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)` be the section that
`Complement/Modification/Local.lean` builds from `s` near a point `a`, and let
`f₀ = D.quotientModel k a (D.peakPair k a c s) 0` be the quadratic model of its pencil quotient.
Near the centre of the chart, the reading of `s'` is `c⁻¹ f₀` times the Gaussian
`exp (-‖z‖ ^ 2 / 4)`, so the function `-log ‖s'‖` read in the chart is
`-log ‖f₀‖ + ‖z‖ ^ 2 / 4` up to the constant `log ‖c‖`. Read on `EuclideanSpace ℂ ι` through
`complexToRealEuclideanIsometry`, `f₀` is `w + q v v`, for `w = f₀ 0` and a complex bilinear form
`q` with `q v v = Q(v, v) / 2`, `Q = D.quotientHessian k a (D.peakPair k a c s)`. So
`ContinuousLinearMap.isNondegenerateCriticalPoint_neg_log_norm_add_apply_self_add_mul_norm_sq_iff`
with the coefficient `1 / 4` decides when the centre is a nondegenerate critical point.

The same data compute the derivative at the centre of the reading of `∂ s'`. The reading of `s'`
is critical at `0`, since `f₀` has no linear term and the Gaussian is flat there, so its model
connection vanishes at `0`; then the pushed-forward structure, which is `J₀` at `0`, gives the
same derivative there as `J₀` (`SymplecticGeometry.hasFDerivAt_modelDelWith_sub_modelDelWith_zero`),
and that derivative is the one of the Gaussian `∂` `gaussianDel (1 / 2)` of `c⁻¹ f₀`. In complex
coordinates it sends `v` to `c⁻¹` times the vector with coordinates
`(q.flip + q) v e_i - (1 / 2) w v̄_i`, which vanishes for each `v` that the kernel condition above
allows. So an injective derivative leaves only `v = 0`, and the centre is nondegenerate.

## Main results

* `RescaledUnitaryCharts.quotientModel_peakPair_zero_ne_zero`: `f₀ 0 ≠ 0` when `s' a ≠ 0`.
* `RescaledUnitaryCharts.neg_log_norm_sub_smul_criticalPointCorrection_peakPair_eventuallyEq`:
  near `0`, `-log ‖s'‖` read in the chart is `-log ‖f₀‖ + ‖z‖ ^ 2 / 4 + log ‖c‖`.
* `isNondegenerateCriticalPoint_neg_log_norm_sub_smul_criticalPointCorrection_peakPair_iff`, in
  `SymplecticGeometry.RescaledUnitaryCharts`: `0` is a nondegenerate critical point of that
  function exactly when the only `v` with `(q.flip + q) v u = (1 / 2) * w * ⟪v, u⟫` for all `u`
  is `0`.
* `RescaledUnitaryCharts.fderiv_delReading_sub_smul_criticalPointCorrection_peakPair_zero`: on a
  boundaryless manifold, the derivative at `0` of the reading of `∂ s'` is that of
  `gaussianDel (1 / 2) (c⁻¹ • (f₀ ∘ e))` composed with `e.symm`, for
  `e = complexToRealEuclideanIsometry ι`.
* `eq_zero_of_injective_fderiv_delReading_sub_smul_criticalPointCorrection_peakPair`, in
  `SymplecticGeometry.RescaledUnitaryCharts`: if that derivative is injective, the only `v` of
  the kernel condition is `0`.
* `isNondegenerateCriticalPoint_neg_log_norm_sub_smul_criticalPointCorrection_peakPair`, in
  `SymplecticGeometry.RescaledUnitaryCharts`: so then `0` is a nondegenerate critical point of
  `-log ‖s'‖` read in the chart.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

open Bundle TauCeti Metric
open scoped Manifold ContDiff Topology InnerProductSpace

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- At the centre, the quadratic model `D.quotientModel k a (D.peakPair k a c s) 0` does not
vanish if the changed section `s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)`
does not vanish at `a`, under the hypotheses of
`reading_sub_smul_criticalPointCorrection_peakPair_eventuallyEq` and `0 < r`. -/
theorem quotientModel_peakPair_zero_ne_zero {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M) {r : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 2) (hrk : r / 2 < ρ₀ * √k) {c : ℂ} (hc : c ≠ 0)
    (s : Π y, PowerBundle P k y)
    (hsa : (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)) a ≠ 0) :
    D.quotientModel k a (D.peakPair k a c s) 0 0 ≠ 0 := by
  have h := (D.reading_sub_smul_criticalPointCorrection_peakPair_eventuallyEq hk hk0 a hr hrk hc
    s (z := 0) (by simpa using half_pos hr0)).eq_of_nhds
  have hn := D.norm_reading_apply_zero hk a
    (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))
  intro h0
  rw [h, Pi.smul_apply, h0, zero_mul, smul_zero, norm_zero] at hn
  exact hsa (norm_eq_zero.1 hn.symm)

/-- **`-log ‖·‖` of the changed section, read in the chart.** Under the hypotheses of
`reading_sub_smul_criticalPointCorrection_peakPair_eventuallyEq`, with `0 < r` and the changed
section `s' = s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)` nonzero at `a`,
near `0` the function `z ↦ -log ‖s' ((D.chart k a).symm z)‖` is
`z ↦ -log ‖f₀ z‖ + ‖z‖ ^ 2 / 4 + log ‖c‖`, for `f₀ = D.quotientModel k a (D.peakPair k a c s) 0`
the quadratic model of the pencil quotient. -/
theorem neg_log_norm_sub_smul_criticalPointCorrection_peakPair_eventuallyEq {k : ℕ}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 2)
    (hrk : r / 2 < ρ₀ * √k) {c : ℂ} (hc : c ≠ 0) (s : Π y, PowerBundle P k y)
    (hsa : (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)) a ≠ 0) :
    (fun z ↦ -Real.log
        ‖(s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))
          ((D.chart k a).symm z)‖) =ᶠ[𝓝 0]
      fun z ↦ -Real.log ‖D.quotientModel k a (D.peakPair k a c s) 0 z‖ + ‖z‖ ^ 2 / 4 +
        Real.log ‖c‖ := by
  have hf₀ : ∀ᶠ z in 𝓝 0, D.quotientModel k a (D.peakPair k a c s) 0 z ≠ 0 :=
    ((D.hasFDerivAt_quotientModel k a _ 0 0).continuousAt).eventually_ne
      (D.quotientModel_peakPair_zero_ne_zero hk hk0 a hr0 hr hrk hc s hsa)
  filter_upwards [D.reading_sub_smul_criticalPointCorrection_peakPair_eventuallyEq hk hk0 a hr
    hrk hc s (z := 0) (by simpa using half_pos hr0), hf₀] with z hz hz₀
  rw [← norm_reading, hz, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (inv_ne_zero (norm_ne_zero_iff.2 hc))
      (mul_ne_zero (norm_ne_zero_iff.2 hz₀) (Real.exp_pos _).ne'),
    Real.log_mul (norm_ne_zero_iff.2 hz₀) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  ring

/-- **The centre as a critical point of `-log ‖·‖` of the changed section.** Under the hypotheses
of `neg_log_norm_sub_smul_criticalPointCorrection_peakPair_eventuallyEq`, let
`f₀ = D.quotientModel k a (D.peakPair k a c s) 0`, `Q = D.quotientHessian k a (D.peakPair k a c s)`
and let `q` be a complex bilinear form on `EuclideanSpace ℂ ι` with `q v v = Q(v, v) / 2`. Then `0`
is a nondegenerate critical point of `z ↦ -log ‖s' ((D.chart k a).symm z)‖`, for
`s' = s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)` the changed section,
exactly when the only `v` with `(q.flip + q) v u = (1 / 2) * f₀ 0 * ⟪v, u⟫` for all `u` is `0`. -/
theorem isNondegenerateCriticalPoint_neg_log_norm_sub_smul_criticalPointCorrection_peakPair_iff
    {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 2)
    (hrk : r / 2 < ρ₀ * √k) {c : ℂ} (hc : c ≠ 0) (s : Π y, PowerBundle P k y)
    (hsa : (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)) a ≠ 0)
    (q : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι →L[ℂ] ℂ)
    (hq : ∀ v, q v v = (1 / 2 : ℂ) *
      (D.quotientHessian k a (D.peakPair k a c s)).toQuadraticForm' (WithLp.ofLp v)) :
    IsNondegenerateCriticalPoint (fun z ↦ -Real.log
        ‖(s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))
          ((D.chart k a).symm z)‖) 0 ↔
      ∀ v, (∀ u, (q.flip + q) v u =
        (1 / 2 : ℂ) * D.quotientModel k a (D.peakPair k a c s) 0 0 * ⟪v, u⟫_ℂ) → v = 0 := by
  set w := D.quotientModel k a (D.peakPair k a c s) 0 0 with hw_def
  have hw : w ≠ 0 := D.quotientModel_peakPair_zero_ne_zero hk hk0 a hr0 hr hrk hc s hsa
  have hw₀ : w = D.quotientReading k a (D.peakPair k a c s) 0 := by
    rw [hw_def, quotientModel_zero, add_zero]
  set e : StdSpace ι ≃L[ℝ] EuclideanSpace ℂ ι :=
    (complexToRealEuclideanIsometry ι).symm.toContinuousLinearEquiv
  -- Read through `e`, the quadratic model is `w + q v v` and the norm is unchanged.
  have hmodel (z : StdSpace ι) :
      D.quotientModel k a (D.peakPair k a c s) 0 z = w + q (e z) (e z) := by
    rw [hq, quotientModel_def, hw₀, add_zero, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      complexToRealEuclideanIsometry_symm_apply, WithLp.ofLp_toLp]
  have hnorm (z : StdSpace ι) : ‖e z‖ = ‖z‖ := by
    rw [LinearIsometryEquiv.coe_toContinuousLinearEquiv, LinearIsometryEquiv.norm_map]
  set h : EuclideanSpace ℂ ι → ℝ := fun v ↦ -Real.log ‖w + q v v‖ + (1 / 4 : ℝ) * ‖v‖ ^ 2
  have heq := (D.neg_log_norm_sub_smul_criticalPointCorrection_peakPair_eventuallyEq hk hk0 a
    hr0 hr hrk hc s hsa).trans (Filter.Eventually.of_forall fun z ↦
      show _ = (h ∘ e) z + Real.log ‖c‖ by
        simp only [h, Function.comp_apply, hmodel, hnorm]
        ring)
  have hf : ContDiffAt ℝ 2 h (e 0) := by
    rw [map_zero]
    exact (q.contDiffAt_neg_log_norm_add_apply_self hw).add
      (contDiffAt_const.mul (contDiff_norm_sq ℂ).contDiffAt)
  rw [heq.isNondegenerateCriticalPoint_iff, isNondegenerateCriticalPoint_add_const_iff,
    isNondegenerateCriticalPoint_comp_iff hf e.contDiff.contDiffAt ⟨e, e.fderiv.symm⟩, map_zero,
    q.isNondegenerateCriticalPoint_neg_log_norm_add_apply_self_add_mul_norm_sq_iff hw]
  norm_num

/-! ### The derivative of `∂` at the centre -/

section Del

variable [I.Boundaryless]

/-- **The derivative of `∂` of the changed section at the centre.** On a boundaryless manifold,
for `k₀ ≤ k` with `k ≠ 0`, `0 < r ≤ 2` with `r / 2 < ρ₀ * √k`, and `c ≠ 0`, let
`s' = s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)` be the changed section and
`f₀ = D.quotientModel k a (D.peakPair k a c s) 0`. The real derivative at `0` of the reading of
`∂ s'` is the derivative at `0` of `gaussianDel (1 / 2) (c⁻¹ • (f₀ ∘ e))` composed with `e.symm`,
for `e = complexToRealEuclideanIsometry ι`. -/
theorem fderiv_delReading_sub_smul_criticalPointCorrection_peakPair_zero {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) (a : M) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 2) (hrk : r / 2 < ρ₀ * √k) {c : ℂ}
    (hc : c ≠ 0) (s : Π y, PowerBundle P k y) :
    fderiv ℝ (D.delReading k a
        (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))) 0 =
      (fderiv ℝ (gaussianDel (1 / 2)
          (c⁻¹ • (D.quotientModel k a (D.peakPair k a c s) 0 ∘ complexToRealEuclideanIsometry ι)))
          0).comp
        ((complexToRealEuclideanIsometry ι).symm.toContinuousLinearEquiv :
          StdSpace ι →L[ℝ] EuclideanSpace ℂ ι) := by
  set e := complexToRealEuclideanIsometry ι
  set s' := s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)
  set f₀ := D.quotientModel k a (D.peakPair k a c s) 0
  set Jx := J.chartPushforward (D.chart k a).toOpenPartialHomeomorph
  -- The reading of `s'` is `q` times the Gaussian, and `q` is `c⁻¹ f₀` near `0`.
  set q : StdSpace ι → ℂ := fun y ↦ D.reading k a s' y * Real.exp (‖y‖ ^ 2 / 4)
  set g : StdSpace ι → ℂ := fun y ↦ q y * Real.exp (-‖y‖ ^ 2 / 4)
  have hqG : D.reading k a s' = g := funext fun y ↦ by
    simp only [g, q]
    rw [mul_assoc, ofReal_exp_norm_sq_div_four_mul_ofReal_exp_neg_norm_sq_div_four, mul_one]
  have hqe : q =ᶠ[𝓝 0] c⁻¹ • f₀ :=
    D.reading_sub_smul_criticalPointCorrection_peakPair_mul_exp_eventuallyEq hk hk0 a hr hrk hc s
      (z := 0) (by simpa using half_pos hr0)
  have hf₀ : ContDiff ℝ 2 (c⁻¹ • f₀) := (D.contDiff_quotientModel k a _ 0).const_smul c⁻¹
  have hqd : ∀ᶠ y in 𝓝 0, DifferentiableAt ℝ q y := hqe.eventually_nhds.mono fun y hy ↦
    ((hf₀.differentiable two_ne_zero) y).congr_of_eventuallyEq hy
  have hq2 : ContDiffAt ℝ 2 q 0 := hf₀.contDiffAt.congr_of_eventuallyEq hqe
  have hge : g =ᶠ[𝓝 0] fun y ↦ (c⁻¹ • f₀) y * (Real.exp (-‖y‖ ^ 2 / 4) : ℂ) :=
    hqe.mono fun y hy ↦ by simp only [g, hy]
  have hg2 : ContDiffAt ℝ 2 g 0 :=
    (hf₀.mul contDiff_ofReal_gaussian).contDiffAt.congr_of_eventuallyEq hge
  -- The model connection of the reading vanishes at the centre, so the change of structure from
  -- `J₀` to the pushed-forward structure does not change the derivative there.
  have hconn : modelConnection g 0 = 0 := by
    rw [modelConnection_zero_eq_fderiv, hge.fderiv_eq,
      fderiv_fun_mul (hf₀.differentiable two_ne_zero 0)
        (contDiff_ofReal_gaussian.differentiable two_ne_zero 0),
      fderiv_ofReal_gaussian_zero, fderiv_const_smul_field]
    ext v
    simp [f₀]
  have hE : HasFDerivAt (fun w ↦ modelDelWith Jx g w - modelDel g w)
      (0 : StdSpace ι →L[ℝ] StdSpace ι →L[ℝ] ℂ) 0 := by
    have hJx : DifferentiableAt ℝ Jx 0 :=
      (J.contDiffAt_chartPushforward (D.chart k a) (D.zero_mem_chart_target hk a)).differentiableAt
        (by simp)
    simp only [modelDel_def]
    exact hasFDerivAt_modelDelWith_sub_modelDelWith_zero hJx (differentiableAt_const _)
      (D.chartPushforward_zero_eq hk a)
      ((contDiffAt_modelConnection (n := 1) hg2).differentiableAt one_ne_zero) hconn
  -- So the reading of `∂ s'` and the Gaussian `∂` of `q` have the same derivative at `0`.
  set Φ : StdSpace ι → EuclideanSpace ℂ ι := fun w ↦
    (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) • gaussianDel (1 / 2) (q ∘ e) (e.symm w)
  have hFΦ : (fun w ↦ D.delReading k a s' w - Φ w) =ᶠ[𝓝 0]
      fun w ↦ stdFrameCoords ι ℂ (modelDelWith Jx g w - modelDel g w) := by
    filter_upwards [hqd] with w hw
    ext i
    rw [D.delReading_sub_smul_gaussianDel_apply (Filter.Eventually.of_forall
      (fun y ↦ congrFun hqG y)) hw i, stdFrameCoords_apply_apply]
  have hqe2 : q ∘ e =ᶠ[𝓝 0] (c⁻¹ • f₀) ∘ e := by
    refine hqe.comp_tendsto ?_
    simpa using e.continuous.tendsto (0 : EuclideanSpace ℂ ι)
  have hgd : DifferentiableAt ℝ (gaussianDel (1 / 2) (q ∘ e)) (e.symm 0) := by
    rw [map_zero]
    exact (contDiffAt_gaussianDel (1 / 2) (n := 1)
      ((show ContDiffAt ℝ 2 q (e 0) by rwa [map_zero]).comp 0 e.contDiff.contDiffAt))
      |>.differentiableAt one_ne_zero
  have hΨ : DifferentiableAt ℝ (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) 0 :=
    hgd.comp 0 e.symm.differentiable.differentiableAt
  have hΦ : DifferentiableAt ℝ Φ 0 := (differentiableAt_ofReal_gaussian 0).smul hΨ
  have hF : HasFDerivAt (D.delReading k a s') (fderiv ℝ Φ 0) 0 := by
    have h := (((stdFrameCoords ι ℂ).hasFDerivAt.comp 0 hE).congr_of_eventuallyEq hFΦ).add
      hΦ.hasFDerivAt
    rw [ContinuousLinearMap.comp_zero, zero_add] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
      (sub_add_cancel (D.delReading k a s' w) (Φ w)).symm)
  have hΦd : fderiv ℝ Φ 0 = fderiv ℝ (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) 0 :=
    fderiv_ofReal_gaussian_smul_zero hΨ
  have hcr : fderiv ℝ (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) 0 =
      (fderiv ℝ (gaussianDel (1 / 2) (q ∘ e)) 0).comp
        (e.symm.toContinuousLinearEquiv : StdSpace ι →L[ℝ] EuclideanSpace ℂ ι) := by
    have h := e.symm.toContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ)
      (f := gaussianDel (1 / 2) (q ∘ e)) (x := (0 : StdSpace ι))
    rwa [map_zero, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h
  rw [hF.fderiv, hΦd, hcr, (hqe2.gaussianDel (1 / 2)).fderiv_eq]
  rfl

/-- **Injectivity of the derivative of `∂` gives the kernel condition.** On a boundaryless
manifold, under the hypotheses of
`isNondegenerateCriticalPoint_neg_log_norm_sub_smul_criticalPointCorrection_peakPair_iff` but
without `s' a ≠ 0`, let `q` be a complex bilinear form on `EuclideanSpace ℂ ι` with
`q v v = Q(v, v) / 2`, `Q = D.quotientHessian k a (D.peakPair k a c s)`, and let
`f₀ = D.quotientModel k a (D.peakPair k a c s) 0`. If the real derivative at `0` of the reading
of `∂ s'`, for the changed section
`s' = s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)`, is injective, then the
only `v` with `(q.flip + q) v u = (1 / 2) * f₀ 0 * ⟪v, u⟫` for all `u` is `0`. -/
theorem eq_zero_of_injective_fderiv_delReading_sub_smul_criticalPointCorrection_peakPair
    {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 2)
    (hrk : r / 2 < ρ₀ * √k) {c : ℂ} (hc : c ≠ 0) (s : Π y, PowerBundle P k y)
    (q : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι →L[ℂ] ℂ)
    (hq : ∀ v, q v v = (1 / 2 : ℂ) *
      (D.quotientHessian k a (D.peakPair k a c s)).toQuadraticForm' (WithLp.ofLp v))
    (hinj : Function.Injective (fderiv ℝ (D.delReading k a
      (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))) 0))
    {v : EuclideanSpace ℂ ι} (hv : ∀ u, (q.flip + q) v u =
      (1 / 2 : ℂ) * D.quotientModel k a (D.peakPair k a c s) 0 0 * ⟪v, u⟫_ℂ) :
    v = 0 := by
  set w := D.quotientModel k a (D.peakPair k a c s) 0 0 with hw_def
  -- Read through `complexToRealEuclideanIsometry ι`, `c⁻¹ f₀` is `c⁻¹ (w + q x x)`, which is
  -- complex differentiable.
  set h : EuclideanSpace ℂ ι → ℂ := fun x ↦ c⁻¹ * (w + q x x)
  have hw₀ : w = D.quotientReading k a (D.peakPair k a c s) 0 := by
    rw [hw_def, quotientModel_zero, add_zero]
  have hmodel : c⁻¹ • (D.quotientModel k a (D.peakPair k a c s) 0 ∘
      complexToRealEuclideanIsometry ι) = h := by
    funext x
    rw [Pi.smul_apply, Function.comp_apply, smul_eq_mul, quotientModel_def,
      complexToRealEuclideanIsometry_apply, ContinuousLinearEquiv.symm_apply_apply]
    simp only [h, hq, hw₀, add_zero]
  have hhd (y : EuclideanSpace ℂ ι) : HasFDerivAt (𝕜 := ℂ) h (c⁻¹ • (q.flip y + q y)) y :=
    ((q.hasFDerivAt_apply_self y).const_add w).const_mul c⁻¹
  have hwirt (i : ι) : (fun y ↦ wirtingerDeriv h y (EuclideanSpace.single i 1)) =
      (c⁻¹ • (q.flip + q).flip (EuclideanSpace.single i 1)).restrictScalars ℝ := by
    funext y
    rw [(hhd y).differentiableAt.wirtingerDeriv_eq_fderiv, (hhd y).fderiv]
    simp
  have hh2 : ContDiffAt ℝ 2 h 0 :=
    ((contDiff_const.mul (contDiff_const.add (q.isBoundedBilinearMap.contDiff.comp
      (contDiff_id.prodMk contDiff_id)))).restrict_scalars ℝ).contDiffAt
  have hzero : fderiv ℝ (D.delReading k a
      (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))) 0
      (complexToRealEuclideanIsometry ι v) = 0 := by
    rw [D.fderiv_delReading_sub_smul_criticalPointCorrection_peakPair_zero hk hk0 a hr0 hr hrk hc
      s, hmodel]
    ext i
    rw [ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      LinearIsometryEquiv.symm_apply_apply]
    rw [fderiv_gaussianDel_apply _ hh2, hwirt i, ContinuousLinearMap.fderiv]
    have := hv (EuclideanSpace.single i 1)
    simp only [EuclideanSpace.inner_single_right, add_apply,
      ContinuousLinearMap.flip_apply, one_mul] at this
    simp [h]
    linear_combination c⁻¹ * this
  exact (complexToRealEuclideanIsometry ι).injective (hinj (by rw [hzero, map_zero, map_zero]))

/-- **The centre is a nondegenerate critical point when `∂` is transverse there.** On a
boundaryless manifold, under the hypotheses of
`isNondegenerateCriticalPoint_neg_log_norm_sub_smul_criticalPointCorrection_peakPair_iff`, if the
real derivative at `0` of the reading of `∂ s'`, for the changed section
`s' = s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)`, is injective, then `0` is
a nondegenerate critical point of `z ↦ -log ‖s' ((D.chart k a).symm z)‖`. -/
theorem isNondegenerateCriticalPoint_neg_log_norm_sub_smul_criticalPointCorrection_peakPair
    {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (a : M) {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 2)
    (hrk : r / 2 < ρ₀ * √k) {c : ℂ} (hc : c ≠ 0) (s : Π y, PowerBundle P k y)
    (hsa : (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s)) a ≠ 0)
    (q : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι →L[ℂ] ℂ)
    (hq : ∀ v, q v v = (1 / 2 : ℂ) *
      (D.quotientHessian k a (D.peakPair k a c s)).toQuadraticForm' (WithLp.ofLp v))
    (hinj : Function.Injective (fderiv ℝ (D.delReading k a
      (s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))) 0)) :
    IsNondegenerateCriticalPoint (fun z ↦ -Real.log
        ‖(s - c⁻¹ • D.criticalPointCorrection k a r 0 (D.peakPair k a c s))
          ((D.chart k a).symm z)‖) 0 :=
  (D.isNondegenerateCriticalPoint_neg_log_norm_sub_smul_criticalPointCorrection_peakPair_iff hk
    hk0 a hr0 hr hrk hc s hsa q hq).2 fun _ hv ↦
    D.eq_zero_of_injective_fderiv_delReading_sub_smul_criticalPointCorrection_peakPair hk hk0 a hr0
      hr hrk hc s q hq hinj hv

end Del

end RescaledUnitaryCharts

end SymplecticGeometry

end
