/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Modification.Local
public import SymplecticGeometry.Analysis.Complex.HolomorphicQuadratic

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

## Main results

* `RescaledUnitaryCharts.quotientModel_peakPair_zero_ne_zero`: `f₀ 0 ≠ 0` when `s' a ≠ 0`.
* `RescaledUnitaryCharts.neg_log_norm_sub_smul_criticalPointCorrection_peakPair_eventuallyEq`:
  near `0`, `-log ‖s'‖` read in the chart is `-log ‖f₀‖ + ‖z‖ ^ 2 / 4 + log ‖c‖`.
* `isNondegenerateCriticalPoint_neg_log_norm_sub_smul_criticalPointCorrection_peakPair_iff`, in
  `SymplecticGeometry.RescaledUnitaryCharts`: `0` is a nondegenerate critical point of that
  function exactly when the only `v` with `(q.flip + q) v u = (1 / 2) * w * ⟪v, u⟫` for all `u`
  is `0`.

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

end RescaledUnitaryCharts

end SymplecticGeometry

end
