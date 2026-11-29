/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Complement.Transversality.Basic
public import SymplecticGeometry.Analysis.Complex.GaussianDel.Basic
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.FrameChange
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ModelDbar
import SymplecticGeometry.LinearAlgebra.Complex.LinearPart
import SymplecticGeometry.Topology.Algebra.Module.ComplexSmulI
import TauCeti.Analysis.SpecialFunctions.Pow.Real

/-!
# Changes of chart for the reading of `∂ s`

Let `D` be rescaled unitary charts of radius `ρ₀ > 0`. The reading `D.delReading k x s` of
`∂ s` in the chart centred at `x` is the model `∂` of the reading of `s` for the structure
`J_{k,x}` pushed forward by the chart. Where the reading of `s` is `q * G`, for the Gaussian
`G = exp (-‖·‖ ^ 2 / 4)`, the model `∂` for the standard structure `J₀` is `G` times the
Gaussian `(1,0)`-derivative `SymplecticGeometry.gaussianDel (1 / 2)` of `q` read in the complex
coordinates of `TauCeti.complexToRealEuclideanIsometry ι`
(`SymplecticGeometry.modelDel_mul_gaussian_complexToRealEuclideanIsometry_single`). Replacing
`J_{k,x}` by `J₀` costs `O(k ^ (-1/2))`.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.delReading_sub_smul_gaussianDel_apply`: where the
  reading of `s` is `q * G` near `w`, the coordinates at `w` of the difference below are those
  of the model `∂` of `q * G` for `J_{k,x}` minus that for `J₀`.
* `SymplecticGeometry.RescaledUnitaryCharts.delReading_mul_gaussian`: there is a constant `C`
  such that, for all large `k`, every centre `x`, every section `s` and every `q` with
  `D.reading k x s = q * G` on the ball of radius `2`, at each point `z` of that ball where `q` is
  `C²`, the `1`-jet norm at `z` of the difference between `D.delReading k x s` and
  `w ↦ G w • gaussianDel (1 / 2) (q ∘ e) (e.symm w)`, for `e = complexToRealEuclideanIsometry ι`,
  is at most `C * k ^ (-1/2)` times the `2`-jet norm of `q` at `z`. The difference is the change
  of structure in the model `∂` (`SymplecticGeometry.exists_jetNormAt_modelDelWith_sub_le`),
  and `J_{k,x} - J₀` is bounded by
  `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_chartPushforward_sub_le`.
* `SymplecticGeometry.RescaledUnitaryCharts.delReading_eq_frameChange_smul_comp` and
  `SymplecticGeometry.RescaledUnitaryCharts.delReading_eventuallyEq_frameChange_smul_comp`: for
  the transition `τ` from the chart centred at `y` to the chart centred at `x` and the change of
  frame `e`, the `i`-th coordinate of the reading of `∂ s` in the chart at `y` is `e` times the
  model `∂`, for `J_{k,x}`, of the reading in the chart at `x`, taken at `τ` and applied to
  `dτ e_i`. Since `dτ` is complex linear for the two pushed-forward structures
  (`SymplecticGeometry.RescaledUnitaryCharts.isComplexLinear_fderiv_chartTransition`), this follows
  from the covariance of the connection
  (`SymplecticGeometry.RescaledUnitaryCharts.connectionReading_eq_frameChange_smul_comp`), as the
  `∂̄` counterpart `SymplecticGeometry.RescaledUnitaryCharts.dbarReading_eq_frameChange_smul_comp`
  does.

## References

* [E. Giroux, *Remarks on Donaldson's symplectic submanifolds*][Giroux2017], Section B
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti Bundle Metric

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

/-- **The coordinates of `∂ s` minus the Gaussian `∂` of `q`.** If the reading of `s` in the
chart centred at `x` agrees near `w` with `q * G`, for the Gaussian `G y = exp (-‖y‖ ^ 2 / 4)`,
and `q` is differentiable at `w`, then the `i`-th coordinate of
`D.delReading k x s w - G w • gaussianDel (1 / 2) (q ∘ e) (e.symm w)`, for
`e = complexToRealEuclideanIsometry ι`, is the value at `e (EuclideanSpace.single i 1)` of the
model `∂` of `q * G` at `w` for the pushed-forward structure `J_{k,x}` minus its model `∂`
`modelDel` for the standard structure. -/
theorem delReading_sub_smul_gaussianDel_apply {k : ℕ} {x : M} {s : Π y, PowerBundle P k y}
    {q : StdSpace ι → ℂ} {w : StdSpace ι}
    (hsq : D.reading k x s =ᶠ[𝓝 w] fun y ↦ q y * Real.exp (-‖y‖ ^ 2 / 4))
    (hq : DifferentiableAt ℝ q w) (i : ι) :
    (D.delReading k x s w - (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) •
        gaussianDel (1 / 2) (q ∘ complexToRealEuclideanIsometry ι)
          ((complexToRealEuclideanIsometry ι).symm w)) i =
      (modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
          (fun y ↦ q y * Real.exp (-‖y‖ ^ 2 / 4)) w -
        modelDel (fun y ↦ q y * Real.exp (-‖y‖ ^ 2 / 4)) w)
        (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)) := by
  set e := complexToRealEuclideanIsometry ι
  have hq' : DifferentiableAt ℝ q (e (e.symm w)) := by
    rwa [LinearIsometryEquiv.apply_symm_apply]
  have h := modelDel_mul_gaussian_complexToRealEuclideanIsometry_single hq' i
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] at h
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, delReading_def, PiLp.toLp_apply,
    modelDelWith_congr_of_eventuallyEq hsq, ← h, sub_apply]

/-- **The reading of `∂ s` for a reading `q * G`.** On a boundaryless manifold, for rescaled
unitary charts of radius `ρ₀ > 0`, there is a constant `C ≥ 0` such that, for all large `k`,
every centre `x`, every section `s` of `PowerBundle P k` and every `q : StdSpace ι → ℂ` with
`D.reading k x s y = q y * G y` on the ball of radius `2`, for the Gaussian
`G y = exp (-‖y‖ ^ 2 / 4)`, and at every point `z` of that ball where `q` is `C²`: the `1`-jet
norm at `z` of `D.delReading k x s` minus `w ↦ G w • gaussianDel (1 / 2) (q ∘ e) (e.symm w)`, for
`e = complexToRealEuclideanIsometry ι`, is at most `C * k ^ (-1/2)` times the `2`-jet norm of `q`
at `z`. -/
theorem delReading_mul_gaussian [I.Boundaryless] (hρ₀ : 0 < ρ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (s : Π y, PowerBundle P k y)
      (q : StdSpace ι → ℂ),
      (∀ y ∈ ball (0 : StdSpace ι) 2, D.reading k x s y = q y * Real.exp (-‖y‖ ^ 2 / 4)) →
      ∀ z ∈ ball (0 : StdSpace ι) 2, ContDiffAt ℝ 2 q z →
        jetNormAt ℝ 1 (fun w ↦ D.delReading k x s w - (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) •
            gaussianDel (1 / 2) (q ∘ complexToRealEuclideanIsometry ι)
              ((complexToRealEuclideanIsometry ι).symm w)) z ≤
          C * (k : ℝ) ^ (-1 / 2 : ℝ) * jetNormAt ℝ 2 q z := by
  obtain ⟨A, hA0, hA⟩ := exists_jetNormAt_modelDelWith_sub_le (ι := ι) 1
  obtain ⟨C₀, hC₀0, hC₀⟩ := D.exists_jetNormAt_chartPushforward_sub_le 1
  obtain ⟨B, hB0, hB⟩ := exists_jetNormAt_le_of_isCompact
    (contDiff_ofReal_gaussian (E := StdSpace ι) (n := 2)) (isCompact_closedBall 0 2)
  set e := complexToRealEuclideanIsometry ι
  -- The coordinates on the vectors `e_i`, as a continuous linear map.
  set T : (StdSpace ι →L[ℝ] ℂ) →L[ℝ] EuclideanSpace ℂ ι :=
    ((PiLp.continuousLinearEquiv 2 ℝ fun _ : ι ↦ ℂ).symm : (ι → ℂ) →L[ℝ] EuclideanSpace ℂ ι).comp
      (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.apply ℝ ℂ (e (EuclideanSpace.single i 1)))
  refine ⟨‖T‖ * A * C₀ * B * 36, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 2 hρ₀]
    with k hk hkρ x s q hsq z hz hq
  set Jx := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph
  set J₀ : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι :=
    fun _ ↦ LinearMap.toContinuousLinearMap (stdComplexStructure ι).toLinearMap
  set g : StdSpace ι → ℂ := fun y ↦ q y * Real.exp (-‖y‖ ^ 2 / 4)
  have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.1 hz
  have hzb : z ∈ ball (0 : StdSpace ι) (ρ₀ * √k) := mem_ball_zero_iff.2 (hz2.trans hkρ)
  -- Near `z`, the difference is the change of structure in the model `∂` of `g`.
  have heq : (fun w ↦ D.delReading k x s w - (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) •
      gaussianDel (1 / 2) (q ∘ e) (e.symm w)) =ᶠ[𝓝 z]
      T ∘ fun w ↦ modelDelWith Jx g w - modelDelWith J₀ g w := by
    filter_upwards [isOpen_ball.mem_nhds hz, hq.eventually (by simp)] with w hw hqw
    ext i
    rw [D.delReading_sub_smul_gaussianDel_apply
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hsq)
      (hqw.differentiableAt (by norm_num)) i, modelDel_def]
    simp only [Function.comp_apply, T, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, PiLp.continuousLinearEquiv_symm_apply,
      ContinuousLinearMap.pi_apply, ContinuousLinearMap.apply_apply, PiLp.toLp_apply]
    -- The two sides differ only by the local abbreviations `Jx`, `J₀`, `g` and `e`.
    rfl
  have hJx : ContDiffAt ℝ 1 Jx z :=
    (J.contDiffAt_chartPushforward (D.chart k x) (D.ball_subset_target hk x hzb)).of_le
      (by exact_mod_cast le_top)
  have hJ₀ : ContDiffAt ℝ 1 J₀ z := contDiffAt_const
  have hG : ContDiffAt ℝ 2 (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z :=
    contDiff_ofReal_gaussian.contDiffAt
  have hg : ContDiffAt ℝ (1 + 1 : ℕ) g z := hq.mul hG
  -- The `2`-jet of `g` is at most `4 B` times that of `q`.
  have hgq : jetNormAt ℝ (1 + 1) g z ≤ 4 * B * jetNormAt ℝ 2 q z := by
    have h := jetNormAt_fun_smul_le (𝕜 := ℝ) hq hG
    have := jetNormAt_nonneg (𝕜 := ℝ) 2 q z
    have := hB z (mem_closedBall_zero_iff.2 hz2.le)
    simp only [smul_eq_mul] at h
    exact h.trans (by nlinarith)
  -- The `1`-jet of `Jx - J₀` is at most `3 C₀ k ^ (-1/2)`.
  have hj : jetNormAt ℝ 1 (fun w ↦ Jx w - J₀ w) z ≤ C₀ * (k : ℝ) ^ (-1 / 2 : ℝ) * 3 := by
    rw [← Real.inv_sqrt_eq_rpow]
    exact (hC₀ hk x hzb).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  rw [jetNormAt_congr_of_eventuallyEq 1 heq]
  refine (jetNormAt_comp_left_le T ((contDiffAt_modelDelWith hJx hg).sub
    (contDiffAt_modelDelWith hJ₀ hg))).trans ?_
  have := jetNormAt_nonneg (𝕜 := ℝ) 1 (fun w ↦ Jx w - J₀ w) z
  have := jetNormAt_nonneg (𝕜 := ℝ) (1 + 1) g z
  calc _ ≤ ‖T‖ * (A * 3 * (C₀ * (k : ℝ) ^ (-1 / 2 : ℝ) * 3) * (4 * B * jetNormAt ℝ 2 q z)) := by
        refine mul_le_mul_of_nonneg_left ((hA Jx J₀ g hg hJx hJ₀).trans ?_) (norm_nonneg T)
        gcongr
        linarith
    _ = _ := by ring

/-! ### Changes of chart -/

/-- **Covariance of the reading of `∂ s`.** Let `α` be a connection form, `k ≥ k₀`, and `τ` the
transition from the chart centred at `y` to the chart centred at `x`. At a point `w` of
`D.chartTransitionDomain k x y`, for a section `s` of `PowerBundle P k` whose reading in the chart
at `x` is differentiable at `τ w`, the `i`-th coordinate of the reading of `∂ s` in the chart at
`y` at `w` is the change of frame `e(w)` times the model `∂`, for `J_x`, of the reading of `s` in
the chart at `x`, taken at `τ w` and applied to `dτ_w e_i`. Here `J_x` is `J` pushed forward by
the chart at `x` and `e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem delReading_eq_frameChange_smul_comp (hα : IsCircleConnectionForm α) {k : ℕ}
    (hk : k₀ ≤ k) {x y : M} {w : StdSpace ι} (hw : w ∈ D.chartTransitionDomain k x y)
    {s : Π y, PowerBundle P k y}
    (hs : DifferentiableAt ℝ (D.reading k x s) (D.chartTransition k x y w)) :
    D.delReading k y s w = WithLp.toLp 2 fun i ↦ D.frameChange k x y w *
      modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) (D.reading k x s)
        (D.chartTransition k x y w)
        (fderiv ℝ (D.chartTransition k x y) w
          (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1))) := by
  have hT :=
    D.isComplexLinear_fderiv_chartTransition (D.chartTransitionDomain_subset_source k x y hw)
  ext i
  have h := LinearMap.congr_fun (hT.complexLinearPart_comp_right
    (J' := (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap)
    (D.connectionReading k x s (D.chartTransition k x y w) : StdSpace ι →ₗ[ℝ] ℂ))
    (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1))
  rw [delReading_apply, D.connectionReading_eq_frameChange_smul_comp hα hk hw hs,
    PiLp.toLp_apply, modelDelWith_def, ← connectionReading_def,
    complexLinearPartContinuousLinearMap_apply_apply,
    Complex.toLinearMap_smulIEquiv_eq_ofComplexModule, ContinuousLinearMap.toLinearMap_smul,
    complexLinearPart_complex_smul, LinearMap.smul_apply, ContinuousLinearMap.toLinearMap_comp, h,
    smul_eq_mul, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]

/-- Let `α` be a connection form, `k ≥ k₀`, `τ` the transition from the chart centred at `y` to
the chart centred at `x`, and `w` a point of `D.chartTransitionDomain k x y`. For a section `s` of
`PowerBundle P k` whose reading in the chart at `x` is differentiable near `τ w`, the reading of
`∂ s` in the chart at `y` agrees near `w` with the vector whose `i`-th coordinate is the change of
frame times the model `∂`, for `J` pushed forward by the chart at `x`, of the reading of `s` in
the chart at `x`, taken at `τ` and applied to `dτ e_i`, for
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem delReading_eventuallyEq_frameChange_smul_comp (hα : IsCircleConnectionForm α) {k : ℕ}
    (hk : k₀ ≤ k) {x y : M} {w : StdSpace ι} (hw : w ∈ D.chartTransitionDomain k x y)
    {s : Π y, PowerBundle P k y}
    (hs : ∀ᶠ u in 𝓝 (D.chartTransition k x y w), DifferentiableAt ℝ (D.reading k x s) u) :
    D.delReading k y s =ᶠ[𝓝 w] fun w' ↦ WithLp.toLp 2 fun i ↦ D.frameChange k x y w' *
      modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) (D.reading k x s)
        (D.chartTransition k x y w')
        (fderiv ℝ (D.chartTransition k x y) w'
          (complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1))) :=
  ((Filter.eventually_mem_set.2 ((D.isOpen_chartTransitionDomain k x y).mem_nhds hw)).and
    ((D.differentiableAt_chartTransition (D.chartTransitionDomain_subset_source k x y hw)
      ).continuousAt.tendsto.eventually hs)).mono fun _ ⟨hw', hs'⟩ ↦
    D.delReading_eq_frameChange_smul_comp hα hk hw' hs'

end RescaledUnitaryCharts

end SymplecticGeometry

end
