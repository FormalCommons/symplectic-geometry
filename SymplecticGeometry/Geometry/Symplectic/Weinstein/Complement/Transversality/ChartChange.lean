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
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartChange
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ModelDbar
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import SymplecticGeometry.Analysis.Calculus.FDeriv.Comp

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
* `SymplecticGeometry.RescaledUnitaryCharts.delReading_sub_smul_gaussianDel_eventuallyEq`: the
  same near a point where `q` is `C¹`, as an eventual equality of functions.
* `SymplecticGeometry.RescaledUnitaryCharts.delReading_mul_gaussian`: there is a constant `C`
  such that, for all large `k`, every centre `x`, every section `s` and every `q` with
  `D.reading k x s = q * G` on the ball of radius `2`, at each point `z` of that ball where `q` is
  `C²`, the `1`-jet norm at `z` of the difference between `D.delReading k x s` and
  `w ↦ G w • gaussianDel (1 / 2) (q ∘ e) (e.symm w)`, for `e = complexToRealEuclideanIsometry ι`,
  is at most `C * k ^ (-1/2)` times the `2`-jet norm of `q` at `z`. The difference is the change
  of structure in the model `∂` (`SymplecticGeometry.exists_jetNormAt_modelDelWith_sub_le`),
  and `J_{k,x} - J₀` is bounded by
  `SymplecticGeometry.RescaledUnitaryCharts.exists_jetNormAt_chartPushforward_sub_le`.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_fderiv_delReading_zero_sub_le`: the same
  at the centre, for the derivatives; the Gaussian factor drops out there.
* `RescaledUnitaryCharts.fderiv_delReading_zero_eq_of_fderiv_eq_zero`: where moreover `q` is
  critical at `0`, the two derivatives at the centre are equal. The model connection of `q * G`
  then vanishes at `0`, so the change of structure does not change the derivative there
  (`SymplecticGeometry.hasFDerivAt_modelDelWith_sub_modelDelWith_zero`).
* `RescaledUnitaryCharts.exists_norm_fderiv_delReading_sub_fderiv_delReading_zero_le`: for two
  sections with readings `q * G` and `q' * G`, the derivatives at the centre of their readings of
  `∂` differ by `O(k ^ (-1/2))` times the `2`-jets of `q` and `q'`, plus a multiple of the
  `2`-jet of `q - q'`, through
  `SymplecticGeometry.norm_fderiv_gaussianDel_sub_fderiv_gaussianDel_le_jetNormAt`.
* `SymplecticGeometry.RescaledUnitaryCharts.delReading_eq_frameChange_smul_comp` and
  `SymplecticGeometry.RescaledUnitaryCharts.delReading_eventuallyEq_frameChange_smul_comp`: for
  the transition `τ` from the chart centred at `y` to the chart centred at `x` and the change of
  frame `e`, the reading of `∂ s` in the chart at `y` is `e • stdFrameCoords ι ℂ (ℓ ∘L dτ)`, for
  `ℓ` the model `∂`, for `J_{k,x}`, of the reading in the chart at `x`, taken at `τ`. Since `dτ`
  is complex linear for the two pushed-forward structures
  (`SymplecticGeometry.RescaledUnitaryCharts.isComplexLinear_fderiv_chartTransition`), this follows
  from the covariance of the connection
  (`SymplecticGeometry.RescaledUnitaryCharts.connectionReading_eq_frameChange_smul_comp`), as the
  `∂̄` counterpart `SymplecticGeometry.RescaledUnitaryCharts.dbarReading_eq_frameChange_smul_comp`
  does.
* `RescaledUnitaryCharts.norm_delReading_le_mul_norm_modelDelWith_mul_norm_fderiv`: the norm
  bound that the covariance gives, with `‖e‖ = 1` and `‖stdFrameCoords ι ℂ‖ ≤ √(card ι)`: the
  reading of `∂ s` in the chart at `y` at `w` is at most `√(card ι) * ‖ℓ‖ * ‖dτ_w‖`. The two value
  bounds below go through it.
* `RescaledUnitaryCharts.exists_mul_norm_delReading_le_norm_delReading_chart_symm_zero`:
  there is `c > 0` such that, for all large `k`, `c` times the norm of the reading of `∂ s` in
  the chart at `x` at a point `z` with `‖z‖ ≤ 1` is at most the norm of its reading at `0` in the
  chart centred at `y = (D.chart k x)⁻¹ z`. Reading `∂ s` at `z` through the chart at `y`, by the
  covariance above for the transition `τ'` back to the chart at `y`, which sends `z` to `0`, gives
  `e • stdFrameCoords ι ℂ (ℓ ∘L dτ'_z)` with `‖e‖ = 1` and `ℓ` the model `∂` at the centre, which
  is complex linear for `J₀`, so that `‖ℓ‖` is the norm of the reading at `0`
  (`SymplecticGeometry.RescaledUnitaryCharts.norm_delReading_zero_eq_norm_modelDel`); and
  `‖dτ'_z‖ ≤ √2` on a comparison radius.
* `RescaledUnitaryCharts.exists_norm_delReading_chart_symm_zero_le_mul_norm_delReading`: the
  reverse bound, with a constant `C ≥ 0`. The covariance at `0` for the transition `τ` from the
  chart at `y` to the chart at `x`, with `τ 0 = z`, writes the reading at the centre as
  `(e ℓ (dτ_0 e_i))ᵢ`, for `ℓ` the model `∂` at `z` for `J_x`, and `‖dτ_0‖ ≤ √2`. The map `ℓ` is
  complex linear for `J_x z`, which is within `1/2` of `J₀` for `k` large, so `‖ℓ‖` is at most
  twice the norm of `(ℓ e_i)ᵢ`, the reading at `z`
  (`SymplecticGeometry.mul_norm_le_norm_stdFrameCoords`).
* `SymplecticGeometry.RescaledUnitaryCharts.fderiv_delReading_apply_eq_frameChange_smul`: the
  derivative of the covariance formula, by the product and chain rules: the derivative of the
  reading of `∂ s` in the chart at `y` has three terms, with `de`, with `dℓ ∘ dτ` and with `d²τ`.
* `RescaledUnitaryCharts.exists_norm_fderiv_delReading_le_fderiv_modelDelWith_chart_symm`:
  there is `K ≥ 0` such that, for all large `k`, `‖z‖ ≤ 1` and a reading of `s` that is `C²` at
  `z`, the derivative at `z` in the direction `a` of the reading of `∂ s` in the chart at `x` is
  at most `K` times `‖a‖` times the norm of the reading of `∂ s` at the centre `0` of the chart at
  `y = (D.chart k x)⁻¹ z`, plus `K` times the norm of the derivative at `0`, in the direction
  `dτ'_z a`, of the model `∂` of the reading of `s` in the chart at `y`. It differentiates the
  argument of `exists_mul_norm_delReading_le_norm_delReading_chart_symm_zero`, with `‖e‖ = 1`,
  the bounds on `de`
  (`SymplecticGeometry.RescaledUnitaryCharts.exists_forall_jetNormAt_frameChange_le`) and on
  `d²τ'`
  (`SymplecticGeometry.RescaledUnitaryCharts.exists_forall_norm_iteratedFDeriv_chartTransition_le`),
  and `‖dτ'_z‖ ≤ √2`.
* `exists_mul_norm_fderiv_delReading_sub_le_norm_fderiv_delReading_chart_symm_zero`:
  there are `c > 0` and `C ≥ 0` such that, for all large `k`, `‖z‖ ≤ 1` and a reading of `s` that
  is `C²` at `z`, `c` times the norm of the derivative at `z`, in the direction `dτ_0 v`, of the
  reading `u` of `∂ s` in the chart at `x`, minus `C * ‖u z‖ * ‖v‖`, is at most the norm of the
  derivative at `0` in the direction `v` of the reading of `∂ s` in the chart at `y`. With
  `a = dτ_0 v`, so that `dτ'_z a = v`
  (`RescaledUnitaryCharts.fderiv_chartTransition_apply_fderiv_chartTransition_zero_apply`) and
  `‖a‖ ≤ √2 ‖v‖`, it chains the previous bound, the bound at the centre
  `SymplecticGeometry.RescaledUnitaryCharts.exists_norm_fderiv_modelDelWith_zero_apply_le` and
  the reverse value bound above.
* `RescaledUnitaryCharts.exists_le_delTransversalityQuantity_of_isRealTransverseOn`: there is
  `C ≥ 1` such that, for all large `k`, `‖z‖ ≤ 1` and a reading of `s` that is `C²` at `z`, real
  transversality to `0` at `z`, with constant `η`, of the reading of `∂ s` in the chart at `x`
  gives `η / C ≤ D.delTransversalityQuantity k s y`. If the value at the centre of the chart at
  `y` is below `η / C`, the value bound above makes `‖u z‖` at most `η`, so that transversality
  bounds the derivative of `u` at `z` below, and the derivative bound above carries this to `0`,
  its error term being small next to `η`; `dτ'_z (dτ_0 v) = v` and `‖dτ'_z‖ ≤ √2` give
  `‖v‖ ≤ 2 ‖dτ_0 v‖`.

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
  rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, delReading_def, Function.comp_apply,
    stdFrameCoords_apply_apply, modelDelWith_congr_of_eventuallyEq hsq, ← h, sub_apply]

/-- **`∂ s` minus the Gaussian `∂` of `q`, near a point.** If the reading of `s` in the chart
centred at `x` agrees near `z` with `q * G`, for the Gaussian `G y = exp (-‖y‖ ^ 2 / 4)`, and `q`
is `C¹` at `z`, then near `z`, `D.delReading k x s - G • gaussianDel (1 / 2) (q ∘ e) ∘ e.symm`,
for `e = complexToRealEuclideanIsometry ι`, is `stdFrameCoords ι ℂ` applied to the model `∂` of
`q * G` for the pushed-forward structure `J_{k,x}` minus its model `∂` `modelDel` for the
standard structure. -/
theorem delReading_sub_smul_gaussianDel_eventuallyEq {k : ℕ} {x : M}
    {s : Π y, PowerBundle P k y} {q : StdSpace ι → ℂ} {z : StdSpace ι}
    (hsq : D.reading k x s =ᶠ[𝓝 z] fun y ↦ q y * Real.exp (-‖y‖ ^ 2 / 4))
    (hq : ContDiffAt ℝ 1 q z) :
    (fun w ↦ D.delReading k x s w - (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) •
        gaussianDel (1 / 2) (q ∘ complexToRealEuclideanIsometry ι)
          ((complexToRealEuclideanIsometry ι).symm w)) =ᶠ[𝓝 z]
      stdFrameCoords ι ℂ ∘ fun w ↦
        modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
          (fun y ↦ q y * Real.exp (-‖y‖ ^ 2 / 4)) w -
        modelDel (fun y ↦ q y * Real.exp (-‖y‖ ^ 2 / 4)) w := by
  filter_upwards [hsq.eventually_nhds, hq.eventually (by simp)] with w hw hqw
  ext i
  rw [D.delReading_sub_smul_gaussianDel_apply hw (hqw.differentiableAt one_ne_zero) i,
    Function.comp_apply, stdFrameCoords_apply_apply]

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
  set T := stdFrameCoords ι ℂ
  refine ⟨‖T‖ * A * C₀ * B * 36, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 2 hρ₀]
    with k hk hkρ x s q hsq z hz hq
  set Jx := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph
  set J₀ : StdSpace ι → StdSpace ι →L[ℝ] StdSpace ι :=
    fun _ ↦ stdComplexStructureCLM ι
  set g : StdSpace ι → ℂ := fun y ↦ q y * Real.exp (-‖y‖ ^ 2 / 4)
  have hz2 : ‖z‖ < 2 := mem_ball_zero_iff.1 hz
  obtain ⟨-, hzb, hzt⟩ :=
    D.mem_ball_and_mem_chart_target_of_norm_lt le_rfl hk x (hz2.trans hkρ)
  -- Near `z`, the difference is the change of structure in the model `∂` of `g`.
  have heq : (fun w ↦ D.delReading k x s w - (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) •
      gaussianDel (1 / 2) (q ∘ e) (e.symm w)) =ᶠ[𝓝 z]
      T ∘ fun w ↦ modelDelWith Jx g w - modelDelWith J₀ g w := by
    simpa only [modelDel_def] using D.delReading_sub_smul_gaussianDel_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hsq) (hq.of_le (by norm_num))
  have hJx : ContDiffAt ℝ 1 Jx z :=
    (J.contDiffAt_chartPushforward (D.chart k x) hzt).of_le
      (by exact_mod_cast le_top)
  have hJ₀ : ContDiffAt ℝ 1 J₀ z := contDiffAt_const
  have hG : ContDiffAt ℝ 2 (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) z :=
    contDiff_ofReal_gaussian.contDiffAt
  have hg : ContDiffAt ℝ (1 + 1 : ℕ) g z := hq.mul hG
  -- The `2`-jet of `g` is at most `4 B` times that of `q`.
  have hgq : jetNormAt ℝ (1 + 1) g z ≤ 4 * B * jetNormAt ℝ 2 q z := by
    have h := jetNormAt_fun_mul_le hq hG
    have := jetNormAt_nonneg (𝕜 := ℝ) 2 q z
    have := hB z (mem_closedBall_zero_iff.2 hz2.le)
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

/-- **The derivative of the reading of `∂ s` at the centre.** On a boundaryless manifold, for
rescaled unitary charts of radius `ρ₀ > 0`, there is `C ≥ 0` such that, for all large `k`, every
centre `x`, every section `s` and every `q` with `D.reading k x s y = q y * exp (-‖y‖ ^ 2 / 4)`
on the ball of radius `2` and `q` of class `C²` at `0`: the real derivative at `0` of the reading
of `∂ s` is within `C * k ^ (-1/2) * jetNormAt ℝ 2 q 0` in operator norm of the derivative at
`0` of `gaussianDel (1 / 2) (q ∘ e)` composed with `e.symm`, for
`e = complexToRealEuclideanIsometry ι`. -/
theorem exists_norm_fderiv_delReading_zero_sub_le [I.Boundaryless] (hρ₀ : 0 < ρ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (s : Π y, PowerBundle P k y)
      (q : StdSpace ι → ℂ),
      (∀ y ∈ ball (0 : StdSpace ι) 2, D.reading k x s y = q y * Real.exp (-‖y‖ ^ 2 / 4)) →
      ContDiffAt ℝ 2 q 0 →
        ‖fderiv ℝ (D.delReading k x s) 0 -
            (fderiv ℝ (gaussianDel (1 / 2) (q ∘ complexToRealEuclideanIsometry ι)) 0).comp
              ((complexToRealEuclideanIsometry ι).symm.toContinuousLinearEquiv :
                StdSpace ι →L[ℝ] EuclideanSpace ℂ ι)‖ ≤
          C * (k : ℝ) ^ (-1 / 2 : ℝ) * jetNormAt ℝ 2 q 0 := by
  obtain ⟨C, hC0, hC⟩ := D.delReading_mul_gaussian hρ₀
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, Filter.eventually_ge_atTop k₀] with k hk hk₀ x s q hsq hq
  set e := complexToRealEuclideanIsometry ι
  have h0 : (0 : StdSpace ι) ∈ ball 0 2 := mem_ball_self two_pos
  have hqe : ContDiffAt ℝ (1 + 1) (q ∘ e) 0 :=
    (show ContDiffAt ℝ 2 q (e 0) by rwa [map_zero]).comp 0 e.contDiff.contDiffAt
  have hgd : DifferentiableAt ℝ (gaussianDel (1 / 2) (q ∘ e)) (e.symm 0) := by
    rw [map_zero]
    exact (contDiffAt_gaussianDel (1 / 2) (n := 1) hqe).differentiableAt one_ne_zero
  have hΨ : DifferentiableAt ℝ (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) 0 :=
    hgd.comp 0 e.symm.differentiable.differentiableAt
  have hΦ : DifferentiableAt ℝ
      (fun w ↦ (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) • (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) w) 0 :=
    (differentiableAt_ofReal_gaussian 0).smul hΨ
  -- The reading of `s` is `q` times the Gaussian near `0`, so it is `C²` there.
  have hs : ContDiffAt ℝ (1 + 1 : ℕ∞) (D.reading k x s) 0 := by
    have hG : ContDiffAt ℝ 2 (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) 0 :=
      contDiff_ofReal_gaussian.contDiffAt
    exact (hq.mul hG).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hsq)
  have hF : DifferentiableAt ℝ (D.delReading k x s) 0 :=
    (D.contDiffAt_delReading (n := 1) (D.zero_mem_chart_target hk₀ x) hs).differentiableAt
      (by simp)
  have hfd := fderiv_ofReal_gaussian_smul_zero hΨ
  have hcr : fderiv ℝ (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) 0 =
      (fderiv ℝ (gaussianDel (1 / 2) (q ∘ e)) 0).comp
        (e.symm.toContinuousLinearEquiv : StdSpace ι →L[ℝ] EuclideanSpace ℂ ι) := by
    have h := e.symm.toContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ)
      (f := gaussianDel (1 / 2) (q ∘ e)) (x := (0 : StdSpace ι))
    rwa [map_zero, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h
  rw [← hcr, ← hfd, ← fderiv_sub hF hΦ]
  exact (norm_fderiv_le_jetNormAt le_rfl _ _).trans (hk x s q hsq 0 h0 hq)

/-- **The derivative of the reading of `∂ s` at a flat centre.** On a boundaryless manifold, for
`k₀ ≤ k`, a centre `x`, a section `s` and `q : StdSpace ι → ℂ` with
`D.reading k x s y = q y * exp (-‖y‖ ^ 2 / 4)` near `0`, `q` of class `C²` at `0` and
`dq_0 = 0`: the real derivative at `0` of the reading of `∂ s` equals the derivative at `0` of
`gaussianDel (1 / 2) (q ∘ e)` composed with `e.symm`, for `e = complexToRealEuclideanIsometry ι`.
This is the exact form of `exists_norm_fderiv_delReading_zero_sub_le` when the reading is
critical at the centre. -/
theorem fderiv_delReading_zero_eq_of_fderiv_eq_zero [I.Boundaryless] {k : ℕ} (hk : k₀ ≤ k)
    {x : M} {s : Π y, PowerBundle P k y} {q : StdSpace ι → ℂ}
    (hsq : D.reading k x s =ᶠ[𝓝 0] fun y ↦ q y * Real.exp (-‖y‖ ^ 2 / 4))
    (hq : ContDiffAt ℝ 2 q 0) (hq0 : fderiv ℝ q 0 = 0) :
    fderiv ℝ (D.delReading k x s) 0 =
      (fderiv ℝ (gaussianDel (1 / 2) (q ∘ complexToRealEuclideanIsometry ι)) 0).comp
        ((complexToRealEuclideanIsometry ι).symm.toContinuousLinearEquiv :
          StdSpace ι →L[ℝ] EuclideanSpace ℂ ι) := by
  set e := complexToRealEuclideanIsometry ι
  set Jx := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph
  set g : StdSpace ι → ℂ := fun y ↦ q y * Real.exp (-‖y‖ ^ 2 / 4)
  have hG : ContDiffAt ℝ 2 (fun y : StdSpace ι ↦ (Real.exp (-‖y‖ ^ 2 / 4) : ℂ)) 0 :=
    contDiff_ofReal_gaussian.contDiffAt
  -- The model connection of `g = q * G` vanishes at `0`, since `q` and `G` are flat there, so
  -- the change of structure from `J₀` to `J_{k,x}` does not change the derivative there.
  have hconn : modelConnection g 0 = 0 := by
    rw [modelConnection_zero_eq_fderiv, fderiv_fun_mul (hq.differentiableAt two_ne_zero)
      (hG.differentiableAt two_ne_zero), fderiv_ofReal_gaussian_zero, hq0]
    ext v
    simp
  have hE : HasFDerivAt (fun w ↦ modelDelWith Jx g w - modelDel g w)
      (0 : StdSpace ι →L[ℝ] StdSpace ι →L[ℝ] ℂ) 0 := by
    simp only [modelDel_def]
    exact hasFDerivAt_modelDelWith_sub_modelDelWith_zero
      (D.differentiableAt_chartPushforward_zero hk x) (differentiableAt_const _)
      (D.chartPushforward_zero_eq hk x)
      ((contDiffAt_modelConnection (n := 1) (hq.mul hG)).differentiableAt one_ne_zero) hconn
  -- So the reading of `∂ s` and `G • gaussianDel (1 / 2) (q ∘ e) ∘ e.symm` have the same
  -- derivative at `0`, and the Gaussian factor drops out there.
  set Φ : StdSpace ι → EuclideanSpace ℂ ι := fun w ↦
    (Real.exp (-‖w‖ ^ 2 / 4) : ℂ) • gaussianDel (1 / 2) (q ∘ e) (e.symm w)
  have hFΦ : (fun w ↦ D.delReading k x s w - Φ w) =ᶠ[𝓝 0]
      stdFrameCoords ι ℂ ∘ fun w ↦ modelDelWith Jx g w - modelDel g w :=
    D.delReading_sub_smul_gaussianDel_eventuallyEq hsq (hq.of_le (by norm_num))
  have hgd : DifferentiableAt ℝ (gaussianDel (1 / 2) (q ∘ e)) (e.symm 0) := by
    rw [map_zero]
    exact (contDiffAt_gaussianDel (1 / 2) (n := 1)
      ((show ContDiffAt ℝ 2 q (e 0) by rwa [map_zero]).comp 0 e.contDiff.contDiffAt))
      |>.differentiableAt one_ne_zero
  have hΨ : DifferentiableAt ℝ (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) 0 :=
    hgd.comp 0 e.symm.differentiable.differentiableAt
  have hF : HasFDerivAt (D.delReading k x s) (fderiv ℝ Φ 0) 0 := by
    have h := (((stdFrameCoords ι ℂ).hasFDerivAt.comp 0 hE).congr_of_eventuallyEq hFΦ).add
      ((differentiableAt_ofReal_gaussian 0).smul hΨ).hasFDerivAt
    rw [ContinuousLinearMap.comp_zero, zero_add] at h
    exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦
      (sub_add_cancel (D.delReading k x s w) (Φ w)).symm)
  have hcr : fderiv ℝ (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) 0 =
      (fderiv ℝ (gaussianDel (1 / 2) (q ∘ e)) 0).comp
        (e.symm.toContinuousLinearEquiv : StdSpace ι →L[ℝ] EuclideanSpace ℂ ι) := by
    have h := e.symm.toContinuousLinearEquiv.comp_right_fderiv (𝕜 := ℝ)
      (f := gaussianDel (1 / 2) (q ∘ e)) (x := (0 : StdSpace ι))
    rwa [map_zero, LinearIsometryEquiv.coe_toContinuousLinearEquiv] at h
  have hΦd : fderiv ℝ Φ 0 = fderiv ℝ (gaussianDel (1 / 2) (q ∘ e) ∘ e.symm) 0 :=
    fderiv_ofReal_gaussian_smul_zero hΨ
  rw [hF.fderiv, hΦd, hcr]

/-- **Comparing the derivatives of two readings of `∂` at the centre.** On a boundaryless
manifold, for rescaled unitary charts of radius `ρ₀ > 0`, there is `C ≥ 0` such that, for all
large `k`, every centre `x` and all sections `s`, `s'` whose readings on the ball of radius `2`
are `q * G` and `q' * G`, for the Gaussian `G y = exp (-‖y‖ ^ 2 / 4)` and `q`, `q'` of class `C²`
at `0`: the real derivatives at `0` of the readings of `∂ s` and `∂ s'` differ in operator norm
by at most `C * k ^ (-1/2)` times the sum of the `2`-jet norms of `q` and `q'` at `0`, plus
`3 / 2 * n` times the `2`-jet norm of `q - q'` at `0`, for `n = card ι`. -/
theorem exists_norm_fderiv_delReading_sub_fderiv_delReading_zero_le [I.Boundaryless]
    (hρ₀ : 0 < ρ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (s s' : Π y, PowerBundle P k y)
      (q q' : StdSpace ι → ℂ),
      (∀ y ∈ ball (0 : StdSpace ι) 2, D.reading k x s y = q y * Real.exp (-‖y‖ ^ 2 / 4)) →
      (∀ y ∈ ball (0 : StdSpace ι) 2, D.reading k x s' y = q' y * Real.exp (-‖y‖ ^ 2 / 4)) →
      ContDiffAt ℝ 2 q 0 → ContDiffAt ℝ 2 q' 0 →
        ‖fderiv ℝ (D.delReading k x s) 0 - fderiv ℝ (D.delReading k x s') 0‖ ≤
          C * (k : ℝ) ^ (-1 / 2 : ℝ) * (jetNormAt ℝ 2 q 0 + jetNormAt ℝ 2 q' 0) +
            3 / 2 * Fintype.card ι * jetNormAt ℝ 2 (q - q') 0 := by
  obtain ⟨C, hC0, hC⟩ := D.exists_norm_fderiv_delReading_zero_sub_le hρ₀
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC] with k hk x s s' q q' hsq hs'q' hq hq'
  set e := complexToRealEuclideanIsometry ι
  set P : StdSpace ι →L[ℝ] EuclideanSpace ℂ ι :=
    (e.symm.toContinuousLinearEquiv : StdSpace ι →L[ℝ] EuclideanSpace ℂ ι)
  set A := fderiv ℝ (gaussianDel (1 / 2) (q ∘ e)) 0
  set A' := fderiv ℝ (gaussianDel (1 / 2) (q' ∘ e)) 0
  have hqe : ContDiffAt ℝ 2 (q ∘ e) 0 :=
    (show ContDiffAt ℝ 2 q (e 0) by rwa [map_zero]).comp 0 e.contDiff.contDiffAt
  have hq'e : ContDiffAt ℝ 2 (q' ∘ e) 0 :=
    (show ContDiffAt ℝ 2 q' (e 0) by rwa [map_zero]).comp 0 e.contDiff.contDiffAt
  have hAA : ‖A.comp P - A'.comp P‖ ≤ 3 / 2 * Fintype.card ι * jetNormAt ℝ 2 (q - q') 0 := by
    have h := norm_fderiv_gaussianDel_sub_fderiv_gaussianDel_le_jetNormAt (1 / 2) hqe hq'e
    rw [← Pi.sub_comp, jetNormAt_comp_linearIsometryEquiv, map_zero, norm_zero] at h
    rw [← ContinuousLinearMap.sub_comp]
    simp only [P, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    refine h.trans_eq ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  have hL := hk x s q hsq hq
  have hL' := hk x s' q' hs'q' hq'
  have hsplit : fderiv ℝ (D.delReading k x s) 0 - fderiv ℝ (D.delReading k x s') 0 =
      (fderiv ℝ (D.delReading k x s) 0 - A.comp P) -
        (fderiv ℝ (D.delReading k x s') 0 - A'.comp P) + (A.comp P - A'.comp P) := by
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  have := norm_sub_le (fderiv ℝ (D.delReading k x s) 0 - A.comp P)
    (fderiv ℝ (D.delReading k x s') 0 - A'.comp P)
  linarith

/-! ### Changes of chart -/

/-- **Covariance of the reading of `∂ s`.** Let `α` be a connection form, `k ≥ k₀`, and `τ` the
transition from the chart centred at `y` to the chart centred at `x`. At a point `w` of
`D.chartTransitionDomain k x y`, for a section `s` of `PowerBundle P k` whose reading in the chart
at `x` is differentiable at `τ w`, the reading of `∂ s` in the chart at `y` at `w` is the change
of frame `e(w)` times the coordinates `stdFrameCoords ι ℂ` of `ℓ ∘ dτ_w`, for `ℓ` the model `∂`,
for `J_x`, of the reading of `s` in the chart at `x`, taken at `τ w`: its `i`-th coordinate is
`e(w) * ℓ (dτ_w e_i)`. Here `J_x` is `J` pushed forward by the chart at `x` and
`e_i = complexToRealEuclideanIsometry ι (EuclideanSpace.single i 1)`. -/
theorem delReading_eq_frameChange_smul_comp (hα : IsCircleConnectionForm α) {k : ℕ}
    (hk : k₀ ≤ k) {x y : M} {w : StdSpace ι} (hw : w ∈ D.chartTransitionDomain k x y)
    {s : Π y, PowerBundle P k y}
    (hs : DifferentiableAt ℝ (D.reading k x s) (D.chartTransition k x y w)) :
    D.delReading k y s w = D.frameChange k x y w • stdFrameCoords ι ℂ
      (modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) (D.reading k x s)
        (D.chartTransition k x y w) ∘L fderiv ℝ (D.chartTransition k x y) w) := by
  have hT :=
    D.isComplexLinear_fderiv_chartTransition (D.chartTransitionDomain_subset_source k x y hw)
  rw [delReading_def, Function.comp_apply, modelDelWith_def, ← connectionReading_def,
    D.connectionReading_eq_frameChange_smul_comp hα hk hw hs, modelDelWith_def,
    ← connectionReading_def, ← hT.complexLinearPartContinuousLinearMap_comp_right,
    complexLinearPartContinuousLinearMap_smulIEquiv_complex_smul, stdFrameCoords_smul]

/-- Let `α` be a connection form, `k ≥ k₀`, `τ` the transition from the chart centred at `y` to
the chart centred at `x`, and `w` a point of `D.chartTransitionDomain k x y`. For a section `s` of
`PowerBundle P k` whose reading in the chart at `x` is differentiable near `τ w`, the reading of
`∂ s` in the chart at `y` agrees near `w` with `w' ↦ e(w') • stdFrameCoords ι ℂ (ℓ_{w'} ∘ dτ_{w'})`,
for `e` the change of frame and `ℓ_{w'}` the model `∂`, for `J` pushed forward by the chart at
`x`, of the reading of `s` in the chart at `x`, taken at `τ w'`. -/
theorem delReading_eventuallyEq_frameChange_smul_comp (hα : IsCircleConnectionForm α) {k : ℕ}
    (hk : k₀ ≤ k) {x y : M} {w : StdSpace ι} (hw : w ∈ D.chartTransitionDomain k x y)
    {s : Π y, PowerBundle P k y}
    (hs : ∀ᶠ u in 𝓝 (D.chartTransition k x y w), DifferentiableAt ℝ (D.reading k x s) u) :
    D.delReading k y s =ᶠ[𝓝 w] fun w' ↦ D.frameChange k x y w' • stdFrameCoords ι ℂ
      (modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) (D.reading k x s)
        (D.chartTransition k x y w') ∘L fderiv ℝ (D.chartTransition k x y) w') :=
  ((Filter.eventually_mem_set.2 ((D.isOpen_chartTransitionDomain k x y).mem_nhds hw)).and
    ((D.differentiableAt_chartTransition (D.chartTransitionDomain_subset_source k x y hw)
      ).continuousAt.tendsto.eventually hs)).mono fun _ ⟨hw', hs'⟩ ↦
    D.delReading_eq_frameChange_smul_comp hα hk hw' hs'

/-- **The reading of `∂ s` through a change of chart is bounded.** Let `α` be a connection form,
`k ≥ k₀`, `τ` the transition from the chart centred at `y` to the chart centred at `x`, and `w` a
point of `D.chartTransitionDomain k x y`. For a section `s` of `PowerBundle P k` whose reading in
the chart at `x` is differentiable at `τ w`, the norm of the reading of `∂ s` in the chart at `y`
at `w` is at most `√(card ι)` times the norm of the model `∂`, for `J` pushed forward by the
chart at `x`, of the reading of `s` in the chart at `x` at `τ w`, times `‖dτ_w‖`. -/
theorem norm_delReading_le_mul_norm_modelDelWith_mul_norm_fderiv
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) {x y : M} {w : StdSpace ι}
    (hw : w ∈ D.chartTransitionDomain k x y) {s : Π y, PowerBundle P k y}
    (hs : DifferentiableAt ℝ (D.reading k x s) (D.chartTransition k x y w)) :
    ‖D.delReading k y s w‖ ≤ √(Fintype.card ι) *
      (‖modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
          (D.reading k x s) (D.chartTransition k x y w)‖ *
        ‖fderiv ℝ (D.chartTransition k x y) w‖) := by
  rw [D.delReading_eq_frameChange_smul_comp hα hk hw hs, norm_smul, D.norm_frameChange, one_mul]
  exact (norm_stdFrameCoords_apply_le _).trans
    (by gcongr; exact ContinuousLinearMap.opNorm_comp_le _ _)

/-- **The reading of `∂ s` at `z` is bounded by its reading at the centre `y`.** Let `α` be a
connection form, `k ≥ k₀`, `ρ₁ ≤ ρ₀` a comparison radius for the chart centred at `x`
(`IsComparisonRadius`), `z` a point of the ball of radius `ρ₁ * √k` and
`y = (D.chart k x)⁻¹ z`. For a section `s` of `PowerBundle P k` whose reading in the chart at `x`
is differentiable at `z`, the norm of the reading of `∂ s` in the chart at `x` at `z` is at most
`√2 * √(card ι)` times the norm of its reading in the chart at `y` at `0`. -/
theorem norm_delReading_le_mul_norm_delReading_chart_symm_zero (hα : IsCircleConnectionForm α)
    {ρ₁ : ℝ} (hρ₁ : ρ₁ ≤ ρ₀) {k : ℕ} (hk : k₀ ≤ k) {x : M} (hcmp : D.IsComparisonRadius k x ρ₁)
    {z : StdSpace ι} (hz : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k)) {s : Π y, PowerBundle P k y}
    (hs : DifferentiableAt ℝ (D.reading k x s) z) :
    ‖D.delReading k x s z‖ ≤
      √2 * √(Fintype.card ι) * ‖D.delReading k ((D.chart k x).symm z) s 0‖ := by
  set y := (D.chart k x).symm z
  obtain ⟨-, hz₀, hzt⟩ :=
    D.mem_ball_and_mem_chart_target_of_norm_lt hρ₁ hk x (mem_ball_zero_iff.1 hz)
  have hsy : DifferentiableAt ℝ (D.reading k y s) (D.chartTransition k y x z) := by
    rw [D.chartTransition_chart_symm_apply_self hk]
    exact D.differentiableAt_reading_chart_symm_zero hk x hz₀ hs
  -- Read `∂ s` at `z` through the chart at `y`, by the covariance at the point `τ' z = 0`; at
  -- the centre of the chart at `y` the pushed-forward structure is `J₀`.
  have h := D.norm_delReading_le_mul_norm_modelDelWith_mul_norm_fderiv hα hk
    (D.mem_chartTransitionDomain_chart_symm hk x hz₀) hsy
  rw [D.chartTransition_chart_symm_apply_self hk, D.modelDelWith_chartPushforward_zero hk y,
    ← D.norm_delReading_zero_eq_norm_modelDel hk] at h
  calc _ ≤ √(Fintype.card ι) * (‖D.delReading k y s 0‖ * √2) := by
        refine h.trans ?_
        gcongr
        exact D.norm_fderiv_chartTransition_chart_symm_le hk hcmp hzt hz
    _ = _ := by ring

/-- **The reading of `∂ s` at the centre bounds its reading at `z`.** Let `α` be a connection
form and `ρ₀ > 0`. There is `c > 0` such that, for all large `k`, every centre `x`, every `z` with
`‖z‖ ≤ 1` and every section `s` of `PowerBundle P k` whose reading in the chart at `x` is
differentiable at `z`, `c` times the norm of the reading of `∂ s` in the chart at `x` at `z` is at
most the norm of its reading in the chart centred at `(D.chart k x)⁻¹ z` at `0`. -/
theorem exists_mul_norm_delReading_le_norm_delReading_chart_symm_zero
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (z : StdSpace ι), ‖z‖ ≤ 1 →
      ∀ s : Π y, PowerBundle P k y, DifferentiableAt ℝ (D.reading k x s) z →
        c * ‖D.delReading k x s z‖ ≤ ‖D.delReading k ((D.chart k x).symm z) s 0‖ := by
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  refine ⟨(√2 * √(Fintype.card ι) + 1)⁻¹, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₁]
    with k hk hk1 x z hz s hs
  have h := D.norm_delReading_le_mul_norm_delReading_chart_symm_zero hα hρ₁₀ hk (hcmp hk x)
    (D.mem_ball_and_mem_chart_target_of_norm_lt hρ₁₀ hk x (hz.trans_lt hk1)).1 hs
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg (D.delReading k ((D.chart k x).symm z) s 0)]

/-- **The reading of `∂ s` at the centre `y` is bounded by its reading at `z`.** Let `α` be a
connection form, `k ≥ k₀`, `ρ₁ ≤ ρ₀` a comparison radius for the chart centred at `x`
(`IsComparisonRadius`), `z` a point of the ball of radius `ρ₁ * √k` at which the structure `J_x`
pushed forward by the chart at `x` is within `1/2` of `J₀` in operator norm, and
`y = (D.chart k x)⁻¹ z`. For a section `s` of `PowerBundle P k` whose reading in the chart at `x`
is differentiable at `z`, the norm of the reading of `∂ s` in the chart at `y` at `0` is at most
`2 * √2 * √(card ι)` times the norm of its reading in the chart at `x` at `z`. -/
theorem norm_delReading_chart_symm_zero_le_mul_norm_delReading (hα : IsCircleConnectionForm α)
    {ρ₁ : ℝ} (hρ₁ : ρ₁ ≤ ρ₀) {k : ℕ} (hk : k₀ ≤ k) {x : M} (hcmp : D.IsComparisonRadius k x ρ₁)
    {z : StdSpace ι} (hz : z ∈ ball (0 : StdSpace ι) (ρ₁ * √k))
    (hJ : ‖J.chartPushforward (D.chart k x).toOpenPartialHomeomorph z -
        stdComplexStructureCLM ι‖ ≤ 1 / 2)
    {s : Π y, PowerBundle P k y} (hs : DifferentiableAt ℝ (D.reading k x s) z) :
    ‖D.delReading k ((D.chart k x).symm z) s 0‖ ≤
      2 * √2 * √(Fintype.card ι) * ‖D.delReading k x s z‖ := by
  set y := (D.chart k x).symm z
  obtain ⟨-, hz₀, hzt⟩ :=
    D.mem_ball_and_mem_chart_target_of_norm_lt hρ₁ hk x (mem_ball_zero_iff.1 hz)
  have hτ0 : D.chartTransition k x y 0 = z := D.chartTransition_symm_zero hk hzt
  -- Read `∂ s` at the centre of the chart at `y` through the chart at `x`, at `τ 0 = z`.
  have h := D.norm_delReading_le_mul_norm_modelDelWith_mul_norm_fderiv hα hk
    (D.zero_mem_chartTransitionDomain hk x hz₀) (hτ0 ▸ hs)
  rw [hτ0] at h
  set Jx := J.chartPushforward (D.chart k x).toOpenPartialHomeomorph
  set ℓ := modelDelWith Jx (D.reading k x s) z
  -- `ℓ` is complex linear for `J_x z`, which is within `1/2` of `J₀`, so `‖ℓ‖ ≤ 2 ‖(ℓ e_i)ᵢ‖`.
  have hℓ : IsComplexLinear (Jx z : StdSpace ι →ₗ[ℝ] StdSpace ι)
      (AlmostComplexStructure.ofComplexModule ℂ).toLinearMap (ℓ : StdSpace ι →ₗ[ℝ] ℂ) :=
    isComplexLinear_modelDelWith (J.chartPushforward_mul_self _ hzt) _
  have hℓz : (1 - ‖Jx z - stdComplexStructureCLM ι‖) * ‖ℓ‖ ≤ ‖D.delReading k x s z‖ := by
    rw [delReading_def, Function.comp_apply]
    exact mul_norm_le_norm_stdFrameCoords hℓ
  have hℓ2 : ‖ℓ‖ ≤ 2 * ‖D.delReading k x s z‖ := by nlinarith [norm_nonneg ℓ]
  have hT : ‖fderiv ℝ (D.chartTransition k x y) 0‖ ≤ √2 :=
    D.norm_fderiv_chartTransition_zero_le hk hcmp ((D.chart k x).map_target hzt)
      ((D.chart k x).right_inv hzt ▸ hz)
  calc _ ≤ √(Fintype.card ι) * (2 * ‖D.delReading k x s z‖ * √2) := by
        refine h.trans ?_
        gcongr
    _ = _ := by ring

/-- **The reading of `∂ s` at `z` bounds its reading at the centre.** Let `α` be a connection
form and `ρ₀ > 0`. There is `C ≥ 0` such that, for all large `k`, every centre `x`, every `z` with
`‖z‖ ≤ 1` and every section `s` of `PowerBundle P k` whose reading in the chart at `x` is
differentiable at `z`, the norm of the reading of `∂ s` in the chart centred at
`(D.chart k x)⁻¹ z` at `0` is at most `C` times the norm of its reading in the chart at `x` at
`z`. -/
theorem exists_norm_delReading_chart_symm_zero_le_mul_norm_delReading
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (z : StdSpace ι), ‖z‖ ≤ 1 →
      ∀ s : Π y, PowerBundle P k y, DifferentiableAt ℝ (D.reading k x s) z →
        ‖D.delReading k ((D.chart k x).symm z) s 0‖ ≤ C * ‖D.delReading k x s z‖ := by
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  set B := max (D.bound 1) 0
  have hB : 0 ≤ B := le_max_right _ _
  refine ⟨2 * √2 * √(Fintype.card ι), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₁,
    Real.eventually_lt_sqrt (2 * B)] with k hk hk1 hkB x z hz s hs
  obtain ⟨hzb, hz₀, -⟩ := D.mem_ball_and_mem_chart_target_of_norm_lt hρ₁₀ hk x (hz.trans_lt hk1)
  refine D.norm_delReading_chart_symm_zero_le_mul_norm_delReading hα hρ₁₀ hk (hcmp hk x) hzb ?_
    hs
  -- `‖J_x z - J₀‖ ≤ B ‖z‖ / √k ≤ 1/2`, since `‖z‖ ≤ 1` and `2 B < √k`.
  refine (D.norm_chartPushforward_sub_le hk x hz₀).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg z]

/-- **The derivative of the covariance of the reading of `∂ s`.** On a boundaryless manifold, let
`α` be a connection form, `k ≥ k₀`, `τ` the transition from the chart centred at `y` to the chart
centred at `x`, `e` the change of frame, `J_x` the structure `J` pushed forward by the chart at `x`
and `ℓ` the model `∂` for `J_x` of the reading of `s` in the chart at `x`. At a point `w` of
`D.chartTransitionDomain k x y` where that reading is `C²` at `τ w`, the derivative at `w` in the
direction `a` of the reading of `∂ s` in the chart at `y` is, in the coordinates
`stdFrameCoords ι ℂ`, the derivative of `w ↦ e w • (ℓ (τ w) ∘L dτ_w)`: the sum of
`e w • (ℓ (τ w) ∘L d²τ_w a + dℓ_{τ w} (dτ_w a) ∘L dτ_w)` and `de_w a • (ℓ (τ w) ∘L dτ_w)`. -/
theorem fderiv_delReading_apply_eq_frameChange_smul [I.Boundaryless]
    (hα : IsCircleConnectionForm α) {k : ℕ} (hk : k₀ ≤ k) {x y : M} {w : StdSpace ι}
    (hw : w ∈ D.chartTransitionDomain k x y) {s : Π y, PowerBundle P k y}
    (hs : ContDiffAt ℝ 2 (D.reading k x s) (D.chartTransition k x y w)) (a : StdSpace ι) :
    fderiv ℝ (D.delReading k y s) w a =
      D.frameChange k x y w • stdFrameCoords ι ℂ
        (modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
            (D.reading k x s) (D.chartTransition k x y w) ∘L
            fderiv ℝ (fderiv ℝ (D.chartTransition k x y)) w a +
          fderiv ℝ (modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
              (D.reading k x s)) (D.chartTransition k x y w)
              (fderiv ℝ (D.chartTransition k x y) w a) ∘L
            fderiv ℝ (D.chartTransition k x y) w) +
      fderiv ℝ (D.frameChange k x y) w a • stdFrameCoords ι ℂ
        (modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
            (D.reading k x s) (D.chartTransition k x y w) ∘L
          fderiv ℝ (D.chartTransition k x y) w) := by
  set τ := D.chartTransition k x y
  set ℓ := modelDelWith (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph)
    (D.reading k x s)
  set T := stdFrameCoords ι ℂ
  have hws : w ∈ τ.source := D.chartTransitionDomain_subset_source k x y hw
  have hJx : ContDiffAt ℝ 1 (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) (τ w) :=
    (J.contDiffAt_chartPushforward (D.chart k x)
      (D.ball_subset_target hk x (D.mem_chartTransitionDomain_iff.1 hw).2.2)).of_le
      (by exact_mod_cast le_top)
  have hℓ : DifferentiableAt ℝ ℓ (τ w) :=
    (contDiffAt_modelDelWith hJx (hs.of_le (by norm_num))).differentiableAt (by simp)
  have hsy : ∀ᶠ u in 𝓝 (τ w), DifferentiableAt ℝ (D.reading k x s) u :=
    (hs.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by norm_num)
  -- Near `w`, the reading of `∂ s` in the chart at `y` is `e • T (ℓ ∘ τ ∘L dτ)`.
  have hu : D.delReading k y s =ᶠ[𝓝 w] fun w' ↦
      D.frameChange k x y w' • T (ℓ (τ w') ∘L fderiv ℝ τ w') :=
    D.delReading_eventuallyEq_frameChange_smul_comp hα hk hw hsy
  have hdτ : DifferentiableAt ℝ (fderiv ℝ τ) w :=
    ((D.contDiffAt_chartTransition (n := 2) hws).fderiv_right (m := 1) (by norm_num)
      ).differentiableAt one_ne_zero
  have hτ : DifferentiableAt ℝ τ w := D.differentiableAt_chartTransition hws
  have hL := hasFDerivAt_comp_clm_comp_fderiv hℓ hτ hdτ
  have hg := (D.differentiableAt_frameChange hk hw).hasFDerivAt.smul (T.hasFDerivAt.comp w hL)
  -- `hg` is about `e • (T ∘ fun w' ↦ ℓ (τ w') ∘L dτ_w')`; restate it for the pointwise form of
  -- `hu`.
  replace hg : HasFDerivAt (fun w' ↦ D.frameChange k x y w' • T (ℓ (τ w') ∘L fderiv ℝ τ w')) _ w :=
    hg
  rw [hu.fderiv_eq, hg.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, Function.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply]

/-- **The derivative of `∂ s` at `z` read through the chart at the centre.** On a boundaryless
manifold, let `α` be a connection form, `J` compatible with `σ` and `ρ₀ > 0`. There is `K ≥ 0`
such that, for all large `k`, every centre `x`, every `z` with `‖z‖ ≤ 1` and every section `s`
of `PowerBundle P k` whose reading in the chart at `x` is `C²` at `z`, the following holds for
`y = (D.chart k x)⁻¹ z`, the transition `τ'` from the chart at `x` to the chart at `y` and
`J_y = J` pushed forward by the chart at `y`: for every vector `a`, the derivative at `z` in the
direction `a` of the reading of `∂ s` in the chart at `x` has norm at most `K` times the sum of
`‖a‖` times the norm of the reading of `∂ s` at `0` in the chart at `y` and the norm of the
derivative at `0`, in the direction `dτ'_z a`, of the model `∂` for `J_y` of the reading of `s`
in the chart at `y`. -/
theorem exists_norm_fderiv_delReading_le_fderiv_modelDelWith_chart_symm [I.Boundaryless]
    (hα : IsCircleConnectionForm α) (hJ : σ.Compatible J) (hρ₀ : 0 < ρ₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (z : StdSpace ι), ‖z‖ ≤ 1 →
      ∀ s : Π y, PowerBundle P k y, ContDiffAt ℝ 2 (D.reading k x s) z → ∀ a : StdSpace ι,
        ‖fderiv ℝ (D.delReading k x s) z a‖ ≤
          K * (‖D.delReading k ((D.chart k x).symm z) s 0‖ * ‖a‖ +
            ‖fderiv ℝ (modelDelWith
                (J.chartPushforward (D.chart k ((D.chart k x).symm z)).toOpenPartialHomeomorph)
                (D.reading k ((D.chart k x).symm z) s)) 0
              (fderiv ℝ (D.chartTransition k ((D.chart k x).symm z) x) z a)‖) := by
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  obtain ⟨Cτ, hCτ0, hCτ⟩ := D.exists_forall_norm_iteratedFDeriv_chartTransition_le hJ 2 √2
  obtain ⟨Ce, hCe0, hCe⟩ := D.exists_forall_jetNormAt_frameChange_le hα 1 Cτ
  refine ⟨√(Fintype.card ι) * (2 * √2 * Ce + Cτ + √2), by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k₀, Real.eventually_lt_mul_sqrt 1 hρ₁]
    with k hk hk1 x z hz s hs a
  set y := (D.chart k x).symm z
  set τ' := D.chartTransition k y x
  set e := D.frameChange k y x
  set ℓ := modelDelWith (J.chartPushforward (D.chart k y).toOpenPartialHomeomorph)
    (D.reading k y s)
  set N := √(Fintype.card ι)
  obtain ⟨hz₁, hz₀, hzt⟩ :=
    D.mem_ball_and_mem_chart_target_of_norm_lt hρ₁₀ hk x (hz.trans_lt hk1)
  have hzD : z ∈ D.chartTransitionDomain k y x := D.mem_chartTransitionDomain_chart_symm hk x hz₀
  have hτz : τ' z = 0 := D.chartTransition_chart_symm_apply_self hk x z
  have hf : ContDiffAt ℝ 2 (D.reading k y s) (τ' z) := by
    rw [hτz]
    exact D.contDiffAt_reading_chart_symm_zero hk x hz₀ hs
  rw [D.fderiv_delReading_apply_eq_frameChange_smul hα hk hzD hf a, hτz]
  -- The bounds on the pieces.
  set m := ‖ℓ 0‖
  set X := ‖fderiv ℝ ℓ 0 (fderiv ℝ τ' z a)‖
  have hm : m = ‖D.delReading k y s 0‖ := by
    rw [D.norm_delReading_zero_eq_norm_modelDel hk, ← D.modelDelWith_chartPushforward_zero hk]
  have hdτ1 : ‖fderiv ℝ τ' z‖ ≤ √2 :=
    D.norm_fderiv_chartTransition_chart_symm_le hk (hcmp hk x) hzt hz₁
  have hτj := hCτ hk hzD hdτ1
  have hdτ2 : ‖fderiv ℝ (fderiv ℝ τ') z‖ ≤ Cτ := by
    rw [TauCeti.norm_fderiv_fderiv]
    exact hτj 2 (by norm_num) le_rfl
  have hde : ‖fderiv ℝ e z‖ ≤ 2 * Ce := by
    have h := hCe hk hzD fun j hj1 hj2 ↦ hτj j hj1 hj2
    rw [hτz, norm_zero, add_zero, pow_one] at h
    refine (norm_fderiv_le_jetNormAt le_rfl e z).trans (h.trans ?_)
    nlinarith
  have hT : ∀ v, ‖stdFrameCoords ι ℂ v‖ ≤ N * ‖v‖ := fun v ↦
    norm_stdFrameCoords_apply_le v
  have h1 : ‖ℓ 0 ∘L fderiv ℝ (fderiv ℝ τ') z a‖ ≤ m * Cτ * ‖a‖ := by
    refine ((ℓ 0).opNorm_comp_le _).trans ?_
    rw [mul_assoc]
    gcongr
    exact (fderiv ℝ (fderiv ℝ τ') z).le_of_opNorm_le hdτ2 a
  have h2 : ‖fderiv ℝ ℓ 0 (fderiv ℝ τ' z a) ∘L fderiv ℝ τ' z‖ ≤ X * √2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
  have h3 : ‖ℓ 0 ∘L fderiv ℝ τ' z‖ ≤ m * √2 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)
  have h4 : ‖fderiv ℝ e z a‖ ≤ 2 * Ce * ‖a‖ := (fderiv ℝ e z).le_of_opNorm_le hde a
  rw [← hm]
  calc _ ≤ ‖e z‖ * (N * (m * Cτ * ‖a‖) + N * (X * √2)) +
        ‖fderiv ℝ e z a‖ * (N * (m * √2)) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, map_add]
        gcongr
        · exact (norm_add_le _ _).trans (add_le_add ((hT _).trans (by gcongr))
            ((hT _).trans (by gcongr)))
        · exact (hT _).trans (by gcongr)
    _ ≤ N * (m * Cτ * ‖a‖) + N * (X * √2) + 2 * Ce * ‖a‖ * (N * (m * √2)) := by
        rw [D.norm_frameChange, one_mul]
        gcongr
    _ ≤ _ := by
        have hX : 0 ≤ X := norm_nonneg _
        have hm0 : 0 ≤ m := norm_nonneg _
        have hN : 0 ≤ N := Real.sqrt_nonneg _
        have := mul_nonneg hN (mul_nonneg (by positivity : 0 ≤ 2 * √2 * Ce + Cτ) hX)
        have := mul_nonneg hN (mul_nonneg (Real.sqrt_nonneg 2) (mul_nonneg hm0 (norm_nonneg a)))
        nlinarith

/-- **The derivative of `∂ s` at the centre bounds its derivative at `z`.** On a boundaryless
manifold, let `α` be a connection form, `J` compatible with `σ` and `ρ₀ > 0`. There are `c > 0`
and `C ≥ 0` such that, for all large `k`, every centre `x`, every `z` with `‖z‖ ≤ 1` and every
section `s` of `PowerBundle P k` whose reading in the chart at `x` is `C²` at `z`, the following
holds for `y = (D.chart k x)⁻¹ z` and the transition `τ` from the chart at `y` to the chart at
`x`: for every vector `v`, `c` times the norm of the derivative at `z`, in the direction
`dτ_0 v`, of the reading `u` of `∂ s` in the chart at `x`, minus `C * ‖u z‖ * ‖v‖`, is at most the
norm of the derivative at `0` in the direction `v` of the reading of `∂ s` in the chart at `y`. -/
theorem exists_mul_norm_fderiv_delReading_sub_le_norm_fderiv_delReading_chart_symm_zero
    [I.Boundaryless] (hα : IsCircleConnectionForm α) (hJ : σ.Compatible J) (hρ₀ : 0 < ρ₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (z : StdSpace ι), ‖z‖ ≤ 1 →
      ∀ s : Π y, PowerBundle P k y, ContDiffAt ℝ 2 (D.reading k x s) z → ∀ v : StdSpace ι,
        c * ‖fderiv ℝ (D.delReading k x s) z
            (fderiv ℝ (D.chartTransition k x ((D.chart k x).symm z)) 0 v)‖ -
          C * ‖D.delReading k x s z‖ * ‖v‖ ≤
        ‖fderiv ℝ (D.delReading k ((D.chart k x).symm z) s) 0 v‖ := by
  obtain ⟨K₁, hK₁0, hK₁⟩ :=
    D.exists_norm_fderiv_delReading_le_fderiv_modelDelWith_chart_symm hα hJ hρ₀
  obtain ⟨K₂, hK₂0, hK₂⟩ := D.exists_norm_fderiv_modelDelWith_zero_apply_le hρ₀
  obtain ⟨C₃, hC₃0, hC₃⟩ :=
    D.exists_norm_delReading_chart_symm_zero_le_mul_norm_delReading hα hρ₀
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hτ⟩ := D.exists_forall_norm_fderiv_chartTransition_zero_le hρ₀
  set c := (K₁ * K₂ + 1)⁻¹
  have hc : 0 < c := by positivity
  refine ⟨c, c * (K₁ * (√2 + K₂) * C₃), hc, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0, hK₁, hC₃,
    Real.eventually_lt_mul_sqrt 1 hρ₁] with k hk hk0 hK₁k hC₃k hk1 x z hz s hs v
  set y := (D.chart k x).symm z
  obtain ⟨hz₁, hz₀, hzt⟩ :=
    D.mem_ball_and_mem_chart_target_of_norm_lt hρ₁₀ hk x (hz.trans_lt hk1)
  set a := fderiv ℝ (D.chartTransition k x y) 0 v
  have ha : ‖a‖ ≤ √2 * ‖v‖ := (fderiv ℝ _ 0).le_of_opNorm_le (hτ hk x z hz₁) v
  -- Reading back through the chart at `y`, `dτ'_z a = v`.
  have h1 := hK₁k x z hz s hs a
  rw [D.fderiv_chartTransition_apply_fderiv_chartTransition_zero_apply hk hzt] at h1
  have h2 := hK₂ hk hk0 y s (D.contDiffAt_reading_chart_symm_zero hk x hz₀ hs) v
  have h3 := hC₃k x z hz s (hs.differentiableAt two_ne_zero)
  set U := ‖fderiv ℝ (D.delReading k x s) z a‖
  set W := ‖fderiv ℝ (D.delReading k y s) 0 v‖
  set m := ‖D.delReading k y s 0‖
  set n := ‖D.delReading k x s z‖
  have hm := norm_nonneg (D.delReading k y s 0)
  have hW := norm_nonneg (fderiv ℝ (D.delReading k y s) 0 v)
  -- `U ≤ K₁ K₂ W + K₁ (√2 + K₂) m ‖v‖`, and `m ≤ C₃ n`.
  have hU : U ≤ K₁ * K₂ * W + K₁ * (√2 + K₂) * (C₃ * n) * ‖v‖ := by
    calc U ≤ K₁ * (m * (√2 * ‖v‖) + K₂ * (W + m * ‖v‖)) := by
          refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ h2) hK₁0)
          exact mul_le_mul_of_nonneg_left ha hm
      _ = K₁ * K₂ * W + K₁ * (√2 + K₂) * m * ‖v‖ := by ring
      _ ≤ _ := by gcongr
  have hcK : c * (K₁ * K₂) ≤ 1 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  calc c * U - c * (K₁ * (√2 + K₂) * C₃) * n * ‖v‖ ≤ c * (K₁ * K₂) * W := by
        nlinarith [mul_le_mul_of_nonneg_left hU hc.le]
    _ ≤ W := mul_le_of_le_one_left hW hcK

/-- **Real transversality at `z` bounds the transversality quantity at the corresponding
centre.** On a boundaryless manifold, let `α` be a connection form, `J` compatible with `σ`,
`ρ₀ > 0` and `ι` nonempty. There is `C ≥ 1` such that, for all large `k`, every centre `x`, every
`z` with `‖z‖ ≤ 1`, every section `s` of `PowerBundle P k` whose reading in the chart at `x` is
`C²` at `z` and every `η`, if the reading of `∂ s` in the chart at `x` is real transverse to `0`
at `z` with constant `η`, then `η / C` is at most the transversality quantity of `∂ s` at
`(D.chart k x)⁻¹ z`. The constant depends neither on `η` nor on a bound on the jets of the
reading. -/
theorem exists_le_delTransversalityQuantity_of_isRealTransverseOn [Nonempty ι] [I.Boundaryless]
    (hα : IsCircleConnectionForm α) (hJ : σ.Compatible J) (hρ₀ : 0 < ρ₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ k : ℕ in Filter.atTop, ∀ (x : M) (z : StdSpace ι), ‖z‖ ≤ 1 →
      ∀ s : Π y, PowerBundle P k y, ContDiffAt ℝ 2 (D.reading k x s) z → ∀ η : ℝ,
        IsRealTransverseOn η (D.delReading k x s) {z} →
          η / C ≤ D.delTransversalityQuantity k s ((D.chart k x).symm z) := by
  obtain ⟨c₁, hc₁, hval⟩ :=
    D.exists_mul_norm_delReading_le_norm_delReading_chart_symm_zero hα hρ₀
  obtain ⟨c₂, C₂, hc₂, hC₂, hder⟩ :=
    D.exists_mul_norm_fderiv_delReading_sub_le_norm_fderiv_delReading_chart_symm_zero hα hJ hρ₀
  obtain ⟨ρ₁, hρ₁, hρ₁₀, hcmp⟩ := D.exists_forall_isComparisonRadius hρ₀
  set C := 1 + c₁⁻¹ + 2 * (1 + C₂ / c₁) / c₂
  have hC' : 0 ≤ 2 * (1 + C₂ / c₁) / c₂ := by positivity
  have hc₁C : c₁⁻¹ ≤ C := by linarith
  have hC1 : 1 ≤ C := by linarith [inv_pos.2 hc₁]
  have hC0 : 0 < C := by linarith
  -- `2 (1 + C₂ / c₁) ≤ C c₂` and `1 ≤ c₁ C`.
  have hCc₂ : 2 * (1 + C₂ / c₁) ≤ C * c₂ := by
    have : 2 * (1 + C₂ / c₁) / c₂ ≤ C := by linarith [inv_pos.2 hc₁]
    rwa [div_le_iff₀ hc₂] at this
  have hc₁C' : 1 ≤ c₁ * C := by
    calc (1 : ℝ) = c₁ * c₁⁻¹ := (mul_inv_cancel₀ hc₁.ne').symm
      _ ≤ c₁ * C := by gcongr
  refine ⟨C, hC1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k₀, hval, hder, Real.eventually_lt_mul_sqrt 1 hρ₁]
    with k hk hvalk hderk hk1 x z hz s hs η hη
  set y := (D.chart k x).symm z
  rw [D.le_delTransversalityQuantity_iff]
  intro hw v
  obtain ⟨hz₁, -, hzt⟩ :=
    D.mem_ball_and_mem_chart_target_of_norm_lt hρ₁₀ hk x (hz.trans_lt hk1)
  set a := fderiv ℝ (D.chartTransition k x y) 0 v
  -- `v = dτ'_z a` and `‖dτ'_z‖ ≤ √2 ≤ 2`, so `‖v‖ ≤ 2 ‖a‖`.
  have hva : ‖v‖ ≤ 2 * ‖a‖ := by
    conv_lhs => rw [← D.fderiv_chartTransition_apply_fderiv_chartTransition_zero_apply hk hzt v]
    refine (fderiv ℝ _ z).le_of_opNorm_le ?_ a
    refine (D.norm_fderiv_chartTransition_chart_symm_le hk (hcmp hk x) hzt hz₁).trans ?_
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  set n := ‖D.delReading k x s z‖
  have hn := norm_nonneg (D.delReading k x s z)
  -- The value at the centre is below `η / C`, so `c₁ C n ≤ η`, hence `n ≤ η`.
  have hn₁ : c₁ * n ≤ η / C := (hvalk x z hz s (hs.differentiableAt two_ne_zero)).trans hw.le
  rw [le_div_iff₀ hC0] at hn₁
  have hη0 : 0 ≤ η := le_trans (by positivity) hn₁
  have hnη : n ≤ η := (le_mul_of_one_le_left hn hc₁C').trans (by linarith)
  have ht := isRealTransverseOn_singleton_iff.1 hη hnη a
  have hd := hderk x z hz s hs v
  -- Then `C W ≥ C c₂ η ‖a‖ - C₂ (C n) ‖v‖ ≥ (1 + C₂ / c₁) η ‖v‖ - (C₂ / c₁) η ‖v‖`.
  have hv := norm_nonneg v
  have h1 : C * c₂ * η * ‖v‖ ≤ 2 * (C * c₂ * η * ‖a‖) := by
    have := mul_le_mul_of_nonneg_left hva (by positivity : 0 ≤ C * c₂ * η)
    linarith
  have h2 : 2 * (1 + C₂ / c₁) * (η * ‖v‖) ≤ C * c₂ * (η * ‖v‖) :=
    mul_le_mul_of_nonneg_right hCc₂ (by positivity)
  have h3 : C₂ * (C * n) * ‖v‖ ≤ C₂ / c₁ * η * ‖v‖ := by
    have : C₂ * (C * n) ≤ C₂ / c₁ * η := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁]
      nlinarith
    exact mul_le_mul_of_nonneg_right this hv
  have h4 : C * (c₂ * (η * ‖a‖)) ≤ C * (c₂ * ‖fderiv ℝ (D.delReading k x s) z a‖) := by
    gcongr
  have h5 := mul_le_mul_of_nonneg_left hd hC0.le
  rw [div_mul_eq_mul_div, div_le_iff₀' hC0]
  nlinarith

end RescaledUnitaryCharts

end SymplecticGeometry

end
