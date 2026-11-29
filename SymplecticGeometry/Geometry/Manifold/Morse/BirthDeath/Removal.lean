/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.LinearAlgebra.Basis.VectorSpace
import SymplecticGeometry.Geometry.Manifold.Morse.Bott.Chart.Hessian

/-!
# Removing a birth–death zero in a chart: the linearization

Let `φ` be a birth–death chart, `N = φ.normalForm` its normal form on the model space `E`, and
`v₀ = L⁻¹ (Pi.single i₀ 1)` the coordinate vector of the cubic coordinate `i₀`, where
`L = φ.toMorseBottChart.coord`. Let `V : E → E` be a map with `V 0 = 0` that is gradient-like for
`N` near `0` in the quantitative sense `c (‖V z‖² + ‖DN z‖²) ≤ DN z (V z)`, for some `c > 0`.

This file shows that `v₀` is not in the range of the linearization `DV 0`, so that a covector `μ`
kills that range and takes the value `1` on `v₀`; and that for any covector with `μ v₀ = 1`
and any `s > 0`, the perturbed function `N + s μ` has no critical point, since its derivative
along `v₀` is `(L z)_{i₀}² + s`. This is the first step of removing a birth–death zero of a
gradient-like field together with the critical point of the function.

The proof that `v₀` misses the range of `DV 0` reads the inequality along two kinds of rays.
Along the cubic axis `t ↦ t v₀`, `DN (t v₀) = t² (L ·)_{i₀}`, so `‖V (t v₀)‖ ≤ K t² / c` and
`DV 0 v₀ = 0`. Along a ray `t ↦ t y` with `(L y)_{i₀} = 0`, `DN (t y) = t DN y`, and dividing the
inequality by `t²` gives `c ‖DN y‖² ≤ DN y (DV 0 y)` in the limit. If `DV 0 u = v₀`, then
`y = u - (L u)_{i₀} v₀` has `DV 0 y = v₀` and `DN y v₀ = 0`, so `DN y = 0`, `y = 0` by
`BirthDeathChart.fderiv_normalForm_eq_zero_iff`, and `v₀ = 0`, which is absurd. The covector is
then `Submodule.exists_le_ker_of_notMem`, rescaled.

## Main declarations

* `SymplecticGeometry.BirthDeathChart.exists_comp_fderiv_eq_zero_and_apply_eq_one`: a covector
  `μ` with `μ ∘ DV 0 = 0` and `μ v₀ = 1`.
* `SymplecticGeometry.BirthDeathChart.fderiv_normalForm_add_smul_apply_pos`: for `μ v₀ = 1` and
  `s > 0`, the derivative of `z ↦ N z + s • μ z` along `v₀` is positive everywhere.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Filter Function Set Topology
open TauCeti

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f : M → ℝ} {x : M}

namespace BirthDeathChart

variable (φ : BirthDeathChart E f x)

/-- The derivative of the normal form of a birth–death chart at a point `t • y` with
`(L y)_{i₀} = 0` is `t` times its derivative at `y`. -/
theorem fderiv_normalForm_smul_of_coord_cubicIndex_eq_zero {y : E}
    (hy : φ.toMorseBottChart.coord y φ.cubicIndex = 0) (t : ℝ) :
    fderiv ℝ φ.normalForm (t • y) = t • fderiv ℝ φ.normalForm y := by
  ext v
  simp only [fderiv_normalForm_apply, map_smul, Pi.smul_apply, smul_eq_mul, hy,
    smul_apply, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    add_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The derivative of the normal form of a birth–death chart on the cubic axis:
at `t • v₀` it is `v ↦ t² (L v)_{i₀}`. -/
theorem fderiv_normalForm_smul_coord_symm_single_cubicIndex_apply (t : ℝ) (v : E) :
    fderiv ℝ φ.normalForm (t • φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)) v =
      t ^ 2 * φ.toMorseBottChart.coord v φ.cubicIndex := by
  rw [fderiv_normalForm_apply, Finset.sum_eq_single φ.cubicIndex (fun j _ hj ↦ by simp [hj])
    (by simp)]
  simp [φ.weight_cubicIndex]

variable {φ} {V : E → E} {c : ℝ}

/-- If the gradient-like inequality holds near `0`, it holds at `t • u` for every small enough
`t > 0`. -/
private theorem eventually_pos_and_le_fderiv_normalForm_smul
    (h : ∀ᶠ z in 𝓝 0, c * (‖V z‖ ^ 2 + ‖fderiv ℝ φ.normalForm z‖ ^ 2) ≤
      fderiv ℝ φ.normalForm z (V z)) (u : E) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ c * (‖V (t • u)‖ ^ 2 + ‖fderiv ℝ φ.normalForm (t • u)‖ ^ 2) ≤
      fderiv ℝ φ.normalForm (t • u) (V (t • u)) := by
  have ht : Tendsto (fun t : ℝ ↦ t • u) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ ↦ t • u) (𝓝 0) (𝓝 ((0 : ℝ) • u)) :=
      (continuous_id.smul continuous_const).tendsto (0 : ℝ)
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and (ht.eventually h)

/-- Under the gradient-like inequality, the linearization of `V` kills the cubic coordinate
vector `v₀`. -/
private theorem fderiv_apply_coord_symm_single_cubicIndex_eq_zero
    (hV : DifferentiableAt ℝ V 0) (hV0 : V 0 = 0) (hc : 0 < c)
    (h : ∀ᶠ z in 𝓝 0, c * (‖V z‖ ^ 2 + ‖fderiv ℝ φ.normalForm z‖ ^ 2) ≤
      fderiv ℝ φ.normalForm z (V z)) :
    fderiv ℝ V 0 (φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)) = 0 := by
  set v₀ := φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)
  set K := ‖φ.toMorseBottChart.coordFun φ.cubicIndex‖
  have hbound : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t⁻¹ • V (t • v₀)‖ ≤ K / c * t := by
    filter_upwards [eventually_pos_and_le_fderiv_normalForm_smul h v₀] with t ⟨ht, hz⟩
    rw [fderiv_normalForm_smul_coord_symm_single_cubicIndex_apply] at hz
    have hcoord : φ.toMorseBottChart.coord (V (t • v₀)) φ.cubicIndex ≤ K * ‖V (t • v₀)‖ := by
      rw [← MorseBottChart.coordFun_apply]
      exact (le_abs_self _).trans ((φ.toMorseBottChart.coordFun _).le_opNorm _)
    have hV2 : c * ‖V (t • v₀)‖ ^ 2 ≤ t ^ 2 * (K * ‖V (t • v₀)‖) :=
      le_trans (by nlinarith [sq_nonneg ‖fderiv ℝ φ.normalForm (t • v₀)‖])
        (hz.trans (mul_le_mul_of_nonneg_left hcoord (sq_nonneg t)))
    have hVle : c * ‖V (t • v₀)‖ ≤ t ^ 2 * K := by
      rcases (norm_nonneg (V (t • v₀))).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]; positivity
      · nlinarith
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, div_mul_eq_mul_div,
      le_div_iff₀ hc, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ ht]
    nlinarith
  have h0 : Tendsto (fun t : ℝ ↦ t⁻¹ • V (t • v₀)) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' hbound ?_
    have : Tendsto (fun t : ℝ ↦ K / c * t) (𝓝 0) (𝓝 (K / c * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • V (t • v₀)) (𝓝[>] 0) (𝓝 (fderiv ℝ V 0 v₀)) := by
    simpa [hV0, Function.comp_def] using (hV.hasFDerivAt.lim_real v₀).comp tendsto_inv_nhdsGT_zero
  exact tendsto_nhds_unique hlim h0

/-- Under the gradient-like inequality, `c ‖DN y‖² ≤ DN y (DV 0 y)` for every `y` with
`(L y)_{i₀} = 0`. -/
private theorem mul_norm_fderiv_normalForm_sq_le
    (hV : DifferentiableAt ℝ V 0) (hV0 : V 0 = 0) (hc : 0 < c)
    (h : ∀ᶠ z in 𝓝 0, c * (‖V z‖ ^ 2 + ‖fderiv ℝ φ.normalForm z‖ ^ 2) ≤
      fderiv ℝ φ.normalForm z (V z))
    {y : E} (hy : φ.toMorseBottChart.coord y φ.cubicIndex = 0) :
    c * ‖fderiv ℝ φ.normalForm y‖ ^ 2 ≤ fderiv ℝ φ.normalForm y (fderiv ℝ V 0 y) := by
  have hlim' : Tendsto (fun t : ℝ ↦ t⁻¹ • V (t • y)) (𝓝[>] 0) (𝓝 (fderiv ℝ V 0 y)) := by
    simpa [hV0, Function.comp_def] using (hV.hasFDerivAt.lim_real y).comp tendsto_inv_nhdsGT_zero
  have hlim := ((fderiv ℝ φ.normalForm y).continuous.tendsto _).comp hlim'
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_pos_and_le_fderiv_normalForm_smul h y] with t ⟨ht, hz⟩
  rw [φ.fderiv_normalForm_smul_of_coord_cubicIndex_eq_zero hy, norm_smul, Real.norm_eq_abs,
    abs_of_pos ht, smul_apply, smul_eq_mul] at hz
  simp only [comp_apply, map_smul, smul_eq_mul]
  rw [le_inv_mul_iff₀ ht]
  have hVsq : 0 ≤ c * ‖V (t • y)‖ ^ 2 := by positivity
  have : t * (t * (c * ‖fderiv ℝ φ.normalForm y‖ ^ 2)) ≤
      t * fderiv ℝ φ.normalForm y (V (t • y)) := by nlinarith
  exact le_of_mul_le_mul_left this ht

/-- Let `V : E → E` be differentiable at `0` with `V 0 = 0`, and gradient-like for the normal form
`N` of a birth–death chart in the sense that `c (‖V z‖² + ‖DN z‖²) ≤ DN z (V z)` near `0`, for
some `c > 0`. Then some covector `μ` vanishes on the range of the linearization `DV 0` and takes
the value `1` on the cubic coordinate vector `v₀ = L⁻¹ (Pi.single i₀ 1)`. -/
theorem exists_comp_fderiv_eq_zero_and_apply_eq_one
    (hV : DifferentiableAt ℝ V 0) (hV0 : V 0 = 0) (hc : 0 < c)
    (h : ∀ᶠ z in 𝓝 0, c * (‖V z‖ ^ 2 + ‖fderiv ℝ φ.normalForm z‖ ^ 2) ≤
      fderiv ℝ φ.normalForm z (V z)) :
    ∃ μ : E →L[ℝ] ℝ, μ ∘L fderiv ℝ V 0 = 0 ∧
      μ (φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)) = 1 := by
  have := φ.toMorseBottChart.finiteDimensional
  set L := φ.toMorseBottChart.coord
  set i₀ := φ.cubicIndex
  set v₀ := L.symm (Pi.single i₀ 1)
  set A := fderiv ℝ V 0
  have hLv₀ : L v₀ = Pi.single i₀ 1 := L.apply_symm_apply _
  have hnot : v₀ ∉ LinearMap.range (A : E →ₗ[ℝ] E) := by
    rintro ⟨u, hu⟩
    simp only [ContinuousLinearMap.coe_coe] at hu
    set y := u - L u i₀ • v₀
    have hy : L y i₀ = 0 := by simp [y, hLv₀]
    have hA0 : A v₀ = 0 := fderiv_apply_coord_symm_single_cubicIndex_eq_zero hV hV0 hc h
    have hAy : A y = v₀ := by simp [y, hu, hA0]
    have hle := mul_norm_fderiv_normalForm_sq_le hV hV0 hc h hy
    rw [hAy, fderiv_normalForm_apply_coord_symm_single, hy] at hle
    simp only [mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ite_self,
      zero_add] at hle
    have hD : fderiv ℝ φ.normalForm y = 0 :=
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (nonpos_of_mul_nonpos_right hle hc) (sq_nonneg _)))
    have hy0 : y = 0 := φ.fderiv_normalForm_eq_zero_iff.1 hD
    have : v₀ = 0 := by rw [← hAy, hy0, map_zero]
    have h1 := congrFun hLv₀ i₀
    simp [this] at h1
  obtain ⟨g, hgv, hg⟩ := Submodule.exists_le_ker_of_notMem hnot
  refine ⟨(g v₀)⁻¹ • LinearMap.toContinuousLinearMap g, ?_, ?_⟩
  · ext u
    have hgu : g (A u) = 0 := LinearMap.mem_ker.1 (hg ⟨u, rfl⟩)
    simp [hgu]
  · simp [hgv]

/-- For a covector `μ` with `μ v₀ = 1` on the cubic coordinate vector `v₀ = L⁻¹ (Pi.single i₀ 1)`
of a birth–death chart and `s > 0`, the derivative of `z ↦ N z + s • μ z` along `v₀` is
`(L z)_{i₀}² + s > 0` at every `z`, so the perturbed normal form has no critical point. -/
theorem fderiv_normalForm_add_smul_apply_pos {μ : E →L[ℝ] ℝ}
    (hμ : μ (φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)) = 1) {s : ℝ}
    (hs : 0 < s) (z : E) :
    0 < fderiv ℝ (fun z ↦ φ.normalForm z + s • μ z) z
      (φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)) := by
  have hd : HasFDerivAt (fun z ↦ φ.normalForm z + s • μ z) (fderiv ℝ φ.normalForm z + s • μ) z :=
    (φ.contDiff_normalForm.differentiable (by simp) z).hasFDerivAt.add
      (μ.hasFDerivAt.const_smul s)
  rw [hd.fderiv, add_apply, fderiv_normalForm_apply_coord_symm_single,
    smul_apply, hμ, φ.weight_cubicIndex]
  simp only [zero_mul, zero_add, ite_true, smul_eq_mul, mul_one]
  positivity

end BirthDeathChart

end SymplecticGeometry

end
