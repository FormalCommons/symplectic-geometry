/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Basis.VectorSpace
import SymplecticGeometry.Analysis.Calculus.FDeriv.SecondOrder
import SymplecticGeometry.Analysis.Normed.Operator.Functional
import SymplecticGeometry.Geometry.Manifold.Morse.BirthDeath.Derivatives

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

The proof that `v₀` misses the range of `A = DV 0` passes the inequality to second order at `0`
with `HasFDerivAt.mul_norm_sq_add_sq_apply_le_apply_apply_of_eventually` and
`ContinuousLinearMap.mul_norm_sq_add_opNorm_sq_le_of_forall_norm_le_one`: with `B` the Hessian of
`N` at `0`, `c (‖A v‖² + ‖B v‖²) ≤ B v (A v)` for every `v`. The kernel of `B` is the line through
`v₀` (`BirthDeathChart.ker_fderiv_fderiv_normalForm_zero`), so `A v₀ = 0`. If `A u = v₀`, then
`c ‖B u‖² ≤ B u v₀ = B v₀ u = 0` by the symmetry of `B`, so `u` lies on that line and
`A u = 0 ≠ v₀`. The covector then comes from `LinearMap.exists_extend_of_notMem`.

## Main declarations

* `SymplecticGeometry.BirthDeathChart.exists_comp_fderiv_eq_zero_and_apply_eq_one`: a covector
  `μ` with `μ ∘ DV 0 = 0` and `μ v₀ = 1`.
* `SymplecticGeometry.BirthDeathChart.fderiv_normalForm_add_smul`: the derivative of
  `z ↦ N z + s μ z` is `DN + s μ`; along `v₀` it is `(L z)_{i₀}² + s` when `μ v₀ = 1`.
* `SymplecticGeometry.BirthDeathChart.fderiv_normalForm_add_smul_apply_pos`: for `μ v₀ = 1` and
  `s > 0`, the derivative of `z ↦ N z + s μ z` along `v₀` is positive everywhere.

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

variable {φ : BirthDeathChart E f x} {V : E → E} {c : ℝ}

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
  set v₀ := φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)
  set A := fderiv ℝ V 0
  set B := fderiv ℝ (fderiv ℝ φ.normalForm) 0
  have hB : HasFDerivAt (fderiv ℝ φ.normalForm) B 0 :=
    ((φ.contDiff_normalForm.fderiv_right (m := 1) (by simp)).differentiable
      (by simp) 0).hasFDerivAt
  -- The inequality passes to the linearizations at `0`.
  have hAB (v : E) : c * (‖A v‖ ^ 2 + ‖B v‖ ^ 2) ≤ B v (A v) := by
    refine (B v).mul_norm_sq_add_opNorm_sq_le_of_forall_norm_le_one fun e he ↦ ?_
    refine hB.mul_norm_sq_add_sq_apply_le_apply_apply_of_eventually φ.fderiv_normalForm_zero
      hV.hasFDerivAt hV0 ?_ v
    filter_upwards [h] with z hz
    have hle : fderiv ℝ φ.normalForm z e ^ 2 ≤ ‖fderiv ℝ φ.normalForm z‖ ^ 2 := by
      rw [← sq_abs, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (((fderiv ℝ φ.normalForm z).le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _)
          he)) 2
    nlinarith
  have hBv₀ : B v₀ = 0 := by
    rw [← ContinuousLinearMap.coe_coe B, ← LinearMap.mem_ker, ker_fderiv_fderiv_normalForm_zero]
    exact Submodule.mem_span_singleton_self v₀
  have hAv₀ : A v₀ = 0 := by
    have := hAB v₀
    rw [hBv₀, zero_apply] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (nonpos_of_mul_nonpos_right (by simpa using this) hc) (sq_nonneg _)))
  have hnot : v₀ ∉ LinearMap.range (A : E →ₗ[ℝ] E) := by
    rintro ⟨u, hu⟩
    rw [ContinuousLinearMap.coe_coe] at hu
    -- By the symmetry of `B`, `B u v₀ = B v₀ u = 0`, so `B u = 0`.
    have hBu : B u = 0 := by
      have := hAB u
      have hsymm : B u v₀ = B v₀ u :=
        φ.contDiff_normalForm.contDiffAt.isSymmSndFDerivAt (by simp) u v₀
      rw [hu, hsymm, hBv₀, zero_apply] at this
      have : c * ‖B u‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖A u‖]
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (nonpos_of_mul_nonpos_right this hc) (sq_nonneg _)))
    have hu' : u ∈ ℝ ∙ v₀ := by
      rw [← ker_fderiv_fderiv_normalForm_zero, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
      exact hBu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hu'
    have h1 : φ.toMorseBottChart.coord v₀ φ.cubicIndex = 1 := by simp [v₀]
    rw [← hu, map_smul, hAv₀, smul_zero] at h1
    simp at h1
  obtain ⟨g, hg, hgv⟩ := LinearMap.exists_extend_of_notMem (0 : _ →ₗ[ℝ] ℝ) hnot 1
  refine ⟨LinearMap.toContinuousLinearMap g, ?_, hgv⟩
  ext u
  simpa using congr($hg ⟨A u, u, rfl⟩)

variable (φ) in
/-- The derivative of the normal form `N` of a birth–death chart perturbed by a multiple of a
covector: the derivative of `z ↦ N z + s μ z` at `z` is `DN z + s μ`. -/
theorem fderiv_normalForm_add_smul (μ : E →L[ℝ] ℝ) (s : ℝ) (z : E) :
    fderiv ℝ (fun z ↦ φ.normalForm z + s * μ z) z = fderiv ℝ φ.normalForm z + s • μ :=
  ((φ.contDiff_normalForm.differentiable (by simp) z).hasFDerivAt.add
    (μ.hasFDerivAt.const_mul s)).fderiv

/-- For a covector `μ` with `μ v₀ = 1` on the cubic coordinate vector `v₀ = L⁻¹ (Pi.single i₀ 1)`
of a birth–death chart, the derivative of `z ↦ N z + s μ z` along `v₀` at `z` is
`(L z)_{i₀}² + s`. -/
theorem fderiv_normalForm_add_smul_apply_coord_symm_single_cubicIndex {μ : E →L[ℝ] ℝ}
    (hμ : μ (φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)) = 1) (s : ℝ) (z : E) :
    fderiv ℝ (fun z ↦ φ.normalForm z + s * μ z) z
        (φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)) =
      φ.toMorseBottChart.coord z φ.cubicIndex ^ 2 + s := by
  rw [fderiv_normalForm_add_smul, add_apply, fderiv_normalForm_apply_coord_symm_single,
    smul_apply, hμ, φ.weight_cubicIndex]
  simp

/-- For a covector `μ` with `μ v₀ = 1` on the cubic coordinate vector `v₀ = L⁻¹ (Pi.single i₀ 1)`
of a birth–death chart and `s > 0`, the derivative of `z ↦ N z + s μ z` along `v₀` is positive at
every `z`, so the perturbed normal form has no critical point. -/
theorem fderiv_normalForm_add_smul_apply_pos {μ : E →L[ℝ] ℝ}
    (hμ : μ (φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)) = 1) {s : ℝ}
    (hs : 0 < s) (z : E) :
    0 < fderiv ℝ (fun z ↦ φ.normalForm z + s * μ z) z
      (φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)) := by
  rw [fderiv_normalForm_add_smul_apply_coord_symm_single_cubicIndex hμ]
  positivity

end BirthDeathChart

end SymplecticGeometry

end
