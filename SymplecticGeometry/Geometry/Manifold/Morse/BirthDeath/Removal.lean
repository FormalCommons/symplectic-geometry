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
import TauCeti.Analysis.Calculus.Taylor.Integral
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Removing a birth–death zero in a chart: the linearization and the removing family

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
`N` at `0`, `c (‖A v‖² + ‖B v‖²) ≤ B v (A v)` for every `v`. Since the kernel of `B` is the line
through `v₀` (`BirthDeathChart.ker_fderiv_fderiv_normalForm_zero`), `B v₀ = 0`. If `A u = v₀`,
then `c ‖B u‖² ≤ B u v₀ = B v₀ u = 0` by the symmetry of `B`, so `B u = 0`, and the inequality
gives `A u = 0 ≠ v₀` (`ContinuousLinearMap.eq_zero_iff_eq_zero_of_mul_le_apply`). The
covector then comes from `LinearMap.exists_extend_of_notMem`.

The second step deforms `V` and `N` together, to `V_s = V + (s λ) Y` and `N_s = N + s μ`, for a map
`Y` continuous at `0` with `Y 0 = v₀`, and shows that for `λ` large and `s` small `V_s` stays
gradient-like for `N_s` near `0`, with a uniform constant. Expanding,
`DN_s z (V_s z) = DN z (V z) + s λ DN z (Y z) + s μ (V z) + s² λ μ (Y z)`. The first term is at
least `c (‖V z‖² + ‖DN z‖²)`; the second is `s λ ((L z)_{i₀}² - O(‖DN z‖ ‖Y z - v₀‖))`; the third
is `O(s ‖z‖²)`, as `μ ∘ V` vanishes to second order at `0` (the case `n = 1` of Tau Ceti's
`ContDiffAt.isBigO_sub_sum_iteratedFDeriv`), and `‖z‖²` is at most a multiple of
`‖DN z‖² + (L z)_{i₀}²`; the last is about `s² λ`. So the second term absorbs the third for `λ`
large, and the first and the last absorb what remains for `s` and `z` small.

## Main declarations

* `SymplecticGeometry.BirthDeathChart.exists_comp_fderiv_eq_zero_and_apply_eq_one`: a covector
  `μ` with `μ ∘ DV 0 = 0` and `μ v₀ = 1`.
* `SymplecticGeometry.BirthDeathChart.fderiv_normalForm_add_smul`: the derivative of
  `z ↦ N z + s μ z` is `DN + s μ`.
* `BirthDeathChart.fderiv_normalForm_add_smul_apply_coord_symm_single_cubicIndex`:
  for `μ v₀ = 1`, the derivative of `z ↦ N z + s μ z` along `v₀` is `(L z)_{i₀}² + s`.
* `SymplecticGeometry.BirthDeathChart.fderiv_normalForm_add_smul_apply_pos`: for `μ v₀ = 1` and
  `s > 0`, the derivative of `z ↦ N z + s μ z` along `v₀` is positive everywhere.
* `SymplecticGeometry.BirthDeathChart.exists_norm_sq_le_mul_norm_fderiv_normalForm_sq_add_coord_sq`:
  `‖z‖² ≤ C (‖DN z‖² + (L z)_{i₀}²)`.
* `SymplecticGeometry.BirthDeathChart.exists_mul_le_fderiv_normalForm_add_smul_apply_add_smul`:
  for some `λ, r, s₀, c' > 0`, `c' (‖V_s z‖² + ‖DN_s z‖²) ≤ DN_s z (V_s z)` for `s ∈ [0, s₀]`
  and `‖z‖ < r`.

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
    φ.contDiff_normalForm.contDiffAt.hasFDerivAt_fderiv (by simp)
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
    have h1 : φ.toMorseBottChart.coord v₀ φ.cubicIndex = 1 := by simp [v₀]
    rw [← hu, (ContinuousLinearMap.eq_zero_iff_eq_zero_of_mul_le_apply hc (hAB u)).1 hBu] at h1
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


/-- The square norm of a point of the model space of a birth–death chart is controlled by the
square norm of the derivative of the normal form there and the square of the cubic coordinate:
`‖z‖² ≤ C (‖DN z‖² + (L z)_{i₀}²)` for some `C ≥ 0`. The derivative of `N` along `L⁻¹ eᵢ` is
`± (L z)ᵢ` for every coordinate `i ≠ i₀`, so it bounds all coordinates but the cubic one. -/
theorem exists_norm_sq_le_mul_norm_fderiv_normalForm_sq_add_coord_sq :
    ∃ C ≥ 0, ∀ z : E, ‖z‖ ^ 2 ≤
      C * (‖fderiv ℝ φ.normalForm z‖ ^ 2 + φ.toMorseBottChart.coord z φ.cubicIndex ^ 2) := by
  set L := φ.toMorseBottChart.coordL
  set C₁ := 1 + ∑ i, ‖L.symm (Pi.single i 1)‖
  have hC₁ (i) : ‖L.symm (Pi.single i 1)‖ ≤ C₁ :=
    (Finset.single_le_sum (fun j _ ↦ norm_nonneg (L.symm (Pi.single j 1)))
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hC₁₀ : 1 ≤ C₁ := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
  set C₂ := ‖(L.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖ * C₁
  refine ⟨2 * C₂ ^ 2, by positivity, fun z ↦ ?_⟩
  set D := fderiv ℝ φ.normalForm z
  set t := φ.toMorseBottChart.coord z φ.cubicIndex
  have hi (i) : |φ.toMorseBottChart.coord z i| ≤ C₁ * (‖D‖ + |t|) := by
    by_cases h : i = φ.cubicIndex
    · subst h
      nlinarith [norm_nonneg D, abs_nonneg t]
    · have hw : |φ.toMorseBottChart.weight i| = 1 := by
        rw [← pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero, sq_abs]
        exact (φ.toMorseBottChart.weight_ne_zero_iff i).1 (φ.weight_ne_zero i h)
      have hD := φ.fderiv_normalForm_apply_coord_symm_single z i
      simp only [h, ↓reduceIte, add_zero] at hD
      rw [← φ.toMorseBottChart.coordL_symm_apply] at hD
      calc |φ.toMorseBottChart.coord z i| = |D (L.symm (Pi.single i 1))| := by
            rw [hD, abs_mul, hw, one_mul]
        _ ≤ ‖D‖ * ‖L.symm (Pi.single i 1)‖ := by
            rw [← Real.norm_eq_abs]; exact D.le_opNorm _
        _ ≤ ‖D‖ * C₁ := by gcongr; exact hC₁ i
        _ ≤ C₁ * (‖D‖ + |t|) := by nlinarith [abs_nonneg t, norm_nonneg D]
  have hLz : ‖L z‖ ≤ C₁ * (‖D‖ + |t|) :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ by
      simpa [L, Real.norm_eq_abs] using hi i
  have hz : ‖z‖ ≤ C₂ * (‖D‖ + |t|) :=
    calc ‖z‖ = ‖(L.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E) (L z)‖ := by simp
      _ ≤ ‖(L.symm : (Fin (Module.finrank ℝ E) → ℝ) →L[ℝ] E)‖ * ‖L z‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ C₂ * (‖D‖ + |t|) := by rw [mul_assoc]; gcongr
  nlinarith [pow_le_pow_left₀ (norm_nonneg z) hz 2, sq_nonneg (‖D‖ - |t|), sq_abs t,
    mul_nonneg (sq_nonneg C₂) (sq_nonneg (‖D‖ - |t|))]

/-- The real inequality behind
`BirthDeathChart.exists_mul_le_fderiv_normalForm_add_smul_apply_add_smul`, with `P`, `Q`, `R`, `S`
standing for `DN z (V z)`, `DN z (Y z)`, `μ (V z)` and `μ (Y z)`. -/
private theorem mul_add_le_add_mul_add_mul_add_mul {P Q R S X₁ X₂ a d t s l M c c' ε B m : ℝ}
    (h₁ : c * (a ^ 2 + d ^ 2) ≤ P) (h₂ : t ^ 2 - d * ε ≤ Q) (h₃ : -(M * (d ^ 2 + t ^ 2)) ≤ R)
    (h₄ : 1 / 2 ≤ S) (h₅ : X₁ ≤ 2 * a ^ 2 + 2 * (s * l) ^ 2 * B ^ 2)
    (h₆ : X₂ ≤ 2 * d ^ 2 + 2 * s ^ 2 * m ^ 2) (hc : 0 < c) (hs : 0 ≤ s) (hl : 0 < l)
    (hMl : M ≤ l) (hsl : s * l ≤ c / 4) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hlε : l * ε ≤ c / 4)
    (hc'₀ : 0 ≤ c')
    (hc' : c' ≤ c / 4) (hc'l : 8 * c' * (l ^ 2 * B ^ 2 + m ^ 2) ≤ l) :
    c' * (X₁ + X₂) ≤ P + s * l * Q + s * R + s * (s * l) * S := by
  have hsl₀ : 0 ≤ s * l := by positivity
  have ha : s * l * (t ^ 2 - d * ε) ≤ s * l * Q := mul_le_mul_of_nonneg_left h₂ hsl₀
  have hb : s * -(M * (d ^ 2 + t ^ 2)) ≤ s * R := mul_le_mul_of_nonneg_left h₃ hs
  have hc₄ : s * (s * l) * (1 / 2) ≤ s * (s * l) * S :=
    mul_le_mul_of_nonneg_left h₄ (by positivity)
  -- The cross term `s l d ε` is absorbed by `c d² / 4` and `s² l / 4`.
  have hlε₂ : l * ε ^ 2 ≤ c / 4 := by nlinarith
  have hd₁ : c * (s * l * d * ε) ≤ c * (c / 4 * d ^ 2 + s ^ 2 * l / 4) := by
    nlinarith [sq_nonneg (c / 2 * d - s * l * ε), mul_le_mul_of_nonneg_left hlε₂
      (by positivity : 0 ≤ s ^ 2 * l)]
  have hd₂ : s * l * d * ε ≤ c / 4 * d ^ 2 + s ^ 2 * l / 4 := le_of_mul_le_mul_left hd₁ hc
  -- The term `s μ (V z)` is absorbed by `s l (L z)_{i₀}²` and `c d² / 4`.
  have he : s * M * (d ^ 2 + t ^ 2) ≤ c / 4 * d ^ 2 + s * l * t ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hMl (by positivity : 0 ≤ s * t ^ 2),
      mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left hMl hs) hsl)
        (sq_nonneg d)]
  have hf : c' * (2 * (s * l) ^ 2 * B ^ 2 + 2 * s ^ 2 * m ^ 2) ≤ s ^ 2 * l / 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hc'l (sq_nonneg s)]
  have hg : c' * (2 * a ^ 2 + 2 * d ^ 2) ≤ c / 2 * (a ^ 2 + d ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ a ^ 2 + d ^ 2)]
  have hX : c' * (X₁ + X₂) ≤ c' * (2 * a ^ 2 + 2 * (s * l) ^ 2 * B ^ 2 +
      (2 * d ^ 2 + 2 * s ^ 2 * m ^ 2)) := mul_le_mul_of_nonneg_left (add_le_add h₅ h₆) hc'₀
  nlinarith

/-- The estimate behind `BirthDeathChart.exists_mul_le_fderiv_normalForm_add_smul_apply_add_smul`
at one point `z`, with `v` and `y` standing for `V z` and `Y z`, from the bounds there on
`DN z (V z)`, on `μ (V z)` and on `‖Y z - v₀‖`, and the inequalities between the constants. -/
private theorem mul_le_fderiv_normalForm_add_smul_apply_add_smul_of_le (hc : 0 < c)
    {μ : E →L[ℝ] ℝ} (hμ : μ (φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)) = 1)
    {z v y : E} {s l M ε c' : ℝ}
    (h₁ : c * (‖v‖ ^ 2 + ‖fderiv ℝ φ.normalForm z‖ ^ 2) ≤ fderiv ℝ φ.normalForm z v)
    (hK : |μ v| ≤
      M * (‖fderiv ℝ φ.normalForm z‖ ^ 2 + φ.toMorseBottChart.coord z φ.cubicIndex ^ 2))
    (hy : ‖y - φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)‖ ≤ ε)
    (hs : 0 ≤ s) (hl : 0 < l) (hMl : M ≤ l) (hsl : s * l ≤ c / 4) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hlε : l * ε ≤ c / 4) (hmε : ‖μ‖ * ε ≤ 1 / 2) (hc'₀ : 0 ≤ c') (hc' : c' ≤ c / 4)
    (hc'l : 8 * c' * (l ^ 2 * (‖φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)‖ + 1) ^ 2
      + ‖μ‖ ^ 2) ≤ l) :
    c' * (‖v + (s * l) • y‖ ^ 2 + ‖fderiv ℝ (fun z ↦ φ.normalForm z + s * μ z) z‖ ^ 2) ≤
      fderiv ℝ (fun z ↦ φ.normalForm z + s * μ z) z (v + (s * l) • y) := by
  set v₀ := φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)
  set D := fderiv ℝ φ.normalForm z
  set t := φ.toMorseBottChart.coord z φ.cubicIndex
  have hDv₀ : D v₀ = t ^ 2 := by
    simp [D, v₀, t, fderiv_normalForm_apply_coord_symm_single, φ.weight_cubicIndex]
  rw [fderiv_normalForm_add_smul]
  have hexp : (D + s • μ) (v + (s * l) • y) =
      D v + s * l * D y + s * μ v + s * (s * l) * μ y := by
    simp only [add_apply, smul_apply, map_add, map_smul, smul_eq_mul]
    ring
  rw [hexp]
  refine mul_add_le_add_mul_add_mul_add_mul (a := ‖v‖) (d := ‖D‖) (t := t) (M := M) (ε := ε)
    (B := ‖v₀‖ + 1) (m := ‖μ‖) h₁ ?_ ?_ ?_ ?_ ?_ hc hs hl hMl hsl hε₀ hε₁ hlε hc'₀ hc' hc'l
  · -- `DN z y` is `(L z)_{i₀}²` up to `‖DN z‖ ε`.
    have he : |D (y - v₀)| ≤ ‖D‖ * ε := by
      rw [← Real.norm_eq_abs]
      exact (D.le_opNorm _).trans (by gcongr)
    have : D y = t ^ 2 + D (y - v₀) := by rw [map_sub, hDv₀]; ring
    rw [this]
    linarith [neg_abs_le (D (y - v₀))]
  · -- `μ v` is `O(‖DN z‖² + (L z)_{i₀}²)`.
    linarith [neg_abs_le (μ v)]
  · -- `μ y` is `1` up to `‖μ‖ ε`.
    have he : |μ (y - v₀)| ≤ ‖μ‖ * ε := by
      rw [← Real.norm_eq_abs]
      exact (μ.le_opNorm _).trans (by gcongr)
    have : μ y = 1 + μ (y - v₀) := by rw [map_sub, hμ]; ring
    rw [this]
    linarith [neg_abs_le (μ (y - v₀))]
  · -- The bound `‖V_s z‖² ≤ 2 ‖V z‖² + 2 (s λ)² (‖v₀‖ + 1)²`.
    have hyB : ‖y‖ ≤ ‖v₀‖ + 1 :=
      calc ‖y‖ = ‖v₀ + (y - v₀)‖ := by rw [add_sub_cancel]
        _ ≤ ‖v₀‖ + ε := (norm_add_le _ _).trans (by gcongr)
        _ ≤ ‖v₀‖ + 1 := by gcongr
    have hn : ‖v + (s * l) • y‖ ≤ ‖v‖ + s * l * (‖v₀‖ + 1) := by
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs hl.le)]
      gcongr
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2,
      add_sq_le (a := ‖v‖) (b := s * l * (‖v₀‖ + 1))]
  · -- The bound `‖DN_s z‖² ≤ 2 ‖DN z‖² + 2 s² ‖μ‖²`.
    have hn : ‖D + s • μ‖ ≤ ‖D‖ + s * ‖μ‖ := by
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2, add_sq_le (a := ‖D‖) (b := s * ‖μ‖)]

/-- **The removing family stays gradient-like.** Let `φ` be a birth–death chart with normal form
`N`, and `v₀ = L⁻¹ (Pi.single i₀ 1)` its cubic coordinate vector. Let `V : E → E` be `C²` at `0`
with `V 0 = 0` and `c (‖V z‖² + ‖DN z‖²) ≤ DN z (V z)` near `0`, for some `c > 0`; let `μ` be a
covector with `μ ∘ DV 0 = 0` and `μ v₀ = 1`, as given by
`BirthDeathChart.exists_comp_fderiv_eq_zero_and_apply_eq_one`; and let `Y : E → E` be continuous
at `0` with `Y 0 = v₀`. Then there are `λ, r, s₀, c' > 0` such that for every `s ∈ [0, s₀]` the
field `V_s = V + (s λ) Y` is gradient-like for `N_s = N + s μ` on the ball of radius `r`:
`c' (‖V_s z‖² + ‖DN_s z‖²) ≤ DN_s z (V_s z)` for `‖z‖ < r`. -/
theorem exists_mul_le_fderiv_normalForm_add_smul_apply_add_smul (hV : ContDiffAt ℝ 2 V 0)
    (hV0 : V 0 = 0) (hc : 0 < c)
    (h : ∀ᶠ z in 𝓝 0, c * (‖V z‖ ^ 2 + ‖fderiv ℝ φ.normalForm z‖ ^ 2) ≤
      fderiv ℝ φ.normalForm z (V z))
    {μ : E →L[ℝ] ℝ} (hμV : μ ∘L fderiv ℝ V 0 = 0)
    (hμ : μ (φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)) = 1) {Y : E → E}
    (hY : ContinuousAt Y 0) (hY0 : Y 0 = φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)) :
    ∃ l > 0, ∃ r > 0, ∃ s₀ > 0, ∃ c' > 0, ∀ s ∈ Icc 0 s₀, ∀ z : E, ‖z‖ < r →
      c' * (‖V z + (s * l) • Y z‖ ^ 2 +
          ‖fderiv ℝ (fun z ↦ φ.normalForm z + s * μ z) z‖ ^ 2) ≤
        fderiv ℝ (fun z ↦ φ.normalForm z + s * μ z) z (V z + (s * l) • Y z) := by
  set v₀ := φ.toMorseBottChart.coord.symm (Pi.single φ.cubicIndex 1)
  obtain ⟨C, hC₀, hC⟩ := φ.exists_norm_sq_le_mul_norm_fderiv_normalForm_sq_add_coord_sq
  -- `μ ∘ V` vanishes to second order at `0`.
  have hμVd : HasFDerivAt (μ ∘ V) (μ ∘L fderiv ℝ V 0) 0 :=
    μ.hasFDerivAt.comp 0 (hV.differentiableAt (by norm_num)).hasFDerivAt
  have hO : (fun z ↦ μ (V z)) =O[𝓝 0] fun z ↦ ‖z‖ ^ 2 := by
    simpa [Finset.sum_range_succ, hV0, hμVd.fderiv.trans hμV] using
      ContDiffAt.isBigO_sub_sum_iteratedFDeriv (n := 1) (μ.contDiff.contDiffAt.comp 0 hV)
  obtain ⟨K, hK₀, hK⟩ := hO.exists_pos
  set l := K * C + 1
  set m := ‖μ‖
  set B := ‖v₀‖ + 1
  have hl : 0 < l := by positivity
  set ε := min 1 (min (1 / (2 * (m + 1))) (c / (4 * l)))
  have hε : 0 < ε := lt_min one_pos (lt_min (by positivity) (by positivity))
  have hlε : l * ε ≤ c / 4 :=
    calc l * ε ≤ l * (c / (4 * l)) := by gcongr; exact (min_le_right _ _).trans (min_le_right _ _)
      _ = c / 4 := by field_simp
  have hmε : m * ε ≤ 1 / 2 :=
    calc m * ε ≤ m * (1 / (2 * (m + 1))) := by
          gcongr; exact (min_le_right _ _).trans (min_le_left _ _)
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]; linarith
  have hYε : ∀ᶠ z in 𝓝 0, dist (Y z) v₀ ≤ ε := by
    rw [← hY0]; exact hY.eventually (Metric.closedBall_mem_nhds _ hε)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (h.and (hK.bound.and hYε))
  set c' := min (c / 4) (l / (8 * (l ^ 2 * B ^ 2 + m ^ 2) + 1))
  have hc'₀ : 0 ≤ c' := le_min (by positivity) (by positivity)
  have hc'l : 8 * c' * (l ^ 2 * B ^ 2 + m ^ 2) ≤ l := by
    have h₁ : c' * (8 * (l ^ 2 * B ^ 2 + m ^ 2) + 1) ≤ l :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  refine ⟨l, hl, r, hr, c / (4 * l), by positivity, c',
    lt_min (by positivity) (by positivity), fun s hs z hz ↦ ?_⟩
  obtain ⟨h₁, hKz, hYz⟩ := hball (by simpa using hz)
  rw [dist_eq_norm] at hYz
  simp only [norm_pow, abs_norm, Real.norm_eq_abs] at hKz
  have hsl : s * l ≤ c / 4 :=
    calc s * l ≤ c / (4 * l) * l := by gcongr; exact hs.2
      _ = c / 4 := by field_simp
  have hKC : |μ (V z)| ≤ K * C * (‖fderiv ℝ φ.normalForm z‖ ^ 2 +
      φ.toMorseBottChart.coord z φ.cubicIndex ^ 2) := by
    rw [mul_assoc]; exact hKz.trans (mul_le_mul_of_nonneg_left (hC z) hK₀.le)
  exact φ.mul_le_fderiv_normalForm_add_smul_apply_add_smul_of_le hc hμ h₁ hKC hYz hs.1 hl
    (le_add_of_nonneg_right zero_le_one) hsl hε.le (min_le_left _ _) hlε hmε hc'₀
    (min_le_left _ _) hc'l

end BirthDeathChart

end SymplecticGeometry

end
