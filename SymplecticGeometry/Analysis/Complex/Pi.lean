/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Analysis.Complex.OperatorNorm
import SymplecticGeometry.Analysis.Normed.Operator.Pi

/-!
# Coordinatewise real and imaginary parts on `ι → ℂ`

Viewing `ι → ℂ` as a real normed space with the sup norm, this file names the three real-linear
maps that relate it to `ι → ℝ`, each the product map (`ContinuousLinearMap.piMap`) of a map of
Mathlib's `Analysis/Complex/Basic.lean`:

* `Complex.piReCLM ι : (ι → ℂ) →L[ℝ] ι → ℝ`, the real part `z ↦ (re (z i))ᵢ`, from
  `Complex.reCLM`;
* `Complex.piImCLM ι : (ι → ℂ) →L[ℝ] ι → ℝ`, the imaginary part `z ↦ (im (z i))ᵢ`, from
  `Complex.imCLM`;
* `Complex.piOfRealCLM ι : (ι → ℝ) →L[ℝ] ι → ℂ`, the inclusion of the real points
  `x ↦ (x i : ℂ)ᵢ`, from `Complex.ofRealCLM`.

## Main results

* `Complex.norm_piReCLM_le`, `Complex.norm_piImCLM_le`, `Complex.norm_piOfRealCLM_le`: for finite
  `ι`, the three maps have operator norm at most `1`, with equality for nonempty `ι`
  (`Complex.norm_piReCLM`, `Complex.norm_piImCLM`, `Complex.norm_piOfRealCLM`).
* `Complex.piOfRealCLM_injective`: the inclusion of the real points is injective.
* `Complex.norm_piOfRealCLM_apply`: the inclusion of the real points preserves the norm.
* `Complex.piReCLM_comp_piOfRealCLM`, `Complex.piImCLM_comp_piOfRealCLM`: the real part is a left
  inverse of the inclusion, and the imaginary part vanishes on its image.
* `Complex.piOfRealCLM_comp_piReCLM_add_I_smul`: every `z : ι → ℂ` is `re z + I • im z`.
-/

public noncomputable section

namespace Complex

open ContinuousLinearMap

variable (ι : Type*)

/-- The coordinatewise real part `z ↦ (re (z i))ᵢ`, a continuous real-linear map
`(ι → ℂ) → ι → ℝ`. -/
def piReCLM : (ι → ℂ) →L[ℝ] ι → ℝ :=
  piMap fun _ ↦ reCLM

/-- The coordinatewise imaginary part `z ↦ (im (z i))ᵢ`, a continuous real-linear map
`(ι → ℂ) → ι → ℝ`. -/
def piImCLM : (ι → ℂ) →L[ℝ] ι → ℝ :=
  piMap fun _ ↦ imCLM

/-- The inclusion `x ↦ (x i : ℂ)ᵢ` of the real points, a continuous real-linear map
`(ι → ℝ) → ι → ℂ`. -/
def piOfRealCLM : (ι → ℝ) →L[ℝ] ι → ℂ :=
  piMap fun _ ↦ ofRealCLM

theorem piReCLM_def : piReCLM ι = piMap fun _ ↦ reCLM :=
  (rfl)

theorem piImCLM_def : piImCLM ι = piMap fun _ ↦ imCLM :=
  (rfl)

theorem piOfRealCLM_def : piOfRealCLM ι = piMap fun _ ↦ ofRealCLM :=
  (rfl)

variable {ι}

@[simp]
theorem piReCLM_apply (z : ι → ℂ) : piReCLM ι z = fun i ↦ (z i).re := by
  ext i
  simp [piReCLM_def]

@[simp]
theorem piImCLM_apply (z : ι → ℂ) : piImCLM ι z = fun i ↦ (z i).im := by
  ext i
  simp [piImCLM_def]

@[simp]
theorem piOfRealCLM_apply (x : ι → ℝ) : piOfRealCLM ι x = fun i ↦ (x i : ℂ) := by
  ext i
  simp [piOfRealCLM_def]

/-- The inclusion of the real points is injective. -/
theorem piOfRealCLM_injective : Function.Injective (piOfRealCLM ι) :=
  Function.Injective.piMap fun _ ↦ ofReal_injective

/-- The real part is a left inverse of the inclusion of the real points. -/
@[simp]
theorem piReCLM_comp_piOfRealCLM : (piReCLM ι).comp (piOfRealCLM ι) = .id ℝ (ι → ℝ) := by
  ext x i
  simp

/-- The imaginary part vanishes on the real points. -/
@[simp]
theorem piImCLM_comp_piOfRealCLM : (piImCLM ι).comp (piOfRealCLM ι) = 0 := by
  ext x i
  simp

/-- A vector `z : ι → ℂ` is the sum of its real part and `I` times its imaginary part, both
included in `ι → ℂ` through the real points. -/
theorem piOfRealCLM_comp_piReCLM_add_I_smul :
    (piOfRealCLM ι).comp (piReCLM ι) + I • (piOfRealCLM ι).comp (piImCLM ι) =
      .id ℝ (ι → ℂ) := by
  ext z i
  simp [mul_comm I, re_add_im]

/-- The real part of `x + I • y`, for real points `x` and `y`, is `x`. -/
theorem piReCLM_piOfRealCLM_add_I_smul (x y : ι → ℝ) :
    piReCLM ι (piOfRealCLM ι x + I • piOfRealCLM ι y) = x := by
  ext i
  simp [piReCLM_apply, piOfRealCLM_apply]

/-- The imaginary part of `x + I • y`, for real points `x` and `y`, is `y`. -/
theorem piImCLM_piOfRealCLM_add_I_smul (x y : ι → ℝ) :
    piImCLM ι (piOfRealCLM ι x + I • piOfRealCLM ι y) = y := by
  ext i
  simp [piImCLM_apply, piOfRealCLM_apply]

section Norm

variable [Fintype ι]

/-- The coordinatewise real part does not increase the sup norm. -/
theorem norm_piReCLM_apply_le (z : ι → ℂ) : ‖piReCLM ι z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i ↦ by
    simpa using (abs_re_le_norm (z i)).trans (norm_le_pi_norm z i)

/-- The coordinatewise imaginary part does not increase the sup norm. -/
theorem norm_piImCLM_apply_le (z : ι → ℂ) : ‖piImCLM ι z‖ ≤ ‖z‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun i ↦ by
    simpa using (abs_im_le_norm (z i)).trans (norm_le_pi_norm z i)

/-- The inclusion of the real points preserves the sup norm. -/
theorem norm_piOfRealCLM_apply (x : ι → ℝ) : ‖piOfRealCLM ι x‖ = ‖x‖ := by
  simp only [piOfRealCLM_apply, Pi.norm_def, nnNorm_real]

theorem norm_piReCLM_le : ‖piReCLM ι‖ ≤ 1 :=
  norm_piMap_le zero_le_one fun _ ↦ reCLM_norm.le

theorem norm_piImCLM_le : ‖piImCLM ι‖ ≤ 1 :=
  norm_piMap_le zero_le_one fun _ ↦ imCLM_norm.le

theorem norm_piOfRealCLM_le : ‖piOfRealCLM ι‖ ≤ 1 :=
  norm_piMap_le zero_le_one fun _ ↦ ofRealCLM_norm.le

variable [Nonempty ι]

@[simp]
theorem norm_piReCLM : ‖piReCLM ι‖ = 1 :=
  le_antisymm norm_piReCLM_le <| by
    simpa using (piReCLM ι).le_opNorm fun _ ↦ (1 : ℂ)

@[simp]
theorem norm_piImCLM : ‖piImCLM ι‖ = 1 :=
  le_antisymm norm_piImCLM_le <| by
    simpa using (piImCLM ι).le_opNorm fun _ ↦ I

@[simp]
theorem norm_piOfRealCLM : ‖piOfRealCLM ι‖ = 1 :=
  le_antisymm norm_piOfRealCLM_le <| by
    simpa using (piOfRealCLM ι).le_opNorm fun _ ↦ (1 : ℝ)

end Norm

end Complex

end
