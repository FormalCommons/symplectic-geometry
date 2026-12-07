/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Topology.MetricSpace.Thickening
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
* `Complex.piEquivRealProdCLM`: the real-linear isomorphism `z ↦ (re z, im z)` of `ι → ℂ` with
  `(ι → ℝ) × (ι → ℝ)`, the coordinatewise version of `Complex.equivRealProdCLM`; its inverse
  carries `(v, w) ↦ (-w, v)` to multiplication by `I` (`Complex.piEquivRealProdCLM_symm_neg_swap`).
* `Complex.exists_pos_forall_mem_of_image_piOfRealCLM_subset`: for finite `ι`, if the real
  points over a compact `C ⊆ ι → ℝ` lie in an open `O`, then so does every `z : ι → ℂ` whose
  real part lies in `C` and whose imaginary part is small enough.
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

variable (ι) in
/-- The real-linear isomorphism `z ↦ (re z, im z)` of `ι → ℂ` with `(ι → ℝ) × (ι → ℝ)`, the
coordinatewise version of `Complex.equivRealProdCLM`. Its inverse is `(x, y) ↦ x + I • y`
(`Complex.piEquivRealProdCLM_symm_apply`). -/
def piEquivRealProdCLM : (ι → ℂ) ≃L[ℝ] (ι → ℝ) × (ι → ℝ) :=
  .ofContinuousLinearMap ((piReCLM ι).prod (piImCLM ι))
    ((piOfRealCLM ι).coprod (I • piOfRealCLM ι)) (by ext x i <;> simp)
    (by ext z i; simp [mul_comm I, re_add_im])

@[simp]
theorem piEquivRealProdCLM_apply (z : ι → ℂ) :
    piEquivRealProdCLM ι z = (piReCLM ι z, piImCLM ι z) :=
  (rfl)

@[simp]
theorem piEquivRealProdCLM_symm_apply (p : (ι → ℝ) × (ι → ℝ)) :
    (piEquivRealProdCLM ι).symm p = piOfRealCLM ι p.1 + I • piOfRealCLM ι p.2 :=
  (rfl)

/-- The inverse of `Complex.piEquivRealProdCLM` sends `(x, 0)` to the real point `x`. -/
theorem piEquivRealProdCLM_symm_mk_zero (x : ι → ℝ) :
    (piEquivRealProdCLM ι).symm (x, 0) = piOfRealCLM ι x := by
  ext i
  simp

/-- The inverse of `Complex.piEquivRealProdCLM` carries `(v, w) ↦ (-w, v)` to multiplication
by `I`. -/
theorem piEquivRealProdCLM_symm_neg_swap (v w : ι → ℝ) :
    (piEquivRealProdCLM ι).symm (-w, v) = I • (piEquivRealProdCLM ι).symm (v, w) := by
  ext i
  simp only [piEquivRealProdCLM_symm_apply, piOfRealCLM_apply, Pi.add_apply, Pi.smul_apply,
    Pi.neg_apply, smul_eq_mul, ofReal_neg]
  linear_combination (-(w i : ℂ)) * I_sq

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

section Thickening

open Set Metric

variable [Fintype ι]

/-- If the real points `piOfRealCLM ι '' C` over a compact set `C ⊆ ι → ℝ` lie in an open set
`O`, then there is `r > 0` such that `O` contains every `z : ι → ℂ` whose real part lies in `C`
and whose imaginary part has norm less than `r`. -/
theorem exists_pos_forall_mem_of_image_piOfRealCLM_subset {C : Set (ι → ℝ)} (hC : IsCompact C)
    {O : Set (ι → ℂ)} (hO : IsOpen O) (hCO : piOfRealCLM ι '' C ⊆ O) :
    ∃ r > 0, ∀ z : ι → ℂ, (fun i ↦ (z i).re) ∈ C → ‖fun i ↦ (z i).im‖ < r → z ∈ O := by
  obtain ⟨r, hr, hrO⟩ :=
    (hC.image (piOfRealCLM ι).continuous).exists_thickening_subset_open hO hCO
  refine ⟨r, hr, fun z hz hzr ↦ hrO (mem_thickening_iff.2 ⟨_, mem_image_of_mem _ hz, ?_⟩)⟩
  refine (dist_pi_lt_iff hr).2 fun i ↦ ?_
  rw [piOfRealCLM_apply, dist_of_re_eq (by simp), ofReal_im, Real.dist_eq, sub_zero]
  exact (norm_le_pi_norm (fun i ↦ (z i).im) i).trans_lt hzr

end Thickening

end Complex

end
