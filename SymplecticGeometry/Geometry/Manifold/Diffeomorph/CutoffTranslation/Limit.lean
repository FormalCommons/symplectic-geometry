/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.CutoffTranslation
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-!
# The inverse of the cut-off translation tends to the identity in `C¹`

Let `ψ` be the inverse of the cut-off translation `z ↦ z + Σ i, χ (z - a i) • d i` of
`SymplecticGeometry.cutoffTranslation`, for `χ` `L`-Lipschitz and `L * Σ i, ‖d i‖ < 1 / 2`. This
file bounds `ψ - id` and its derivative uniformly in the point, and deduces that both tend to `0`
uniformly as the displacements `d` tend to `0`.

The derivative bound is a general fact about perturbations of the identity: if `u` is
`K`-Lipschitz with `K < 1` and `g` is a right inverse of `x ↦ x + u x`, then `g` is
`(1 - K)⁻¹`-Lipschitz and `Dg = (1 + Du)⁻¹ = 1 - Du ∘ Dg`, so `‖Dg - 1‖ ≤ K / (1 - K)`. The
derivative of `g` is the one of Tau Ceti's `LipschitzWith.hasFDerivAt_idAddHomeomorph_symm`,
obtained here for any right inverse through the same `HasFDerivAt.of_local_left_inverse`.

## Main results

* `LipschitzWith.norm_fderiv_sub_id_le_of_add_apply_eq`: `‖Dg - 1‖ ≤ K / (1 - K)` for a right
  inverse `g` of `x ↦ x + u x`, `u` `K`-Lipschitz, `K < 1`.
* `SymplecticGeometry.norm_cutoffTranslation_symm_sub_le`: `‖ψ z - z‖ ≤ Σ i, ‖d i‖`.
* `SymplecticGeometry.norm_fderiv_cutoffTranslation_symm_sub_id_le`:
  `‖Dψ z - 1‖ ≤ 2 * (L * Σ i, ‖d i‖)`.
* `SymplecticGeometry.eventually_forall_norm_cutoffTranslation_symm_sub_lt`,
  `SymplecticGeometry.eventually_forall_norm_fderiv_cutoffTranslation_symm_sub_id_lt`: for each
  `ε > 0`, both quantities are less than `ε` at every point, for all `d` near `0`.
-/

public section

open Filter Topology
open scoped NNReal

namespace LipschitzWith

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [CompleteSpace E] {u : E → E} {K : ℝ≥0}

/-- If `u` is `K`-Lipschitz with `K < 1` and `g` is a right inverse of `x ↦ x + u x`, then at
each `y` where `u` is differentiable at `g y`, the derivative of `g` is within `K / (1 - K)` of
the identity. -/
theorem norm_fderiv_sub_id_le_of_add_apply_eq (hlip : LipschitzWith K u) (hK : K < 1)
    {g : E → E} (hg : ∀ y, g y + u (g y) = y) {y : E} (hu : DifferentiableAt 𝕜 u (g y)) :
    ‖fderiv 𝕜 g y - ContinuousLinearMap.id 𝕜 E‖ ≤ K / (1 - K) := by
  have hglip : LipschitzWith (1 - K)⁻¹ g := (hlip.antilipschitzWith_id_add hK).to_rightInverse hg
  have hB : ‖fderiv 𝕜 u (g y)‖ ≤ K := norm_fderiv_le_of_lipschitz 𝕜 hlip
  have hd := HasFDerivAt.of_local_left_inverse hglip.continuous.continuousAt
    (hlip.hasFDerivAt_id_add hK hu)
    (Eventually.of_forall hg)
  have hM := norm_fderiv_le_of_lipschitz 𝕜 hglip (x₀ := y)
  have hcomp : (ContinuousLinearMap.id 𝕜 E + fderiv 𝕜 u (g y)).comp (fderiv 𝕜 g y) =
      ContinuousLinearMap.id 𝕜 E := by
    rw [hd.fderiv, ← coe_idAddFDerivEquiv 𝕜 hlip hK, ContinuousLinearEquiv.coe_comp_coe_symm]
  have heq : fderiv 𝕜 g y - ContinuousLinearMap.id 𝕜 E =
      -(fderiv 𝕜 u (g y)).comp (fderiv 𝕜 g y) := by
    rw [← hcomp, ContinuousLinearMap.add_comp, ContinuousLinearMap.id_comp]
    abel
  rw [heq, norm_neg, div_eq_mul_inv]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hB ?_ (norm_nonneg _)
    K.coe_nonneg)
  simpa [NNReal.coe_sub hK.le] using hM

end LipschitzWith

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  {ι : Type*} [Fintype ι] {χ : ContDiffBump (0 : E)} {a d : ι → E}

variable (χ a d) in
/-- The displacement field of the cut-off translation is bounded by `Σ i, ‖d i‖`. -/
theorem norm_cutoffDisplacement_le (z : E) : ‖cutoffDisplacement χ a d z‖ ≤ ∑ i, ‖d i‖ := by
  rw [cutoffDisplacement_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (χ.nonneg' _)]
  exact mul_le_of_le_one_left (norm_nonneg _) (χ.le_one)

variable [CompleteSpace E] {L : ℝ≥0} {n : ℕ∞}

/-- The inverse of the cut-off translation moves each point by at most `Σ i, ‖d i‖`. -/
theorem norm_cutoffTranslation_symm_sub_le (hL : LipschitzWith L χ)
    (hd : L * ∑ i, ‖d i‖ < 1 / 2) (hn : 1 ≤ n) (z : E) :
    ‖(cutoffTranslation χ a d hL hd hn).symm z - z‖ ≤ ∑ i, ‖d i‖ := by
  set ψ := cutoffTranslation χ a d hL hd hn
  have h := cutoffTranslation_apply (a := a) hL hd hn (ψ.symm z)
  rw [ψ.apply_symm_apply] at h
  rw [show ψ.symm z - z = -cutoffDisplacement χ a d (ψ.symm z) by nth_rw 2 [h]; abel, norm_neg]
  exact norm_cutoffDisplacement_le χ a d _

/-- The derivative of the inverse of the cut-off translation is within `2 * (L * Σ i, ‖d i‖)` of
the identity at every point. -/
theorem norm_fderiv_cutoffTranslation_symm_sub_id_le (hL : LipschitzWith L χ)
    (hd : L * ∑ i, ‖d i‖ < 1 / 2) (hn : 1 ≤ n) (z : E) :
    ‖fderiv ℝ (cutoffTranslation χ a d hL hd hn).symm z - ContinuousLinearMap.id ℝ E‖ ≤
      2 * (L * ∑ i, ‖d i‖) := by
  set ψ := cutoffTranslation χ a d hL hd hn
  set K : ℝ≥0 := L * ∑ i, ‖d i‖₊
  have hK : (K : ℝ) = L * ∑ i, ‖d i‖ := by simp [K]
  have hK2 : K < 1 / 2 := by rw [← NNReal.coe_lt_coe]; simpa [hK] using hd
  have hinv : ∀ y, ψ.symm y + cutoffDisplacement χ a d (ψ.symm y) = y := fun y ↦ by
    rw [← cutoffTranslation_apply (a := a) hL hd hn, ψ.apply_symm_apply]
  refine ((lipschitzWith_cutoffDisplacement χ a d hL).norm_fderiv_sub_id_le_of_add_apply_eq
    (hK2.trans (by norm_num)) hinv
    ((contDiff_cutoffDisplacement χ a d (n := 1)).differentiable (by norm_num) _)).trans ?_
  rw [← hK, div_le_iff₀ (by rw [sub_pos]; exact_mod_cast hK2.trans (by norm_num))]
  have : (K : ℝ) < 1 / 2 := by exact_mod_cast hK2
  nlinarith [K.coe_nonneg]

variable (a) in
/-- For every `ε > 0`, for all displacements `d` near `0`, the inverse of the cut-off translation
moves every point by less than `ε`. -/
theorem eventually_forall_norm_cutoffTranslation_symm_sub_lt (hL : LipschitzWith L χ)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in 𝓝 (0 : ι → E), ∀ (hd : L * ∑ i, ‖d i‖ < 1 / 2) (z : E),
      ‖(cutoffTranslation χ a d hL hd hn).symm z - z‖ < ε := by
  have h : Tendsto (fun d : ι → E ↦ ∑ i, ‖d i‖) (𝓝 0) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun d : ι → E ↦ ∑ i, ‖d i‖).tendsto 0
  filter_upwards [h.eventually (gt_mem_nhds hε)] with d hdε hd z
  exact (norm_cutoffTranslation_symm_sub_le hL hd hn z).trans_lt hdε

variable (a) in
/-- For every `ε > 0`, for all displacements `d` near `0`, the derivative of the inverse of the
cut-off translation is within `ε` of the identity at every point. -/
theorem eventually_forall_norm_fderiv_cutoffTranslation_symm_sub_id_lt (hL : LipschitzWith L χ)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in 𝓝 (0 : ι → E), ∀ (hd : L * ∑ i, ‖d i‖ < 1 / 2) (z : E),
      ‖fderiv ℝ (cutoffTranslation χ a d hL hd hn).symm z - ContinuousLinearMap.id ℝ E‖ < ε := by
  have h : Tendsto (fun d : ι → E ↦ 2 * (L * ∑ i, ‖d i‖)) (𝓝 0) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun d : ι → E ↦ 2 * (L * ∑ i, ‖d i‖)).tendsto 0
  filter_upwards [h.eventually (gt_mem_nhds hε)] with d hdε hd z
  exact (norm_fderiv_cutoffTranslation_symm_sub_id_le hL hd hn z).trans_lt hdε

end SymplecticGeometry
