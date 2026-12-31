/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Diffeomorph.CutoffTranslation
import SymplecticGeometry.Analysis.Calculus.FDeriv.IdAdd

/-!
# The inverse of the cut-off translation tends to the identity in `C¹`

Let `ψ` be the inverse of the cut-off translation `z ↦ z + Σ i, χ (z - a i) • d i` of
`SymplecticGeometry.cutoffTranslation`, for `χ` `L`-Lipschitz and `L * Σ i, ‖d i‖ < 1 / 2`. This
file bounds `ψ - id` and its derivative uniformly in the point, and deduces that both tend to `0`
uniformly as the displacements `d` tend to `0`.

The derivative bound applies `LipschitzWith.norm_fderiv_sub_id_le_of_add_apply_eq`, which bounds
`‖Dg - 1‖` by `K / (1 - K)` for a right inverse `g` of `x ↦ x + u x` with `u` `K`-Lipschitz and
`K < 1`, to the displacement field, with `K = L * Σ i, ‖d i‖ < 1 / 2`.

## Main results

*`SymplecticGeometry.norm_cutoffTranslation_symm_sub_le`: `‖ψ z - z‖ ≤ Σ i, ‖d i‖`.
* `SymplecticGeometry.norm_fderiv_cutoffTranslation_symm_sub_id_le`:
  `‖Dψ z - 1‖ ≤ 2 * (L * Σ i, ‖d i‖)`.
* `SymplecticGeometry.eventually_forall_norm_cutoffTranslation_symm_sub_lt`,
  `SymplecticGeometry.eventually_forall_norm_fderiv_cutoffTranslation_symm_sub_id_lt`: for each
  `ε > 0`, both quantities are less than `ε` at every point, for all `d` near `0`.
-/

public section

open Filter Topology
open scoped NNReal

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
  {ι : Type*} [Fintype ι] {χ : ContDiffBump (0 : E)} {a d : ι → E}

variable [CompleteSpace E] {L : ℝ≥0} {n : ℕ∞}

/-- The inverse of the cut-off translation moves each point by at most `Σ i, ‖d i‖`. -/
theorem norm_cutoffTranslation_symm_sub_le (hL : LipschitzWith L χ)
    (hd : L * ∑ i, ‖d i‖ < 1 / 2) (hn : 1 ≤ n) (z : E) :
    ‖(cutoffTranslation χ a d hL hd hn).symm z - z‖ ≤ ∑ i, ‖d i‖ := by
  have h := cutoffTranslation_symm_add_cutoffDisplacement (a := a) hL hd hn z
  rw [← norm_neg, neg_sub, ← eq_sub_of_add_eq' h]
  exact norm_cutoffDisplacement_le χ a d _

/-- The derivative of the inverse of the cut-off translation is within `2 * (L * Σ i, ‖d i‖)` of
the identity at every point. -/
theorem norm_fderiv_cutoffTranslation_symm_sub_id_le (hL : LipschitzWith L χ)
    (hd : L * ∑ i, ‖d i‖ < 1 / 2) (hn : 1 ≤ n) (z : E) :
    ‖fderiv ℝ (cutoffTranslation χ a d hL hd hn).symm z - ContinuousLinearMap.id ℝ E‖ ≤
      2 * (L * ∑ i, ‖d i‖) := by
  set K : ℝ≥0 := L * ∑ i, ‖d i‖₊
  have hK : (K : ℝ) = L * ∑ i, ‖d i‖ := by simp [K]
  have hK2 : K < 1 / 2 := by rw [← NNReal.coe_lt_coe]; simpa [hK] using hd
  refine ((lipschitzWith_cutoffDisplacement χ a d hL).norm_fderiv_sub_id_le_of_add_apply_eq
    (hK2.trans (by norm_num)) (cutoffTranslation_symm_add_cutoffDisplacement (a := a) hL hd hn)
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
