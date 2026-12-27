/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import SymplecticGeometry.Topology.Compactification.OnePoint.Homotopy

/-!
# Affine rescalings of the one-point compactification of a normed space

For a point `z` of a real normed space `E` and a real `r ≠ 0`, the affine homeomorphism
`y ↦ z + r • y` of `E` extends, by fixing `∞`, to a homeomorphism of `OnePoint E`
(`SymplecticGeometry.onePointAffineHomeomorph`), whose inverse is `y ↦ r⁻¹ • (y - z)`. For `E = ℂ`
this rescales the Riemann sphere `OnePoint ℂ` so that the closed unit disc goes onto the closed
disc of centre `z` and radius `r`.

For `r > 0` and a proper space `E`, both are homotopic to the identity
(`SymplecticGeometry.homotopic_onePointAffineHomeomorph`,
`SymplecticGeometry.homotopic_onePointAffineHomeomorph_symm`), through the affine maps
`y ↦ t • z + ((1 - t) + t * r) • y`, whose extensions by `∞ ↦ ∞` form a homotopy since the family
is proper (`OnePoint.homotopic_of_isProperMap`). The sign of `r` matters: on `OnePoint ℝ`, a
circle, `y ↦ -y` is a reflection.
-/

public section

open Set Metric OnePoint unitInterval

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The homeomorphism of the one-point compactification `OnePoint E` that is `y ↦ z + r • y` on
`E`, for `r ≠ 0`, and fixes `∞`. -/
noncomputable def onePointAffineHomeomorph (z : E) {r : ℝ} (hr : r ≠ 0) :
    OnePoint E ≃ₜ OnePoint E :=
  ((Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft z)).onePointCongr

variable (z : E) {r : ℝ} (hr : r ≠ 0)

@[simp]
theorem onePointAffineHomeomorph_coe (y : E) :
    onePointAffineHomeomorph z hr y = ↑(z + r • y) := by
  simp [onePointAffineHomeomorph]

@[simp]
theorem onePointAffineHomeomorph_infty : onePointAffineHomeomorph z hr ∞ = ∞ := by
  simp [onePointAffineHomeomorph]

@[simp]
theorem onePointAffineHomeomorph_symm_coe (y : E) :
    (onePointAffineHomeomorph z hr).symm y = ↑(r⁻¹ • (y - z)) := by
  rw [Homeomorph.symm_apply_eq, onePointAffineHomeomorph_coe, smul_inv_smul₀ hr, add_sub_cancel]

@[simp]
theorem onePointAffineHomeomorph_symm_infty : (onePointAffineHomeomorph z hr).symm ∞ = ∞ := by
  simp [onePointAffineHomeomorph]

/-- The affine homeomorphism `y ↦ z + r • y` of `OnePoint E`, for `r > 0`, is homotopic to the
identity. -/
theorem homotopic_onePointAffineHomeomorph [ProperSpace E] (hr : 0 < r) :
    ContinuousMap.Homotopic (onePointAffineHomeomorph z hr.ne').toContinuousMap
      (ContinuousMap.id _) := by
  -- The scale `(1 - t) + t * r` stays above `m = min 1 r > 0`.
  set m := min 1 r
  have hm : 0 < m := lt_min one_pos hr
  have hscale : ∀ t : I, m ≤ 1 - (t : ℝ) + t * r := fun t ↦ by
    have h1 : m * (1 - t) ≤ 1 * (1 - t) := mul_le_mul_of_nonneg_right (min_le_left _ _)
      (sub_nonneg.2 t.property.2)
    have h2 : m * t ≤ r * t := mul_le_mul_of_nonneg_right (min_le_right _ _) t.property.1
    nlinarith
  set F : I × E → E := fun p ↦ (p.1 : ℝ) • z + (1 - (p.1 : ℝ) + p.1 * r) • p.2 with hFdef
  have hFc : Continuous F := by fun_prop
  -- `F` is proper: the preimage of a compact set lies in `I ×ˢ closedBall 0 R` for some `R`.
  have hF : IsProperMap F := by
    refine isProperMap_iff_isCompact_preimage.2 ⟨hFc, fun K hK ↦ ?_⟩
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine (isCompact_univ.prod (isCompact_closedBall (0 : E) ((R + ‖z‖) / m))).of_isClosed_subset
      (hK.isClosed.preimage hFc) fun p hp ↦ ⟨mem_univ _, ?_⟩
    have hFR : ‖F p‖ ≤ R := by simpa using hR hp
    have hz : ‖(p.1 : ℝ) • z‖ ≤ ‖z‖ := by
      rw [norm_smul, Real.norm_of_nonneg p.1.property.1]
      exact mul_le_of_le_one_left (norm_nonneg _) p.1.property.2
    have hy : m * ‖p.2‖ ≤ ‖(1 - (p.1 : ℝ) + p.1 * r) • p.2‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hm.le.trans (hscale p.1))]
      exact mul_le_mul_of_nonneg_right (hscale p.1) (norm_nonneg _)
    have htri : ‖(1 - (p.1 : ℝ) + p.1 * r) • p.2‖ ≤ ‖F p‖ + ‖(p.1 : ℝ) • z‖ :=
      calc ‖(1 - (p.1 : ℝ) + p.1 * r) • p.2‖ = ‖F p - (p.1 : ℝ) • z‖ := by simp [hFdef]
        _ ≤ ‖F p‖ + ‖(p.1 : ℝ) • z‖ := norm_sub_le _ _
    rw [mem_closedBall_zero_iff, le_div_iff₀ hm, mul_comm]
    linarith
  refine (OnePoint.homotopic_of_isProperMap hF ?_ ?_).symm
  · funext y
    induction y using OnePoint.rec <;> simp [hFdef]
  · funext y
    induction y using OnePoint.rec <;> simp [hFdef]

/-- The inverse `y ↦ r⁻¹ • (y - z)` of the affine homeomorphism of `OnePoint E`, for `r > 0`, is
homotopic to the identity. -/
theorem homotopic_onePointAffineHomeomorph_symm [ProperSpace E] (hr : 0 < r) :
    ContinuousMap.Homotopic (onePointAffineHomeomorph z hr.ne').symm.toContinuousMap
      (ContinuousMap.id _) := by
  have h := (ContinuousMap.Homotopic.refl
    (onePointAffineHomeomorph z hr.ne').symm.toContinuousMap).comp
    (homotopic_onePointAffineHomeomorph z hr)
  rw [ContinuousMap.comp_id, Homeomorph.symm_comp_toContinuousMap] at h
  exact h.symm

end SymplecticGeometry

end
