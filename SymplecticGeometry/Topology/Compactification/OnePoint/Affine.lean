/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Homotopy.Basic
import TauCeti.Topology.Homeomorph.Prod
import SymplecticGeometry.Topology.Compactification.OnePoint.Homotopy

/-!
# Affine rescalings of the one-point compactification of a normed space

For a point `z` of a real normed space `E` and a real `r ≠ 0`, the affine homeomorphism
`y ↦ z + r • y` of `E` extends, by fixing `∞`, to a homeomorphism of `OnePoint E`
(`SymplecticGeometry.onePointAffineHomeomorph`), whose inverse is `y ↦ r⁻¹ • (y - z)`. For `E = ℂ`
this rescales the Riemann sphere `OnePoint ℂ` so that the closed unit disc goes onto the closed
disc of centre `z` and radius `|r|`.

For `r > 0` and a proper space `E`, both are homotopic to the identity relative to `{∞}`
(`SymplecticGeometry.homotopicRel_onePointAffineHomeomorph`,
`SymplecticGeometry.homotopicRel_onePointAffineHomeomorph_symm`), through the affine maps
`y ↦ t • z + ((1 - t) + t * r) • y`, whose extensions by `∞ ↦ ∞` form a homotopy since the family
is proper (`OnePoint.homotopicRel_of_isProperMap`): it is the projection `Prod.snd` after a shear
homeomorphism of `I × E` (Tau Ceti's `Homeomorph.prodShear`). The sign of `r` matters: on
`OnePoint ℝ`, a circle, `y ↦ -y` is a reflection.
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
identity relative to `{∞}`. -/
theorem homotopicRel_onePointAffineHomeomorph [ProperSpace E] (hr : 0 < r) :
    (onePointAffineHomeomorph z hr.ne').toContinuousMap.HomotopicRel (ContinuousMap.id _) {∞} := by
  -- The family `(t, y) ↦ t • z + ((1 - t) + t * r) • y` is `Prod.snd` after a shear
  -- homeomorphism of `I × E`, since the scale `(1 - t) + t * r` never vanishes; so it is proper.
  have hs : ∀ t : I, 1 - (t : ℝ) + t * r ≠ 0 := fun t ↦
    (by nlinarith [t.prop.1, t.prop.2, mul_nonneg t.prop.1 hr.le] : (0 : ℝ) < _).ne'
  let e : I → E ≃ E := fun t ↦ (Equiv.smulRight (hs t)).trans (Equiv.addLeft ((t : ℝ) • z))
  have hF : IsProperMap fun p : I × E ↦ (p.1 : ℝ) • z + (1 - (p.1 : ℝ) + p.1 * r) • p.2 :=
    isProperMap_snd_of_compactSpace.comp
      (Homeomorph.prodShear (Homeomorph.refl I) e
        (by simp only [e, Equiv.trans_apply, Equiv.smulRight_apply, Equiv.coe_addLeft]; fun_prop)
        (by
          simp only [e, Equiv.symm_trans, Equiv.addLeft_symm, Equiv.trans_apply,
            Equiv.coe_addLeft, Equiv.smulRight_symm_apply]
          fun_prop (disch := exact fun p ↦ hs p.1))).isProperMap
  refine (OnePoint.homotopicRel_of_isProperMap hF ?_ ?_).symm
  · funext y
    induction y using OnePoint.rec <;> simp
  · funext y
    induction y using OnePoint.rec <;> simp

/-- The inverse `y ↦ r⁻¹ • (y - z)` of the affine homeomorphism of `OnePoint E`, for `r > 0`, is
homotopic to the identity relative to `{∞}`. -/
theorem homotopicRel_onePointAffineHomeomorph_symm [ProperSpace E] (hr : 0 < r) :
    (onePointAffineHomeomorph z hr.ne').symm.toContinuousMap.HomotopicRel
      (ContinuousMap.id _) {∞} := by
  have h := (homotopicRel_onePointAffineHomeomorph z hr).comp_continuousMap
    (onePointAffineHomeomorph z hr.ne').symm.toContinuousMap
  rw [Homeomorph.symm_comp_toContinuousMap, ContinuousMap.comp_id] at h
  exact h.symm

end SymplecticGeometry

end
