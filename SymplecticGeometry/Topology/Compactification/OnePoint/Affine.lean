/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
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
`SymplecticGeometry.homotopicRel_onePointAffineHomeomorph_symm`): the affine maps
`y ↦ t • z + ((1 - t) + t * r) • y` form an ambient isotopy (`TauCeti.AmbientIsotopy`), whose
total map is a shear homeomorphism of `I × E` (Tau Ceti's `Homeomorph.prodShear`), and the
extension of its final map by `∞ ↦ ∞` is homotopic to the identity
(`TauCeti.AmbientIsotopy.homotopicRel_onePointCongr_finalHomeomorph`). The sign of `r` matters: on
`OnePoint ℝ`, a circle, `y ↦ -y` is a reflection.

On `ℂ`, the homeomorphism `p ↦ u + L re p + (im p) i`, for real `L ≠ 0`
(`SymplecticGeometry.complexReStretch`), stretches only the real direction. For `L > 0` it
carries the open unit square onto the open rectangle `u + (0, L) × (0, 1)`
(`SymplecticGeometry.preimage_complexReStretch_reProdIm`), and its extension to the Riemann
sphere is homotopic to the identity relative to `{∞}`
(`SymplecticGeometry.homotopicRel_onePointCongr_complexReStretch`), by the same argument through
the maps `p ↦ t u + ((1 - t) + t L) re p + (im p) i`.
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
  -- The maps `y ↦ t • z + ((1 - t) + t * r) • y` form an ambient isotopy, whose total map is a
  -- shear homeomorphism of `I × E` since the scale `(1 - t) + t * r` never vanishes.
  have hs : ∀ t : I, 1 - (t : ℝ) + t * r ≠ 0 := fun t ↦
    (by nlinarith [t.prop.1, t.prop.2, mul_nonneg t.prop.1 hr.le] : (0 : ℝ) < _).ne'
  let e : I → E ≃ E := fun t ↦ (Equiv.smulRight (hs t)).trans (Equiv.addLeft ((t : ℝ) • z))
  have he : Continuous fun p : I × E ↦ e p.1 p.2 := by
    simp only [e, Equiv.trans_apply, Equiv.smulRight_apply, Equiv.coe_addLeft]; fun_prop
  let Φ : TauCeti.AmbientIsotopy E :=
    { toFun := fun p ↦ e p.1 p.2
      continuous_toFun := he
      isHomeomorph_total' := (Homeomorph.prodShear (Homeomorph.refl I) e he (by
        simp only [e, Equiv.symm_trans, Equiv.addLeft_symm, Equiv.trans_apply,
          Equiv.coe_addLeft, Equiv.smulRight_symm_apply]
        fun_prop (disch := exact fun p ↦ hs p.1))).isHomeomorph
      map_zero_left' := fun y ↦ by simp [e] }
  have hΦ : Φ.finalHomeomorph = (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft z) :=
    Homeomorph.ext fun y ↦ by simp [Φ, e]
  rw [onePointAffineHomeomorph, ← hΦ]
  exact Φ.homotopicRel_onePointCongr_finalHomeomorph

/-- The inverse `y ↦ r⁻¹ • (y - z)` of the affine homeomorphism of `OnePoint E`, for `r > 0`, is
homotopic to the identity relative to `{∞}`. -/
theorem homotopicRel_onePointAffineHomeomorph_symm [ProperSpace E] (hr : 0 < r) :
    (onePointAffineHomeomorph z hr.ne').symm.toContinuousMap.HomotopicRel
      (ContinuousMap.id _) {∞} := by
  have h := (homotopicRel_onePointAffineHomeomorph z hr).comp_continuousMap
    (onePointAffineHomeomorph z hr.ne').symm.toContinuousMap
  rw [Homeomorph.symm_comp_toContinuousMap, ContinuousMap.comp_id] at h
  exact h.symm

/-! ### Stretching the real direction of `ℂ` -/

/-- The affine homeomorphism `p ↦ u + L re p + (im p) i` of `ℂ`, for a real `L ≠ 0`: it stretches
the real direction by the factor `L`, keeps the imaginary one, and translates by `u`. -/
noncomputable def complexReStretch (u : ℂ) {L : ℝ} (hL : L ≠ 0) : ℂ ≃ₜ ℂ where
  toFun p := u + ((L * p.re : ℝ) : ℂ) + (p.im : ℂ) * Complex.I
  invFun q := (((q - u).re / L : ℝ) : ℂ) + ((q - u).im : ℂ) * Complex.I
  left_inv p := by apply Complex.ext <;> simp [hL]
  right_inv q := by apply Complex.ext <;> simp [mul_div_cancel₀ _ hL]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (u : ℂ) {L : ℝ}

@[simp]
theorem complexReStretch_apply (hL : L ≠ 0) (p : ℂ) :
    complexReStretch u hL p = u + ((L * p.re : ℝ) : ℂ) + (p.im : ℂ) * Complex.I :=
  (rfl)

@[simp]
theorem complexReStretch_symm_apply (hL : L ≠ 0) (q : ℂ) :
    (complexReStretch u hL).symm q = (((q - u).re / L : ℝ) : ℂ) + ((q - u).im : ℂ) * Complex.I :=
  (rfl)

/-- For `L > 0`, the points that `p ↦ u + L re p + (im p) i` sends into the open rectangle
`(re u, re u + L) × (im u, im u + 1)` are those of the open unit square. -/
theorem preimage_complexReStretch_reProdIm (hL : 0 < L) :
    complexReStretch u hL.ne' ⁻¹' (Ioo u.re (u.re + L) ×ℂ Ioo u.im (u.im + 1)) =
      Ioo 0 1 ×ℂ Ioo 0 1 := by
  ext p
  simp [Complex.mem_reProdIm, mul_pos_iff_of_pos_left hL, mul_lt_iff_lt_one_right hL]

/-- For `L > 0`, the extension to the Riemann sphere of the homeomorphism
`p ↦ u + L re p + (im p) i` of `ℂ` is homotopic to the identity relative to `{∞}`. -/
theorem homotopicRel_onePointCongr_complexReStretch (hL : 0 < L) :
    (complexReStretch u hL.ne').onePointCongr.toContinuousMap.HomotopicRel
      (ContinuousMap.id _) {∞} := by
  -- The maps `p ↦ t u + ((1 - t) + t L) re p + (im p) i` form an ambient isotopy, whose total
  -- map is a shear homeomorphism of `I × ℂ` since the factor `(1 - t) + t L` never vanishes.
  have hs : ∀ t : I, 1 - (t : ℝ) + t * L ≠ 0 := fun t ↦
    (by nlinarith [t.prop.1, t.prop.2, mul_nonneg t.prop.1 hL.le] : (0 : ℝ) < _).ne'
  let e : I → ℂ ≃ ℂ := fun t ↦ (complexReStretch ((t : ℝ) • u) (hs t)).toEquiv
  have he : Continuous fun p : I × ℂ ↦ e p.1 p.2 := by
    simp only [e, Homeomorph.coe_toEquiv, complexReStretch_apply]; fun_prop
  let Φ : TauCeti.AmbientIsotopy ℂ :=
    { toFun := fun p ↦ e p.1 p.2
      continuous_toFun := he
      isHomeomorph_total' := (Homeomorph.prodShear (Homeomorph.refl I) e he (by
        simp only [e, Homeomorph.coe_symm_toEquiv, complexReStretch_symm_apply]
        fun_prop (disch := exact fun p ↦ hs p.1))).isHomeomorph
      map_zero_left' := fun y ↦ by simp [e, Complex.re_add_im] }
  have hΦ : Φ.finalHomeomorph = complexReStretch u hL.ne' :=
    Homeomorph.ext fun y ↦ by simp [Φ, e]
  rw [← hΦ]
  exact Φ.homotopicRel_onePointCongr_finalHomeomorph

end SymplecticGeometry

end
