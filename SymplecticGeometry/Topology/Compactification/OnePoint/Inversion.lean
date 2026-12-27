/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import SymplecticGeometry.Topology.Compactification.OnePoint.Affine
public import TauCeti.Topology.Compactification.OnePoint.UnitCircleInversion
import TauCeti.Geometry.Euclidean.Inversion

/-!
# The inversion of the Riemann sphere in a circle

For `z : ℂ` and a real `r ≠ 0`, the inversion `EuclideanGeometry.inversion z r` in the circle
`Metric.sphere z |r|` extends to a homeomorphism of the Riemann sphere `OnePoint ℂ` that exchanges
`z` and `∞` (`SymplecticGeometry.onePointInversion`). It is Tau Ceti's inversion
`OnePoint.unitCircleInversion` in the unit circle, conjugated by the affine rescaling
`y ↦ z + r y` (`SymplecticGeometry.onePointAffineHomeomorph`).

## Main results

* `SymplecticGeometry.onePointInversion_coe_of_ne`: off `z` it is the inversion of `ℂ` in the
  circle, and it fixes that circle (`SymplecticGeometry.onePointInversion_coe_of_mem_sphere`).
* `SymplecticGeometry.onePointInversion_coe_self`, `SymplecticGeometry.onePointInversion_infty`:
  it exchanges `z` and `∞`.
* `SymplecticGeometry.onePointInversion_onePointInversion`: it is an involution.
-/

public section

noncomputable section

open EuclideanGeometry OnePoint

namespace SymplecticGeometry

/-- The inversion of the Riemann sphere in the circle of centre `z` and radius `|r|`, for
`r ≠ 0`: the homeomorphism of `OnePoint ℂ` that is `EuclideanGeometry.inversion z r` off `z` and
exchanges `z` and `∞`. -/
def onePointInversion (z : ℂ) {r : ℝ} (hr : r ≠ 0) : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  (onePointAffineHomeomorph z hr).symm.trans
    (unitCircleInversion.trans (onePointAffineHomeomorph z hr))

variable (z : ℂ) {r : ℝ} (hr : r ≠ 0)

theorem onePointInversion_def :
    onePointInversion z hr = (onePointAffineHomeomorph z hr).symm.trans
      (unitCircleInversion.trans (onePointAffineHomeomorph z hr)) :=
  (rfl)

theorem onePointInversion_apply (x : OnePoint ℂ) :
    onePointInversion z hr x = onePointAffineHomeomorph z hr
      (unitCircleInversion ((onePointAffineHomeomorph z hr).symm x)) :=
  (rfl)

@[simp]
theorem onePointInversion_coe_self : onePointInversion z hr z = ∞ := by
  simp [onePointInversion_apply]

@[simp]
theorem onePointInversion_infty : onePointInversion z hr ∞ = z := by
  simp [onePointInversion_apply]

theorem onePointInversion_coe_of_ne {p : ℂ} (hp : p ≠ z) :
    onePointInversion z hr p = ↑(inversion z r p) := by
  have hpz : r⁻¹ • (p - z) ≠ 0 := smul_ne_zero (inv_ne_zero hr) (sub_ne_zero.2 hp)
  have hc : (starRingEnd ℂ) (p - z) ≠ 0 := (map_ne_zero _).2 (sub_ne_zero.2 hp)
  have h := TauCeti.inversion_eq_conj_reciprocal z r p
  rw [RCLike.ofReal_eq_complex_ofReal] at h
  rw [onePointInversion_apply, onePointAffineHomeomorph_symm_coe, unitCircleInversion_coe hpz,
    onePointAffineHomeomorph_coe, h, coe_eq_coe, Complex.real_smul, Complex.real_smul]
  simp only [map_mul, Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
  field_simp

/-- The inversion of the Riemann sphere fixes each point of its circle. -/
theorem onePointInversion_coe_of_mem_sphere {p : ℂ} (hp : p ∈ Metric.sphere z r) :
    onePointInversion z hr p = p := by
  rw [onePointInversion_coe_of_ne z hr (Metric.ne_of_mem_sphere hp hr), inversion_of_mem_sphere hp]

/-- The inversion of the Riemann sphere in a circle is an involution. -/
@[simp]
theorem onePointInversion_onePointInversion (x : OnePoint ℂ) :
    onePointInversion z hr (onePointInversion z hr x) = x := by
  simp [onePointInversion_apply]

@[simp]
theorem onePointInversion_symm : (onePointInversion z hr).symm = onePointInversion z hr := by
  ext x
  rw [Homeomorph.symm_apply_eq, onePointInversion_onePointInversion]

/-- The inversion of the Riemann sphere takes the value `z` only at `∞`. -/
theorem onePointInversion_eq_coe_self_iff {x : OnePoint ℂ} :
    onePointInversion z hr x = z ↔ x = ∞ := by
  rw [← onePointInversion_infty z hr, (onePointInversion z hr).injective.eq_iff]

end SymplecticGeometry

end
