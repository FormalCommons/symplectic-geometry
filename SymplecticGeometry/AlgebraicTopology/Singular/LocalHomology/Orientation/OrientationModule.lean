/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear.Equiv

/-!
# Generators of orientation lines along linear equivalences

For a finite-dimensional real normed space `E`, a commutative ring `k` and an orientation `ω` of
`E`, Tau Ceti's `Orientation.baseChangeOrientationModuleEquiv` is the trivialization
`k ⊗ o_E ≃ k` selected by `ω`, and `LinearEquiv.orientationModuleEquiv` identifies `o_E` with
`o_E'` along a linear equivalence `f : E ≃ₗ[ℝ] E'`. Tau Ceti shows that the identification carries
the trivialization selected by `ω` to the one selected by `f_* ω`
(`LinearEquiv.baseChangeOrientationModuleEquiv_baseChange_orientationModuleEquiv`). This file
states the same for the inverse trivializations: the identification carries the element that the
trivialization of `ω` sends to `a` to the element that the trivialization of `f_* ω` sends to `a`
(`LinearEquiv.baseChange_orientationModuleEquiv_baseChangeOrientationModuleEquiv_symm`). In
particular it carries the generator selected by `ω` to the one selected by `f_* ω`. For a linear
automorphism `f` of `E`, the identification is multiplication by the sign of `det f`
(`LinearEquiv.orientationModuleEquiv_apply_eq_sign_det_smul`).

## Main results

* `LinearEquiv.baseChange_orientationModuleEquiv_baseChangeOrientationModuleEquiv_symm`: the
  identification of orientation lines along a linear equivalence commutes with the inverse
  trivializations selected by orientations.
* `LinearEquiv.orientationModuleEquiv_apply_eq_sign_det_smul`: along a linear automorphism, the
  identification is multiplication by the sign of the determinant.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Section 4.1][Pardon2016]
-/

public section

noncomputable section

open Module TauCeti
open scoped TensorProduct

universe w

namespace LinearEquiv

variable (k : Type w) [CommRing k]
  {E E' : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']

/-- A linear equivalence `f : E ≃ₗ[ℝ] E'` carries the element of `k ⊗ o_E` that the trivialization
selected by `ω` sends to `a` to the element of `k ⊗ o_E'` that the trivialization selected by
`f_* ω` sends to `a`. -/
theorem baseChange_orientationModuleEquiv_baseChangeOrientationModuleEquiv_symm
    (f : E ≃ₗ[ℝ] E') (ω : Orientation ℝ E (Fin (finrank ℝ E))) (a : k) :
    f.orientationModuleEquiv.baseChange ℤ k _ _
        ((Orientation.baseChangeOrientationModuleEquiv k ω).symm a) =
      (Orientation.baseChangeOrientationModuleEquiv k (f.mapOrientation ω)).symm a := by
  rw [LinearEquiv.eq_symm_apply,
    LinearEquiv.baseChangeOrientationModuleEquiv_baseChange_orientationModuleEquiv,
    LinearEquiv.apply_symm_apply]

/-- The identification of the orientation line of `E` with itself along a linear automorphism
`f` of `E` is multiplication by the sign of `det f`. -/
theorem orientationModuleEquiv_apply_eq_sign_det_smul (f : E ≃ₗ[ℝ] E) (x : orientationModule E) :
    f.orientationModuleEquiv x = (SignType.sign (LinearMap.det (f : E →ₗ[ℝ] E)) : ℤ) • x := by
  set ω := (Module.finBasis ℝ E).orientation
  set i := (Orientation.localHomologyIso (ModuleCat.of ℤ (ULift.{w} ℤ)) ω rfl).toLinearEquiv
  have key := localHomologyIso_hom_orientationModuleEquiv f ω x
  have hmap : f.mapOrientation ω = Orientation.map _ f ω := by simp [mapOrientation_apply]
  rcases (LinearEquiv.isUnit_det' f).ne_zero.lt_or_gt with hneg | hpos
  · rw [hmap, (ω.map_eq_neg_iff_det_neg f (by simp)).2 hneg,
      Orientation.localHomologyIso_neg_hom] at key
    -- `f_* ω = -ω`, whose isomorphism with `ℤ` is the negative of that of `ω`
    have h : i (f.orientationModuleEquiv x) = i (-x) := by
      rw [map_neg, CategoryTheory.Iso.toLinearEquiv_apply, CategoryTheory.Iso.toLinearEquiv_apply]
      exact neg_eq_iff_eq_neg.1 key
    rw [sign_neg hneg, i.injective h]
    simp
  · rw [hmap, (ω.map_eq_iff_det_pos f (by simp)).2 hpos] at key
    have h : i (f.orientationModuleEquiv x) = i x := by
      rw [CategoryTheory.Iso.toLinearEquiv_apply, CategoryTheory.Iso.toLinearEquiv_apply]
      exact key
    rw [sign_pos hpos, i.injective h]
    simp

end LinearEquiv

end
