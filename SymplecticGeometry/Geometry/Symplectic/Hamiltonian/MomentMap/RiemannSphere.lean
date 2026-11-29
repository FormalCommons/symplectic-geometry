/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Rotation
public import SymplecticGeometry.Geometry.Manifold.GroupAction.Circle
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.FubiniStudy
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.Circle
import TauCeti.Geometry.Manifold.Instances.OnePoint.Rotation
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic

/-!
# The moment map of the rotations of the Riemann sphere

The circle acts on the Riemann sphere `OnePoint ℂ` by the rotations `u • z = u⁻¹ * z`
(`OnePoint.circleAction`). This file shows that the action preserves Tau Ceti's Fubini–Study form
`ω_FS = OnePoint.fubiniStudyForm`, of total area one, and gives a moment map of it, in the form
that Weinstein's construction `SymplecticGeometry.associatedForm`
(`Geometry/Symplectic/Fibration/Associated.lean`) takes as data on the fibre.

* The rotation by `u` is the Möbius transformation of `diag(u⁻¹, 1)`, a unitary matrix, so it
  preserves `ω_FS` by Tau Ceti's
  `OnePoint.mpullback_smul_fubiniStudyForm_eq_self_iff_exists_star_mul_self_eq_scalar`.
* The flow of the period-one generator `ξ₁ = circlePeriodOneGenerator` is
  `(t, z) ↦ e^{-2πit} z`, so its fundamental vector field is `-2π R`, where `R = i z ∂_z` is
  Tau Ceti's infinitesimal rotation `OnePoint.rotationVectorField`. The sign comes from the
  inverse in `u⁻¹ * z`.
* Tau Ceti's `OnePoint.isHamiltonianVectorField_rotationVectorField` says that `R` is the
  Hamiltonian vector field of the height `h = |z|² / (1 + |z|²)` (`OnePoint.fubiniStudyHeight`)
  for `-2π ω_FS`. Hence `ω_FS (X_{ξ₁}, ·) = (-2π ω_FS) (R, ·) = dh`, and the map
  `μ = -h · ξ₁*`, where `ξ₁*` is the coordinate along `ξ₁`
  (`SymplecticGeometry.circlePeriodOneCoord`), has `-μ` as a moment map for `ω_FS` in Tau Ceti's
  sense, the sign convention of `associatedForm`. Since the circle is commutative, `-μ` is
  coadjoint-equivariant
  (`TauCeti.SmoothTwoForm.IsMomentMap.isEquivariantMomentMap_circle`).

The moment map vanishes at the fixed point `0` and is `-ξ₁*` at the fixed point `∞`.

The computation of the fundamental vector field follows that of the library's
`SymplecticGeometry.PowerModel.fundamentalVectorField_circlePeriodOneGenerator`, for the action of
weight `k` on `ℂ`, read in the affine chart of the sphere.

## Main definitions

* `OnePoint.circleMomentMap`: the map `z ↦ -h(z) · ξ₁*` to the dual of the Lie algebra of the
  circle.

## Main results

* `OnePoint.mpullback_circle_smul_fubiniStudyForm`: the rotations preserve `ω_FS`.
* `OnePoint.fundamentalVectorField_circlePeriodOneGenerator`,
  `OnePoint.fundamentalVectorField_circle`: the fundamental vector field of `ξ₁` is `-2π R`, and
  that of `ξ` is `-2π ξ₁*(ξ) R`.
* `OnePoint.isHamiltonianVectorField_neg_two_pi_smul_rotationVectorField`: `-2π R` is the
  Hamiltonian vector field of the height for `ω_FS`.
* `OnePoint.circleMomentMap_zero`, `OnePoint.circleMomentMap_infty`: the moment map is `0` at `0`
  and `-ξ₁*` at `∞`.
* `OnePoint.isMomentMap_neg_circleMomentMap`,
  `OnePoint.isEquivariantMomentMap_neg_circleMomentMap`: `-μ` is a moment map of the rotations for
  `ω_FS`, and is coadjoint-equivariant.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], Chapter 5
  (Hamiltonian circle actions and their moment maps) and §6.3 (Weinstein's construction).
-/

public section

noncomputable section

open Manifold TauCeti SymplecticGeometry Real
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace OnePoint

/-! ### Invariance of the Fubini–Study form -/

/-- **The rotations preserve the Fubini–Study form**: its pull-back along `z ↦ u • z` is itself,
for every `u` in the circle. -/
theorem mpullback_circle_smul_fubiniStudyForm (u : Circle) :
    SmoothForm.mpullback (fun z : OnePoint ℂ ↦ u • z)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) u) fubiniStudyForm = fubiniStudyForm := by
  simp only [circle_smul_def]
  refine (mpullback_smul_fubiniStudyForm_eq_self_iff_exists_star_mul_self_eq_scalar
    (circleToGL u)).2 ⟨1, ?_⟩
  have hu : (starRingEnd ℂ (u : ℂ))⁻¹ * (u : ℂ)⁻¹ = 1 := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_inv, mul_inv_cancel₀ (Circle.coe_ne_zero u)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_circleToGL, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two, hu]

/-! ### The fundamental vector field -/

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The fundamental vector field of the rotations**: for the period-one generator
`ξ₁ = circlePeriodOneGenerator`, it is `-2π` times Tau Ceti's infinitesimal rotation
`R = i z ∂_z`, since the flow of `ξ₁` is `(t, z) ↦ e^{-2πit} z`. -/
theorem fundamentalVectorField_circlePeriodOneGenerator (x : OnePoint ℂ) :
    fundamentalVectorField 𝓘(ℝ, ℂ) circlePeriodOneGenerator x =
      (-(2 * π)) • rotationVectorField x := by
  induction x using OnePoint.rec with
  | infty =>
    rw [rotationVectorField_infty, smul_zero]
    exact fundamentalVectorField_eq_zero_of_forall_smul_eq circle_smul_infty _
  | coe z =>
    -- The orbit `t ↦ exp (t ξ₁) • z` is an integral curve of the fundamental vector field; compare
    -- its velocity at time zero with that of `t ↦ e^{-2πit} z`, read in the affine chart.
    have hγ : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ ↦ mulInvariantExp (I := 𝓡 1) (G := Circle)
        (t • circlePeriodOneGenerator) • (z : OnePoint ℂ)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (fundamentalVectorField 𝓘(ℝ, ℂ) circlePeriodOneGenerator (z : OnePoint ℂ))) := by
      have h := isMIntegralCurve_mulInvariantExp_smul_smul (I' := 𝓘(ℝ, ℂ))
        circlePeriodOneGenerator (z : OnePoint ℂ) 0
      beta_reduce at h
      generalize hy : mulInvariantExp (I := 𝓡 1) (G := Circle)
        ((0 : ℝ) • circlePeriodOneGenerator) • (z : OnePoint ℂ) = y at h
      rw [zero_smul, mulInvariantExp_zero, one_smul] at hy
      subst hy
      exact h
    have horbit : (fun t : ℝ ↦ mulInvariantExp (I := 𝓡 1) (G := Circle)
        (t • circlePeriodOneGenerator) • (z : OnePoint ℂ)) =
        fun t : ℝ ↦ ((Complex.exp ((t : ℂ) * (-(2 * π) * Complex.I)) * z : ℂ) : OnePoint ℂ) := by
      funext t
      rw [mulInvariantExp_smul_circlePeriodOneGenerator, circle_smul_coe, Circle.coe_exp,
        ← Complex.exp_neg]
      congr 3
      push_cast
      ring
    have hf : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * (-(2 * π) * Complex.I)) * z)
        (-(2 * π) * Complex.I * z : ℂ) 0 := by
      have he : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * (-(2 * π) * Complex.I)))
          (-(2 * π) * Complex.I) ((0 : ℝ) : ℂ) := by
        simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const (-(2 * π) * Complex.I)).cexp
      exact he.comp_ofReal.mul_const z
    have h2 := (hasMFDerivAt_coe _).comp (0 : ℝ) hf.hasFDerivAt.hasMFDerivAt
    rw [horbit] at hγ
    -- Read both derivatives as maps `ℝ →L[ℝ] ℂ`, the model of the tangent spaces.
    have h3 : (1 : ℝ →L[ℝ] ℝ).smulRight
          (fundamentalVectorField 𝓘(ℝ, ℂ) circlePeriodOneGenerator (z : OnePoint ℂ) : ℂ) =
        (ContinuousLinearMap.id ℝ ℂ).comp
          (ContinuousLinearMap.toSpanSingleton ℝ (-(2 * π) * Complex.I * z : ℂ)) :=
      hasMFDerivAt_unique (x := (0 : ℝ)) hγ h2
    rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton] at h3
    refine (ContinuousLinearMap.toSpanSingleton_inj.1 h3).trans ?_
    rw [rotationVectorField_coe]
    -- The tangent space at `z` is `ℂ`; the identity is one of complex numbers.
    have h : (-(2 * π) * Complex.I * z : ℂ) = ((-(2 * π) : ℝ) • (Complex.I * z) : ℂ) := by
      rw [← Complex.coe_smul]
      push_cast
      ring
    exact h

/-- The fundamental vector field of `ξ` for the rotations is `-2π ξ₁*(ξ) R`, where `ξ₁*` is the
coordinate along `circlePeriodOneGenerator` and `R` is the infinitesimal rotation. -/
theorem fundamentalVectorField_circle (ξ : GroupLieAlgebra (𝓡 1) Circle) (x : OnePoint ℂ) :
    fundamentalVectorField 𝓘(ℝ, ℂ) ξ x =
      (-(2 * π) * circlePeriodOneCoord ξ) • rotationVectorField x := by
  conv_lhs => rw [← circlePeriodOneCoord_smul_circlePeriodOneGenerator ξ,
    fundamentalVectorField_smul, Pi.smul_apply, fundamentalVectorField_circlePeriodOneGenerator]
  rw [smul_smul, mul_comm]

/-! ### The moment map -/

/-- **The rotation field is Hamiltonian for the Fubini–Study form**: `-2π R`, where `R = i z ∂_z`
is the infinitesimal rotation, is the Hamiltonian vector field of the height
`h = |z|² / (1 + |z|²)` for `ω_FS`, with the convention `ι_{X_f} σ = df`. This is Tau Ceti's
`OnePoint.isHamiltonianVectorField_rotationVectorField`, for `-2π ω_FS`, with the factor `-2π`
moved to the vector field. -/
theorem isHamiltonianVectorField_neg_two_pi_smul_rotationVectorField :
    fubiniStudyForm.IsHamiltonianVectorField fubiniStudyHeight
      ((-(2 * π)) • rotationVectorField) := by
  refine SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ ?_
  rw [Pi.smul_apply, SmoothBundleForm.eval₂_smul_left, smul_eq_mul, ← smul_eq_mul,
    ← SmoothForm.eval₂_smul]
  exact SmoothTwoForm.isHamiltonianVectorField_iff.1
    isHamiltonianVectorField_rotationVectorField x v

/-- The **moment map of the rotations** of the Riemann sphere: `z ↦ -h(z) · ξ₁*`, where `h` is
Tau Ceti's height `|z|² / (1 + |z|²)` (`OnePoint.fubiniStudyHeight`) and `ξ₁*` is the coordinate
along the period-one generator of the Lie algebra of `Circle`. The constant `-1` comes from Tau
Ceti's height being a moment map of the infinitesimal rotation for `-2π ω_FS`, and from the
fundamental vector field of `ξ₁` being `-2π` times that rotation. Its negative is a moment map for
the Fubini–Study form (`isMomentMap_neg_circleMomentMap`), the sign convention of
`SymplecticGeometry.associatedForm`. -/
def circleMomentMap (x : OnePoint ℂ) : Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  (-fubiniStudyHeight x) • circlePeriodOneCoord

theorem circleMomentMap_def (x : OnePoint ℂ) :
    circleMomentMap x = (-fubiniStudyHeight x) • circlePeriodOneCoord :=
  (rfl)

theorem circleMomentMap_apply (x : OnePoint ℂ) (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    circleMomentMap x ξ = -fubiniStudyHeight x * circlePeriodOneCoord ξ := by
  rw [circleMomentMap_def, LinearMap.smul_apply, smul_eq_mul]

/-- The moment map pairs with the period-one generator to minus the height. -/
@[simp]
theorem circleMomentMap_apply_circlePeriodOneGenerator (x : OnePoint ℂ) :
    circleMomentMap x circlePeriodOneGenerator = -fubiniStudyHeight x := by
  rw [circleMomentMap_apply, circlePeriodOneCoord_circlePeriodOneGenerator, mul_one]

/-- The moment map pairs with `circleLieGenerator` to `-h / (2π)`. -/
@[simp]
theorem circleMomentMap_apply_circleLieGenerator (x : OnePoint ℂ) :
    circleMomentMap x circleLieGenerator = -fubiniStudyHeight x / (2 * π) := by
  rw [circleMomentMap_apply, circlePeriodOneCoord_circleLieGenerator, div_eq_mul_inv]

/-- The moment map vanishes at the fixed point `0`, where the height is `0`. -/
@[simp]
theorem circleMomentMap_zero : circleMomentMap ((0 : ℂ) : OnePoint ℂ) = 0 := by
  rw [circleMomentMap_def, fubiniStudyHeight_coe, norm_zero]
  simp

/-- The moment map is `-ξ₁*` at the fixed point `∞`, where the height is `1`. -/
@[simp]
theorem circleMomentMap_infty : circleMomentMap ∞ = -circlePeriodOneCoord := by
  ext ξ
  rw [circleMomentMap_apply, fubiniStudyHeight_infty, LinearMap.neg_apply, neg_one_mul]

/-- **The moment map of the rotations**: `-μ` is a moment map, in Tau Ceti's sense, of the
rotations of the Riemann sphere for the Fubini–Study form, that is,
`ω_FS (X_ξ, ·) = -d ⟨μ, ξ⟩`. -/
theorem isMomentMap_neg_circleMomentMap :
    fubiniStudyForm.IsMomentMap
      (InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, ℂ) (OnePoint ℂ))
      fun x ↦ -circleMomentMap x := by
  have hneg (ξ : GroupLieAlgebra (𝓡 1) Circle) :
      (fun x ↦ (-circleMomentMap x) ξ) = circlePeriodOneCoord ξ • fubiniStudyHeight := by
    funext x
    rw [LinearMap.neg_apply, circleMomentMap_apply, Pi.smul_apply, smul_eq_mul]
    ring
  refine SmoothTwoForm.isMomentMap_iff.2 fun ξ ↦ ⟨?_, ?_⟩
  · rw [hneg]
    exact contMDiff_fubiniStudyHeight.const_smul _
  · have hX : InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, ℂ) (OnePoint ℂ) ξ =
        circlePeriodOneCoord ξ • ((-(2 * π)) • rotationVectorField) := by
      funext x
      rw [InfinitesimalAction.fundamental_apply, fundamentalVectorField_circle, Pi.smul_apply,
        Pi.smul_apply, smul_smul, mul_comm]
    rw [hneg, hX]
    exact isHamiltonianVectorField_neg_two_pi_smul_rotationVectorField.const_smul _

/-- **The moment map of the rotations is equivariant**: `-μ` is a coadjoint-equivariant moment
map of the rotations of the Riemann sphere for the Fubini–Study form. With
`mpullback_circle_smul_fubiniStudyForm`, this is the data on the fibre that
`SymplecticGeometry.associatedForm` takes. -/
theorem isEquivariantMomentMap_neg_circleMomentMap :
    fubiniStudyForm.IsEquivariantMomentMap fun x ↦ -circleMomentMap x :=
  isMomentMap_neg_circleMomentMap.isEquivariantMomentMap_circle

end OnePoint

end
