/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.Rotation
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Integration.RiemannSphere
public import SymplecticGeometry.Geometry.Manifold.GroupAction.Circle
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.MomentMap.FubiniStudy
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.Circle
import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Manifold
import TauCeti.Geometry.Manifold.Instances.OnePoint.Rotation
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter

/-!
# The moment map of the rotations of the Riemann sphere

The circle acts on the Riemann sphere `OnePoint ℂ` by the rotations `u • z = u * z`
(Tau Ceti's `OnePoint.instMulAction`). This file shows that the action preserves Tau Ceti's
Fubini–Study form
`ω_FS = OnePoint.fubiniStudyForm`, of total area one, and gives a moment map of it, in the form
that Weinstein's construction `SymplecticGeometry.associatedForm`
(`Geometry/Symplectic/Fibration/Associated.lean`) takes as data on the fibre.

* The rotation by `u` is the Möbius transformation of `diag(u, 1)`, a unitary matrix, so it
  preserves `ω_FS` by Tau Ceti's
  `OnePoint.mpullback_smul_fubiniStudyForm_eq_self_iff_exists_star_mul_self_eq_scalar`.
* The flow of the period-one generator `ξ₁ = circlePeriodOneGenerator` is
  `(t, z) ↦ e^{2πit} z`, so its fundamental vector field is `2π R`, where `R = i z ∂_z` is
  Tau Ceti's infinitesimal rotation `OnePoint.rotationVectorField`.
* Tau Ceti's `OnePoint.isHamiltonianVectorField_rotationVectorField` says that `R` is the
  Hamiltonian vector field of the height `h = |z|² / (1 + |z|²)` (`OnePoint.fubiniStudyHeight`)
  for `-2π ω_FS`. Hence `ω_FS (X_{ξ₁}, ·) = -(-2π ω_FS) (R, ·) = -dh`, and the map
  `μ = h · ξ₁*`, where `ξ₁*` is the coordinate along `ξ₁`
  (`SymplecticGeometry.circlePeriodOneCoord`), has `-μ` as a moment map for `ω_FS` in Tau Ceti's
  sense, the sign convention of `associatedForm`
  (`TauCeti.SmoothTwoForm.isMomentMap_smul_circlePeriodOneCoord_iff`). Since the circle is
  commutative, `-μ` is coadjoint-equivariant
  (`TauCeti.SmoothTwoForm.IsMomentMap.isEquivariantMomentMap_circle`).

The moment map vanishes at the fixed point `0` and is `ξ₁*` at the fixed point `∞`.

The height has mean `1 / 2` for `ω_FS`: `∫ h ω_FS = 1 / 2`, half of the total area. In the affine
coordinate this is the planar integral of `h ρ`, where `ρ = 1 / (π (1 + |z|²)²)` is the
Fubini–Study density (`OnePoint.integralTopForm_smul_fubiniStudyForm`), and in polar coordinates
it is `2π ∫₀^∞ r³ / (π (1 + r²)³) dr = 1 / 2`. The planar computation follows the proof of Tau
Ceti's `OnePoint.integral_fubiniStudyDensity`, with the height as an extra factor.

At a point `z` of the affine chart, the orbit `t ↦ exp (t ξ₁) • z` is the curve
`t ↦ e^{2πit} z` of `ℂ`, mapped into the sphere, whose velocity at time zero is `2πi z`. By Tau
Ceti's `TauCeti.mfderiv_fundamentalVectorField_eq_of_hasMFDerivAt`, applied to the identity of the
sphere, that velocity is the fundamental vector field of `ξ₁` at `z`, and `2πi z = 2π (i z)`.

## Main definitions

* `OnePoint.circleMomentMap`: the map `z ↦ h(z) · ξ₁*` to the dual of the Lie algebra of the
  circle.

## Main results

* `OnePoint.mpullback_circle_smul_fubiniStudyForm`: the rotations preserve `ω_FS`.
* `OnePoint.fundamentalVectorField_circlePeriodOneGenerator`,
  `OnePoint.fundamentalVectorField_circle`: the fundamental vector field of `ξ₁` is `2π R`, and
  that of `ξ` is `2π ξ₁*(ξ) R`.
* `OnePoint.isHamiltonianVectorField_two_pi_smul_rotationVectorField`: `2π R` is the
  Hamiltonian vector field of minus the height for `ω_FS`.
* `OnePoint.circleMomentMap_zero`, `OnePoint.circleMomentMap_infty`: the moment map is `0` at `0`
  and `ξ₁*` at `∞`.
* `OnePoint.isMomentMap_neg_circleMomentMap`,
  `OnePoint.isEquivariantMomentMap_neg_circleMomentMap`: `-μ` is a moment map of the rotations for
  `ω_FS`, and is coadjoint-equivariant.
* `OnePoint.integral_fubiniStudyHeight_mul_fubiniStudyDensity`,
  `OnePoint.integralTopForm_fubiniStudyHeight_smul_fubiniStudyForm`: the height integrates to
  `1 / 2` against the Fubini–Study density over `ℂ`, and against `ω_FS` over the sphere with its
  complex orientation.
* `OnePoint.integralTopForm_circleMomentMap_smul_fubiniStudyForm`: hence the pairing of the
  moment map with `TauCeti.circleGroupLieAlgebraGenerator` integrates to `(4π)⁻¹` against `ω_FS`.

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
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_circleToGL, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two,
      Circle.conj_coe_mul_self]

/-! ### The fundamental vector field -/

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- **The fundamental vector field of the rotations**: for the period-one generator
`ξ₁ = circlePeriodOneGenerator`, it is `2π` times Tau Ceti's infinitesimal rotation
`R = i z ∂_z`, since the flow of `ξ₁` is `(t, z) ↦ e^{2πit} z`. -/
theorem fundamentalVectorField_circlePeriodOneGenerator (x : OnePoint ℂ) :
    fundamentalVectorField 𝓘(ℝ, ℂ) circlePeriodOneGenerator x =
      (2 * π) • rotationVectorField x := by
  induction x using OnePoint.rec with
  | infty =>
    rw [rotationVectorField_infty, smul_zero]
    exact fundamentalVectorField_eq_zero_of_forall_smul_eq circle_smul_infty _
  | coe z =>
    -- The orbit `t ↦ exp (t ξ₁) • z` is the curve `t ↦ e^{2πit} z` of `ℂ`, mapped into the
    -- sphere, so the fundamental vector field at `z` is that curve's velocity at time zero.
    have horbit : (fun t : ℝ ↦ id (mulInvariantExp (I := 𝓡 1) (G := Circle)
        (t • circlePeriodOneGenerator) • (z : OnePoint ℂ))) =
        ((↑) : ℂ → OnePoint ℂ) ∘
          fun t : ℝ ↦ Complex.exp ((t : ℂ) * ((2 * π) * Complex.I)) * z := by
      funext t
      rw [id, Function.comp_apply, mulInvariantExp_smul_circlePeriodOneGenerator,
        circle_smul_coe, Circle.coe_exp]
      congr 3
      push_cast
      ring
    have hf : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * ((2 * π) * Complex.I)) * z)
        ((2 * π) * Complex.I * z : ℂ) 0 := by
      simpa [mul_comm] using
        (Complex.hasDerivAt_exp_mul_ofReal ((2 * π) * Complex.I) 0).mul_const z
    have hv : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (fun t : ℝ ↦ id (mulInvariantExp (I := 𝓡 1)
        (G := Circle) (t • circlePeriodOneGenerator) • (z : OnePoint ℂ))) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((2 * π) * Complex.I * z : ℂ)) := by
      -- The derivative, read as a map `ℝ →L[ℝ] ℂ` into the model of the tangent spaces.
      have hd : (ContinuousLinearMap.id ℝ ℂ).comp
          (ContinuousLinearMap.toSpanSingleton ℝ ((2 * π) * Complex.I * z : ℂ)) =
          (1 : ℝ →L[ℝ] ℝ).smulRight ((2 * π) * Complex.I * z : ℂ) := by
        rw [ContinuousLinearMap.id_comp, ContinuousLinearMap.smulRight_one_eq_toSpanSingleton]
      rw [horbit]
      exact ((hasMFDerivAt_coe _).comp (0 : ℝ) hf.hasFDerivAt.hasMFDerivAt).congr_mfderiv hd
    have h := mfderiv_fundamentalVectorField_eq_of_hasMFDerivAt (I' := 𝓘(ℝ, ℂ))
      mdifferentiableAt_id hv
    rw [mfderiv_id, ContinuousLinearMap.id_apply] at h
    refine h.trans ?_
    rw [rotationVectorField_coe]
    -- The tangent space at `z` is `ℂ`; the identity is one of complex numbers.
    have h : ((2 * π) * Complex.I * z : ℂ) = (((2 * π) : ℝ) • (Complex.I * z) : ℂ) := by
      rw [← Complex.coe_smul]
      push_cast
      ring
    exact h

/-- The fundamental vector field of `ξ` for the rotations is `2π ξ₁*(ξ) R`, where `ξ₁*` is the
coordinate along `circlePeriodOneGenerator` and `R` is the infinitesimal rotation. -/
theorem fundamentalVectorField_circle (ξ : GroupLieAlgebra (𝓡 1) Circle) (x : OnePoint ℂ) :
    fundamentalVectorField 𝓘(ℝ, ℂ) ξ x =
      ((2 * π) * circlePeriodOneCoord ξ) • rotationVectorField x := by
  rw [fundamentalVectorField_eq_circlePeriodOneCoord_smul, Pi.smul_apply,
    fundamentalVectorField_circlePeriodOneGenerator, smul_smul, mul_comm]

/-! ### The moment map -/

/-- **The rotation field is Hamiltonian for the Fubini–Study form**: `2π R`, where `R = i z ∂_z`
is the infinitesimal rotation, is the Hamiltonian vector field of minus the height
`h = |z|² / (1 + |z|²)` for `ω_FS`, with the convention `ι_{X_f} σ = df`. This is Tau Ceti's
`OnePoint.isHamiltonianVectorField_rotationVectorField`, for `-2π ω_FS`, with the factor `-2π`
moved to the vector field by `TauCeti.SmoothTwoForm.isHamiltonianVectorField_smul_iff` and the
sign moved to the function. -/
theorem isHamiltonianVectorField_two_pi_smul_rotationVectorField :
    fubiniStudyForm.IsHamiltonianVectorField (-fubiniStudyHeight)
      ((2 * π) • rotationVectorField) := by
  have h := SmoothTwoForm.isHamiltonianVectorField_iff.1
    (SmoothTwoForm.isHamiltonianVectorField_smul_iff.1 isHamiltonianVectorField_rotationVectorField)
  refine SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ ?_
  have hx := h x v
  rw [Pi.smul_apply, SmoothBundleForm.eval₂_smul_left] at hx ⊢
  simp [mvfderiv_neg, ← hx]

/-- The **moment map of the rotations** of the Riemann sphere: `z ↦ h(z) · ξ₁*`, where `h` is
Tau Ceti's height `|z|² / (1 + |z|²)` (`OnePoint.fubiniStudyHeight`) and `ξ₁*` is the coordinate
along the period-one generator of the Lie algebra of `Circle`. Tau Ceti's height is a moment map
of the infinitesimal rotation for `-2π ω_FS`, and the fundamental vector field of `ξ₁` is `2π`
times that rotation. Its negative is a moment map for the Fubini–Study form
(`isMomentMap_neg_circleMomentMap`), the sign convention of
`SymplecticGeometry.associatedForm`. -/
def circleMomentMap (x : OnePoint ℂ) : Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  fubiniStudyHeight x • circlePeriodOneCoord

theorem circleMomentMap_def (x : OnePoint ℂ) :
    circleMomentMap x = fubiniStudyHeight x • circlePeriodOneCoord :=
  (rfl)

theorem circleMomentMap_apply (x : OnePoint ℂ) (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    circleMomentMap x ξ = fubiniStudyHeight x * circlePeriodOneCoord ξ := by
  rw [circleMomentMap_def, LinearMap.smul_apply, smul_eq_mul]

/-- The moment map pairs with the period-one generator to the height. -/
@[simp]
theorem circleMomentMap_apply_circlePeriodOneGenerator (x : OnePoint ℂ) :
    circleMomentMap x circlePeriodOneGenerator = fubiniStudyHeight x := by
  rw [circleMomentMap_apply, circlePeriodOneCoord_circlePeriodOneGenerator, mul_one]

/-- The moment map pairs with `TauCeti.circleGroupLieAlgebraGenerator` to `h / (2π)`. -/
@[simp]
theorem circleMomentMap_apply_circleGroupLieAlgebraGenerator (x : OnePoint ℂ) :
    circleMomentMap x circleGroupLieAlgebraGenerator = fubiniStudyHeight x / (2 * π) := by
  rw [circleMomentMap_apply, circlePeriodOneCoord_circleGroupLieAlgebraGenerator, div_eq_mul_inv]

/-- The moment map vanishes at the fixed point `0`, where the height is `0`. -/
@[simp]
theorem circleMomentMap_zero : circleMomentMap ((0 : ℂ) : OnePoint ℂ) = 0 := by
  rw [circleMomentMap_def, fubiniStudyHeight_coe, norm_zero]
  simp

/-- The moment map is `ξ₁*` at the fixed point `∞`, where the height is `1`. -/
@[simp]
theorem circleMomentMap_infty : circleMomentMap ∞ = circlePeriodOneCoord := by
  rw [circleMomentMap_def, fubiniStudyHeight_infty, one_smul]

/-- **The moment map of the rotations**: `-μ` is a moment map, in Tau Ceti's sense, of the
rotations of the Riemann sphere for the Fubini–Study form, that is,
`ω_FS (X_ξ, ·) = -d ⟨μ, ξ⟩`. -/
theorem isMomentMap_neg_circleMomentMap :
    fubiniStudyForm.IsMomentMap
      (InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, ℂ) (OnePoint ℂ))
      fun x ↦ -circleMomentMap x := by
  have hneg : (fun x ↦ -circleMomentMap x) =
      fun x ↦ (-fubiniStudyHeight) x • circlePeriodOneCoord := by
    funext x
    ext ξ
    simp [circleMomentMap_apply]
  rw [hneg, SmoothTwoForm.isMomentMap_smul_circlePeriodOneCoord_iff,
    funext fundamentalVectorField_circlePeriodOneGenerator]
  exact ⟨isHamiltonianVectorField_two_pi_smul_rotationVectorField,
    contMDiff_fubiniStudyHeight.neg⟩

/-- **The moment map of the rotations is equivariant**: `-μ` is a coadjoint-equivariant moment
map of the rotations of the Riemann sphere for the Fubini–Study form. With
`mpullback_circle_smul_fubiniStudyForm`, this is the data on the fibre that
`SymplecticGeometry.associatedForm` takes. -/
theorem isEquivariantMomentMap_neg_circleMomentMap :
    fubiniStudyForm.IsEquivariantMomentMap fun x ↦ -circleMomentMap x :=
  isMomentMap_neg_circleMomentMap.isEquivariantMomentMap_circle

/-! ### The mean of the height -/

/-- The radial integral behind the mean of the height: against `r dr`, the profile
`r² / (1 + r²) · 1 / (π (1 + r²)²)` integrates to `1 / (4π)`, through the primitive
`r ↦ (1 / (2 (1 + r²)²) - 1 / (1 + r²)) / (2π)`. -/
private theorem integral_Ioi_mul_height_mul_density :
    ∫ r in Set.Ioi (0 : ℝ), r * (r ^ 2 / (1 + r ^ 2) * (π * (1 + r ^ 2) ^ 2)⁻¹) =
      (4 * π)⁻¹ := by
  have hderiv (r : ℝ) : HasDerivAt
      (fun r : ℝ ↦ (((1 + r ^ 2) ^ 2)⁻¹ / 2 - (1 + r ^ 2)⁻¹) / (2 * π))
      (r * (r ^ 2 / (1 + r ^ 2) * (π * (1 + r ^ 2) ^ 2)⁻¹)) r := by
    have hg : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).const_add 1
    have hpos : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have h := ((((hg.pow 2).inv (pow_pos hpos 2).ne').div_const 2).sub
      (hg.inv hpos.ne')).div_const (2 * π)
    convert h using 1
    simp only [Pi.pow_apply]
    norm_num
    field_simp
    ring
  have hlim : Filter.Tendsto
      (fun r : ℝ ↦ (((1 + r ^ 2) ^ 2)⁻¹ / 2 - (1 + r ^ 2)⁻¹) / (2 * π)) Filter.atTop
      (nhds 0) := by
    have h : Filter.Tendsto (fun r : ℝ ↦ 1 + r ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 (Filter.tendsto_pow_atTop two_ne_zero)
    have h4 := (Filter.tendsto_pow_atTop two_ne_zero).comp h
    have h2 := ((h4.inv_tendsto_atTop.div_const 2).sub h.inv_tendsto_atTop).div_const (2 * π)
    simpa using h2
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' (fun r _ ↦ hderiv r)
    (fun r hr ↦ by have : 0 < r := hr; positivity) hlim]
  field_simp
  norm_num

/-- **The mean of the height in the affine coordinate**: the height `|z|² / (1 + |z|²)` integrates
to `1 / 2` against the Fubini–Study density `1 / (π (1 + |z|²)²)` over `ℂ`. -/
theorem integral_fubiniStudyHeight_mul_fubiniStudyDensity :
    ∫ z : ℂ, fubiniStudyHeight z * fubiniStudyDensity z = 1 / 2 := by
  simp only [fubiniStudyHeight_coe, fubiniStudyDensity_def]
  rw [TauCeti.integral_fun_norm_complex
    fun r ↦ r ^ 2 / (1 + r ^ 2) * (π * (1 + r ^ 2) ^ 2)⁻¹]
  simp only [smul_eq_mul, integral_Ioi_mul_height_mul_density]
  field_simp
  norm_num

/-- **The mean of the height is one half**: over the Riemann sphere with its complex orientation,
the height `h = |z|² / (1 + |z|²)` integrates to `1 / 2` against the Fubini–Study form `ω_FS`,
which has total integral one (`OnePoint.integralTopForm_fubiniStudyForm`). -/
theorem integralTopForm_fubiniStudyHeight_smul_fubiniStudyForm :
    integralTopForm (complexCurveOrientation ℂ (OnePoint ℂ))
      (fun x ↦ fubiniStudyHeight x • fubiniStudyForm.val x) = 1 / 2 :=
  (integralTopForm_smul_fubiniStudyForm (contMDiff_fubiniStudyHeight (n := 0)).continuous).trans
    integral_fubiniStudyHeight_mul_fubiniStudyDensity

/-- **The mean of the moment map**: over the Riemann sphere with its complex orientation, the
pairing `μ(·)(ξ₀) = h / (2π)` of the moment map with `TauCeti.circleGroupLieAlgebraGenerator`
integrates to `(4π)⁻¹` against the Fubini–Study form. -/
theorem integralTopForm_circleMomentMap_smul_fubiniStudyForm :
    integralTopForm (complexCurveOrientation ℂ (OnePoint ℂ))
      (fun x ↦ circleMomentMap x circleGroupLieAlgebraGenerator • fubiniStudyForm.val x) =
          (4 * π)⁻¹ := by
  have h : (fun x ↦ circleMomentMap x circleGroupLieAlgebraGenerator • fubiniStudyForm.val x) =
      ((2 * π)⁻¹) • fun x ↦ fubiniStudyHeight x • fubiniStudyForm.val x := by
    ext1 x
    rw [circleMomentMap_apply_circleGroupLieAlgebraGenerator, Pi.smul_apply, smul_smul]
    congr 1
    ring
  rw [h, integralTopForm_smul, integralTopForm_fubiniStudyHeight_smul_fubiniStudyForm]
  field_simp
  ring

end OnePoint

end
