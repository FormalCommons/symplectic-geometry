/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.MomentMap.Circle
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The area form and the moment map of the model fibre of weight `k`

The model fibre `SymplecticGeometry.PowerModel k` is `ℂ`, on which the circle acts by
`g • z = g ^ k * z`. This file gives it its area form and the moment map of this action, in the
form that Weinstein's construction `SymplecticGeometry.associatedForm`
(`Geometry/Symplectic/Fibration/Associated.lean`) takes for the bundle
`SymplecticGeometry.PowerBundle P k`.

* The area form `σ = dx ∧ dy` is the constant two-form `(u, v) ↦ Im (conj u * v)`, Tau Ceti's
  `TauCeti.imInnerSymplecticForm` as a constant form (`TauCeti.SymplecticForm.constSmooth`). It is
  symplectic, and invariant under the action, since `g ^ k` has modulus one.
* The flow of the period-one generator `ξ₁ = circlePeriodOneGenerator` is
  `(t, z) ↦ exp (2πi k t) z`, so its fundamental vector field is `z ↦ 2πi k z`. This is read off
  from Tau Ceti's `TauCeti.isMIntegralCurve_mulInvariantExp_smul_smul` at time zero.
* The moment map is `μ z = π k ‖z‖² · ξ₁*`, where `ξ₁*` is the coordinate along `ξ₁`
  (`SymplecticGeometry.circlePeriodOneCoord`). In the sign convention of `associatedForm`, `-μ` is
  a moment map in Tau Ceti's sense: `σ (X_ξ, ·) = -d ⟨μ, ξ⟩`. It is then coadjoint-equivariant by
  `TauCeti.SmoothTwoForm.IsMomentMap.isEquivariantMomentMap_circle`, since `Circle` is abelian.

With this sign, Weinstein's form `σ + d ⟨μ, A⟩` is `σ + d ((k r² / 2) α)` for a connection form `A`
whose coordinate along `circleLieGenerator` is `α` (the coordinate along `ξ₁ = 2π • ξ₀` is
`α / (2π)`), as in McDuff and Salamon's form (6.3.1).

## Main definitions

* `SymplecticGeometry.PowerModel.areaForm k`: the area form of `PowerModel k`.
* `SymplecticGeometry.PowerModel.momentMap k`: the map `z ↦ π k ‖z‖² · ξ₁*`.

## Main results

* `SymplecticGeometry.PowerModel.areaForm_apply`: `σ_z(u, v) = Im (conj u * v)`.
* `SymplecticGeometry.PowerModel.isSymplectic_areaForm`: the area form is closed and
  nondegenerate.
* `SymplecticGeometry.PowerModel.mpullback_smul_areaForm`: the area form is invariant under the
  action of weight `k`.
* `SymplecticGeometry.PowerModel.fundamentalVectorField_circlePeriodOneGenerator`: the fundamental
  vector field of `ξ₁` at `z` is `2πi k z`.
* `SymplecticGeometry.PowerModel.isMomentMap_neg_momentMap`,
  `SymplecticGeometry.PowerModel.isEquivariantMomentMap_neg_momentMap`: `-μ` is a moment map of
  the action for the area form, and is coadjoint-equivariant.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §5.1
  (the moment map `π ‖z‖²` of the circle action on `ℂ`) and §6.3 (the form (6.3.1)).
-/

public section

noncomputable section

open Manifold TauCeti Real Complex
open scoped Manifold ContDiff InnerProductSpace

namespace SymplecticGeometry

namespace PowerModel

variable (k : ℤ)

/-- The **area form** `dx ∧ dy` of the model fibre of weight `k`: the constant two-form
`(u, v) ↦ Im (conj u * v)`. -/
def areaForm : SmoothTwoForm 𝓘(ℝ, PowerModel k) (PowerModel k) :=
  (imInnerSymplecticForm (PowerModel k)).constSmooth

theorem areaForm_def : areaForm k = (imInnerSymplecticForm (PowerModel k)).constSmooth :=
  (rfl)

variable {k}

/-- The area form of the model fibre of weight `k` is `(u, v) ↦ Im (conj u * v)`. -/
theorem areaForm_apply (z : PowerModel k) (u v : TangentSpace 𝓘(ℝ, PowerModel k) z) :
    (areaForm k).eval₂ z u v =
      (starRingEnd ℂ (toComplex (NormedSpace.fromTangentSpace z u)) *
        toComplex (NormedSpace.fromTangentSpace z v)).im := by
  rw [areaForm_def, SymplecticForm.fromTangentSpace_constSmooth_apply,
    imInnerSymplecticForm_apply]
  -- The Hermitian product of the model fibre is that of `ℂ`, through `toComplex`.
  rw [← toComplex.inner_map_map, RCLike.inner_apply']

variable (k) in
/-- The area form of the model fibre is symplectic: closed and nondegenerate. -/
theorem isSymplectic_areaForm : (areaForm k).IsSymplectic :=
  SymplecticForm.isSymplectic_constSmooth _

variable (k) in
/-- **The area form is invariant under the action of weight `k`**: its pull-back along
`v ↦ g • v` is itself, for every `g` in the circle. -/
theorem mpullback_smul_areaForm (g : Circle) :
    SmoothForm.mpullback (fun v : PowerModel k ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) (areaForm k) = areaForm k := by
  -- The action of `g` is the linear map of multiplication by `g ^ k`, which has modulus one and so
  -- preserves `Im ⟪u, v⟫`.
  have he : SymplecticForm.IsSymplectomorphism (imInnerSymplecticForm (PowerModel k))
      (imInnerSymplecticForm (PowerModel k))
      (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) g).toLinearEquiv :=
    SymplecticForm.isSymplectomorphism_iff.2 fun u v ↦ by
      have hg : starRingEnd ℂ ((g : ℂ) ^ k) * (g : ℂ) ^ k = 1 := by
        rw [Complex.conj_mul', norm_zpow, Circle.norm_coe, one_zpow, Complex.ofReal_one,
          one_pow]
      rw [ContinuousLinearEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.smulLeft_apply_apply,
        ContinuousLinearEquiv.smulLeft_apply_apply, imInnerSymplecticForm_apply,
        imInnerSymplecticForm_apply, smul_def, smul_def, inner_smul_left, inner_smul_right,
        ← mul_assoc, hg, one_mul]
  have hfun : (fun v : PowerModel k ↦ g • v) =
      ⇑(ContinuousLinearEquiv.smulLeft (R₁ := ℝ) g).toDiffeomorph := funext fun v ↦ by
    rw [ContinuousLinearEquiv.coe_toDiffeomorph, ContinuousLinearEquiv.smulLeft_apply_apply]
  rw [areaForm_def]
  convert he.mpullback_constSmooth using 2
  simp only [hfun]

/-! ### The fundamental vector field -/

attribute [local instance] finrank_real_complex_fact' LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The orbit of `z` under the one-parameter subgroup of `circlePeriodOneGenerator` is
`t ↦ exp (2πi k t) z`. -/
private theorem mulInvariantExp_smul_circlePeriodOneGenerator_smul (z : PowerModel k) (t : ℝ) :
    mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circlePeriodOneGenerator) • z =
      Complex.exp ((t : ℂ) * (2 * π * k * I)) • z := by
  rw [mulInvariantExp_smul_circlePeriodOneGenerator, smul_def, Circle.coe_exp,
    ← Complex.exp_intCast_mul]
  congr 2
  push_cast
  ring

variable (k) in
/-- **The fundamental vector field of the action of weight `k`**: for the period-one generator
`ξ₁ = circlePeriodOneGenerator`, its value at `z` is `2πi k z`. -/
theorem fundamentalVectorField_circlePeriodOneGenerator (z : PowerModel k) :
    NormedSpace.fromTangentSpace z
        (fundamentalVectorField 𝓘(ℝ, PowerModel k) circlePeriodOneGenerator z) =
      (2 * π * k * I : ℂ) • z := by
  -- The orbit `t ↦ exp (t ξ₁) • z` is an integral curve of the fundamental vector field; compare
  -- its velocity at time zero with that of `t ↦ exp (2πi k t) z`.
  have hγ := isMIntegralCurve_mulInvariantExp_smul_smul (I' := 𝓘(ℝ, PowerModel k))
    circlePeriodOneGenerator z 0
  have h1 : HasDerivAt (fun t : ℝ ↦ mulInvariantExp (I := 𝓡 1) (G := Circle)
      (t • circlePeriodOneGenerator) • z)
      (fundamentalVectorField 𝓘(ℝ, PowerModel k) circlePeriodOneGenerator
        (mulInvariantExp (I := 𝓡 1) (G := Circle) ((0 : ℝ) • circlePeriodOneGenerator) • z) :
          PowerModel k) 0 :=
    hasDerivAt_iff_hasFDerivAt.2 (hasMFDerivAt_iff_hasFDerivAt.1 hγ)
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * (2 * π * k * I)) • z)
      ((2 * π * k * I : ℂ) • z) 0 := by
    have he : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * (2 * π * k * I)))
        (2 * π * k * I) ((0 : ℝ) : ℂ) := by
      simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const (2 * π * k * I)).cexp
    exact he.comp_ofReal.smul_const z
  simp only [mulInvariantExp_smul_circlePeriodOneGenerator_smul] at h1
  have h3 := h1.unique h2
  rw [zero_smul, mulInvariantExp_zero, one_smul] at h3
  rw [NormedSpace.fromTangentSpace_apply]
  exact h3

/-! ### The moment map -/

variable (k) in
/-- The **moment map of the action of weight `k`** on the model fibre: `z ↦ π k ‖z‖² · ξ₁*`, where
`ξ₁*` is the coordinate along the period-one generator `ξ₁` of the Lie algebra of `Circle`. Its
negative is a moment map for the area form (`isMomentMap_neg_momentMap`), the sign convention of
`SymplecticGeometry.associatedForm`. -/
def momentMap (z : PowerModel k) : Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  (π * k * ‖z‖ ^ 2) • circlePeriodOneCoord

theorem momentMap_def (z : PowerModel k) :
    momentMap k z = (π * k * ‖z‖ ^ 2) • circlePeriodOneCoord :=
  (rfl)

theorem momentMap_apply (z : PowerModel k) (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    momentMap k z ξ = π * k * ‖z‖ ^ 2 * circlePeriodOneCoord ξ := by
  rw [momentMap_def, LinearMap.smul_apply, smul_eq_mul]

/-- The moment map pairs with the period-one generator to `π k ‖z‖²`. -/
@[simp]
theorem momentMap_apply_circlePeriodOneGenerator (z : PowerModel k) :
    momentMap k z circlePeriodOneGenerator = π * k * ‖z‖ ^ 2 := by
  rw [momentMap_apply, circlePeriodOneCoord_circlePeriodOneGenerator, mul_one]

variable (k) in
/-- The moment map vanishes at the origin. -/
@[simp]
theorem momentMap_zero : momentMap k 0 = 0 := by
  rw [momentMap_def, norm_zero, zero_pow two_ne_zero, mul_zero, zero_smul]

variable (k) in
/-- **The moment map of the action of weight `k`**: `-μ` is a moment map, in Tau Ceti's sense, of
the action of weight `k` for the area form, that is, `σ (X_ξ, ·) = -d ⟨μ, ξ⟩`. -/
theorem isMomentMap_neg_momentMap :
    (areaForm k).IsMomentMap
      (InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, PowerModel k) (PowerModel k))
      fun z ↦ -momentMap k z := by
  have hf (ξ : GroupLieAlgebra (𝓡 1) Circle) :
      (fun z : PowerModel k ↦ (-momentMap k z) ξ) =
        fun z ↦ -(π * k * circlePeriodOneCoord ξ) * ‖z‖ ^ 2 := by
    ext z
    rw [LinearMap.neg_apply, momentMap_apply]
    ring
  refine ⟨fun ξ ↦ ?_, fun ξ ↦ SmoothTwoForm.isHamiltonianVectorField_iff.2 fun x v ↦ ?_⟩
  · rw [hf]
    exact (contDiff_const.mul (contDiff_norm_sq ℝ)).contMDiff
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one finrank_groupLieAlgebra_circle
    circlePeriodOneGenerator_ne_zero ξ
  obtain ⟨w, rfl⟩ : ∃ w : PowerModel k, (NormedSpace.fromTangentSpace x).symm w = v :=
    ⟨_, (NormedSpace.fromTangentSpace x).symm_apply_apply v⟩
  have hd : HasFDerivAt (fun z : PowerModel k ↦
      -(π * k * circlePeriodOneCoord (c • circlePeriodOneGenerator)) * ‖z‖ ^ 2)
      ((-(π * k * circlePeriodOneCoord (c • circlePeriodOneGenerator))) •
        (2 • innerSL ℝ x)) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul _
  rw [TauCeti.mvfderiv_eq_fderiv_apply, hf, hd.fderiv, map_smul,
    InfinitesimalAction.fundamental_apply, Pi.smul_apply, areaForm_apply, map_smul,
    fundamentalVectorField_circlePeriodOneGenerator, ← algebraMap_smul ℂ c, toComplex.map_smul,
    toComplex.map_smul, circlePeriodOneCoord.map_smul,
    circlePeriodOneCoord_circlePeriodOneGenerator, ContinuousLinearEquiv.apply_symm_apply,
    NormedSpace.fromTangentSpace_symm_apply]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [nsmul_eq_mul, Nat.cast_ofNat, real_inner_eq_re_inner]
  simp only [Complex.coe_algebraMap, ← toComplex.inner_map_map, RCLike.inner_apply', map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  simp only [Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im,
    Complex.re_ofNat, Complex.im_ofNat,
    Complex.intCast_re, Complex.intCast_im]
  ring

variable (k) in
/-- **The moment map of the action of weight `k` is equivariant**: `-μ` is a coadjoint-equivariant
moment map of the action of weight `k` for the area form. This is the hypothesis on the moment
map of `SymplecticGeometry.associatedForm`. -/
theorem isEquivariantMomentMap_neg_momentMap :
    (areaForm k).IsEquivariantMomentMap fun z ↦ -momentMap k z :=
  (isMomentMap_neg_momentMap k).isEquivariantMomentMap_circle

end PowerModel

end SymplecticGeometry

end
