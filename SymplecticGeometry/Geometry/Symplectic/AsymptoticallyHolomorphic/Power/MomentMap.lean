/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Power.Basic
public import SymplecticGeometry.Geometry.Manifold.GroupAction.Circle
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.Manifold.TwoForm
import SymplecticGeometry.Geometry.Lie.FundamentalVectorField

/-!
# The area form and the moment map of the model fibre of weight `k`

The model fibre `SymplecticGeometry.PowerModel k` is `ℂ`, on which the circle acts by
`g • z = g ^ k * z`. This file gives it its area form and the moment map of this action, in the
form that Weinstein's construction `SymplecticGeometry.associatedForm`
(`Geometry/Symplectic/Fibration/Associated.lean`) takes for the bundle
`SymplecticGeometry.PowerBundle P k`.

* The area form `σ = dx ∧ dy` is the constant two-form `(u, v) ↦ Im (conj u * v)`, Tau Ceti's
  `TauCeti.imInnerSymplecticForm` as a constant form (`TauCeti.SymplecticForm.constSmooth`). It is
  symplectic, and the circle acts on it by linear symplectomorphisms, since `g ^ k` has modulus
  one, so it is invariant (Tau Ceti's `TauCeti.SymplecticForm.mpullback_smul_constSmooth`).
* The flow of the period-one generator `ξ₁ = circlePeriodOneGenerator` is
  `(t, z) ↦ exp (2πi k t) z`, so its fundamental vector field is `z ↦ 2πi k z`, the velocity of
  the orbit at time zero (`TauCeti.hasMFDerivAt_mulInvariantExp_smul_smul_zero`).
* The moment map is `μ z = π k ‖z‖² · ξ₁*`, where `ξ₁*` is the coordinate along `ξ₁`
  (`SymplecticGeometry.circlePeriodOneCoord`). In the sign convention of `associatedForm`, `-μ` is
  a moment map in Tau Ceti's sense: `σ (X_ξ, ·) = -d ⟨μ, ξ⟩`. Indeed `-μ` is Tau Ceti's quadratic
  moment map `v ↦ (ξ ↦ ½ σ (ξ_V v, v))` of a linear symplectic action
  (`TauCeti.SymplecticForm.linearActionMomentMap`), as the value `2πi k z` of `X_{ξ₁}` shows, so
  the moment map condition and the coadjoint equivariance come from Tau Ceti's
  `TauCeti.SymplecticForm.isMomentMap_linearActionMomentMap` and
  `TauCeti.SymplecticForm.isEquivariantMomentMap_linearActionMomentMap`.

With this sign, Weinstein's form `σ + d ⟨μ, A⟩` is `σ + d ((k r² / 2) α)` for a connection form `A`
whose coordinate along `circleLieGenerator` is `α` (the coordinate along `ξ₁ = 2π • ξ₀` is
`α / (2π)`), where `r = ‖z‖`.

## Main definitions

* `SymplecticGeometry.PowerModel.areaForm k`: the area form of `PowerModel k`.
* `SymplecticGeometry.PowerModel.momentMap k`: the map `z ↦ π k ‖z‖² · ξ₁*`.

## Main results

* `SymplecticGeometry.PowerModel.areaForm_apply`: `σ_z(u, v) = Im (conj u * v)`.
* `SymplecticGeometry.PowerModel.isSymplectic_areaForm`: the area form is closed and
  nondegenerate.
* `SymplecticGeometry.PowerModel.imInnerSymplecticForm_smul_smul`,
  `SymplecticGeometry.PowerModel.mpullback_smul_areaForm`: the circle acts by linear
  symplectomorphisms, and the area form is invariant under the action of weight `k`.
* `SymplecticGeometry.PowerModel.fundamentalVectorField_circlePeriodOneGenerator`,
  `SymplecticGeometry.PowerModel.fundamentalVectorField_apply`: the fundamental
  vector field of `ξ₁` at `z` is `2πi k z`, and that of `ξ` is `2πi k ξ₁*(ξ) z`.
* `SymplecticGeometry.PowerModel.fundamentalLinearMap_smul_circleLieGenerator`: the infinitesimal
  action of `r • ξ₀`, for `ξ₀ = circleLieGenerator`, is multiplication by `i k r`.
* `SymplecticGeometry.PowerModel.fundamentalVectorField_zero`: the fundamental vector fields
  vanish at the origin.
* `SymplecticGeometry.PowerModel.mvfderiv_momentMap_apply_zero`: the moment map vanishes to second
  order at the origin.
* `SymplecticGeometry.PowerModel.linearActionMomentMap_eq_neg_momentMap`: `-μ` is Tau Ceti's
  quadratic moment map of the action.
* `SymplecticGeometry.PowerModel.isMomentMap_neg_momentMap`,
  `SymplecticGeometry.PowerModel.isEquivariantMomentMap_neg_momentMap`: `-μ` is a moment map of
  the action for the area form, and is coadjoint-equivariant.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], Chapter 5
  (Hamiltonian circle actions and their moment maps) and §6.3 (Weinstein's construction).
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

/-- The circle acts on the model fibre of weight `k` by linear symplectomorphisms of the form
`Im ⟪u, v⟫`, since `g ^ k` has modulus one. -/
theorem imInnerSymplecticForm_smul_smul (g : Circle) (u v : PowerModel k) :
    imInnerSymplecticForm (PowerModel k) (g • u) (g • v) =
      imInnerSymplecticForm (PowerModel k) u v := by
  have hg : starRingEnd ℂ ((g : ℂ) ^ k) * (g : ℂ) ^ k = 1 := by
    rw [Complex.conj_mul', norm_zpow, Circle.norm_coe, one_zpow, Complex.ofReal_one, one_pow]
  rw [imInnerSymplecticForm_apply, imInnerSymplecticForm_apply, smul_def, smul_def,
    inner_smul_left, inner_smul_right, ← mul_assoc, hg, one_mul]

variable (k) in
/-- **The area form is invariant under the action of weight `k`**: its pull-back along
`v ↦ g • v` is itself, for every `g` in the circle. -/
theorem mpullback_smul_areaForm (g : Circle) :
    SmoothForm.mpullback (fun v : PowerModel k ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g) (areaForm k) = areaForm k :=
  (imInnerSymplecticForm (PowerModel k)).mpullback_smul_constSmooth (𝓡 1)
    (imInnerSymplecticForm_smul_smul g)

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
  -- The velocity at time zero of the orbit `t ↦ exp (t ξ₁) • z` is the fundamental vector field;
  -- compare it with the velocity of `t ↦ exp (2πi k t) z`.
  have hγ := hasMFDerivAt_mulInvariantExp_smul_smul_zero (I' := 𝓘(ℝ, PowerModel k))
    circlePeriodOneGenerator z
  have h1 : HasDerivAt (fun t : ℝ ↦ mulInvariantExp (I := 𝓡 1) (G := Circle)
      (t • circlePeriodOneGenerator) • z)
      (fundamentalVectorField 𝓘(ℝ, PowerModel k) circlePeriodOneGenerator z : PowerModel k) 0 :=
    hasDerivAt_iff_hasFDerivAt.2 (hasMFDerivAt_iff_hasFDerivAt.1 hγ)
  have h2 : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * (2 * π * k * I)) • z)
      ((2 * π * k * I : ℂ) • z) 0 := by
    have he : HasDerivAt (fun w : ℂ ↦ Complex.exp (w * (2 * π * k * I)))
        (2 * π * k * I) ((0 : ℝ) : ℂ) := by
      simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const (2 * π * k * I)).cexp
    exact he.comp_ofReal.smul_const z
  simp only [mulInvariantExp_smul_circlePeriodOneGenerator_smul] at h1
  rw [NormedSpace.fromTangentSpace_apply]
  exact h1.unique h2

variable (k) in
/-- The fundamental vector field of `ξ` for the action of weight `k` at `z` is
`2πi k ξ₁*(ξ) z`, where `ξ₁*` is the coordinate along `circlePeriodOneGenerator`. -/
theorem fundamentalVectorField_apply (ξ : GroupLieAlgebra (𝓡 1) Circle) (z : PowerModel k) :
    NormedSpace.fromTangentSpace z (fundamentalVectorField 𝓘(ℝ, PowerModel k) ξ z) =
      (2 * π * k * circlePeriodOneCoord ξ * I : ℂ) • z := by
  rw [fundamentalVectorField_eq_circlePeriodOneCoord_smul, Pi.smul_apply, map_smul,
    fundamentalVectorField_circlePeriodOneGenerator, ← Complex.coe_smul, smul_smul]
  congr 1
  ring

variable (k) in
/-- **The infinitesimal action of weight `k`**: the element `r • circleLieGenerator` of the Lie
algebra of `Circle` acts on the model fibre of weight `k` by multiplication by `i k r`, in the form
of Tau Ceti's `TauCeti.fundamentalLinearMap`. -/
theorem fundamentalLinearMap_smul_circleLieGenerator (r : ℝ) (z : PowerModel k) :
    fundamentalLinearMap (𝓡 1) Circle (PowerModel k) (r • circleLieGenerator) z =
      (I * k * r : ℂ) • z := by
  rw [fundamentalLinearMap_apply_eq_fundamentalVectorField, fundamentalVectorField_apply, map_smul,
    circlePeriodOneCoord_circleLieGenerator, smul_eq_mul]
  congr 1
  push_cast
  field_simp

variable (k) in
/-- The fundamental vector fields of the action of weight `k` vanish at the origin, a fixed point
of the action. -/
@[simp]
theorem fundamentalVectorField_zero (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    fundamentalVectorField (I := 𝓡 1) (G := Circle) 𝓘(ℝ, PowerModel k) ξ (0 : PowerModel k) =
      0 :=
  fundamentalVectorField_eq_zero_of_forall_smul_eq (fun g ↦ smul_zero g) ξ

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

/-- The moment map pairs with `circleLieGenerator` to `k ‖z‖² / 2`. -/
@[simp]
theorem momentMap_apply_circleLieGenerator (z : PowerModel k) :
    momentMap k z circleLieGenerator = k * ‖z‖ ^ 2 / 2 := by
  rw [momentMap_apply, circlePeriodOneCoord_circleLieGenerator]
  field_simp

variable (k) in
/-- The moment map vanishes at the origin. -/
@[simp]
theorem momentMap_zero : momentMap k 0 = 0 := by
  rw [momentMap_def, norm_zero, zero_pow two_ne_zero, mul_zero, zero_smul]

/-- The moment map vanishes to second order at the origin: the derivative there of each of its
components `z ↦ μ(z)(ξ)` is zero. -/
theorem mvfderiv_momentMap_apply_zero (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    mvfderiv 𝓘(ℝ, PowerModel k) (fun z ↦ momentMap k z ξ) 0 = 0 := by
  have h : HasFDerivAt (fun z : PowerModel k ↦ momentMap k z ξ) (0 : PowerModel k →L[ℝ] ℝ) 0 := by
    simpa [momentMap_apply] using
      ((hasStrictFDerivAt_norm_sq (0 : PowerModel k)).hasFDerivAt.const_mul (π * k)).mul_const
        (circlePeriodOneCoord ξ)
  rw [mvfderiv_eq_fderiv, h.fderiv, ContinuousLinearMap.zero_comp]

variable (k) in
/-- The moment map of weight `k` is the negative of Tau Ceti's quadratic moment map
`v ↦ (ξ ↦ ½ Im ⟪ξ_V v, v⟫)` of the linear action of the circle on `PowerModel k`
(`TauCeti.SymplecticForm.linearActionMomentMap`). -/
theorem linearActionMomentMap_eq_neg_momentMap (z : PowerModel k) :
    SymplecticForm.linearActionMomentMap (𝓡 1) Circle (imInnerSymplecticForm (PowerModel k)) z =
      -momentMap k z := by
  refine LinearMap.ext_of_finrank_eq_one finrank_groupLieAlgebra_circle
    circlePeriodOneGenerator_ne_zero ?_
  rw [SymplecticForm.linearActionMomentMap_apply, LinearMap.neg_apply,
    momentMap_apply_circlePeriodOneGenerator, fundamentalLinearMap_apply_eq_fundamentalVectorField,
    fundamentalVectorField_circlePeriodOneGenerator, imInnerSymplecticForm_apply,
    inner_smul_left, inner_self_eq_norm_sq_to_K]
  simp [← Complex.ofReal_pow, Complex.mul_im]
  ring

variable (k) in
/-- **The moment map of the action of weight `k`**: `-μ` is a moment map, in Tau Ceti's sense, of
the action of weight `k` for the area form, that is, `σ (X_ξ, ·) = -d ⟨μ, ξ⟩`. -/
theorem isMomentMap_neg_momentMap :
    (areaForm k).IsMomentMap
      (InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, PowerModel k) (PowerModel k))
      fun z ↦ -momentMap k z := by
  rw [areaForm_def, ← funext (linearActionMomentMap_eq_neg_momentMap k)]
  exact
    (imInnerSymplecticForm (PowerModel k)).isMomentMap_linearActionMomentMap (I := 𝓡 1)
      imInnerSymplecticForm_smul_smul

variable (k) in
/-- **The moment map of the action of weight `k` is equivariant**: `-μ` is a coadjoint-equivariant
moment map of the action of weight `k` for the area form. This is the hypothesis on the moment
map of `SymplecticGeometry.associatedForm`. -/
theorem isEquivariantMomentMap_neg_momentMap :
    (areaForm k).IsEquivariantMomentMap fun z ↦ -momentMap k z := by
  rw [areaForm_def, ← funext (linearActionMomentMap_eq_neg_momentMap k)]
  exact
    (imInnerSymplecticForm (PowerModel k)).isEquivariantMomentMap_linearActionMomentMap
      (I := 𝓡 1) imInnerSymplecticForm_smul_smul

end PowerModel

end SymplecticGeometry

end
