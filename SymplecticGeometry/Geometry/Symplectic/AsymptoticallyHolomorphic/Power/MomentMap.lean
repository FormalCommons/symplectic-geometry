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
import SymplecticGeometry.Geometry.Symplectic.Complex.ImInner
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter

/-!
# The area form and the moment map of the model fibre of weight `k`

The model fibre, Tau Ceti's line
`TauCeti.CharacterLine (ContinuousMonoidHom.id Circle ^ k)`, is `ℂ`, on which the circle acts
by `g • z = g ^ k * z`. This file gives it its area form and the moment map of this action, in the
form that Weinstein's construction `SymplecticGeometry.associatedForm`
(`Geometry/Symplectic/Fibration/Associated.lean`) takes for the bundle
`SymplecticGeometry.PowerBundle P k`.

* The area form `σ = dx ∧ dy` is the constant two-form `(u, v) ↦ Im (conj u * v)`, Tau Ceti's
  `TauCeti.imInnerSymplecticForm` as a constant form (`TauCeti.SymplecticForm.constSmooth`). It is
  defined, and is symplectic, on the line of every character. For the weight `k`, the circle acts
  on it by linear symplectomorphisms, since `g ^ k` has modulus one, so that the action is
  isometric and commutes with the complex scalars
  (`TauCeti.imInnerSymplecticForm_smul_smul`, in `Geometry/Symplectic/Complex/ImInner.lean`);
  hence the form is invariant (Tau Ceti's `TauCeti.SymplecticForm.mpullback_smul_constSmooth`).
* The flow of the period-one generator `ξ₁ = circlePeriodOneGenerator` is
  `(t, z) ↦ exp (2πi k t) z`, so its fundamental vector field is `z ↦ 2πi k z`, the velocity of
  the orbit at time zero (`TauCeti.mfderiv_fundamentalVectorField_eq_of_hasDerivAt`).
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

* `TauCeti.CharacterLine.areaForm χ`: the area form of the line of a character `χ`.
* `TauCeti.CharacterLine.momentMap k`: the map `z ↦ π k ‖z‖² · ξ₁*`.

## Main results

* `TauCeti.CharacterLine.areaForm_apply`: `σ_z(u, v) = Im (conj u * v)`.
* `TauCeti.CharacterLine.isSymplectic_areaForm`: the area form is closed and
  nondegenerate.
* `TauCeti.CharacterLine.mpullback_smul_areaForm`: the area form is invariant under the
  action of weight `k`.
* `TauCeti.CharacterLine.fundamentalVectorField_circlePeriodOneGenerator`,
  `TauCeti.CharacterLine.fundamentalVectorField_apply`: the fundamental
  vector field of `ξ₁` at `z` is `2πi k z`, and that of `ξ` is `2πi k ξ₁*(ξ) z`.
* `TauCeti.CharacterLine.fundamentalLinearMap_smul_circleLieGenerator`: the infinitesimal
  action of `r • ξ₀`, for `ξ₀ = circleLieGenerator`, is multiplication by `i k r`.
* `TauCeti.CharacterLine.fundamentalVectorField_zero`: the fundamental vector fields
  vanish at the origin.
* `TauCeti.CharacterLine.mvfderiv_momentMap_apply_zero`: the moment map vanishes to second
  order at the origin.
* `TauCeti.CharacterLine.linearActionMomentMap_eq_neg_momentMap`: `-μ` is Tau Ceti's
  quadratic moment map of the action.
* `TauCeti.CharacterLine.isMomentMap_neg_momentMap`,
  `TauCeti.CharacterLine.isEquivariantMomentMap_neg_momentMap`: `-μ` is a moment map of
  the action for the area form, and is coadjoint-equivariant.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], Chapter 5
  (Hamiltonian circle actions and their moment maps) and §6.3 (Weinstein's construction).
-/

public section

noncomputable section

open Manifold TauCeti SymplecticGeometry Real Complex
open scoped Manifold ContDiff InnerProductSpace

/-- The line `TauCeti.CharacterLine (ContinuousMonoidHom.id Circle ^ k)` of the character
`z ↦ zᵏ` of the circle. -/
local notation:max "𝕃" k:max => CharacterLine (ContinuousMonoidHom.id Circle ^ (k : ℤ))

namespace TauCeti.CharacterLine

section AreaForm

variable {G : Type} [Group G] [TopologicalSpace G] (χ : G →ₜ* Circle)

/-- The **area form** `dx ∧ dy` of the line of a character: the constant two-form
`(u, v) ↦ Im (conj u * v)`. -/
def areaForm : SmoothTwoForm 𝓘(ℝ, CharacterLine χ) (CharacterLine χ) :=
  (imInnerSymplecticForm (CharacterLine χ)).constSmooth

theorem areaForm_def : areaForm χ = (imInnerSymplecticForm (CharacterLine χ)).constSmooth :=
  (rfl)

variable {χ} in
/-- The area form of the line of a character is `(u, v) ↦ Im (conj u * v)`. -/
theorem areaForm_apply (z : CharacterLine χ) (u v : TangentSpace 𝓘(ℝ, CharacterLine χ) z) :
    (areaForm χ).eval₂ z u v =
      (starRingEnd ℂ (toComplex _ (NormedSpace.fromTangentSpace z u)) *
        toComplex _ (NormedSpace.fromTangentSpace z v)).im := by
  rw [areaForm_def, SymplecticForm.fromTangentSpace_constSmooth_apply,
    imInnerSymplecticForm_apply]
  -- The Hermitian product of the model fibre is that of `ℂ`, through `toComplex`.
  rw [← inner_toComplex, RCLike.inner_apply']

/-- The area form of the line of a character is symplectic: closed and nondegenerate. -/
theorem isSymplectic_areaForm : (areaForm χ).IsSymplectic :=
  SymplecticForm.isSymplectic_constSmooth _

end AreaForm

variable {k : ℤ}

variable (k) in
/-- **The area form is invariant under the action of weight `k`**: its pull-back along
`v ↦ g • v` is itself, for every `g` in the circle. -/
theorem mpullback_smul_areaForm (g : Circle) :
    SmoothForm.mpullback (fun v : 𝕃 k ↦ g • v)
      (ContMDiffSMul.contMDiff_const_smul (I := 𝓡 1) g)
        (areaForm (ContinuousMonoidHom.id Circle ^ k)) =
        areaForm (ContinuousMonoidHom.id Circle ^ k) :=
  (imInnerSymplecticForm (𝕃 k)).mpullback_smul_constSmooth (𝓡 1)
    (imInnerSymplecticForm_smul_smul g)

/-! ### The fundamental vector field -/

attribute [local instance] finrank_real_complex_fact' LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The orbit of `z` under the one-parameter subgroup of `circlePeriodOneGenerator` is
`t ↦ exp (2πi k t) z`. -/
private theorem mulInvariantExp_smul_circlePeriodOneGenerator_smul (z : 𝕃 k) (t : ℝ) :
    mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circlePeriodOneGenerator) • z =
      Complex.exp ((t : ℂ) * (2 * π * k * I)) • z := by
  rw [mulInvariantExp_smul_circlePeriodOneGenerator, smul_def_id_zpow, Circle.coe_exp,
    ← Complex.exp_intCast_mul]
  congr 2
  push_cast
  ring

variable (k) in
/-- **The fundamental vector field of the action of weight `k`**: for the period-one generator
`ξ₁ = circlePeriodOneGenerator`, its value at `z` is `2πi k z`. -/
theorem fundamentalVectorField_circlePeriodOneGenerator (z : 𝕃 k) :
    NormedSpace.fromTangentSpace z
        (fundamentalVectorField 𝓘(ℝ, 𝕃 k) circlePeriodOneGenerator z) =
      (2 * π * k * I : ℂ) • z := by
  -- The orbit `t ↦ exp (t ξ₁) • z` is `t ↦ exp (2πi k t) z`, whose velocity at time zero is
  -- `2πi k z`; Tau Ceti's lemma identifies that velocity with the fundamental vector field.
  have h : HasDerivAt (fun t : ℝ ↦ id (mulInvariantExp (I := 𝓡 1) (G := Circle)
      (t • circlePeriodOneGenerator) • z)) ((2 * π * k * I : ℂ) • z) 0 := by
    simp only [id, mulInvariantExp_smul_circlePeriodOneGenerator_smul]
    simpa [mul_comm] using (Complex.hasDerivAt_exp_mul_ofReal (2 * π * k * I) 0).smul_const z
  have hX := mfderiv_fundamentalVectorField_eq_of_hasDerivAt mdifferentiableAt_id h
  rw [mfderiv_id, ContinuousLinearMap.id_apply] at hX
  rw [NormedSpace.fromTangentSpace_apply]
  exact hX

variable (k) in
/-- The fundamental vector field of `ξ` for the action of weight `k` at `z` is
`2πi k ξ₁*(ξ) z`, where `ξ₁*` is the coordinate along `circlePeriodOneGenerator`. -/
theorem fundamentalVectorField_apply (ξ : GroupLieAlgebra (𝓡 1) Circle) (z : 𝕃 k) :
    NormedSpace.fromTangentSpace z (fundamentalVectorField 𝓘(ℝ, 𝕃 k) ξ z) =
      (2 * π * k * circlePeriodOneCoord ξ * I : ℂ) • z := by
  rw [fundamentalVectorField_eq_circlePeriodOneCoord_smul, Pi.smul_apply, map_smul,
    fundamentalVectorField_circlePeriodOneGenerator, ← Complex.coe_smul, smul_smul]
  congr 1
  ring

variable (k) in
/-- **The infinitesimal action of weight `k`**: the element `r • circleLieGenerator` of the Lie
algebra of `Circle` acts on the model fibre of weight `k` by multiplication by `i k r`, in the form
of Tau Ceti's `TauCeti.fundamentalLinearMap`. -/
theorem fundamentalLinearMap_smul_circleLieGenerator (r : ℝ) (z : 𝕃 k) :
    fundamentalLinearMap (𝓡 1) Circle (𝕃 k) (r • circleLieGenerator) z =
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
    fundamentalVectorField (I := 𝓡 1) (G := Circle) 𝓘(ℝ, 𝕃 k) ξ (0 : 𝕃 k) =
      0 :=
  fundamentalVectorField_eq_zero_of_forall_smul_eq (fun g ↦ smul_zero g) ξ

/-! ### The moment map -/

variable (k) in
/-- The **moment map of the action of weight `k`** on the model fibre: `z ↦ π k ‖z‖² · ξ₁*`, where
`ξ₁*` is the coordinate along the period-one generator `ξ₁` of the Lie algebra of `Circle`. Its
negative is a moment map for the area form (`isMomentMap_neg_momentMap`), the sign convention of
`SymplecticGeometry.associatedForm`. -/
def momentMap (z : 𝕃 k) : Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  (π * k * ‖z‖ ^ 2) • circlePeriodOneCoord

theorem momentMap_def (z : 𝕃 k) :
    momentMap k z = (π * k * ‖z‖ ^ 2) • circlePeriodOneCoord :=
  (rfl)

theorem momentMap_apply (z : 𝕃 k) (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    momentMap k z ξ = π * k * ‖z‖ ^ 2 * circlePeriodOneCoord ξ := by
  rw [momentMap_def, LinearMap.smul_apply, smul_eq_mul]

/-- The moment map pairs with the period-one generator to `π k ‖z‖²`. -/
@[simp]
theorem momentMap_apply_circlePeriodOneGenerator (z : 𝕃 k) :
    momentMap k z circlePeriodOneGenerator = π * k * ‖z‖ ^ 2 := by
  rw [momentMap_apply, circlePeriodOneCoord_circlePeriodOneGenerator, mul_one]

/-- The moment map pairs with `circleLieGenerator` to `k ‖z‖² / 2`. -/
@[simp]
theorem momentMap_apply_circleLieGenerator (z : 𝕃 k) :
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
    mvfderiv 𝓘(ℝ, 𝕃 k) (fun z ↦ momentMap k z ξ) 0 = 0 := by
  have h : HasFDerivAt (fun z : 𝕃 k ↦ momentMap k z ξ) (0 : 𝕃 k →L[ℝ] ℝ) 0 := by
    simpa [momentMap_apply] using
      ((hasStrictFDerivAt_norm_sq (0 : 𝕃 k)).hasFDerivAt.const_mul (π * k)).mul_const
        (circlePeriodOneCoord ξ)
  rw [mvfderiv_eq_fderiv, h.fderiv, ContinuousLinearMap.zero_comp]

variable (k) in
/-- The moment map of weight `k` is the negative of Tau Ceti's quadratic moment map
`v ↦ (ξ ↦ ½ Im ⟪ξ_V v, v⟫)` of the linear action of the circle on
`CharacterLine (ContinuousMonoidHom.id Circle ^ k)`
(`TauCeti.SymplecticForm.linearActionMomentMap`). -/
theorem linearActionMomentMap_eq_neg_momentMap (z : 𝕃 k) :
    SymplecticForm.linearActionMomentMap (𝓡 1) Circle (imInnerSymplecticForm (𝕃 k)) z =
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
    (areaForm (ContinuousMonoidHom.id Circle ^ k)).IsMomentMap
      (InfinitesimalAction.fundamental (𝓡 1) Circle 𝓘(ℝ, 𝕃 k) (𝕃 k))
      fun z ↦ -momentMap k z := by
  rw [areaForm_def, ← funext (linearActionMomentMap_eq_neg_momentMap k)]
  exact
    (imInnerSymplecticForm (𝕃 k)).isMomentMap_linearActionMomentMap (I := 𝓡 1)
      imInnerSymplecticForm_smul_smul

variable (k) in
/-- **The moment map of the action of weight `k` is equivariant**: `-μ` is a coadjoint-equivariant
moment map of the action of weight `k` for the area form. This is the hypothesis on the moment
map of `SymplecticGeometry.associatedForm`. -/
theorem isEquivariantMomentMap_neg_momentMap :
    (areaForm (ContinuousMonoidHom.id Circle ^ k)).IsEquivariantMomentMap
      fun z ↦ -momentMap k z := by
  rw [areaForm_def, ← funext (linearActionMomentMap_eq_neg_momentMap k)]
  exact
    (imInnerSymplecticForm (𝕃 k)).isEquivariantMomentMap_linearActionMomentMap
      (I := 𝓡 1) imInnerSymplecticForm_smul_smul

end TauCeti.CharacterLine

end
