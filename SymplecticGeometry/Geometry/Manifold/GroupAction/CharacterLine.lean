/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import SymplecticGeometry.Topology.VectorBundle.Associated.Circle.Character
public import SymplecticGeometry.Geometry.Manifold.GroupAction.Circle
public import TauCeti.Geometry.Lie.FundamentalVectorField.Linear
import TauCeti.Geometry.Lie.FundamentalVectorField.Character
import TauCeti.Geometry.Lie.MaurerCartan.Circle
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.RealParameter

/-!
# The smooth circle action on the line of `z ↦ zᵏ` and its fundamental vector fields

For an integer `k`, the circle acts on Tau Ceti's line
`TauCeti.CharacterLine (ContinuousMonoidHom.id Circle ^ k)` of the character `z ↦ zᵏ` by
`g • w = g ^ k * w`. This file shows that this action is smooth
(`TauCeti.CharacterLine.instContMDiffSMulIdZPow`), as Tau Ceti's smooth associated bundles ask of
their model fibre. The proof follows that of Tau Ceti's `Circle.instContMDiffSMul`, with the
smooth map `g ↦ g ^ k` of the Lie group `Circle` composed before the inclusion into `ℂ`.

It then computes the infinitesimal action. The flow of the period-one generator
`ξ₁ = circlePeriodOneGenerator` is `(t, z) ↦ exp (2πi k t) z`, so its fundamental vector field is
`z ↦ 2πi k z`, the velocity of the orbit at time zero
(`TauCeti.mfderiv_fundamentalVectorField_eq_of_hasDerivAt`). In terms of
`ξ₀ = TauCeti.circleGroupLieAlgebraGenerator`, the element `r • ξ₀` acts by multiplication by `i k
r`, in the form of Tau Ceti's `TauCeti.fundamentalLinearMap` that its Chern–Weil theorem for
associated line bundles takes. This is Tau Ceti's formula for the line of any character
(`TauCeti.fundamentalLinearMap_characterLine_apply`) at the real weight `k r` of `z ↦ zᵏ`, which
follows from Tau Ceti's `ContinuousMonoidHom.lieWeight_zpow`.

## Main results

* `TauCeti.CharacterLine.instContMDiffSMulIdZPow`: the circle acts smoothly on the line of the
  character `z ↦ zᵏ`.
* `TauCeti.CharacterLine.fundamentalVectorField_circlePeriodOneGenerator`: the fundamental vector
  field of `ξ₁` at `z` is `2πi k z`.
* `ContinuousMonoidHom.groupLieAlgebraWeight_id_zpow_apply`: the real weight of `z ↦ zᵏ` at `ξ` is
  `k` times the coordinate of `ξ` along `ξ₀`.
* `TauCeti.CharacterLine.fundamentalLinearMap_smul_circleGroupLieAlgebraGenerator`: the
  infinitesimal action of `r • ξ₀` is multiplication by `i k r`.
* `TauCeti.CharacterLine.fundamentalLinearMap_eq_circleGroupLieAlgebraEquiv_smul`: the same,
  for a vector `ξ` of the model space `ℝ¹`, with `r = circleGroupLieAlgebraEquiv ξ`.
* `TauCeti.CharacterLine.fundamentalVectorField_apply_zero`: the fundamental vector fields
  vanish at the origin.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti.CharacterLine

variable {k : ℤ}

attribute [local instance] finrank_real_complex_fact'

/-- The circle acts smoothly on the line of the character `z ↦ zᵏ`. -/
instance instContMDiffSMulIdZPow {n : ℕ∞ω} :
    ContMDiffSMul (𝓡 1) 𝓘(ℝ, CharacterLine (ContinuousMonoidHom.id Circle ^ k)) n Circle
      (CharacterLine (ContinuousMonoidHom.id Circle ^ k)) where
  contMDiff_smul := by
    -- The action is multiplication by the image of `g ^ k` in `ℂ`.
    have hsmul : ContDiff ℝ n
        fun p : ℂ × CharacterLine (ContinuousMonoidHom.id Circle ^ k) ↦ p.1 • p.2 :=
      contDiff_fst.smul contDiff_snd
    exact (hsmul.comp_contMDiff (((contMDiff_coe_sphere.comp
      (contMDiff_zpow (I := 𝓡 1) (G := Circle) k)).comp contMDiff_fst).prodMk_space
        contMDiff_snd)).congr
      fun p ↦ by
        rw [Function.comp_apply, smul_def_id_zpow]
        exact congrArg (· • p.2) (Circle.coe_zpow p.1 k).symm

/-! ### The fundamental vector fields -/

section FundamentalVectorField

open SymplecticGeometry Real Complex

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

end FundamentalVectorField

end TauCeti.CharacterLine

namespace ContinuousMonoidHom

open TauCeti

/-- **The real weight of `z ↦ zᵏ`**: the real weight of the character `z ↦ zᵏ` of the circle at
`ξ` is `k` times the coordinate `circleGroupLieAlgebraEquiv ξ` of `ξ` along
`TauCeti.circleGroupLieAlgebraGenerator`. -/
theorem groupLieAlgebraWeight_id_zpow_apply (k : ℤ) (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    (ContinuousMonoidHom.id Circle ^ k).groupLieAlgebraWeight (𝓡 1) ξ =
      k * circleGroupLieAlgebraEquiv ξ := by
  -- The weight is additive in the character, and that of the identity character is the
  -- coordinate along the generator.
  rw [groupLieAlgebraWeight_apply_eq_lieWeight, lieWeight_zpow, LinearMap.smul_apply,
    ← groupLieAlgebraWeight_apply_eq_lieWeight, groupLieAlgebraWeight_id_apply,
    imCircleLieAlgebra_apply_eq_circleGroupLieAlgebraEquiv, zsmul_eq_mul]

end ContinuousMonoidHom

namespace TauCeti.CharacterLine

variable {k : ℤ}

section FundamentalVectorField

open SymplecticGeometry Complex
variable (k) in
/-- **The infinitesimal action of weight `k`**: the element `r •
TauCeti.circleGroupLieAlgebraGenerator` of the Lie algebra of `Circle` acts on the model fibre of
weight `k` by multiplication by `i k r`, in the form of Tau Ceti's
`TauCeti.fundamentalLinearMap`. -/
theorem fundamentalLinearMap_smul_circleGroupLieAlgebraGenerator (r : ℝ) (z : 𝕃 k) :
    fundamentalLinearMap (𝓡 1) Circle (𝕃 k) (r • TauCeti.circleGroupLieAlgebraGenerator) z =
      (I * k * r : ℂ) • z := by
  -- Tau Ceti's formula on the line of a character, at the weight `k r` of `z ↦ zᵏ` at `r ξ₀`.
  rw [fundamentalLinearMap_characterLine_apply,
    ContinuousMonoidHom.groupLieAlgebraWeight_id_zpow_apply, ← smul_circleLieGeneratorModel,
    circleGroupLieAlgebraEquiv_smul_circleLieGeneratorModel, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  ring

variable (k) in
/-- **The infinitesimal action of weight `k`, in coordinates**: a vector `ξ` of the model space
`ℝ¹` of the Lie algebra of `Circle` acts on the model fibre of weight `k` by multiplication by
`i k r`, where `r = circleGroupLieAlgebraEquiv ξ` is its coordinate along
`TauCeti.circleGroupLieAlgebraGenerator`. This is the form of the infinitesimal action that Tau
Ceti's Chern–Weil theorem for associated line bundles asks for. -/
theorem fundamentalLinearMap_eq_circleGroupLieAlgebraEquiv_smul (ξ : EuclideanSpace ℝ (Fin 1))
    (z : 𝕃 k) :
    fundamentalLinearMap (𝓡 1) Circle (𝕃 k) ξ z =
      (circleGroupLieAlgebraEquiv : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) ξ •
        ContinuousLinearMap.lsmul ℝ ℂ (k * I) z := by
  obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one finrank_groupLieAlgebra_circle
    circleGroupLieAlgebraGenerator_ne_zero (ξ : GroupLieAlgebra (𝓡 1) Circle)
  rw [fundamentalLinearMap_smul_circleGroupLieAlgebraGenerator, ← smul_circleLieGeneratorModel,
    ContinuousLinearEquiv.coe_coe, circleGroupLieAlgebraEquiv_smul_circleLieGeneratorModel,
    ContinuousLinearMap.lsmul_apply, ← Complex.coe_smul, smul_smul]
  congr 1
  ring

variable (k) in
/-- The fundamental vector fields of the action of weight `k` vanish at the origin, a fixed point
of the action. -/
@[simp]
theorem fundamentalVectorField_apply_zero (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    fundamentalVectorField (I := 𝓡 1) (G := Circle) 𝓘(ℝ, 𝕃 k) ξ (0 : 𝕃 k) =
      0 :=
  fundamentalVectorField_eq_zero_of_forall_smul_eq (fun g ↦ smul_zero g) ξ

end FundamentalVectorField

end TauCeti.CharacterLine

end
