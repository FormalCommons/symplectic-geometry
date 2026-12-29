/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Lie.FundamentalVectorField.Right
public import TauCeti.Geometry.Manifold.GroupAction.InvariantForm

/-!
# Circle actions

A circle action is an action of Mathlib's `Circle`. This file treats three subjects about such
actions: the generator of the Lie algebra of `Circle` for parameters of period one, the flow and
the fixed points of its fundamental vector field, and the fundamental vector fields of right
circle actions as velocities of orbit curves.

Parameters are taken with period one: the parameter `t : ℝ` acts as `Circle.exp (2 * π * t)`. The
file supplies the generator of the Lie algebra of `Circle` for this normalization,
`ξ₁ = 2π • TauCeti.circleGroupLieAlgebraGenerator`, and two facts about its fundamental vector field
`X_{ξ₁}`.

* The flow of `X_{ξ₁}` is `(t, x) ↦ Circle.exp (2 * π * t) • x`, so it has period one. This is Tau
  Ceti's `TauCeti.globalFlow_fundamentalVectorField` for this generator.
* A point is fixed by the whole circle exactly when `X_{ξ₁}` vanishes there. One direction is Tau
  Ceti's `TauCeti.fundamentalVectorField_eq_zero_of_forall_smul_eq`; the other is Tau Ceti's
  `TauCeti.mulInvariantExp_smul_smul_eq_iff` together with the surjectivity of
  `t ↦ exp (t • ξ₁)`.

For a right action of `Circle`, the velocity of the curve `t ↦ x · Circle.exp t` at `0` is the
fundamental vector field of `TauCeti.circleGroupLieAlgebraGenerator` at `x`
(`SymplecticGeometry.rightFundamentalVectorField_circleGroupLieAlgebraGenerator_eq_mfderiv`). Maps
of weight `k` between right actions, with `f (x · g) = f x · g ^ k`, are treated for every Lie
group by `TauCeti.mfderiv_rightFundamentalVectorField_of_map_op_smul_zpow`, in
`SymplecticGeometry.Geometry.Lie.FundamentalVectorField`.

## Main definitions

* `SymplecticGeometry.circlePeriodOneGenerator`: the generator `ξ₁` of the Lie algebra of `Circle`
  whose one-parameter subgroup `t ↦ Circle.exp (2 * π * t)` has period one.
* `SymplecticGeometry.circlePeriodOneCoord`: the coordinate on the Lie algebra of `Circle` along
  `ξ₁`.

## Main results

* `SymplecticGeometry.circlePeriodOneCoord_smul_circlePeriodOneGenerator`: every element of the
  Lie algebra of `Circle` is its coordinate along `ξ₁` times `ξ₁`.
* `SymplecticGeometry.circlePeriodOneCoord_circleGroupLieAlgebraGenerator`: the coordinate of
  `TauCeti.circleGroupLieAlgebraGenerator` along `ξ₁` is `(2π)⁻¹`.
* `SymplecticGeometry.fundamentalVectorField_eq_circlePeriodOneCoord_smul`: for a circle action,
  the fundamental vector field of `ξ` is `ξ₁*(ξ) X_{ξ₁}`, where `ξ₁*` is the coordinate along
  `ξ₁`.
* `SymplecticGeometry.rightFundamentalVectorField_circlePeriodOneGenerator`: for a right circle
  action, the fundamental vector field of `ξ₁` is `2π` times that of
  `TauCeti.circleGroupLieAlgebraGenerator`.
* `SymplecticGeometry.mulInvariantExp_smul_circlePeriodOneGenerator`: the one-parameter subgroup
  of `ξ₁` is `t ↦ Circle.exp (2 * π * t)`.
* `SymplecticGeometry.mulInvariantExp_smul_circlePeriodOneGenerator_surjective`: this one-parameter
  subgroup covers `Circle`, as does `t ↦ Circle.exp (2 * π * t)`
  (`Circle.exp_two_pi_mul_surjective`).
* `SymplecticGeometry.mulInvariantExp_intCast_smul_circlePeriodOneGenerator`: the exponential of
  every integer multiple of `ξ₁` is `1`.
* `SymplecticGeometry.globalFlow_fundamentalVectorField_circlePeriodOneGenerator`: the flow of
  `X_{ξ₁}` at time `t` is the action of `Circle.exp (2 * π * t)`.
* `SymplecticGeometry.periodic_globalFlow_fundamentalVectorField_circlePeriodOneGenerator`: this
  flow has period one.
* `SymplecticGeometry.fixedPoints_circle_eq_setOfPred_fundamentalVectorField_eq_zero`: the fixed
  points of a circle action are the zeros of `X_{ξ₁}`.

## References

* [John M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Chapter 20 (one-parameter
  subgroups and infinitesimal generators of actions).
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], Section 5.1
  (circle actions and their fundamental vector fields).
-/

public section

noncomputable section

open Manifold TauCeti Real
open scoped Manifold ContDiff

namespace SymplecticGeometry

/-- The generator `ξ₁ = 2π • TauCeti.circleGroupLieAlgebraGenerator` of the Lie algebra of `Circle`
for circle parameters of period one: its one-parameter subgroup is `t ↦ Circle.exp (2 * π * t)`. -/
def circlePeriodOneGenerator : GroupLieAlgebra (𝓡 1) Circle :=
  (2 * π) • TauCeti.circleGroupLieAlgebraGenerator

theorem circlePeriodOneGenerator_def :
    circlePeriodOneGenerator = (2 * π) • TauCeti.circleGroupLieAlgebraGenerator :=
  (rfl)

/-- The period-one generator of the Lie algebra of `Circle` is nonzero. -/
theorem circlePeriodOneGenerator_ne_zero : circlePeriodOneGenerator ≠ 0 := by
  rw [circlePeriodOneGenerator_def]
  exact smul_ne_zero (by positivity) circleGroupLieAlgebraGenerator_ne_zero

/-- The coordinate on the Lie algebra of `Circle` along `circlePeriodOneGenerator`: the linear
form that takes the value `1` on it (`circlePeriodOneCoord_circlePeriodOneGenerator`). -/
def circlePeriodOneCoord : Module.Dual ℝ (GroupLieAlgebra (𝓡 1) Circle) :=
  (FiniteDimensional.basisSingleton Unit finrank_groupLieAlgebra_circle circlePeriodOneGenerator
    circlePeriodOneGenerator_ne_zero).coord ()

theorem circlePeriodOneCoord_def :
    circlePeriodOneCoord = (FiniteDimensional.basisSingleton Unit finrank_groupLieAlgebra_circle
      circlePeriodOneGenerator circlePeriodOneGenerator_ne_zero).coord () :=
  (rfl)

/-- The coordinate along `circlePeriodOneGenerator` takes the value `1` on it. -/
@[simp]
theorem circlePeriodOneCoord_circlePeriodOneGenerator :
    circlePeriodOneCoord circlePeriodOneGenerator = 1 := by
  let b := FiniteDimensional.basisSingleton Unit finrank_groupLieAlgebra_circle
    circlePeriodOneGenerator circlePeriodOneGenerator_ne_zero
  have h : b.coord () (b ()) = 1 := by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
  rwa [FiniteDimensional.basisSingleton_apply, ← circlePeriodOneCoord_def] at h

/-- Every element `ξ` of the Lie algebra of `Circle` is its coordinate along
`circlePeriodOneGenerator` times that generator. -/
@[simp]
theorem circlePeriodOneCoord_smul_circlePeriodOneGenerator (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    circlePeriodOneCoord ξ • circlePeriodOneGenerator = ξ := by
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one finrank_groupLieAlgebra_circle
    circlePeriodOneGenerator_ne_zero ξ
  rw [map_smul, circlePeriodOneCoord_circlePeriodOneGenerator, smul_eq_mul, mul_one]

/-- The coordinate of `TauCeti.circleGroupLieAlgebraGenerator` along `circlePeriodOneGenerator`,
which is `2π • TauCeti.circleGroupLieAlgebraGenerator`, is `(2π)⁻¹`. -/
theorem circlePeriodOneCoord_circleGroupLieAlgebraGenerator :
    circlePeriodOneCoord TauCeti.circleGroupLieAlgebraGenerator = (2 * π)⁻¹ := by
  have h := circlePeriodOneCoord_circlePeriodOneGenerator
  rw [circlePeriodOneGenerator_def, map_smul, smul_eq_mul] at h
  exact eq_inv_of_mul_eq_one_right h

/-- For a right action of `Circle` on `M`, the fundamental vector field of
`circlePeriodOneGenerator` is `2π` times that of `TauCeti.circleGroupLieAlgebraGenerator`. -/
theorem rightFundamentalVectorField_circlePeriodOneGenerator {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    (I' : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    [MulAction Circleᵐᵒᵖ M] :
    rightFundamentalVectorField (M := M) I' circlePeriodOneGenerator =
      (2 * π) • rightFundamentalVectorField I' TauCeti.circleGroupLieAlgebraGenerator :=
  by rw [circlePeriodOneGenerator_def, rightFundamentalVectorField_smul]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The one-parameter subgroup of `Circle` generated by `circlePeriodOneGenerator` is
`t ↦ Circle.exp (2 * π * t)`. -/
@[simp] theorem mulInvariantExp_smul_circlePeriodOneGenerator (t : ℝ) :
    mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circlePeriodOneGenerator) =
      Circle.exp (2 * π * t) := by
  rw [circlePeriodOneGenerator_def, smul_smul, mulInvariantExp_smul_circleGroupLieAlgebraGenerator,
      mul_comm]

/-- Every element of `Circle` is `Circle.exp (2 * π * t)` for some real `t`. -/
theorem _root_.Circle.exp_two_pi_mul_surjective :
    Function.Surjective fun t : ℝ ↦ Circle.exp (2 * π * t) := fun g ↦ by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective g
  exact ⟨θ / (2 * π), congrArg Circle.exp (mul_div_cancel₀ _ (by positivity))⟩

/-- The one-parameter subgroup of `Circle` generated by `circlePeriodOneGenerator` covers
`Circle`. -/
theorem mulInvariantExp_smul_circlePeriodOneGenerator_surjective :
    Function.Surjective
      (fun t : ℝ ↦ mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circlePeriodOneGenerator)) := by
  simpa only [mulInvariantExp_smul_circlePeriodOneGenerator] using
    Circle.exp_two_pi_mul_surjective

/-- The exponential of `circlePeriodOneGenerator` is the identity of `Circle`. -/
@[simp] theorem mulInvariantExp_circlePeriodOneGenerator :
    mulInvariantExp (I := 𝓡 1) (G := Circle) circlePeriodOneGenerator = 1 := by
  simpa using mulInvariantExp_smul_circlePeriodOneGenerator 1

/-- The exponential of an integer multiple of `circlePeriodOneGenerator` is the identity of
`Circle`. -/
theorem mulInvariantExp_intCast_smul_circlePeriodOneGenerator (n : ℤ) :
    mulInvariantExp (I := 𝓡 1) (G := Circle) ((n : ℝ) • circlePeriodOneGenerator) = 1 := by
  rw [mulInvariantExp_smul_circlePeriodOneGenerator, Circle.exp_two_pi_mul_int]

/-- The one-parameter subgroup of `Circle` generated by `circlePeriodOneGenerator` has period
one. -/
theorem periodic_mulInvariantExp_smul_circlePeriodOneGenerator :
    Function.Periodic
      (fun t : ℝ ↦ mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circlePeriodOneGenerator)) 1 :=
  fun t ↦ by
    simp only [mulInvariantExp_smul_circlePeriodOneGenerator, mul_add, mul_one,
      Circle.exp_add_two_pi]

section RightAction

open MulOpposite

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction Circleᵐᵒᵖ M]

/-- For a right action of `Circle` whose orbit map at `x` is differentiable at `1`, the
fundamental vector field of `TauCeti.circleGroupLieAlgebraGenerator` at `x` is the velocity at `0`
of the curve `t ↦ x · Circle.exp t`. -/
theorem rightFundamentalVectorField_circleGroupLieAlgebraGenerator_eq_mfderiv {x : M}
    (horbit : MDifferentiableAt (𝓡 1) I' (fun g : Circle ↦ op g • x) 1) :
    rightFundamentalVectorField I' TauCeti.circleGroupLieAlgebraGenerator x =
      mfderiv 𝓘(ℝ) I' (fun t : ℝ ↦ op (Circle.exp t) • x) 0 1 := by
  rw [rightFundamentalVectorField_apply, TauCeti.circleGroupLieAlgebraGenerator_eq_mfderiv]
  exact (mfderiv_comp_apply_of_eq 0 horbit
    (contMDiff_circleExp.mdifferentiableAt (n := 1) one_ne_zero) Circle.exp_zero 1).symm

end RightAction

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction Circle M]

/-- For an action of `Circle`, the fundamental vector field of `ξ` is its coordinate along
`circlePeriodOneGenerator` times the fundamental vector field of that generator. -/
theorem fundamentalVectorField_eq_circlePeriodOneCoord_smul (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    fundamentalVectorField (M := M) I' ξ =
      circlePeriodOneCoord ξ • fundamentalVectorField I' circlePeriodOneGenerator := by
  conv_lhs => rw [← circlePeriodOneCoord_smul_circlePeriodOneGenerator ξ]
  exact fundamentalVectorField_smul _ _

section Flow

variable [FiniteDimensional ℝ E'] [I'.Boundaryless] [T2Space M] [IsManifold I' ∞ M]
  [ContMDiffSMul (𝓡 1) I' ∞ Circle M]

/-- For a smooth circle action, the flow of the fundamental vector field of
`circlePeriodOneGenerator` at time `t` is the action of `Circle.exp (2 * π * t)`. -/
theorem globalFlow_fundamentalVectorField_circlePeriodOneGenerator
    (hv : ContMDiff I' I'.tangent 1
      (fun x ↦ (⟨x, fundamentalVectorField I' circlePeriodOneGenerator x⟩ : TangentBundle I' M)))
    (hc : IsCompleteVectorField (fundamentalVectorField I' (M := M) circlePeriodOneGenerator))
    (t : ℝ) (x : M) :
    globalFlow (fundamentalVectorField I' circlePeriodOneGenerator) hv hc t x =
      Circle.exp (2 * π * t) • x := by
  rw [globalFlow_fundamentalVectorField, mulInvariantExp_smul_circlePeriodOneGenerator]

/-- For a smooth circle action, the flow of the fundamental vector field of
`circlePeriodOneGenerator` has period one. -/
theorem periodic_globalFlow_fundamentalVectorField_circlePeriodOneGenerator
    (hv : ContMDiff I' I'.tangent 1
      (fun x ↦ (⟨x, fundamentalVectorField I' circlePeriodOneGenerator x⟩ : TangentBundle I' M)))
    (hc : IsCompleteVectorField (fundamentalVectorField I' (M := M) circlePeriodOneGenerator)) :
    Function.Periodic (globalFlow (fundamentalVectorField I' circlePeriodOneGenerator) hv hc) 1 :=
  fun t ↦ funext fun x ↦ by
    simp only [globalFlow_fundamentalVectorField_circlePeriodOneGenerator, mul_add, mul_one,
      Circle.exp_add_two_pi]

end Flow

section FixedPoints

variable [IsManifold I' 1 M] [T2Space M] [BoundarylessManifold I' M]
  [ContMDiffSMul (𝓡 1) I' 2 Circle M]

/-- For a `C²` circle action on a Hausdorff manifold without boundary, a point is fixed by every
element of `Circle` exactly when the fundamental vector field of `circlePeriodOneGenerator`
vanishes there. -/
theorem mem_fixedPoints_circle_iff_fundamentalVectorField_eq_zero {x : M} :
    x ∈ MulAction.fixedPoints Circle M ↔
      fundamentalVectorField I' circlePeriodOneGenerator x = 0 := by
  refine ⟨fun hx ↦ fundamentalVectorField_eq_zero_of_forall_smul_eq hx _, fun hx g ↦ ?_⟩
  obtain ⟨t, rfl⟩ := mulInvariantExp_smul_circlePeriodOneGenerator_surjective g
  exact (mulInvariantExp_smul_smul_eq_iff (I' := I')).2 hx t

/-- For a `C²` circle action on a Hausdorff manifold without boundary, the fixed points of the
action are the zeros of the fundamental vector field of `circlePeriodOneGenerator`. -/
theorem fixedPoints_circle_eq_setOfPred_fundamentalVectorField_eq_zero :
    MulAction.fixedPoints Circle M =
      {x : M | fundamentalVectorField I' circlePeriodOneGenerator x = 0} :=
  Set.ext fun _ ↦ mem_fixedPoints_circle_iff_fundamentalVectorField_eq_zero

end FixedPoints

end SymplecticGeometry

end
