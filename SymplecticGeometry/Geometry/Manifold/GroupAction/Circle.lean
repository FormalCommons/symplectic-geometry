/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import SymplecticGeometry.Geometry.Lie.Exponential.Circle
public import TauCeti.Geometry.Lie.FundamentalVectorField.Right
public import TauCeti.Geometry.Lie.Tangent.Differential
public import TauCeti.Geometry.Manifold.GroupAction.InvariantForm
import SymplecticGeometry.Geometry.Lie.FundamentalVectorField
import TauCeti.Geometry.Manifold.Algebra.LieGroup

/-!
# Circle actions

A circle action is an action of Mathlib's `Circle`. This file treats three subjects about such
actions: the generator of the Lie algebra of `Circle` for parameters of period one, the flow and
the fixed points of its fundamental vector field, and maps of weight `k` between right circle
actions.

Parameters are taken with period one: the parameter `t : ℝ` acts as `Circle.exp (2 * π * t)`. The
file supplies the generator of the Lie algebra of `Circle` for this normalization,
`ξ₁ = 2π • circleLieGenerator`, and two facts about its fundamental vector field `X_{ξ₁}`.

* The flow of `X_{ξ₁}` is `(t, x) ↦ Circle.exp (2 * π * t) • x`, so it has period one. This is Tau
  Ceti's `TauCeti.globalFlow_fundamentalVectorField` for this generator.
* A point is fixed by the whole circle exactly when `X_{ξ₁}` vanishes there. One direction is Tau
  Ceti's `TauCeti.fundamentalVectorField_eq_zero_of_forall_smul_eq`; the other is Tau Ceti's
  `TauCeti.mulInvariantExp_smul_smul_eq_iff` together with the surjectivity of
  `t ↦ exp (t • ξ₁)`.

For right actions of `Circle`, a map `f` with `f (x · g) = f x · g ^ k` sends the fundamental
vector field of any `ξ` at `x` to `k` times that at `f x`
(`SymplecticGeometry.mfderiv_rightFundamentalVectorField_of_map_op_smul_zpow`). It is the case
`φ = zpowGroupHom k` of `MonoidHom.mfderiv_rightFundamentalVectorField_of_map_op_smul`, for maps
equivariant along a homomorphism `φ`, once the differential of `g ↦ g ^ k` at `1` is known to be
multiplication by `k` (`Circle.groupLieAlgebraMap_zpowGroupHom`). That differential is computed
on `circleLieGenerator`, the velocity of `Circle.exp` at `0`: along `Circle.exp`, the power map is
`t ↦ k t`. The velocity of the curve `t ↦ x · Circle.exp t` at `0` is the fundamental vector field
of `circleLieGenerator` at `x`
(`SymplecticGeometry.rightFundamentalVectorField_circleLieGenerator_eq_mfderiv`).

## Main definitions

* `SymplecticGeometry.circlePeriodOneGenerator`: the generator `ξ₁` of the Lie algebra of `Circle`
  whose one-parameter subgroup `t ↦ Circle.exp (2 * π * t)` has period one.
* `SymplecticGeometry.circlePeriodOneCoord`: the coordinate on the Lie algebra of `Circle` along
  `ξ₁`.

## Main results

* `SymplecticGeometry.circlePeriodOneCoord_smul_circlePeriodOneGenerator`: every element of the
  Lie algebra of `Circle` is its coordinate along `ξ₁` times `ξ₁`.
* `SymplecticGeometry.circlePeriodOneCoord_circleLieGenerator`: the coordinate of
  `circleLieGenerator` along `ξ₁` is `(2π)⁻¹`.
* `SymplecticGeometry.rightFundamentalVectorField_circlePeriodOneGenerator`: for a right circle
  action, the fundamental vector field of `ξ₁` is `2π` times that of `circleLieGenerator`.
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
* `Circle.groupLieAlgebraMap_zpowGroupHom`: the differential at `1` of `g ↦ g ^ k` is
  multiplication by `k`.
* `SymplecticGeometry.mfderiv_rightFundamentalVectorField_of_map_op_smul_zpow`: a map that is
  equivariant with weight `k` for right circle actions multiplies the fundamental vector fields
  by `k`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 20 (one-parameter subgroups and
  infinitesimal generators of actions).
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], Section 5.1
  (circle actions and their fundamental vector fields).
-/

public section

noncomputable section

open Manifold TauCeti Real
open scoped Manifold ContDiff

namespace SymplecticGeometry

/-- The generator `ξ₁ = 2π • circleLieGenerator` of the Lie algebra of `Circle` for circle
parameters of period one: its one-parameter subgroup is `t ↦ Circle.exp (2 * π * t)`. -/
def circlePeriodOneGenerator : GroupLieAlgebra (𝓡 1) Circle :=
  (2 * π) • circleLieGenerator

theorem circlePeriodOneGenerator_def :
    circlePeriodOneGenerator = (2 * π) • circleLieGenerator :=
  (rfl)

/-- The period-one generator of the Lie algebra of `Circle` is nonzero. -/
theorem circlePeriodOneGenerator_ne_zero : circlePeriodOneGenerator ≠ 0 := by
  rw [circlePeriodOneGenerator_def]
  exact smul_ne_zero (by positivity) circleLieGenerator_ne_zero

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

/-- The coordinate of `circleLieGenerator` along `circlePeriodOneGenerator`, which is
`2π • circleLieGenerator`, is `(2π)⁻¹`. -/
theorem circlePeriodOneCoord_circleLieGenerator :
    circlePeriodOneCoord circleLieGenerator = (2 * π)⁻¹ := by
  have h := circlePeriodOneCoord_circlePeriodOneGenerator
  rw [circlePeriodOneGenerator_def, map_smul, smul_eq_mul] at h
  exact eq_inv_of_mul_eq_one_right h

/-- For a right action of `Circle` on `M`, the fundamental vector field of
`circlePeriodOneGenerator` is `2π` times that of `circleLieGenerator`. -/
theorem rightFundamentalVectorField_circlePeriodOneGenerator {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    (I' : ModelWithCorners ℝ E' H') {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
    [MulAction Circleᵐᵒᵖ M] :
    rightFundamentalVectorField (M := M) I' circlePeriodOneGenerator =
      (2 * π) • rightFundamentalVectorField I' circleLieGenerator :=
  by rw [circlePeriodOneGenerator_def, rightFundamentalVectorField_smul]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-- The one-parameter subgroup of `Circle` generated by `circlePeriodOneGenerator` is
`t ↦ Circle.exp (2 * π * t)`. -/
@[simp] theorem mulInvariantExp_smul_circlePeriodOneGenerator (t : ℝ) :
    mulInvariantExp (I := 𝓡 1) (G := Circle) (t • circlePeriodOneGenerator) =
      Circle.exp (2 * π * t) := by
  rw [circlePeriodOneGenerator_def, smul_smul, mulInvariantExp_smul_circleLieGenerator, mul_comm]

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
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H'' N] [MulAction Circleᵐᵒᵖ N]

/-- For a right action of `Circle` whose orbit map at `x` is differentiable at `1`, the
fundamental vector field of `circleLieGenerator` at `x` is the velocity at `0` of the curve
`t ↦ x · Circle.exp t`. -/
theorem rightFundamentalVectorField_circleLieGenerator_eq_mfderiv {x : M}
    (horbit : MDifferentiableAt (𝓡 1) I' (fun g : Circle ↦ op g • x) 1) :
    rightFundamentalVectorField I' circleLieGenerator x =
      mfderiv 𝓘(ℝ) I' (fun t : ℝ ↦ op (Circle.exp t) • x) 0 1 := by
  rw [rightFundamentalVectorField_apply, circleLieGenerator_def]
  exact (mfderiv_comp_apply_of_eq 0 horbit
    (contMDiff_circleExp.mdifferentiableAt (n := 1) one_ne_zero) Circle.exp_zero 1).symm

/-- **The differential of `g ↦ g ^ k` on `Circle`.** At the identity, the derivative of the power
map `g ↦ g ^ k` of `Circle` is multiplication by `k` on the Lie algebra of `Circle`. -/
theorem _root_.Circle.groupLieAlgebraMap_zpowGroupHom (k : ℤ) :
    (zpowGroupHom k : Circle →* Circle).groupLieAlgebraMap (𝓡 1) (𝓡 1) =
      (k : ℝ) • ContinuousLinearMap.id ℝ (GroupLieAlgebra (𝓡 1) Circle) := by
  have hexp (t : ℝ) : MDifferentiableAt 𝓘(ℝ) (𝓡 1) Circle.exp t :=
    contMDiff_circleExp.mdifferentiableAt (n := 1) one_ne_zero
  have hpow : MDifferentiableAt (𝓡 1) (𝓡 1) (fun g : Circle ↦ g ^ k) 1 :=
    (contMDiff_zpow (n := 1) k).mdifferentiableAt one_ne_zero
  have hmul : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ (k : ℝ) * t) 0
      (ContinuousLinearMap.toSpanSingleton ℝ ((k : ℝ) * 1)) :=
    ((hasDerivAt_id' (0 : ℝ)).const_mul (k : ℝ)).hasFDerivAt.hasMFDerivAt
  have hk : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ ↦ (k : ℝ) * t) 0 1 = (k : ℝ) • (1 : ℝ) := by
    rw [hmul.mfderiv]
    exact (ContinuousLinearMap.toSpanSingleton_apply_one (R₁ := ℝ) ((k : ℝ) * 1)).trans
      (smul_eq_mul _ _).symm
  -- Along `Circle.exp`, the power map is the multiplication of the parameter by `k`.
  have he : ((fun g : Circle ↦ g ^ k) ∘ Circle.exp) = Circle.exp ∘ fun t : ℝ ↦ (k : ℝ) * t := by
    funext t
    simp [Circle.exp_intCast_mul]
  have hgen : (mfderiv (𝓡 1) (𝓡 1) (fun g : Circle ↦ g ^ k) 1 circleLieGenerator :
      GroupLieAlgebra (𝓡 1) Circle) = (k : ℝ) • circleLieGenerator := by
    rw [circleLieGenerator_def, ← mfderiv_comp_apply_of_eq 0 hpow (hexp 0) Circle.exp_zero, he,
      mfderiv_comp_apply_of_eq 0 (hexp _) hmul.mdifferentiableAt rfl, hk]
    refine ((mfderiv 𝓘(ℝ) (𝓡 1) Circle.exp ((k : ℝ) * 0)).map_smul (k : ℝ)
      (1 : TangentSpace 𝓘(ℝ) ((k : ℝ) * 0))).trans ?_
    rw [mul_zero]
    -- The two sides differ only in the base point, `Circle.exp 0` or `1`, of the tangent space
    -- whose scalar multiplication they use; every tangent space of `Circle` is its model space.
    rfl
  have hφ : ⇑(zpowGroupHom k : Circle →* Circle) = fun g ↦ g ^ k :=
    funext (zpowGroupHom_apply k)
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one finrank_groupLieAlgebra_circle
    circleLieGenerator_ne_zero ξ
  rw [map_smul, map_smul, MonoidHom.groupLieAlgebraMap_apply, hφ, hgen, smul_apply,
    ContinuousLinearMap.id_apply]

/-- **Maps of weight `k` scale the fundamental vector fields by `k`.** Let `Circle` act on the
right on `M` and on `N`, and let `f : M → N` satisfy `f (x · g) = f x · g ^ k` for every `g`. If
`f` is differentiable at `x` and the orbit maps of `x` and `f x` are differentiable at `1`, then
`df_x` sends the fundamental vector field of `ξ` at `x` to `k` times that at `f x`. -/
theorem mfderiv_rightFundamentalVectorField_of_map_op_smul_zpow {f : M → N} {x : M} {k : ℤ}
    (hf : MDifferentiableAt I' I'' f x)
    (horbit : MDifferentiableAt (𝓡 1) I' (fun g : Circle ↦ op g • x) 1)
    (horbit' : MDifferentiableAt (𝓡 1) I'' (fun g : Circle ↦ op g • f x) 1)
    (hfx : ∀ g : Circle, f (op g • x) = op (g ^ k) • f x) (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    mfderiv I' I'' f x (rightFundamentalVectorField I' ξ x) =
      (k : ℝ) • rightFundamentalVectorField I'' ξ (f x) := by
  rw [(zpowGroupHom k).mfderiv_rightFundamentalVectorField_of_map_op_smul
      (((contMDiff_zpow (n := 1) k).mdifferentiableAt one_ne_zero).congr_of_eventuallyEq
        (.of_forall (zpowGroupHom_apply k)))
      hf horbit horbit' (fun g ↦ by rw [zpowGroupHom_apply, hfx]),
    Circle.groupLieAlgebraMap_zpowGroupHom, smul_apply, ContinuousLinearMap.id_apply,
    rightFundamentalVectorField_smul, Pi.smul_apply]

end RightAction

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [MulAction Circle M]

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
