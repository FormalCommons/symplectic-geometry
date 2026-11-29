/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.LeftInverseAlong
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Normed.Operator.Splitting.RangeComplement

/-!
# Derivative of a left inverse along a fixed projection

For a fixed continuous linear map `P : F →L[𝕜] Y` and an operator `T : E →L[𝕜] F` with
`P ∘L T` invertible, the left inverse `K = T.leftInverseAlong P = (P ∘L T)⁻¹ ∘L P` of `T`
depends differentiably on `T`, with derivative `v ↦ -(K ∘L v ∘L K)`. Over `ℂ` this map is
complex differentiable, so for a real-differentiable family `M : V → E →L[ℂ] F` of
complex-linear operators on a real normed space `V`, the left inverses
`y ↦ (M y).leftInverseAlong P` are real differentiable where `P ∘L M y` is invertible, with
derivative `v ↦ -(K ∘L DM(v) ∘L K)`, of norm at most `‖K‖ ^ 2 ‖DM(v)‖`. Tau Ceti's family
lemmas in `TauCeti.Analysis.Calculus.LeftInverseAlong` work over a single field, so they do not
apply to such a family; here the complex derivative is restricted to `ℝ` and composed with `M`.

## Main results

* `ContinuousLinearMap.hasFDerivAt_leftInverseAlong`: the derivative of
  `S ↦ S.leftInverseAlong P` at `T`, the case of the identity family and a constant `P` of
  Tau Ceti's `HasFDerivAt.leftInverseAlong`.
* `HasFDerivAt.leftInverseAlong_of_complex`, `DifferentiableAt.leftInverseAlong_of_complex`,
  `DifferentiableAt.fderiv_leftInverseAlong_of_complex`,
  `DifferentiableAt.norm_fderiv_leftInverseAlong_of_complex_apply_le`: the real derivative of
  `y ↦ (M y).leftInverseAlong P` and the bound `‖K‖ ^ 2 ‖DM(v)‖` on it.
* `ContDiffAt.leftInverseAlong_of_complex`: the left inverses of a family `M` that is `C^n`
  over `ℝ` are `C^n` over `ℝ`. Tau Ceti's `ContDiffAt.leftInverseAlong`, for the identity family
  over `ℂ`, is restricted to `ℝ` and composed with `M`.
-/

public section

open ContinuousLinearMap

section General

variable {𝕜 E F Y : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {P : F →L[𝕜] Y} {T : E →L[𝕜] F}

/-- **The derivative of a left inverse along a fixed projection.** Where `P ∘L T` is
invertible, the map `S ↦ S.leftInverseAlong P` is differentiable at `T`, with derivative
`v ↦ -(K ∘L v ∘L K)` for `K = T.leftInverseAlong P`. -/
theorem ContinuousLinearMap.hasFDerivAt_leftInverseAlong (h : (P ∘L T).IsInvertible) :
    HasFDerivAt (fun S : E →L[𝕜] F ↦ S.leftInverseAlong P)
      (-(compL 𝕜 F F E (T.leftInverseAlong P) ∘L (compL 𝕜 F E F).flip (T.leftInverseAlong P)))
      T := by
  refine ((hasFDerivAt_id T).leftInverseAlong (hasFDerivAt_const P T) h).congr_fderiv ?_
  ext v f
  simp

end General

section Complex

variable {V E F Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {M : V → E →L[ℂ] F} {P : F →L[ℂ] Y} {z : V}

/-- The real derivative of the left inverses `y ↦ (M y).leftInverseAlong P` of a
real-differentiable family `M` of complex-linear operators, at a point where `P ∘L M z` is
invertible: along `v` it is `-(K ∘L M'(v) ∘L K)`, for `K = (M z).leftInverseAlong P`. -/
theorem HasFDerivAt.leftInverseAlong_of_complex {M' : V →L[ℝ] E →L[ℂ] F}
    (hM : HasFDerivAt M M' z) (h : (P ∘L M z).IsInvertible) :
    HasFDerivAt (fun y ↦ (M y).leftInverseAlong P)
      ((-(compL ℂ F F E ((M z).leftInverseAlong P) ∘L
        (compL ℂ F E F).flip ((M z).leftInverseAlong P))).restrictScalars ℝ ∘L M') z :=
  ((hasFDerivAt_leftInverseAlong h).restrictScalars ℝ).comp z hM

/-- The left inverses `y ↦ (M y).leftInverseAlong P` of a real-differentiable family `M` of
complex-linear operators are real differentiable where `P ∘L M z` is invertible. -/
theorem DifferentiableAt.leftInverseAlong_of_complex (hM : DifferentiableAt ℝ M z)
    (h : (P ∘L M z).IsInvertible) :
    DifferentiableAt ℝ (fun y ↦ (M y).leftInverseAlong P) z :=
  (hM.hasFDerivAt.leftInverseAlong_of_complex h).differentiableAt

/-- The real derivative of the left inverses `y ↦ (M y).leftInverseAlong P` along `v` is
`-(K ∘L DM(v) ∘L K)`, for `K = (M z).leftInverseAlong P`, where `P ∘L M z` is invertible. -/
theorem DifferentiableAt.fderiv_leftInverseAlong_of_complex (hM : DifferentiableAt ℝ M z)
    (h : (P ∘L M z).IsInvertible) (v : V) :
    fderiv ℝ (fun y ↦ (M y).leftInverseAlong P) z v =
      -((M z).leftInverseAlong P ∘L fderiv ℝ M z v ∘L (M z).leftInverseAlong P) := by
  rw [(hM.hasFDerivAt.leftInverseAlong_of_complex h).fderiv]
  simp

/-- The real derivative of the left inverses `y ↦ (M y).leftInverseAlong P` along `v` has norm
at most `‖K‖ ^ 2 ‖DM(v)‖`, for `K = (M z).leftInverseAlong P`, where `P ∘L M z` is
invertible. -/
theorem DifferentiableAt.norm_fderiv_leftInverseAlong_of_complex_apply_le
    (hM : DifferentiableAt ℝ M z) (h : (P ∘L M z).IsInvertible) (v : V) :
    ‖fderiv ℝ (fun y ↦ (M y).leftInverseAlong P) z v‖ ≤
      ‖(M z).leftInverseAlong P‖ ^ 2 * ‖fderiv ℝ M z v‖ := by
  rw [hM.fderiv_leftInverseAlong_of_complex h, norm_neg]
  grw [opNorm_comp_le, opNorm_comp_le]
  exact le_of_eq (by ring)

/-- The left inverses `y ↦ (M y).leftInverseAlong P` of a family `M` of complex-linear operators
that is `C^n` over `ℝ` at `z` are `C^n` over `ℝ` at `z`, where `P ∘L M z` is invertible. -/
theorem ContDiffAt.leftInverseAlong_of_complex {n : WithTop ℕ∞} (hM : ContDiffAt ℝ n M z)
    (h : (P ∘L M z).IsInvertible) :
    ContDiffAt ℝ n (fun y ↦ (M y).leftInverseAlong P) z :=
  ((contDiffAt_id.leftInverseAlong contDiffAt_const h).restrict_scalars ℝ).comp z hM

end Complex

end
