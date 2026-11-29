/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.LeftInverseAlong
public import TauCeti.Analysis.Complex.Wirtinger.Basic

/-!
# Derivatives of a left inverse along a fixed projection

For a fixed continuous linear map `P : F →L[𝕜] Y` and an operator `T : E →L[𝕜] F` with
`P ∘L T` invertible, the left inverse `K = T.leftInverseAlong P = (P ∘L T)⁻¹ ∘L P` of `T`
depends differentiably on `T`, with derivative `v ↦ -(K ∘L v ∘L K)`
(`ContinuousLinearMap.hasFDerivAt_leftInverseAlong`). Over `ℂ` this map is complex
differentiable, so for a real-differentiable family `M : V → E →L[ℂ] F` of complex-linear
operators, the family of left inverses `y ↦ (M y).leftInverseAlong P` is real differentiable
where `P ∘L M y` is invertible, its derivative is `v ↦ -(K ∘L DM(v) ∘L K)`, and its conjugate
Wirtinger derivative is `v ↦ -(K ∘L \bar∂M(v) ∘L K)`. In particular the derivative and the
conjugate Wirtinger derivative of the left inverses are bounded by `‖K‖ ^ 2` times those of `M`:
an approximately holomorphic family with bounded left inverses has approximately holomorphic
left inverses.

## Main results

* `ContinuousLinearMap.hasFDerivAt_leftInverseAlong`: the derivative of
  `S ↦ S.leftInverseAlong P` at `T`, the case of the identity family and a constant `P` of
  Tau Ceti's `HasFDerivAt.leftInverseAlong`.
* `HasFDerivAt.leftInverseAlong_of_complex`, `DifferentiableAt.leftInverseAlong_of_complex`,
  `DifferentiableAt.fderiv_leftInverseAlong_of_complex`,
  `DifferentiableAt.norm_fderiv_leftInverseAlong_of_complex_apply_le`: the real derivative of
  `y ↦ (M y).leftInverseAlong P` and the bound `‖K‖ ^ 2 ‖DM(v)‖` on it.
* `TauCeti.conjWirtingerDeriv_leftInverseAlong_apply`,
  `TauCeti.norm_conjWirtingerDeriv_leftInverseAlong_le`: its conjugate Wirtinger derivative, by
  Tau Ceti's chain rule `TauCeti.conjWirtingerDeriv_comp`, and the bound `‖K‖ ^ 2 ‖\bar∂M‖`.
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

variable {V E F Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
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

/-- **The conjugate Wirtinger derivative of a left inverse.** For a real-differentiable family
`M` of complex-linear operators and a point where `P ∘L M z` is invertible, the conjugate
Wirtinger derivative of `y ↦ (M y).leftInverseAlong P` along `v` is `-(K ∘L \bar∂M(v) ∘L K)`,
for `K = (M z).leftInverseAlong P`. -/
theorem TauCeti.conjWirtingerDeriv_leftInverseAlong_apply (hM : DifferentiableAt ℝ M z)
    (h : (P ∘L M z).IsInvertible) (v : V) :
    conjWirtingerDeriv (fun y ↦ (M y).leftInverseAlong P) z v =
      -((M z).leftInverseAlong P ∘L conjWirtingerDeriv M z v ∘L (M z).leftInverseAlong P) := by
  have hΦ := hasFDerivAt_leftInverseAlong h
  rw [← Function.comp_def (fun S : E →L[ℂ] F ↦ S.leftInverseAlong P) M,
    conjWirtingerDeriv_comp hΦ.differentiableAt hM, hΦ.fderiv]
  simp

/-- **Left inverses of an approximately holomorphic family.** For a real-differentiable family
`M` of complex-linear operators and a point where `P ∘L M z` is invertible, the conjugate
Wirtinger derivative of `y ↦ (M y).leftInverseAlong P` has norm at most `‖K‖ ^ 2 ‖\bar∂M‖`, for
`K = (M z).leftInverseAlong P`. -/
theorem TauCeti.norm_conjWirtingerDeriv_leftInverseAlong_le (hM : DifferentiableAt ℝ M z)
    (h : (P ∘L M z).IsInvertible) :
    ‖conjWirtingerDeriv (fun y ↦ (M y).leftInverseAlong P) z‖ ≤
      ‖(M z).leftInverseAlong P‖ ^ 2 * ‖conjWirtingerDeriv M z‖ := by
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [conjWirtingerDeriv_leftInverseAlong_apply hM h, norm_neg]
  grw [opNorm_comp_le, opNorm_comp_le, le_opNorm]
  exact le_of_eq (by ring)

end Complex

end
