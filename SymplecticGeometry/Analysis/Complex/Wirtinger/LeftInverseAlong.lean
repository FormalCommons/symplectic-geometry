/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.LeftInverseAlong
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Analysis.Calculus.FDeriv.LeftInverseAlong

/-!
# Conjugate Wirtinger derivative of a left inverse along a fixed projection

For a fixed complex-linear map `P : F →L[ℂ] Y` and a real-differentiable family
`M : V → E →L[ℂ] F` of complex-linear operators, the left inverses
`y ↦ (M y).leftInverseAlong P` have conjugate Wirtinger derivative
`v ↦ -(K ∘L \bar∂M(v) ∘L K)` at each `z` where `P ∘L M z` is invertible, for
`K = (M z).leftInverseAlong P`. This follows from Tau Ceti's chain rule
`TauCeti.conjWirtingerDeriv_comp`, since `S ↦ S.leftInverseAlong P` is complex differentiable
(`ContinuousLinearMap.hasFDerivAt_leftInverseAlong`). So the conjugate Wirtinger derivative of
the left inverses is at most `‖K‖ ^ 2` times that of `M`: an approximately holomorphic family
with bounded left inverses has approximately holomorphic left inverses.

## Main results

* `TauCeti.conjWirtingerDeriv_leftInverseAlong_apply`: the conjugate Wirtinger derivative of
  `y ↦ (M y).leftInverseAlong P`.
* `TauCeti.norm_conjWirtingerDeriv_leftInverseAlong_le`: the bound `‖K‖ ^ 2 ‖\bar∂M‖` on it.
-/

public section

open ContinuousLinearMap

section Complex

variable {V E F Y : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {M : V → E →L[ℂ] F} {P : F →L[ℂ] Y} {z : V}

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
