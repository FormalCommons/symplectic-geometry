/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import SymplecticGeometry.Analysis.Normed.Operator.RightInverse
import TauCeti.Analysis.InnerProductSpace.Adjoint

/-!
# Bounded right inverses from a lower bound on the adjoint

Let `T : E →L[𝕜] F` be a continuous linear map from a Hilbert space to a finite-dimensional inner
product space. If the adjoint is bounded below, `ε ‖y‖ ≤ ‖T† y‖` with `ε > 0`, then `T` has a
right inverse of norm at most `ε⁻¹`, namely `T† (T T†)⁻¹`. Hence `ε ≤ (rightInverseNorm T)⁻¹`
when `F` is nontrivial.

The operator `T T†` is invertible by Tau Ceti's `ContinuousLinearMap.isUnit_adjoint_comp_self_iff`
applied to `T†`, since the bound makes `T†` injective. For `w = (T T†)⁻¹ y` the bound
`‖T† w‖ ≤ ε⁻¹ ‖y‖` follows from `‖T† w‖² = re ⟪y, w⟫ ≤ ‖y‖ ‖w‖` and `ε ‖w‖ ≤ ‖T† w‖`.

## Main results

* `ContinuousLinearMap.exists_comp_eq_id_and_norm_le_of_forall_mul_norm_le_norm_adjoint`: a lower
  bound `ε` on `T†` gives a right inverse of `T` of norm at most `ε⁻¹`.
* `ContinuousLinearMap.le_inv_rightInverseNorm_of_forall_mul_norm_le_norm_adjoint`: the same bound
  gives `ε ≤ (rightInverseNorm T)⁻¹` on a nontrivial target.

## References

This is standard linear algebra; it is the step that turns a lower bound on the adjoint of a
derivative into a bounded right inverse in [Auroux1997] and [Donaldson1999].

* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997]
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
-/

public section

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [FiniteDimensional 𝕜 F]

/-- If the adjoint of `T : E →L[𝕜] F`, for a Hilbert space `E` and a finite-dimensional `F`, is
bounded below, `ε ‖y‖ ≤ ‖T† y‖` with `ε > 0`, then `T` has a right inverse of norm at most
`ε⁻¹`. -/
theorem exists_comp_eq_id_and_norm_le_of_forall_mul_norm_le_norm_adjoint (T : E →L[𝕜] F)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ y, ε * ‖y‖ ≤ ‖adjoint T y‖) :
    ∃ g : F →L[𝕜] E, T ∘L g = ContinuousLinearMap.id 𝕜 F ∧ ‖g‖ ≤ ε⁻¹ := by
  have hinj : Function.Injective (adjoint T) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
    have := h y
    rw [hy, norm_zero] at this
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this hε)
  set S := T ∘L adjoint T
  have hS : IsUnit S := by
    simpa [S] using (isUnit_adjoint_comp_self_iff (adjoint T)).2 hinj
  refine ⟨adjoint T ∘L Ring.inverse S, ?_, opNorm_le_bound _ (by positivity) fun y ↦ ?_⟩
  · rw [← comp_assoc]
    exact Ring.mul_inverse_cancel S hS
  rw [comp_apply, inv_mul_eq_div, le_div_iff₀ hε]
  set w := Ring.inverse S y
  have hSw : T (adjoint T w) = y :=
    (comp_apply T (adjoint T) w).symm.trans (apply_ringInverse_apply hS y)
  have hsq : ‖adjoint T w‖ ^ 2 ≤ ‖w‖ * ‖y‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), adjoint_inner_left, hSw]
    exact (RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hw : ε * ‖w‖ ≤ ‖adjoint T w‖ := h w
  rcases (norm_nonneg (adjoint T w)).eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]
    exact norm_nonneg y
  · refine le_of_mul_le_mul_left ?_ h0
    nlinarith [norm_nonneg y]

/-- If the adjoint of `T : E →L[𝕜] F`, for a Hilbert space `E` and a finite-dimensional
nontrivial `F`, satisfies `ε ‖y‖ ≤ ‖T† y‖`, then `ε ≤ (rightInverseNorm T)⁻¹`. -/
theorem le_inv_rightInverseNorm_of_forall_mul_norm_le_norm_adjoint [Nontrivial F]
    (T : E →L[𝕜] F) {ε : ℝ} (h : ∀ y, ε * ‖y‖ ≤ ‖adjoint T y‖) :
    ε ≤ (rightInverseNorm T)⁻¹ := by
  rcases le_or_gt ε 0 with hε | hε
  · exact hε.trans (inv_nonneg.2 (rightInverseNorm_nonneg T))
  obtain ⟨g, hg, hgε⟩ := exists_comp_eq_id_and_norm_le_of_forall_mul_norm_le_norm_adjoint T hε h
  exact le_inv_rightInverseNorm_of_norm_le hg hgε

end ContinuousLinearMap

end
