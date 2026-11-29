/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import SymplecticGeometry.Analysis.Normed.Lp.PiLp

/-!
# Coordinates of adjoints on Euclidean spaces

For a continuous linear map `f` from `EuclideanSpace 𝕜 ι` to `EuclideanSpace 𝕜 κ`, the coordinate
`c` of the adjoint `f† w` (`ContinuousLinearMap.adjoint f`) is the inner product of
`f (single c 1)` with `w`. In matrix terms, the entries of the conjugate transpose of a matrix are
read off from the columns of the matrix.

For a map `B` into `EuclideanSpace 𝕜 (Fin 2)` whose adjoint is small on a vector `y`, the two rows
of `B` are nearly proportional: if `|y a| ≤ |y b|`, row `b` is close to a multiple of row `a`.

## Main results

* `ContinuousLinearMap.adjoint_apply_apply`: `f† w c = ⟪f (single c 1), w⟫`.
* `ContinuousLinearMap.norm_proj_comp_sub_smul_proj_comp_mul_le`: for `y ∈ 𝕜²` with
  `|y a| ≤ |y b|`, the norm of row `b` of `B` minus `-conj (y a) / conj (y b)` times row `a`,
  times `‖y‖`, is at most `2 ‖B† y‖`.
-/

public section

namespace ContinuousLinearMap

variable {𝕜 ι κ : Type*} [RCLike 𝕜] [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The coordinate `c` of the adjoint `f† w` is the inner product of the image under `f` of the
unit vector at `c` with `w`. -/
theorem adjoint_apply_apply (f : EuclideanSpace 𝕜 ι →L[𝕜] EuclideanSpace 𝕜 κ)
    (w : EuclideanSpace 𝕜 κ) (c : ι) :
    adjoint f w c = inner 𝕜 (f (EuclideanSpace.single c 1)) w := by
  rw [← adjoint_inner_right, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Let `y ∈ 𝕜²` with `|y a| ≤ |y b|` for the two indices `a ≠ b`, and `B : E → 𝕜²`. Then row `b`
of `B` minus `λ` times row `a`, for `λ = -conj (y a) / conj (y b)`, has norm times `‖y‖` at most
`2 ‖B† y‖`. -/
theorem norm_proj_comp_sub_smul_proj_comp_mul_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (B : E →L[𝕜] EuclideanSpace 𝕜 (Fin 2)) (y : EuclideanSpace 𝕜 (Fin 2))
    {a b : Fin 2} (hab : a ≠ b) (hy : ‖y a‖ ≤ ‖y b‖) :
    ‖(EuclideanSpace.proj b).comp B -
        (-(starRingEnd 𝕜 (y a) / starRingEnd 𝕜 (y b))) • (EuclideanSpace.proj a).comp B‖ *
      ‖y‖ ≤ 2 * ‖adjoint B y‖ := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  have hrest (c : Fin 2) (hc : c ≠ a ∧ c ≠ b) : False := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have hy2 : ‖y‖ ≤ 2 * ‖y b‖ := by
    refine (PiLp.norm_le_card_mul_of_norm_apply_le (B := ‖y b‖) fun c ↦ ?_).trans_eq (by simp)
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  have hyb' : 0 < ‖y b‖ := by
    have := norm_pos_iff.2 hy0
    linarith
  have hcb : starRingEnd 𝕜 (y b) ≠ 0 := by simpa using norm_pos_iff.1 hyb'
  set D := (EuclideanSpace.proj b).comp B -
    (-(starRingEnd 𝕜 (y a) / starRingEnd 𝕜 (y b))) • (EuclideanSpace.proj a).comp B
  have hD : ‖D‖ ≤ ‖adjoint B y‖ / ‖y b‖ := by
    refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hinner : inner 𝕜 y (B x) =
        starRingEnd 𝕜 (y a) * B x a + starRingEnd 𝕜 (y b) * B x b := by
      rw [PiLp.inner_apply, Fintype.sum_eq_add a b hab fun c hc ↦ (hrest c hc).elim]
      simp [mul_comm]
    have key : starRingEnd 𝕜 (y b) * D x = inner 𝕜 (adjoint B y) x := by
      rw [adjoint_inner_left, hinner]
      simp only [D, sub_apply, smul_apply, coe_comp, Function.comp_apply,
        EuclideanSpace.coe_proj, smul_eq_mul]
      field_simp
      ring
    have hn : ‖y b‖ * ‖D x‖ ≤ ‖adjoint B y‖ * ‖x‖ := by
      have := norm_inner_le_norm (𝕜 := 𝕜) (adjoint B y) x
      rwa [← key, norm_mul, RCLike.norm_conj] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hyb']
    linarith
  calc ‖D‖ * ‖y‖ ≤ ‖adjoint B y‖ / ‖y b‖ * (2 * ‖y b‖) :=
        mul_le_mul hD hy2 (norm_nonneg _) (by positivity)
    _ = 2 * ‖adjoint B y‖ := by field_simp

end ContinuousLinearMap

end
