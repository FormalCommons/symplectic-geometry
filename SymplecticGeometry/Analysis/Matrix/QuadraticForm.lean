/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Algebra.CharP.Invertible
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Nondegeneracy of the quadratic form of a nearly symmetric matrix

For a square matrix `H` over a commutative ring in which `2` is invertible, the bilinear form
associated with the quadratic form `H.toQuadraticForm'` is that of the symmetric part
`⅟2 • (H + Hᵀ)`. Over `ℝ` or `ℂ`, if `H` is bounded below, `η * ‖w‖ ≤ ‖H *ᵥ w‖` in the sup norm,
and its antisymmetric part `H - Hᵀ` is small compared with `η`, then the symmetric part is still
injective, so the associated form is separating.

## Main results

* `Matrix.associated_toQuadraticForm'_apply`: the associated form of `H.toQuadraticForm'` at
  `(x, y)` is `⅟2 * ((H + Hᵀ) *ᵥ x ⬝ᵥ y)`.
* `Matrix.separatingLeft_associated_toQuadraticForm'_of_le_norm_mulVec`: if
  `η * ‖w‖ ≤ ‖H *ᵥ w‖` for every `w` and every entry of `H - Hᵀ` has norm at most `δ`, with
  `card n * δ < 2 * η`, then `QuadraticMap.associated H.toQuadraticForm'` is separating.
-/

public section

namespace Matrix

variable {R 𝕜 n : Type*} [Fintype n] [DecidableEq n]

/-- Over a commutative ring in which `2` is invertible, the bilinear form associated with the
quadratic form `H.toQuadraticForm'` of a square matrix `H` is that of the symmetric part
`⅟2 • (H + Hᵀ)`: its value at `(x, y)` is `⅟2 * ((H + Hᵀ) *ᵥ x ⬝ᵥ y)`. -/
theorem associated_toQuadraticForm'_apply [CommRing R] [Invertible (2 : R)] (H : Matrix n n R)
    (x y : n → R) :
    QuadraticMap.associated H.toQuadraticForm' x y = ⅟2 * ((H + Hᵀ) *ᵥ x ⬝ᵥ y) := by
  rw [Matrix.toQuadraticForm', QuadraticMap.associated_toQuadraticMap, Module.End.smul_def,
    Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply', add_mulVec, add_dotProduct,
    mulVec_transpose, ← dotProduct_mulVec, QuadraticMap.half_moduleEnd_apply_eq_half_smul,
    smul_eq_mul, dotProduct_comm (H *ᵥ x), add_comm]

variable [RCLike 𝕜]

/-- **A nearly symmetric matrix bounded below has a nondegenerate quadratic form.** Let `H` be a
square matrix over `𝕜 = ℝ` or `ℂ` with `η * ‖w‖ ≤ ‖H *ᵥ w‖` for every vector `w` (sup norm),
and with every entry of `H - Hᵀ` of norm at most `δ`, where `card n * δ < 2 * η`. Then the
bilinear form associated with `H.toQuadraticForm'` is separating. -/
theorem separatingLeft_associated_toQuadraticForm'_of_le_norm_mulVec {H : Matrix n n 𝕜}
    {η δ : ℝ} (hH : ∀ w, η * ‖w‖ ≤ ‖H *ᵥ w‖) (hδ : ∀ i j, ‖(H - Hᵀ) i j‖ ≤ δ)
    (hlt : Fintype.card n * δ < 2 * η) :
    (QuadraticMap.associated H.toQuadraticForm').SeparatingLeft := by
  intro x hx
  have hsym : (H + Hᵀ) *ᵥ x = 0 := by
    rw [← dotProduct_eq_zero_iff]
    intro y
    simpa [associated_toQuadraticForm'_apply] using hx y
  by_contra hx0
  have hn : Nonempty n := by
    by_contra h
    exact hx0 (funext fun i ↦ (h ⟨i⟩).elim)
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ hn.some hn.some)
  have hbound : ‖(H - Hᵀ) *ᵥ x‖ ≤ Fintype.card n * δ * ‖x‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦ ?_
    calc ‖((H - Hᵀ) *ᵥ x) i‖ ≤ ∑ j, ‖(H - Hᵀ) i j‖ * ‖x j‖ := by
          simp only [mulVec, dotProduct]
          exact (norm_sum_le _ _).trans (by simp)
      _ ≤ ∑ _j : n, δ * ‖x‖ := by
          gcongr with j
          · exact hδ i j
          · exact norm_le_pi_norm x j
      _ = _ := by simp [mul_assoc]
  -- Since `Hᵀ *ᵥ x = -(H *ᵥ x)`, the antisymmetric part sends `x` to `2 • H *ᵥ x`.
  have h2 : (H - Hᵀ) *ᵥ x = (2 : 𝕜) • (H *ᵥ x) := by
    rw [sub_mulVec, two_smul, eq_neg_of_add_eq_zero_right ((add_mulVec _ _ _).symm.trans hsym)]
    abel
  have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have := hH x
  rw [h2, norm_smul, RCLike.norm_two] at hbound
  nlinarith

end Matrix

end
