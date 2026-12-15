/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-!
# The vector dual to a linear form, through the inverse Gram matrix

Let `B` be a bilinear form on a module `M` over a commutative ring, and `b` a finite basis of `M`
whose Gram matrix `G = BilinForm.toMatrix b B` has an invertible determinant. For a linear form
`ξ` on `M`, the vector `u = ∑ᵢⱼ G⁻¹ᵢⱼ ξ(bᵢ) bⱼ` satisfies `B u = ξ`
(`LinearMap.BilinForm.apply_sum_inv_toMatrix_smul`). No symmetry of `B` is needed. The dual
statement, which recovers the coordinates of a vector from its pairings with the basis, is Tau
Ceti's `LinearMap.repr_eq_sum_inv_toMatrix₂_mul_apply`.

For a continuous bilinear form `B` over a normed field, the matrix of the bilinear form underlying
`B` is the Gram matrix `(B bᵢ bⱼ)ᵢⱼ` (`LinearMap.BilinForm.toMatrix_toLinearMap₁₂`).
-/

public section

namespace LinearMap.BilinForm

open Module
open scoped Matrix

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Fintype ι] [DecidableEq ι]

/-- **The vector dual to a linear form.** If the Gram matrix `G` of a bilinear form `B` in a basis
`b` has an invertible determinant, then for every linear form `ξ` the vector
`∑ᵢⱼ G⁻¹ᵢⱼ ξ(bᵢ) bⱼ` is sent to `ξ` by `B`. -/
theorem apply_sum_inv_toMatrix_smul (B : LinearMap.BilinForm R M) (b : Basis ι R M)
    (hB : IsUnit (toMatrix b B).det) (ξ : M →ₗ[R] R) :
    B (∑ i, ∑ j, (toMatrix b B)⁻¹ i j • ξ (b i) • b j) = ξ := by
  set G := toMatrix b B
  have hG : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul _ hB
  refine b.ext fun c ↦ ?_
  have h (i : ι) : ∑ j, G⁻¹ i j * B (b j) (b c) = (1 : Matrix ι ι R) i c := by
    simp only [← hG, Matrix.mul_apply, G, toMatrix_apply]
  simp only [_root_.map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  simp_rw [mul_left_comm (G⁻¹ _ _), ← Finset.mul_sum, h, Matrix.one_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The matrix in a basis `b` of the bilinear form underlying a continuous bilinear form `B` is
the Gram matrix `(B bᵢ bⱼ)ᵢⱼ`. -/
theorem toMatrix_toLinearMap₁₂ {𝕜 V : Type*} [NormedField 𝕜] [AddCommGroup V] [Module 𝕜 V]
    [TopologicalSpace V] (B : V →L[𝕜] V →L[𝕜] 𝕜) (b : Basis ι 𝕜 V) :
    toMatrix b B.toLinearMap₁₂ = Matrix.of fun i j ↦ B (b i) (b j) := by
  ext i j
  rw [toMatrix_apply, Matrix.of_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply]

end LinearMap.BilinForm

end
