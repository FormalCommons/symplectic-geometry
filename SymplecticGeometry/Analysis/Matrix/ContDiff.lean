/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Data.Matrix.Mul

/-!
# Smoothness of affine maps in homogeneous coordinates

For a `2 × 2` matrix `A` over a nontrivially normed field `𝕜`, the homogeneous coordinates
`A *ᵥ ![w, 1]` of the image of the point `w` under the Möbius transformation of `A` are affine in
`w`, so smooth.

## Main results

* `Matrix.contDiff_mulVec_vecCons_one_apply`: each entry of `A *ᵥ ![w, 1]` is smooth in `w`.
-/

public section

open scoped Matrix

namespace Matrix

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- Each entry of the vector `A *ᵥ ![w, 1]`, for a `2 × 2` matrix `A`, is `C^n` in `w`: it is
the affine function `A i 0 * w + A i 1`. -/
theorem contDiff_mulVec_vecCons_one_apply (A : Matrix (Fin 2) (Fin 2) 𝕜) (i : Fin 2)
    {n : WithTop ℕ∞} : ContDiff 𝕜 n fun w : 𝕜 ↦ (A *ᵥ ![w, 1]) i := by
  have h : (fun w : 𝕜 ↦ (A *ᵥ ![w, 1]) i) = fun w ↦ A i 0 * w + A i 1 := by
    ext w
    simp [mulVec, dotProduct, Fin.sum_univ_two]
  rw [h]
  exact (contDiff_const.mul contDiff_id).add contDiff_const

end Matrix

end
