/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.Matrix.Normed
import SymplecticGeometry.Analysis.Matrix.L2OpNorm
import SymplecticGeometry.Analysis.Matrix.LinftyOpNorm
import TauCeti.Analysis.Matrix.Exponential.Log
import TauCeti.Analysis.Matrix.Normed

/-!
# Smoothness of the matrix square root in the entries

Tau Ceti's `Matrix.contDiffOn_sqrt` says that the square root `CFC.sqrt` is `C^k` on the positive
definite matrices, for the ℓ² operator norm `Matrix.Norms.L2Operator`. This file restates it
without a norm on matrices, as a statement on the entries (`Matrix.contDiffOn_sqrt_apply`), and
for the `L∞` operator norm `Matrix.Norms.Operator` (`Matrix.contDiffOn_sqrt_linftyOp`). It moves
between the norms through the entry functions `n → n → 𝕜`, with `Matrix.contDiffOn_l2Op_iff` and
`Matrix.contDiffOn_linftyOp_iff`.

## Main results

* `Matrix.contDiffOn_sqrt_apply`: the entries of `√A` are `C^k` functions of the entries of `A`
  on the positive definite matrices.
* `Matrix.contDiffOn_sqrt_linftyOp`: the square root is `C^k` on the positive definite matrices
  for the `L∞` operator norm.
-/

public section

open scoped ComplexOrder ContDiff MatrixOrder

namespace Matrix

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] {k : ℕ∞ω}

section L2

open scoped Matrix.Norms.L2Operator

open scoped Classical in
/-- The entries of the square root, as functions of the entries of the matrix, are `C^k` on the
positive definite matrices. The statement involves no norm on matrices. -/
theorem contDiffOn_sqrt_apply (i j : n) :
    ContDiffOn 𝕜 k (fun v : n → n → 𝕜 ↦ CFC.sqrt (of v) i j) {v | (of v).PosDef} := by
  let e : (n → n → 𝕜) ≃L[𝕜] Matrix n n 𝕜 := (ofLinearEquiv 𝕜).toContinuousLinearEquiv
  have h : ContDiffOn 𝕜 k (fun v : n → n → 𝕜 ↦ CFC.sqrt (of v)) {v | (of v).PosDef} :=
    contDiffOn_sqrt.comp e.contDiff.contDiffOn fun _ hv ↦ hv
  exact contDiffOn_l2Op_iff.1 h i j

end L2

open scoped Matrix.Norms.Operator

open scoped Classical in
/-- The square root is `C^k` on the positive definite matrices, for the `L∞` operator norm
`Matrix.Norms.Operator`. This is Tau Ceti's `Matrix.contDiffOn_sqrt`, which is stated for the ℓ²
operator norm. -/
theorem contDiffOn_sqrt_linftyOp :
    ContDiffOn 𝕜 k (CFC.sqrt : Matrix n n 𝕜 → Matrix n n 𝕜) {P | P.PosDef} :=
  contDiffOn_linftyOp_iff.2 fun i j ↦ by
    have h := (contDiffOn_sqrt_apply (𝕜 := 𝕜) (k := k) i j).comp
      ((ofContinuousLinearEquiv 𝕜 (m := n) (n := n) (α := 𝕜)).symm.contDiff.contDiffOn
        (s := {P : Matrix n n 𝕜 | P.PosDef})) fun P hP ↦ by
          rwa [Set.mem_ofPred_eq, coe_ofContinuousLinearEquiv_symm, Equiv.apply_symm_apply]
    refine h.congr fun P _ ↦ ?_
    rw [Function.comp_apply, coe_ofContinuousLinearEquiv_symm, Equiv.apply_symm_apply]

end Matrix

end
