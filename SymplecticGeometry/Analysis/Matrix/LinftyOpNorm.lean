/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Normed

/-!
# Smoothness of matrix-valued maps under the `L∞` operator norm

Under the `L∞` operator norm `Matrix.Norms.Operator`, a map `f : E → Matrix m n F` into matrices
whose entries lie in a normed space `F` over `𝕜` is `C^k` over `𝕜` exactly when each entry
`fun x ↦ f x i j` is. The entries may lie in a larger field than `𝕜`: this covers, for
instance, real smoothness of maps into complex matrices.

The topology of the `L∞` operator norm is the entrywise topology, so Tau Ceti's
`Matrix.ofContinuousLinearEquiv` identifies `Matrix m n F` with `m → n → F` as normed spaces up
to a continuous linear equivalence. Composing with it and applying `contDiffWithinAt_pi` twice
gives the criteria; this follows `Matrix.contDiffWithinAt_l2Op_iff`, which does the same for the
ℓ² operator norm, and Mathlib's `contDiffWithinAt_piLp`.

## Main results

* `Matrix.contDiffWithinAt_linftyOp_iff`, `Matrix.contDiffAt_linftyOp_iff`,
  `Matrix.contDiffOn_linftyOp_iff`, `Matrix.contDiff_linftyOp_iff`: under
  `Matrix.Norms.Operator`, a matrix-valued map is `C^k` exactly when each of its entries is.
-/

public section

namespace Matrix

open scoped Matrix.Norms.Operator

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {m n : Type*} [Fintype m] [Fintype n]
  {k : WithTop ℕ∞} {f : E → Matrix m n F} {s : Set E} {x : E}

/-- Under the `L∞` operator norm, a matrix-valued map is `C^k` within `s` at `x` if and only if
each of its entries is. -/
theorem contDiffWithinAt_linftyOp_iff :
    ContDiffWithinAt 𝕜 k f s x ↔ ∀ i j, ContDiffWithinAt 𝕜 k (fun y ↦ f y i j) s x := by
  rw [← (ofContinuousLinearEquiv 𝕜).symm.comp_contDiffWithinAt_iff, contDiffWithinAt_pi]
  simp only [contDiffWithinAt_pi, Function.comp_def, coe_ofContinuousLinearEquiv_symm,
    of_symm_apply]

/-- Under the `L∞` operator norm, a matrix-valued map is `C^k` at `x` if and only if each of its
entries is. -/
theorem contDiffAt_linftyOp_iff :
    ContDiffAt 𝕜 k f x ↔ ∀ i j, ContDiffAt 𝕜 k (fun y ↦ f y i j) x := by
  simp_rw [← contDiffWithinAt_univ, contDiffWithinAt_linftyOp_iff]

/-- Under the `L∞` operator norm, a matrix-valued map is `C^k` on `s` if and only if each of its
entries is. -/
theorem contDiffOn_linftyOp_iff :
    ContDiffOn 𝕜 k f s ↔ ∀ i j, ContDiffOn 𝕜 k (fun y ↦ f y i j) s := by
  simp only [ContDiffOn, contDiffWithinAt_linftyOp_iff]
  exact ⟨fun h i j y hy ↦ h y hy i j, fun h y hy i j ↦ h i j y hy⟩

/-- Under the `L∞` operator norm, a matrix-valued map is `C^k` if and only if each of its
entries is. -/
theorem contDiff_linftyOp_iff :
    ContDiff 𝕜 k f ↔ ∀ i j, ContDiff 𝕜 k fun y ↦ f y i j := by
  simp_rw [← contDiffOn_univ, contDiffOn_linftyOp_iff]

end Matrix

end
