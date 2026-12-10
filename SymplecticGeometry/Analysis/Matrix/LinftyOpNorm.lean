/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Normed

/-!
# Smoothness and analyticity of matrix-valued maps under the `L∞` operator norm

Under the `L∞` operator norm `Matrix.Norms.Operator`, a map `f : E → Matrix m n F` into matrices
whose entries lie in a normed space `F` over `𝕜` is `C^k` over `𝕜` exactly when each entry
`fun x ↦ f x i j` is, and analytic over `𝕜` exactly when each entry is. The entries may lie in a
larger field than `𝕜`: this covers, for instance, real smoothness of maps into complex matrices.

The topology of the `L∞` operator norm is the entrywise topology, so Tau Ceti's
`Matrix.ofContinuousLinearEquiv` identifies `Matrix m n F` with `m → n → F` as normed spaces up
to a continuous linear equivalence. Composing with it and applying `contDiffWithinAt_pi` twice
gives the `C^k` criteria; this follows `Matrix.contDiffWithinAt_l2Op_iff`, which does the same
for the ℓ² operator norm, and Mathlib's `contDiffWithinAt_piLp`. The analytic criteria go the
same way, with Mathlib's `analyticWithinAt_pi_iff` in place of `contDiffWithinAt_pi`.

## Main results

* `Matrix.contDiffWithinAt_linftyOp_iff`, `Matrix.contDiffAt_linftyOp_iff`,
  `Matrix.contDiffOn_linftyOp_iff`, `Matrix.contDiff_linftyOp_iff`: under
  `Matrix.Norms.Operator`, a matrix-valued map is `C^k` exactly when each of its entries is.
* `Matrix.analyticWithinAt_linftyOp_iff`, `Matrix.analyticAt_linftyOp_iff`,
  `Matrix.analyticOn_linftyOp_iff`, `Matrix.analyticOnNhd_linftyOp_iff`: under
  `Matrix.Norms.Operator`, a matrix-valued map is analytic exactly when each of its entries is.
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

/-- Under the `L∞` operator norm, a matrix-valued map is analytic within `s` at `x` if and only if
each of its entries is. -/
theorem analyticWithinAt_linftyOp_iff :
    AnalyticWithinAt 𝕜 f s x ↔ ∀ i j, AnalyticWithinAt 𝕜 (fun y ↦ f y i j) s x := by
  have hf : f = ofContinuousLinearEquiv 𝕜 ∘ fun y i j ↦ f y i j := by
    ext y i j
    simp
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := ((ofContinuousLinearEquiv 𝕜).symm.analyticAt (f x)).comp_analyticWithinAt h
    rw [hf, ← Function.comp_assoc, ContinuousLinearEquiv.symm_comp_self, Function.id_comp] at h'
    exact fun i ↦ analyticWithinAt_pi_iff.1 (analyticWithinAt_pi_iff.1 h' i)
  · rw [hf]
    exact ((ofContinuousLinearEquiv 𝕜).analyticAt _).comp_analyticWithinAt
      (.pi fun i ↦ .pi (h i))

/-- Under the `L∞` operator norm, a matrix-valued map is analytic at `x` if and only if each of its
entries is. -/
theorem analyticAt_linftyOp_iff :
    AnalyticAt 𝕜 f x ↔ ∀ i j, AnalyticAt 𝕜 (fun y ↦ f y i j) x := by
  simp_rw [← analyticWithinAt_univ, analyticWithinAt_linftyOp_iff]

/-- Under the `L∞` operator norm, a matrix-valued map is analytic on `s`, in the sense of
`AnalyticOn`, if and only if each of its entries is. -/
theorem analyticOn_linftyOp_iff :
    AnalyticOn 𝕜 f s ↔ ∀ i j, AnalyticOn 𝕜 (fun y ↦ f y i j) s := by
  simp only [AnalyticOn, analyticWithinAt_linftyOp_iff]
  exact ⟨fun h i j y hy ↦ h y hy i j, fun h y hy i j ↦ h i j y hy⟩

/-- Under the `L∞` operator norm, a matrix-valued map is analytic at every point of `s` if and
only if each of its entries is. -/
theorem analyticOnNhd_linftyOp_iff :
    AnalyticOnNhd 𝕜 f s ↔ ∀ i j, AnalyticOnNhd 𝕜 (fun y ↦ f y i j) s := by
  simp only [AnalyticOnNhd, analyticAt_linftyOp_iff]
  exact ⟨fun h i j y hy ↦ h y hy i j, fun h y hy i j ↦ h i j y hy⟩

end Matrix

end
