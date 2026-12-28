/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import TauCeti.Analysis.Analytic.Uniqueness

/-!
# Pairs of vectors with nonzero determinant are dense

For two distinct indices `i ≠ j` of a finite type, the families `m : ι → Fin 2 → 𝕜` of vectors
in the plane over `𝕜 = ℝ` or `ℂ` for which `m i` and `m j` are independent, that is the matrix
with rows `m i` and `m j` has nonzero determinant, form a dense set
(`Matrix.dense_setOf_det_ne_zero`). The determinant is a polynomial, hence analytic, function of `m`
that does not vanish identically, so this is Tau Ceti's `AnalyticOnNhd.dense_setOf_ne_zero`.
-/

public section

open Set

namespace Matrix

/-- **Independent pairs of vectors are dense.** For distinct indices `i ≠ j`, the families
`m : ι → Fin 2 → 𝕜` for which the matrix with rows `m i` and `m j` has nonzero determinant form a
dense set. -/
theorem dense_setOf_det_ne_zero {𝕜 ι : Type*} [RCLike 𝕜] [Finite ι] {i j : ι} (hij : i ≠ j) :
    Dense {m : ι → Fin 2 → 𝕜 | (Matrix.of ![m i, m j]).det ≠ 0} := by
  classical
  have := Fintype.ofFinite ι
  have ha (k : ι) (l : Fin 2) : AnalyticOnNhd 𝕜 (fun m : ι → Fin 2 → 𝕜 ↦ m k l) univ :=
    ((ContinuousLinearMap.proj l).comp
      (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : ι ↦ Fin 2 → 𝕜) k)).analyticOnNhd univ
  have han : AnalyticOnNhd 𝕜 (fun m : ι → Fin 2 → 𝕜 ↦ (Matrix.of ![m i, m j]).det) univ := by
    simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ((ha i 0).mul (ha j 1)).sub ((ha i 1).mul (ha j 0))
  refine han.dense_setOf_ne_zero (z₀ := fun k ↦ if k = i then ![1, 0] else ![0, 1]) ?_
  simp [Matrix.det_fin_two, hij.symm]

end Matrix

end
