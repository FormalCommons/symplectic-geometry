/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import SymplecticGeometry.Analysis.Convex.OrderedSimplex
import SymplecticGeometry.Analysis.Convex.OrderPolytope

/-!
# The curve of a point of the cube in the simplex

On a flow line of `Floer.simplexFlowField n` in the simplex `orderPolytope (Fin n)`, consecutive
coordinates satisfy `tan (π y_j / 2) = r_j * tan (π y_(j+1) / 2)`, where `r_j` is the ratio
`Floer.SimplexFlowLine.ratio` of the line. Clearing the denominators gives an equation that
still makes sense where a coordinate equals `1`. For `x : Fin (n - 1) → ℝ`, the set
`Floer.cubeCurve x` consists of the points `y` of the simplex with

`sin (π y_j / 2) * cos (π y_(j+1) / 2) = x j * cos (π y_j / 2) * sin (π y_(j+1) / 2)`

for every `j : Fin (n - 1)`, where `j` and `j + 1` are read in `Fin n`.

This file gives its membership lemma (`Floer.mem_cubeCurve_iff`), shows that it is closed and
compact for every `x` (`Floer.isClosed_cubeCurve`, `Floer.isCompact_cubeCurve`), that it contains
the vertices `0` and `n` of the simplex (`Floer.simplexVertex_zero_mem_cubeCurve`,
`Floer.simplexVertex_last_mem_cubeCurve`), and treats the cases `n ≤ 1`, where there are no
equations and the curve is the whole simplex (`Floer.cubeCurve_of_le_one`), a single point when
`n = 0` (`Floer.cubeCurve_zero`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016]
-/

public section

open Set Real TauCeti

namespace SymplecticGeometry

namespace Floer

variable {n : ℕ}

/-- The **curve of `x`** in the simplex `orderPolytope (Fin n)`, for `x : Fin (n - 1) → ℝ`: the
points `y` of the simplex with
`sin (π y_j / 2) * cos (π y_(j+1) / 2) = x j * cos (π y_j / 2) * sin (π y_(j+1) / 2)` for every
`j : Fin (n - 1)`, where `j` and `j + 1` are read in `Fin n`. -/
noncomputable def cubeCurve (x : Fin (n - 1) → ℝ) : Set (Fin n → ℝ) :=
  {y | y ∈ orderPolytope (Fin n) ∧ ∀ j : Fin (n - 1),
    sin (π * y ⟨j, by omega⟩ / 2) * cos (π * y ⟨j + 1, by omega⟩ / 2) =
      x j * cos (π * y ⟨j, by omega⟩ / 2) * sin (π * y ⟨j + 1, by omega⟩ / 2)}

theorem mem_cubeCurve_iff {x : Fin (n - 1) → ℝ} {y : Fin n → ℝ} :
    y ∈ cubeCurve x ↔ y ∈ orderPolytope (Fin n) ∧ ∀ j : Fin (n - 1),
      sin (π * y ⟨j, by omega⟩ / 2) * cos (π * y ⟨j + 1, by omega⟩ / 2) =
        x j * cos (π * y ⟨j, by omega⟩ / 2) * sin (π * y ⟨j + 1, by omega⟩ / 2) :=
  Iff.rfl

theorem cubeCurve_subset_orderPolytope (x : Fin (n - 1) → ℝ) :
    cubeCurve x ⊆ orderPolytope (Fin n) :=
  fun _ hy ↦ hy.1

theorem isClosed_cubeCurve (x : Fin (n - 1) → ℝ) : IsClosed (cubeCurve x) := by
  have hc (k : Fin n) (f : ℝ → ℝ) (hf : Continuous f) :
      Continuous fun y : Fin n → ℝ ↦ f (π * y k / 2) :=
    hf.comp ((continuous_const.mul (continuous_apply k)).div_const 2)
  rw [cubeCurve, ofPred_and, ofPred_mem_eq, ofPred_forall]
  refine isClosed_orderPolytope.inter (isClosed_iInter fun j ↦ isClosed_eq ?_ ?_)
  · exact (hc _ _ continuous_sin).mul (hc _ _ continuous_cos)
  · exact (continuous_const.mul (hc _ _ continuous_cos)).mul (hc _ _ continuous_sin)

theorem isCompact_cubeCurve (x : Fin (n - 1) → ℝ) : IsCompact (cubeCurve x) :=
  isCompact_orderPolytope.of_isClosed_subset (isClosed_cubeCurve x)
    (cubeCurve_subset_orderPolytope x)

/-- The vertex `0` of the simplex, the origin, lies on every curve `cubeCurve x`. -/
theorem simplexVertex_zero_mem_cubeCurve (x : Fin (n - 1) → ℝ) :
    simplexVertex n 0 ∈ cubeCurve x := by
  refine ⟨simplexVertex_mem n 0, fun j ↦ ?_⟩
  simp [simplexVertex_zero]

/-- The vertex `n` of the simplex, the point with all coordinates `1`, lies on every curve
`cubeCurve x`. -/
theorem simplexVertex_last_mem_cubeCurve (x : Fin (n - 1) → ℝ) :
    simplexVertex n (Fin.last n) ∈ cubeCurve x := by
  refine ⟨simplexVertex_mem n _, fun j ↦ ?_⟩
  simp [simplexVertex_last]

theorem cubeCurve_nonempty (x : Fin (n - 1) → ℝ) : (cubeCurve x).Nonempty :=
  ⟨_, simplexVertex_zero_mem_cubeCurve x⟩

/-- For `n ≤ 1` there are no equations, so the curve is the whole simplex. -/
theorem cubeCurve_of_le_one (hn : n ≤ 1) (x : Fin (n - 1) → ℝ) :
    cubeCurve x = orderPolytope (Fin n) := by
  have : IsEmpty (Fin (n - 1)) := by rw [show n - 1 = 0 by omega]; infer_instance
  ext y
  simp [mem_cubeCurve_iff]

/-- For `n = 0` the curve is the single point of the simplex. -/
theorem cubeCurve_zero (x : Fin (0 - 1) → ℝ) :
    cubeCurve x = {simplexVertex 0 0} := by
  ext y
  simp [Subsingleton.elim y (simplexVertex 0 0), simplexVertex_zero_mem_cubeCurve]

end Floer

end SymplecticGeometry

end
