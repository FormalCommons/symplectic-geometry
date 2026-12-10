/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Instances.Matrix
import TauCeti.Topology.Instances.Matrix

/-!
# Topological facts about matrices

This file complements Mathlib's `Mathlib.Topology.Instances.Matrix`.

## Main results

* `Continuous.isOpen_setOfPred_isUnit_det`: for a continuous family `f` of square matrices over a
  topological field in which points are closed, the parameters `x` at which `f x` is invertible
  form an open set.
* `ContinuousWithinAt.eventually_isUnit_matrix`: such a family that is continuous within `s` at
  `t` and invertible at `t` is invertible at the points of `s` near `t`.
* `Matrix.isOpen_setOfPred_isUnit_det_map_im`: the complex matrices whose imaginary part is
  invertible form an open set.
* `Matrix.isOpen_setOfPred_isUnit_det_toBlocks₂₁`: over a topological field in which points are
  closed, the block matrices whose lower left block is square and invertible form an open set.

## References

This is standard point-set topology; the file follows no source beyond Mathlib's API.
-/

public section

/-- For a continuous family `f` of square matrices over a topological field whose points are
closed, the set of parameters `x` at which the determinant of `f x` is a unit, that is, at which
`f x` is invertible, is open. -/
theorem Continuous.isOpen_setOfPred_isUnit_det {X K n : Type*} [TopologicalSpace X] [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] [Fintype n] [DecidableEq n]
    {f : X → Matrix n n K} (hf : Continuous f) : IsOpen {x | IsUnit (f x).det} := by
  simp only [isUnit_iff_ne_zero]
  exact isOpen_ne_fun hf.matrix_det continuous_const

open scoped Topology in
/-- A family of square matrices over a topological field whose points are closed, continuous
within `s` at `t` and invertible at `t`, is invertible at the points of `s` near `t`. -/
theorem ContinuousWithinAt.eventually_isUnit_matrix {α n K : Type*} [TopologicalSpace α]
    [Fintype n] [DecidableEq n] [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    [T1Space K] {M : α → Matrix n n K} {s : Set α} {t : α} (hM : ContinuousWithinAt M s t)
    (ht : IsUnit (M t)) : ∀ᶠ x in 𝓝[s] t, IsUnit (M x) := by
  filter_upwards [hM.eventually_matrix_det_ne_zero
    ((Matrix.isUnit_iff_isUnit_det _).1 ht).ne_zero] with x hx
  exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hx)

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The complex matrices with invertible imaginary part form an open set. -/
theorem isOpen_setOfPred_isUnit_det_map_im :
    IsOpen {Z : Matrix n n ℂ | IsUnit (Z.map Complex.im).det} :=
  (continuous_id.matrix_map Complex.continuous_im).isOpen_setOfPred_isUnit_det

/-- Over a topological field whose points are closed, the matrices with rows indexed by `m ⊕ n`
and columns by `n ⊕ o` whose square lower left block is invertible form an open set. -/
theorem isOpen_setOfPred_isUnit_det_toBlocks₂₁ {K m o : Type*} [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [T1Space K] :
    IsOpen {M : Matrix (m ⊕ n) (n ⊕ o) K | IsUnit M.toBlocks₂₁.det} :=
  (continuous_id.matrix_submatrix Sum.inr Sum.inl).isOpen_setOfPred_isUnit_det

end Matrix

end
