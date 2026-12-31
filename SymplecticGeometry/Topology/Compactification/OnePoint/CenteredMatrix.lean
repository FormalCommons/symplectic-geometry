/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
public import Mathlib.Topology.Instances.Matrix

/-!
# The centred Möbius coordinates near a point

The matrix `OnePoint.centeredMatrix z` (`Topology/Compactification/OnePoint/ProjectiveLine.lean`)
is the Möbius coordinate centred at `z`. This file records two facts about it:

* the coordinates `adjugate (centeredMatrix c) *ᵥ toHomogeneous z` of a point `z` in the
  coordinate centred at `c` have vanishing first entry exactly when `z = c`
  (`OnePoint.adjugate_centeredMatrix_mulVec_toHomogeneous_zero_eq_zero_iff`);
* at a finite point `a`, the matrix depends continuously on its centre
  (`OnePoint.tendsto_centeredMatrix_coe`); at `∞` it does not.
-/

public section

open Filter Topology Matrix

namespace OnePoint

variable {K : Type*} [Field K]

/-- In the coordinate centred at `c`, the first homogeneous coordinate of a point `z` vanishes
exactly when `z` is the centre. -/
theorem adjugate_centeredMatrix_mulVec_toHomogeneous_zero_eq_zero_iff {c z : OnePoint K} :
    (adjugate (centeredMatrix c) *ᵥ toHomogeneous z) 0 = 0 ↔ z = c := by
  induction c using OnePoint.rec with
  | infty =>
    induction z using OnePoint.rec with
    | infty => simp [adjugate_fin_two]
    | coe b => simp [adjugate_fin_two]
  | coe a =>
    induction z using OnePoint.rec with
    | infty => simp [adjugate_fin_two]
    | coe b => simp [adjugate_fin_two, ← sub_eq_add_neg, sub_eq_zero]

/-- At a finite point `a`, the centred matrix tends to `!![1, a; 0, 1]` as its centre tends
to `a`. -/
theorem tendsto_centeredMatrix_coe {K : Type*} [NontriviallyNormedField K] (a : K) :
    Tendsto centeredMatrix (𝓝 (a : OnePoint K)) (𝓝 !![1, a; 0, 1]) := by
  rw [nhds_coe_eq, tendsto_map'_iff]
  have h : (centeredMatrix ∘ ((↑) : K → OnePoint K)) = fun b ↦ !![1, b; 0, 1] :=
    funext centeredMatrix_coe
  rw [h]
  refine Continuous.tendsto ?_ a
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  exacts [continuous_const, continuous_id, continuous_const, continuous_const]

end OnePoint
