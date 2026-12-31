/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Möbius images of discs in homogeneous coordinates

Let `M` be an invertible `2 × 2` matrix over a normed field `𝕜`, and write
`![a, b] = M *ᵥ OnePoint.toHomogeneous z` for the coordinates of a point `z` of `OnePoint 𝕜`
moved by `M`. These are homogeneous coordinates of the image `g • z` of `z` under the Möbius
transformation `g = GeneralLinearGroup.mkOfDetNeZero M hM`, so inequalities between `‖a‖` and
`‖b‖` say where `g • z` lies with respect to a disc around `0`:

* `g • z` lies in the open disc of radius `ρ` exactly when `‖a‖ < ρ * ‖b‖`
  (`OnePoint.mkOfDetNeZero_smul_mem_image_coe_ball_iff`);
* for `0 < s`, `g • z` lies in the closed disc of radius `t / s` exactly when `s * ‖a‖ ≤ t * ‖b‖`
  (`OnePoint.mkOfDetNeZero_smul_mem_image_coe_closedBall_iff`).

Over a proper nontrivially normed field, Möbius transformations are homeomorphisms of
`OnePoint 𝕜` (Tau Ceti's `OnePoint.instContinuousConstSMulGL`). So the points with
`ρ * ‖b‖ ≤ ‖a‖`, those whose image avoids an open disc, form a closed set
(`OnePoint.isClosed_setOf_mul_norm_mulVec_toHomogeneous_le`), and for `0 < s` the points with
`t * ‖b‖ < s * ‖a‖`, those whose image avoids a closed disc, form an open set
(`OnePoint.isOpen_setOf_mul_norm_mulVec_toHomogeneous_lt`). These are the shapes in which the cores
and the necks of a tree of spheres are written.
-/

public section

open Metric
open scoped Matrix

namespace OnePoint

section NormedField

variable {𝕜 : Type*} [NormedField 𝕜] [DecidableEq 𝕜] {M : Matrix (Fin 2) (Fin 2) 𝕜}

/-- **A Möbius image in an open disc, in homogeneous coordinates.** For an invertible matrix `M`,
the image of `z` under `M` lies in the open disc of radius `ρ` around `0` exactly when the
coordinates `![a, b] = M *ᵥ toHomogeneous z` satisfy `‖a‖ < ρ * ‖b‖`. -/
theorem mkOfDetNeZero_smul_mem_image_coe_ball_iff (hM : M.det ≠ 0) (z : OnePoint 𝕜) {ρ : ℝ} :
    Matrix.GeneralLinearGroup.mkOfDetNeZero M hM • z ∈ ((↑) : 𝕜 → OnePoint 𝕜) '' ball 0 ρ ↔
      ‖(M *ᵥ toHomogeneous z) 0‖ < ρ * ‖(M *ᵥ toHomogeneous z) 1‖ := by
  rw [← ofHomogeneous_mulVec_toHomogeneous, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
    ofHomogeneous_mem_image_coe_ball_iff]

/-- **A Möbius image in a closed disc, in homogeneous coordinates.** For an invertible matrix `M`
and `0 < s`, the image of `z` under `M` lies in the closed disc of radius `t / s` around `0`
exactly when the coordinates `![a, b] = M *ᵥ toHomogeneous z` satisfy `s * ‖a‖ ≤ t * ‖b‖`. -/
theorem mkOfDetNeZero_smul_mem_image_coe_closedBall_iff (hM : M.det ≠ 0) (z : OnePoint 𝕜)
    {s t : ℝ} (hs : 0 < s) :
    Matrix.GeneralLinearGroup.mkOfDetNeZero M hM • z ∈
        ((↑) : 𝕜 → OnePoint 𝕜) '' closedBall 0 (t / s) ↔
      s * ‖(M *ᵥ toHomogeneous z) 0‖ ≤ t * ‖(M *ᵥ toHomogeneous z) 1‖ := by
  have hne : M *ᵥ toHomogeneous z ≠ 0 := fun h ↦
    toHomogeneous_ne_zero z (Matrix.eq_zero_of_mulVec_eq_zero hM h)
  rw [← ofHomogeneous_mulVec_toHomogeneous, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
    ofHomogeneous_mem_image_coe_closedBall_iff hne hs]

end NormedField

section Proper

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [ProperSpace 𝕜]
  {M : Matrix (Fin 2) (Fin 2) 𝕜}

/-- **Points whose Möbius image avoids an open disc form a closed set.** For an invertible matrix
`M`, the points `z` whose coordinates `![a, b] = M *ᵥ toHomogeneous z` satisfy `ρ * ‖b‖ ≤ ‖a‖`
form a closed subset of `OnePoint 𝕜`. -/
theorem isClosed_setOf_mul_norm_mulVec_toHomogeneous_le (hM : M.det ≠ 0) (ρ : ℝ) :
    IsClosed {z : OnePoint 𝕜 |
      ρ * ‖(M *ᵥ toHomogeneous z) 1‖ ≤ ‖(M *ᵥ toHomogeneous z) 0‖} := by
  classical
  have : {z : OnePoint 𝕜 | ρ * ‖(M *ᵥ toHomogeneous z) 1‖ ≤ ‖(M *ᵥ toHomogeneous z) 0‖} =
      (Matrix.GeneralLinearGroup.mkOfDetNeZero M hM • ·) ⁻¹'
        (((↑) : 𝕜 → OnePoint 𝕜) '' ball 0 ρ)ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
      mkOfDetNeZero_smul_mem_image_coe_ball_iff, not_lt]
  rw [this]
  exact (isOpenMap_coe _ isOpen_ball).isClosed_compl.preimage (continuous_const_smul _)

/-- **Points whose Möbius image avoids a closed disc form an open set.** For an invertible matrix
`M` and `0 < s`, the points `z` whose coordinates `![a, b] = M *ᵥ toHomogeneous z` satisfy
`t * ‖b‖ < s * ‖a‖` form an open subset of `OnePoint 𝕜`. -/
theorem isOpen_setOf_mul_norm_mulVec_toHomogeneous_lt (hM : M.det ≠ 0) (t : ℝ) {s : ℝ}
    (hs : 0 < s) :
    IsOpen {z : OnePoint 𝕜 |
      t * ‖(M *ᵥ toHomogeneous z) 1‖ < s * ‖(M *ᵥ toHomogeneous z) 0‖} := by
  classical
  have : {z : OnePoint 𝕜 | t * ‖(M *ᵥ toHomogeneous z) 1‖ < s * ‖(M *ᵥ toHomogeneous z) 0‖} =
      (Matrix.GeneralLinearGroup.mkOfDetNeZero M hM • ·) ⁻¹'
        (((↑) : 𝕜 → OnePoint 𝕜) '' closedBall 0 (t / s))ᶜ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
      mkOfDetNeZero_smul_mem_image_coe_closedBall_iff hM z hs, not_le]
  rw [this]
  exact ((isCompact_closedBall _ _).image continuous_coe).isClosed.isOpen_compl.preimage
    (continuous_const_smul _)

end Proper

end OnePoint
