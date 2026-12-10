/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
public import TauCeti.Topology.Algebra.Matrix.UnitaryGroup.Basic

/-!
# The determinant of the unitary group under block embedding and reindexing

Facts about Tau Ceti's determinant `Matrix.UnitaryGroup.detCircle : U(ι) → S¹` on the complex
unitary group `U(ι) = Matrix.unitaryGroup ι ℂ`: it is unchanged by the block embedding
`B ↦ diag(1, B)` and by reindexing.

The section `z ↦ diag(1, …, z, …, 1)` of the determinant is Tau Ceti's
`Matrix.UnitaryGroup.diagonalCircleSmoothHom`, and the continuous retraction of `U(ι)` onto the
special unitary group `SU(ι) = Matrix.specialUnitaryGroup ι ℂ`,
`A ↦ A · diag(1, …, star (det A), …, 1)`, is Tau Ceti's
`Matrix.UnitaryGroup.toSpecialUnitaryAt`, with `Matrix.UnitaryGroup.continuous_toSpecialUnitaryAt`.

## Main results

* `Matrix.UnitaryGroup.detCircle_fromBlocksOne`: the determinant of `diag(1_r, B)` is that of `B`.
* `Matrix.UnitaryGroup.detCircle_unitaryReindexContinuousMulEquiv`: reindexing does not change
  the determinant.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Proposition 2.2.6.
-/

public section

namespace Matrix.UnitaryGroup

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of a block-diagonal unitary matrix `diag(1_r, B)` is that of `B`. -/
@[simp]
theorem detCircle_fromBlocksOne (r : ℕ) {m : ℕ} (B : unitaryGroup (Fin m) ℂ) :
    detCircle (fromBlocksOne ℂ r m B) = detCircle B := by
  refine Circle.ext ?_
  rw [coe_detCircle, coe_detCircle, det_fromBlocksOne]

/-- Reindexing a unitary matrix does not change its determinant. -/
@[simp]
theorem detCircle_unitaryReindexContinuousMulEquiv {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (U : unitaryGroup ι ℂ) :
    detCircle (unitaryReindexContinuousMulEquiv ℂ e U) = detCircle U := by
  refine Circle.ext ?_
  rw [coe_detCircle, coe_detCircle, coe_unitaryReindexContinuousMulEquiv_apply, det_reindex_self]

end Matrix.UnitaryGroup

end
