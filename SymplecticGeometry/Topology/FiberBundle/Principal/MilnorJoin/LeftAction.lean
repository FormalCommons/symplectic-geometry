/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Basic

/-!
# The left action of a commutative group on Milnor's total space

Tau Ceti's `TauCeti.MilnorTotalSpace G` carries a right action of `G`, written as a left action
of `Gᵐᵒᵖ` that multiplies every vertex label on the right
(`TauCeti.MilnorTotalSpace.instMulActionOp`). When `G` is commutative, `MulOpposite.op` is an
isomorphism `G ≃* Gᵐᵒᵖ` (`MulOpposite.opMulEquiv`), and composing with it gives a left action of
`G` itself. This file puts that action on `MilnorTotalSpace G`, and transfers to it the joint
continuity (`TauCeti.MilnorTotalSpace.instContinuousSMul`) and the freeness
(`TauCeti.MilnorTotalSpace.instIsCancelSMulOp`) of the right action.

## Main definitions and results

* `TauCeti.MilnorTotalSpace.instMulActionOfComm`: for a commutative monoid `G`, the action of
  `G` on `MilnorTotalSpace G` by `g • p = op g • p`.
* `TauCeti.MilnorTotalSpace.instIsCentralScalar`: the two actions agree.
* `TauCeti.MilnorTotalSpace.instContinuousSMulOfComm`: the action is jointly continuous.
* `TauCeti.MilnorTotalSpace.instIsCancelSMulOfComm`: for a commutative group the action is free.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §3.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti.MilnorTotalSpace

variable {G : Type*}

section CommMonoid

variable [CommMonoid G]

/-- For a commutative monoid `G`, the left action of `G` on `MilnorTotalSpace G` through the
isomorphism `op : G ≃* Gᵐᵒᵖ`: `g • p` multiplies every vertex label of `p` by `g`. -/
instance instMulActionOfComm : MulAction G (MilnorTotalSpace G) :=
  MulAction.compHom _ (opMulEquiv : G ≃* Gᵐᵒᵖ).toMonoidHom

/-- The left action of a commutative monoid is its right action. -/
instance instIsCentralScalar : IsCentralScalar G (MilnorTotalSpace G) where
  op_smul_eq_smul _ _ := rfl

/-- The left action of a commutative monoid preserves the weights. -/
@[simp] theorem weight_smul' (g : G) (i : ℕ) (p : MilnorTotalSpace G) :
    weight i (g • p) = weight i p := by
  rw [← op_smul_eq_smul, weight_smul]

/-- The left action of a commutative monoid preserves each coordinate set. -/
theorem smul_mem_coordSet_iff' (g : G) {i : ℕ} {p : MilnorTotalSpace G} :
    g • p ∈ coordSet G i ↔ p ∈ coordSet G i := by
  rw [← op_smul_eq_smul, smul_mem_coordSet_iff]

/-- On a coordinate set, the left action multiplies the label by `g`. -/
@[simp] theorem label_smul (g : G) {i : ℕ} {p : MilnorTotalSpace G} (hp : p ∈ coordSet G i) :
    label i (g • p) = g * label i p := by
  rw [← op_smul_eq_smul, label_op_smul g hp, mul_comm]

/-- The left action multiplies the label of a vertex by `g`. -/
@[simp] theorem smul_vertex (g : G) (i : ℕ) (a : G) : g • vertex i a = vertex i (g * a) := by
  rw [← op_smul_eq_smul, op_smul_vertex, mul_comm]

/-- The left action of `g` moves the basepoint to the vertex `vertex 0 g`. -/
@[simp] theorem smul_basepoint (g : G) : g • basepoint G = vertex 0 g := by
  rw [← op_smul_eq_smul, op_smul_basepoint]

/-- The left action of a commutative topological monoid on `MilnorTotalSpace G` is jointly
continuous. -/
instance instContinuousSMulOfComm [TopologicalSpace G] [ContinuousMul G] :
    ContinuousSMul G (MilnorTotalSpace G) :=
  MulAction.continuousSMul_compHom (f := (opMulEquiv : G ≃* Gᵐᵒᵖ).toMonoidHom) continuous_op

end CommMonoid

/-- The left action of a commutative group on `MilnorTotalSpace G` is free. -/
instance instIsCancelSMulOfComm [CommGroup G] : IsCancelSMul G (MilnorTotalSpace G) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g p h ↦
    op_injective (IsCancelSMul.eq_one_of_smul (G := Gᵐᵒᵖ) ((op_smul_eq_smul g p).trans h))

end TauCeti.MilnorTotalSpace

end
