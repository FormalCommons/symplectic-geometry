/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.FiberBundle.Principal.MilnorJoin.LabelAction

/-!
# Milnor's total space of a monoid, acted on by left multiplication of the labels

A monoid `G` acts on itself by left multiplication, so it acts on Tau Ceti's
`TauCeti.MilnorTotalSpace G` on the vertex labels (`TauCeti.MilnorTotalSpace.instMulActionLabel`):
`g • p` multiplies every label of `p` by `g` on the left. Its continuity and freeness are the
general instances `TauCeti.MilnorTotalSpace.instContinuousSMulLabel` and
`TauCeti.MilnorTotalSpace.instIsCancelSMulLabel`. Tau Ceti also gives `MilnorTotalSpace G` a
right action of `G`, written as a left action of `Gᵐᵒᵖ` that multiplies every label on the right
(`TauCeti.MilnorTotalSpace.instMulActionOp`). This file compares the two.

## Main results

* `TauCeti.MilnorTotalSpace.smul_basepoint`: `g` moves the basepoint to the vertex `vertex 0 g`.
* `TauCeti.MilnorTotalSpace.instIsCentralScalar`: for a commutative monoid, the left and the right
  action agree.

## References

* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436, §3.
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti.MilnorTotalSpace

variable {G : Type*}

/-- Left multiplication by `g` moves the basepoint to the vertex `vertex 0 g`. -/
@[simp] theorem smul_basepoint [MulOneClass G] (g : G) : g • basepoint G = vertex 0 g :=
  ext_val (by
    rw [val_smul, val_basepoint, Finsupp.mapDomain_single, val_vertex, smul_eq_mul, mul_one])

/-- For a commutative monoid `G`, multiplying the labels of a point of `MilnorTotalSpace G` on
the left by `g` is multiplying them on the right by `g`. -/
instance instIsCentralScalar [CommMonoid G] : IsCentralScalar G (MilnorTotalSpace G) where
  op_smul_eq_smul g p := by
    refine ext_val ?_
    rw [val_op_smul, val_smul]
    simp_rw [smul_eq_mul, mul_comm g]

end TauCeti.MilnorTotalSpace

end
