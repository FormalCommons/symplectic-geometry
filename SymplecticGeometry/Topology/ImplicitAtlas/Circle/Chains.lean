/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import SymplecticGeometry.Topology.FiberBundle.Principal.MilnorJoin.LeftAction
public import TauCeti.Topology.FiberBundle.Principal.MilnorJoin.Contractible

/-!
# Equivariant chains for circle actions

The chain model of `Circle`-equivariant homology used for implicit atlases with a circle action.

This file starts with the universal space `circleUniversalSpace` of the circle: Milnor's total
space `TauCeti.MilnorTotalSpace Circle`, on which `Circle` acts on the left by multiplying the
vertex labels (`TauCeti.MilnorTotalSpace.instMulActionOfComm`, available since `Circle` is
commutative). The action is jointly continuous
(`TauCeti.MilnorTotalSpace.instContinuousSMulOfComm`) and free
(`TauCeti.MilnorTotalSpace.instIsCancelSMulOfComm`), and the space is contractible
(`TauCeti.MilnorTotalSpace.instContractibleSpace`); the examples below check that these
instances apply to `circleUniversalSpace`. Contractibility is imported publicly so that it comes
with the space.

## Main definitions

* `SymplecticGeometry.circleUniversalSpace`: the space $ES^1$ with its free, jointly continuous
  action of `Circle`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), §8.1][Pardon2016]
* J. Milnor, *Construction of universal bundles, II*, Ann. of Math. (2) 63 (1956), 430–436.
-/

public section

namespace SymplecticGeometry

/-- The universal space $ES^1$ of the circle: Milnor's total space of `Circle`, with the left
action of `Circle` that multiplies the vertex labels. -/
abbrev circleUniversalSpace : Type := TauCeti.MilnorTotalSpace Circle

example : ContinuousSMul Circle circleUniversalSpace := inferInstance

example : ContractibleSpace circleUniversalSpace := inferInstance

example {g : Circle} {e : circleUniversalSpace} (h : g • e = e) : g = 1 :=
  IsCancelSMul.eq_one_of_smul h

end SymplecticGeometry

end
