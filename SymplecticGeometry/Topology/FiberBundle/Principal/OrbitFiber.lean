/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Algebra.Group.Action.Opposite
public import TauCeti.Topology.FiberBundle.MapFiber

/-!
# The fibres of the orbit projection of a commutative group action

For an action of a commutative group `G` on a type `X`, the fibres of the orbit projection
`X → X ⧸ G` form the family `SymplecticGeometry.OrbitFiber G X`, as Tau Ceti's
`TauCeti.MapFiber` of `Quotient.mk (orbitRel G X)`. Since `G` is commutative, its action on `X`
is also a right action, `MulAction.toMulOpposite` (from
`SymplecticGeometry.Algebra.Group.Action.Opposite`), and the orbit projection preserves it
(`MulAction.quotientMk_toMulOpposite_smul`), so it restricts to each fibre. This file makes that
restricted action an instance, so that a principal bundle structure on the orbit projection,
such as the one of `SymplecticGeometry.principalBundle_milnorOrbitAtlas`, is stated with the
right action found by instance search.

Tau Ceti's `TauCeti.orbitRelFiber` is the analogous family for a group that need not be
commutative; it lives on a type copy of `X`, with the right action `x · g = g⁻¹ • x`, and so is
not the family of fibres of `Quotient.mk (orbitRel G X)` itself.

## Main definitions and results

* `SymplecticGeometry.OrbitFiber`: the fibres of the orbit projection `X → X ⧸ G`, with the right
  action of `G` as an instance.
* `SymplecticGeometry.OrbitFiber.coe_smul`, `SymplecticGeometry.OrbitFiber.coe_op_smul`: on
  points of `X`, `g : Gᵐᵒᵖ` acts as `unop g` acts on `X`.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics 20, Springer, 1994,
  Chapter 4.
-/

public section

open MulAction MulOpposite TauCeti

namespace SymplecticGeometry

variable {G X : Type*} [CommGroup G] [MulAction G X]

variable (G X) in
/-- The fibres of the orbit projection `X → X ⧸ G` of an action of a commutative group `G`: the
fibre over an orbit is the orbit itself, as a subtype of `X`. It carries, as an instance, the
right action of `G` by `op g • x = g • x`. -/
abbrev OrbitFiber : Quotient (orbitRel G X) → Type _ :=
  MapFiber (Quotient.mk (orbitRel G X))

/-- The right action of a commutative group `G` on the fibres of the orbit projection
`X → X ⧸ G`, by `op g • x = g • x`. -/
instance (b : Quotient (orbitRel G X)) : MulAction Gᵐᵒᵖ (OrbitFiber G X b) :=
  letI := toMulOpposite G X
  MapFiber.mulAction quotientMk_toMulOpposite_smul b

/-- On the fibres of the orbit projection, `g : Gᵐᵒᵖ` acts as `unop g` acts on `X`. -/
@[simp high] theorem OrbitFiber.coe_smul {b : Quotient (orbitRel G X)} (g : Gᵐᵒᵖ)
    (x : OrbitFiber G X b) : ((g • x : OrbitFiber G X b) : X) = g.unop • (x : X) := by
  simp [toMulOpposite_smul_def]

/-- On the fibres of the orbit projection, `G` acts on the right as it acts on `X`. -/
theorem OrbitFiber.coe_op_smul {b : Quotient (orbitRel G X)} (g : G) (x : OrbitFiber G X b) :
    ((op g • x : OrbitFiber G X b) : X) = g • (x : X) := by
  simp only [OrbitFiber.coe_smul, unop_op]

end SymplecticGeometry

end
