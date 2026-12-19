/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.Algebra.Group.Equiv.Opposite
import Mathlib.Algebra.Group.Action.Basic

/-!
# The left action of a commutative monoid given by a right action

A right action of a monoid `G` on `X` is written in Mathlib as an action of `Gᵐᵒᵖ`. When `G` is
commutative, `MulOpposite.op` is an isomorphism `G ≃* Gᵐᵒᵖ` (`MulOpposite.opMulEquiv`), so
composing with it (`MulAction.compHom`) gives an action of `G` itself, by `g • x = op g • x`.

## Main definitions and results

* `MulAction.ofMulOpposite`: for a commutative monoid `G` and an action of `Gᵐᵒᵖ` on `X`, the
  action of `G` on `X` by `g • x = op g • x`. It is a definition and not an instance, since `X`
  may carry another action of `G`.
* `MulAction.isCentralScalar_ofMulOpposite`: this action agrees with the action of `Gᵐᵒᵖ`.
* `MulAction.isCancelSMul_ofMulOpposite`: for a commutative group, it is free when the action of
  `Gᵐᵒᵖ` is.

The continuity of this action is `MulAction.continuousSMul_ofMulOpposite`, in
`SymplecticGeometry.Topology.Algebra.MulAction`.
-/

public section

open MulOpposite

namespace MulAction

variable (G X : Type*)

/-- For a commutative monoid `G`, the action of `G` on `X` given by an action of `Gᵐᵒᵖ`, through
the isomorphism `op : G ≃* Gᵐᵒᵖ`: `g • x = op g • x`. -/
abbrev ofMulOpposite [CommMonoid G] [MulAction Gᵐᵒᵖ X] : MulAction G X :=
  compHom X (opMulEquiv : G ≃* Gᵐᵒᵖ).toMonoidHom

variable {G X}

/-- Under `MulAction.ofMulOpposite`, `g` acts as `op g` does. -/
theorem ofMulOpposite_smul_def [CommMonoid G] [MulAction Gᵐᵒᵖ X] (g : G) (x : X) :
    letI := ofMulOpposite G X
    g • x = op g • x :=
  (rfl)

/-- The action `MulAction.ofMulOpposite` of a commutative monoid agrees with the action of the
opposite monoid that it comes from. -/
theorem isCentralScalar_ofMulOpposite [CommMonoid G] [MulAction Gᵐᵒᵖ X] :
    letI := ofMulOpposite G X
    IsCentralScalar G X :=
  letI := ofMulOpposite G X
  ⟨fun g x ↦ (ofMulOpposite_smul_def g x).symm⟩

/-- For a commutative group `G`, the action `MulAction.ofMulOpposite` is free if the action of
`Gᵐᵒᵖ` is. -/
theorem isCancelSMul_ofMulOpposite [CommGroup G] [MulAction Gᵐᵒᵖ X] [IsCancelSMul Gᵐᵒᵖ X] :
    letI := ofMulOpposite G X
    IsCancelSMul G X :=
  letI := ofMulOpposite G X
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun g x h ↦
    op_injective (IsCancelSMul.eq_one_of_smul ((ofMulOpposite_smul_def g x).symm.trans h))

end MulAction

end
