/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Group.Action.Hom
public import Mathlib.Algebra.Group.Equiv.Opposite
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Left and right actions of a commutative monoid

A right action of a monoid `G` on `X` is written in Mathlib as an action of `Gᵐᵒᵖ`. When `G` is
commutative, `MulOpposite.op` is an isomorphism `G ≃* Gᵐᵒᵖ` (`MulOpposite.opMulEquiv`). Composing
with it (`MulAction.compHom`) turns a right action into a left action, by `g • x = op g • x`, and
composing with its inverse turns a left action into a right action, by `op g • x = g • x`.

## Main definitions and results

* `MulAction.ofMulOpposite`: for a commutative monoid `G` and an action of `Gᵐᵒᵖ` on `X`, the
  action of `G` on `X` by `g • x = op g • x`. It is a definition and not an instance, since `X`
  may carry another action of `G`.
* `MulAction.isCentralScalar_ofMulOpposite`: this action agrees with the action of `Gᵐᵒᵖ`.
* `MulAction.isCancelSMul_ofMulOpposite`: it is free when the action of `Gᵐᵒᵖ` is.
* `MulAction.toMulOpposite`: conversely, the action of `Gᵐᵒᵖ` on `X` given by an action of `G`,
  by `op g • x = g • x`, through the inverse isomorphism `unop : Gᵐᵒᵖ ≃* G`. Tau Ceti's
  principal bundles act on the right, and this lets a commutative group acting on the left act on
  their fibres.
* `MulAction.toMulOpposite_smul_def`: under it, `g : Gᵐᵒᵖ` acts as `unop g` does.
* `MulAction.quotientMk_toMulOpposite_smul`: for a commutative group, the projection to the
  orbit space of the left action preserves this right action.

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

/-- The action `MulAction.ofMulOpposite` of a commutative monoid `G` is free if the action of
`Gᵐᵒᵖ` is. -/
theorem isCancelSMul_ofMulOpposite [CommMonoid G] [MulAction Gᵐᵒᵖ X] [IsCancelSMul Gᵐᵒᵖ X] :
    letI := ofMulOpposite G X
    IsCancelSMul G X :=
  letI := ofMulOpposite G X
  { left_cancel' := fun g a b h ↦ IsCancelSMul.left_cancel (op g) a b
      ((ofMulOpposite_smul_def g a).symm.trans (h.trans (ofMulOpposite_smul_def g b)))
    right_cancel' := fun a b c h ↦ op_injective (IsCancelSMul.right_cancel (op a) (op b) c
      ((ofMulOpposite_smul_def a c).symm.trans (h.trans (ofMulOpposite_smul_def b c)))) }

variable (G X) in
/-- For a commutative monoid `G`, the action of `Gᵐᵒᵖ` on `X` given by an action of `G`, through
the isomorphism `unop : Gᵐᵒᵖ ≃* G`: `op g • x = g • x`. It is a definition and not an instance,
since `X` may carry another action of `Gᵐᵒᵖ`. -/
abbrev toMulOpposite [CommMonoid G] [MulAction G X] : MulAction Gᵐᵒᵖ X :=
  compHom X (opMulEquiv : G ≃* Gᵐᵒᵖ).symm.toMonoidHom

/-- Under `MulAction.toMulOpposite`, `op g` acts as `g` does. -/
@[simp]
theorem toMulOpposite_op_smul [CommMonoid G] [MulAction G X] (g : G) (x : X) :
    letI := toMulOpposite G X
    op g • x = g • x :=
  (rfl)

/-- Under `MulAction.toMulOpposite`, `g : Gᵐᵒᵖ` acts as `unop g` does. -/
theorem toMulOpposite_smul_def [CommMonoid G] [MulAction G X] (g : Gᵐᵒᵖ) (x : X) :
    letI := toMulOpposite G X
    g • x = unop g • x :=
  (rfl)

/-- For a commutative group `G`, the projection to the orbit space of the action of `G`
preserves the right action `MulAction.toMulOpposite`. -/
theorem quotientMk_toMulOpposite_smul [CommGroup G] [MulAction G X] (g : Gᵐᵒᵖ) (x : X) :
    letI := toMulOpposite G X
    Quotient.mk (orbitRel G X) (g • x) = Quotient.mk (orbitRel G X) x :=
  orbitRel.Quotient.quotient_smul_eq

end MulAction

end
