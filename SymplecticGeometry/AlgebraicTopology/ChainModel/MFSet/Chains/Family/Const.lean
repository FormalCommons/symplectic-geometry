/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Chains.Family.Basic

/-!
# The constant family over an MF-set

For a type `α` and an MF-set `Y`, the family `SymplecticGeometry.MFSet.Family.const Y α` has the
type `α` over every index, and its restrictions to the faces are the identity. With `α` a
one-point type, its generators of degree `n` are the indices of `Y` whose cell has dimension `n`,
so that a construction on the generators of a family specializes to one on the indices of `Y`.

## Main definitions

* `SymplecticGeometry.MFSet.Family.const`: the constant family.
-/

public section

namespace SymplecticGeometry.MFSet.Family

universe u v

variable (Y : MFSet.{u}) (α : Type v)

/-- The **constant family** over an MF-set `Y` at a type `α`: the type `α` over every index, with
the identity as restriction to every face.

It is exposed and reducible, as `SymplecticGeometry.MFSet.Family.prod` is, so that its types are
seen as `α`. -/
@[expose, reducible]
def const : Family.{u, v} Y where
  obj _ := α
  res _ _ x := x
  cast_res_top _ _ := cast_eq _ _
  cast_res_res _ _ _ _ := cast_eq _ _

/-- The type of the constant family over an index is `α`. -/
theorem const_obj (i : Y.ι) : (const Y α).obj i = α :=
  (rfl)

/-- The restriction of the constant family to a face is the identity. -/
@[simp]
theorem const_res (i : Y.ι) (t : (Y.cell i).Idx) (x : (const Y α).obj i) :
    (const Y α).res i t x = x :=
  (rfl)

end SymplecticGeometry.MFSet.Family

end
