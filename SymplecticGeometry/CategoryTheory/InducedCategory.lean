/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.InducedCategory
public import Mathlib.CategoryTheory.Iso

/-!
# Isomorphisms in an induced category

For a map `F : C → D` to a category `D`, the arrow of `D` of an isomorphism in
`CategoryTheory.InducedCategory D F` is an isomorphism, and the arrow of `D` of its inverse is
the inverse of its arrow (`CategoryTheory.InducedCategory.hom_inv`). These are the counterparts
for induced categories of Mathlib's `CategoryTheory.ObjectProperty.FullSubcategory.hom_inv` and
the `IsIso f.hom` instance before it, and are proved the same way.
-/

public section

namespace CategoryTheory.InducedCategory

variable {C D : Type*} [Category* D] {F : C → D}

instance {X Y : InducedCategory D F} (f : X ⟶ Y) [IsIso f] : IsIso f.hom :=
  (inducedFunctor F).map_isIso f

/-- The arrow of `D` of the inverse of an isomorphism in `InducedCategory D F` is the inverse of
its arrow of `D`. -/
@[simp]
theorem hom_inv {X Y : InducedCategory D F} (f : X ⟶ Y) [IsIso f] : (inv f).hom = inv f.hom :=
  IsIso.eq_inv_of_hom_inv_id ((inducedFunctor F).congr_map (IsIso.hom_inv_id f))

end CategoryTheory.InducedCategory

end
