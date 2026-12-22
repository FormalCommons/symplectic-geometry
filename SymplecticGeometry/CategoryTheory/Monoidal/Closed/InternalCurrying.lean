/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Naturality of internal currying in the target

For objects `x y` of a monoidal category with the needed `Closed` instances, Mathlib's
`CategoryTheory.MonoidalClosed.ihomCurryIso x y z : (ihom (x ⊗ y)).obj z ≅
(ihom y).obj ((ihom x).obj z)` is natural in `z`. This file proves that naturality and assembles
the components into an isomorphism of functors `ihom (x ⊗ y) ≅ ihom x ⋙ ihom y`.

## Main results

* `CategoryTheory.MonoidalClosed.ihom_map_comp_ihomCurryIso_hom`: naturality of
  `ihomCurryIso x y z` in `z`.
* `CategoryTheory.MonoidalClosed.ihom_map_comp_ihomCurry`,
  `CategoryTheory.MonoidalClosed.ihom_map_ihom_map_comp_ihomUncurry`: the same naturality for
  `ihomCurry` and `ihomUncurry`, the simp normal forms of the two directions.
* `CategoryTheory.MonoidalClosed.ihomCurryNatIso`: the isomorphism of functors
  `ihom (x ⊗ y) ≅ ihom x ⋙ ihom y` whose components are `ihomCurryIso x y z`.
* `CategoryTheory.MonoidalClosed.preservesColimitsOfShape_ihom_tensor`: through
  `ihomCurryNatIso`, `ihom (x ⊗ y)` preserves the colimits of a shape that `ihom x` and `ihom y`
  preserve.

The proof of naturality uncurries twice, as Tau Ceti's
`CategoryTheory.MonoidalClosed.pre_whiskerLeft_app_comp_ihomCurryIso_hom`, the naturality in
`y`, does.
-/

public section

namespace CategoryTheory.MonoidalClosed

open MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The internal currying isomorphism `C(x ⊗ y, z) ≅ C(y, C(x, z))` is natural in `z`:
postcomposition with `f : z ⟶ z'` on `C(x ⊗ y, -)` corresponds to postcomposition with `f`
inside both internal homs of `C(y, C(x, -))`. -/
@[reassoc]
theorem ihom_map_comp_ihomCurryIso_hom (x y : C) [Closed x] [Closed y] [Closed (x ⊗ y)]
    {z z' : C} (f : z ⟶ z') :
    (ihom (x ⊗ y)).map f ≫ (ihomCurryIso x y z').hom =
      (ihomCurryIso x y z).hom ≫ (ihom y).map ((ihom x).map f) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_ihom_map, uncurry_natural_right,
    uncurry_natural_right, ihomCurryIso_hom, uncurry_uncurry_ihomCurry,
    Category.assoc]

/-- Internal currying `ihomCurry x y z : C(x ⊗ y, z) ⟶ C(y, C(x, z))` is natural in `z`. This is
`ihom_map_comp_ihomCurryIso_hom` in simp normal form. -/
@[reassoc (attr := simp)]
theorem ihom_map_comp_ihomCurry (x y : C) [Closed x] [Closed y] [Closed (x ⊗ y)]
    {z z' : C} (f : z ⟶ z') :
    (ihom (x ⊗ y)).map f ≫ ihomCurry x y z' =
      ihomCurry x y z ≫ (ihom y).map ((ihom x).map f) := by
  simpa using ihom_map_comp_ihomCurryIso_hom x y f

/-- The internal currying isomorphism as an isomorphism of functors
`C(x ⊗ y, -) ≅ C(y, C(x, -))`, with components `ihomCurryIso x y z`. -/
def ihomCurryNatIso (x y : C) [Closed x] [Closed y] [Closed (x ⊗ y)] :
    ihom (x ⊗ y) ≅ ihom x ⋙ ihom y :=
  NatIso.ofComponents (fun z ↦ ihomCurryIso x y z) fun f ↦ ihom_map_comp_ihomCurryIso_hom x y f

/-- The component of `ihomCurryNatIso x y` at `z` is `ihomCurry x y z`. -/
@[simp]
theorem ihomCurryNatIso_hom_app (x y : C) [Closed x] [Closed y] [Closed (x ⊗ y)] (z : C) :
    (ihomCurryNatIso x y).hom.app z = ihomCurry x y z :=
  by simp [ihomCurryNatIso]

/-- The component of the inverse of `ihomCurryNatIso x y` at `z` is `ihomUncurry x y z`. -/
@[simp]
theorem ihomCurryNatIso_inv_app (x y : C) [Closed x] [Closed y] [Closed (x ⊗ y)] (z : C) :
    (ihomCurryNatIso x y).inv.app z = ihomUncurry x y z :=
  by simp [ihomCurryNatIso]

/-- Internal uncurrying `ihomUncurry x y z : C(y, C(x, z)) ⟶ C(x ⊗ y, z)` is natural in `z`. -/
@[reassoc (attr := simp)]
theorem ihom_map_ihom_map_comp_ihomUncurry (x y : C) [Closed x] [Closed y] [Closed (x ⊗ y)]
    {z z' : C} (f : z ⟶ z') :
    (ihom y).map ((ihom x).map f) ≫ ihomUncurry x y z' =
      ihomUncurry x y z ≫ (ihom (x ⊗ y)).map f := by
  simpa using (ihomCurryNatIso x y).inv.naturality f

open Limits in
/-- If `ihom x` and `ihom y` preserve colimits of shape `K`, then so does `ihom (x ⊗ y)`, which is
isomorphic to `ihom x ⋙ ihom y` by `ihomCurryNatIso`. -/
instance preservesColimitsOfShape_ihom_tensor {K : Type*} [Category K] (x y : C) [Closed x]
    [Closed y] [Closed (x ⊗ y)] [PreservesColimitsOfShape K (ihom x)]
    [PreservesColimitsOfShape K (ihom y)] : PreservesColimitsOfShape K (ihom (x ⊗ y)) :=
  preservesColimitsOfShape_of_natIso (ihomCurryNatIso x y).symm

end CategoryTheory.MonoidalClosed

end
