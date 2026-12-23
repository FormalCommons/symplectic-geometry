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
# Naturality of internal currying

For objects `x y` of a monoidal category with the needed `Closed` instances, Mathlib's
`CategoryTheory.MonoidalClosed.ihomCurryIso x y z : (ihom (x ⊗ y)).obj z ≅
(ihom y).obj ((ihom x).obj z)` is natural in `z`. This file proves that naturality and assembles
the components into an isomorphism of functors `ihom (x ⊗ y) ≅ ihom x ⋙ ihom y`. It also proves
the naturality in `x`, and the naturality in `x` and `y` together, along a tensor product of
morphisms `f ⊗ g`.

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
* `CategoryTheory.MonoidalClosed.pre_whiskerRight_app_comp_ihomCurryIso_hom`: naturality of
  `ihomCurryIso x y z` in `x`; and `CategoryTheory.MonoidalClosed.pre_tensorHom_app_comp_ihomCurry`,
  naturality of `ihomCurry x y z` along `f ⊗ g`.

The proofs of naturality in `z`, in `x` and along `f ⊗ g` uncurry twice, as Tau Ceti's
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

/-- The internal currying isomorphism `C(x ⊗ y, z) ≅ C(y, C(x, z))` is natural in `x`:
precomposition with `f ▷ y` on `C(x' ⊗ y, z)` corresponds to precomposition with `f` in the inner
internal hom of `C(y, C(x', z))`. -/
@[reassoc]
theorem pre_whiskerRight_app_comp_ihomCurryIso_hom {x x' : C} (y z : C) [Closed x] [Closed x']
    [Closed y] [Closed (x ⊗ y)] [Closed (x' ⊗ y)] (f : x ⟶ x') :
    (pre (f ▷ y)).app z ≫ (ihomCurryIso x y z).hom =
      (ihomCurryIso x' y z).hom ≫ (ihom y).map ((pre f).app z) := by
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_natural_right, uncurry_pre_app,
    show (ihomCurryIso x' y z).hom = 𝟙 _ ≫ (ihomCurryIso x' y z).hom from
      (Category.id_comp _).symm,
    uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre, uncurry_id_eq_ev,
    associator_inv_naturality_left_assoc]

/-- Internal currying `ihomCurry x y z : C(x ⊗ y, z) ⟶ C(y, C(x, z))` is natural in `x` and `y`
together: precomposition with `f ⊗ g` on `C(x' ⊗ y', z)` corresponds to precomposition with `f`
inside and with `g` outside on `C(y', C(x', z))`. -/
@[reassoc]
theorem pre_tensorHom_app_comp_ihomCurry {x x' y y' : C} (z : C) [Closed x] [Closed x']
    [Closed y] [Closed y'] [Closed (x ⊗ y)] [Closed (x' ⊗ y')]
    (f : x ⟶ x') (g : y ⟶ y') :
    (pre (f ⊗ₘ g)).app z ≫ ihomCurry x y z =
      ihomCurry x' y' z ≫ (ihom y').map ((pre f).app z) ≫ (pre g).app ((ihom x).obj z) := by
  simp only [← ihomCurryIso_hom]
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_pre,
    ← Category.assoc (ihomCurryIso x' y' z).hom, uncurry_pre_app,
    uncurry_natural_left, uncurry_natural_right, uncurry_pre_app,
    show (ihomCurryIso x' y' z).hom = 𝟙 _ ≫ (ihomCurryIso x' y' z).hom from
      (Category.id_comp _).symm,
    uncurry_uncurry_comp_ihomCurryIso_hom, uncurry_id_eq_ev, tensorHom_def', comp_whiskerRight,
    Category.assoc, ← associator_inv_naturality_middle_assoc, associator_inv_naturality_left_assoc]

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
