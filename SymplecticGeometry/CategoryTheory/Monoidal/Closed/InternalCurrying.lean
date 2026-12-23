/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Monoidal.Closed.InternalCurrying

import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying

/-!
# Naturality and associativity of internal currying

For objects `x y` of a monoidal category with the needed `Closed` instances, Mathlib's
`CategoryTheory.MonoidalClosed.ihomCurryIso x y z : (ihom (x ⊗ y)).obj z ≅
(ihom y).obj ((ihom x).obj z)` is natural in `z`. This file proves that naturality and assembles
the components into an isomorphism of functors `ihom (x ⊗ y) ≅ ihom x ⋙ ihom y`, which it shows
to be coherent with the associator of `C`.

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
* `CategoryTheory.MonoidalClosed.preIso`: the isomorphism `ihom B ≅ ihom A` that an isomorphism
  `A ≅ B` induces by precomposition.
* `CategoryTheory.MonoidalClosed.ihomCurry_comp_ihom_map_ihomCurry`,
  `CategoryTheory.MonoidalClosed.ihomCurryNatIso_hom_comp_whiskerRight_comp_associator_hom`,
  `CategoryTheory.MonoidalClosed.ihomCurryNatIso_trans_isoWhiskerRight_trans_associator`:
  currying a function of three variables is coherent with the associator, on components, as
  natural transformations and as isomorphisms `ihom ((x ⊗ y) ⊗ z) ≅ ihom x ⋙ ihom y ⋙ ihom z`.

The proof of naturality uncurries twice, as Tau Ceti's
`CategoryTheory.MonoidalClosed.pre_whiskerLeft_app_comp_ihomCurryIso_hom`, the naturality in
`y`, does.
The coherence with the associator is proved the same way, by uncurrying three times.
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

/-- An isomorphism `e : A ≅ B` induces, by precomposition, an isomorphism of internal hom functors
`ihom B ≅ ihom A`, with forward map `pre e.hom` and inverse `pre e.inv`. -/
def preIso {A B : C} [Closed A] [Closed B] (e : A ≅ B) : ihom B ≅ ihom A where
  hom := pre e.hom
  inv := pre e.inv
  hom_inv_id := by rw [← pre_map, e.inv_hom_id, pre_id]
  inv_hom_id := by rw [← pre_map, e.hom_inv_id, pre_id]

/-- The forward map of `preIso e` is precomposition with `e.hom`. -/
@[simp]
theorem preIso_hom {A B : C} [Closed A] [Closed B] (e : A ≅ B) : (preIso e).hom = pre e.hom :=
  (rfl)

/-- The inverse of `preIso e` is precomposition with `e.inv`. -/
@[simp]
theorem preIso_inv {A B : C} [Closed A] [Closed B] (e : A ≅ B) : (preIso e).inv = pre e.inv :=
  (rfl)

/-- Internal currying is coherent with the associator, componentwise. As maps
`C((x ⊗ y) ⊗ z, w) ⟶ C(z, C(y, C(x, w)))`, splitting off `z` from `x ⊗ y` and then `y` from `x`
agrees with precomposing by `(α_ x y z).inv`, splitting off `y ⊗ z` from `x` and then `z` from
`y`. -/
@[reassoc]
theorem ihomCurry_comp_ihom_map_ihomCurry (x y z : C) [Closed x] [Closed y] [Closed z]
    [Closed (x ⊗ y)] [Closed (y ⊗ z)] [Closed ((x ⊗ y) ⊗ z)] [Closed (x ⊗ (y ⊗ z))] (w : C) :
    ihomCurry (x ⊗ y) z w ≫ (ihom z).map (ihomCurry x y w) =
      (pre (α_ x y z).inv).app w ≫ ihomCurry x (y ⊗ z) w ≫ ihomCurry y z ((ihom x).obj w) := by
  apply uncurry_injective
  apply uncurry_injective
  apply uncurry_injective
  rw [uncurry_natural_right, ← ihomCurryIso_hom x y w, uncurry_uncurry_comp_ihomCurryIso_hom,
    ← Category.assoc, ← ihomCurryIso_hom y z, uncurry_uncurry_comp_ihomCurryIso_hom,
    uncurry_natural_left, uncurry_natural_left, ← ihomCurryIso_hom x (y ⊗ z) w,
    uncurry_natural_left, ihomCurryIso_hom, uncurry_uncurry_ihomCurry, uncurry_uncurry_ihomCurry,
    associator_inv_naturality_right_assoc, id_tensor_pre_app_comp_ev]
  simp only [Functor.id_obj, ← Category.assoc]
  congr 1
  monoidal

/-- Internal currying is coherent with the associator, as natural transformations
`ihom ((x ⊗ y) ⊗ z) ⟶ ihom x ⋙ ihom y ⋙ ihom z`: `ihomCurryNatIso (x ⊗ y) z` followed by
`ihomCurryNatIso x y` under `ihom z` agrees with precomposition by `(α_ x y z).inv` followed by
`ihomCurryNatIso x (y ⊗ z)` and `ihomCurryNatIso y z` after `ihom x`. -/
theorem ihomCurryNatIso_hom_comp_whiskerRight_comp_associator_hom (x y z : C) [Closed x]
    [Closed y] [Closed z] [Closed (x ⊗ y)] [Closed (y ⊗ z)] [Closed ((x ⊗ y) ⊗ z)]
    [Closed (x ⊗ (y ⊗ z))] :
    (ihomCurryNatIso (x ⊗ y) z).hom ≫ Functor.whiskerRight (ihomCurryNatIso x y).hom (ihom z) ≫
        (Functor.associator (ihom x) (ihom y) (ihom z)).hom =
      pre (α_ x y z).inv ≫ (ihomCurryNatIso x (y ⊗ z)).hom ≫
        Functor.whiskerLeft (ihom x) (ihomCurryNatIso y z).hom := by
  ext w
  simp [ihomCurry_comp_ihom_map_ihomCurry]

/-- Internal currying is coherent with the associator, as isomorphisms
`ihom ((x ⊗ y) ⊗ z) ≅ ihom x ⋙ ihom y ⋙ ihom z`: `ihomCurryNatIso (x ⊗ y) z` followed by
`ihomCurryNatIso x y` under `ihom z` is the isomorphism `preIso` of the associator followed by
`ihomCurryNatIso x (y ⊗ z)` and `ihomCurryNatIso y z` after `ihom x`. -/
theorem ihomCurryNatIso_trans_isoWhiskerRight_trans_associator (x y z : C) [Closed x]
    [Closed y] [Closed z] [Closed (x ⊗ y)] [Closed (y ⊗ z)] [Closed ((x ⊗ y) ⊗ z)]
    [Closed (x ⊗ (y ⊗ z))] :
    ihomCurryNatIso (x ⊗ y) z ≪≫ Functor.isoWhiskerRight (ihomCurryNatIso x y) (ihom z) ≪≫
        Functor.associator (ihom x) (ihom y) (ihom z) =
      preIso (α_ x y z).symm ≪≫ ihomCurryNatIso x (y ⊗ z) ≪≫
        Functor.isoWhiskerLeft (ihom x) (ihomCurryNatIso y z) := by
  ext1
  simpa using ihomCurryNatIso_hom_comp_whiskerRight_comp_associator_hom x y z

open Limits in
/-- If `ihom x` and `ihom y` preserve colimits of shape `K`, then so does `ihom (x ⊗ y)`, which is
isomorphic to `ihom x ⋙ ihom y` by `ihomCurryNatIso`. -/
instance preservesColimitsOfShape_ihom_tensor {K : Type*} [Category K] (x y : C) [Closed x]
    [Closed y] [Closed (x ⊗ y)] [PreservesColimitsOfShape K (ihom x)]
    [PreservesColimitsOfShape K (ihom y)] : PreservesColimitsOfShape K (ihom (x ⊗ y)) :=
  preservesColimitsOfShape_of_natIso (ihomCurryNatIso x y).symm

end CategoryTheory.MonoidalClosed

end
