/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Naturality of `Functor.mapBiproduct`

For functors `G` and `G'` that preserve the biproduct of a family `f` of objects, Mathlib's
`CategoryTheory.Functor.mapBiproduct` identifies `G.obj (⨁ f)` with `⨁ fun j ↦ G.obj (f j)`, and
likewise for `G'`. This file shows that these identifications are natural in the functor: a
natural transformation `α : G ⟶ G'` at `⨁ f` becomes the biproduct of its components at the
`f j` (`CategoryTheory.Functor.mapBiproduct_hom_naturality` and its inverse form).

The case of the evaluation functors of a category of functors is stated on its own
(`CategoryTheory.Functor.evaluation_mapBiproduct_hom_naturality`): for a family `F` of functors
and a morphism `f : K ⟶ K'`, evaluation at `K` and at `K'` turn `(⨁ F).map f` into
`biproduct.map fun j ↦ (F j).map f`.
-/

public section

namespace CategoryTheory.Functor

open Limits

variable {C : Type*} [Category* C] {D : Type*} [Category* D] [HasZeroMorphisms C]
  [HasZeroMorphisms D] {J : Type*} (f : J → C) [HasBiproduct f]

section

variable {G G' : C ⥤ D} [G.PreservesZeroMorphisms] [G'.PreservesZeroMorphisms]
  [PreservesBiproduct f G] [PreservesBiproduct f G'] (α : G ⟶ G')

/-- **Naturality of `mapBiproduct` in the functor.** A natural transformation `α : G ⟶ G'` at the
biproduct `⨁ f`, followed by the identification of `G'.obj (⨁ f)` with the biproduct of the
`G'.obj (f j)`, is the identification for `G` followed by the biproduct of the components of `α`
at the `f j`. -/
@[reassoc]
theorem mapBiproduct_hom_naturality :
    α.app (⨁ f) ≫ (G'.mapBiproduct f).hom =
      (G.mapBiproduct f).hom ≫ biproduct.map fun j ↦ α.app (f j) := by
  refine biproduct.hom_ext _ _ fun j ↦ ?_
  rw [mapBiproduct_hom, mapBiproduct_hom, Category.assoc, Category.assoc]
  -- `mapBiproduct` carries the instance `HasBiproduct (G'.obj ∘ f)` of its bicone, which `rw`
  -- does not match with the instances of `biproduct.map_π` and `biproduct.lift_π`
  erw [biproduct.map_π, biproduct.lift_π, biproduct.lift_π_assoc]
  exact (α.naturality _).symm

/-- **Naturality of `mapBiproduct` in the functor**, for the inverses: the biproduct of the
components of `α : G ⟶ G'` at the `f j`, followed by the inverse identification for `G'`, is the
inverse identification for `G` followed by `α` at the biproduct `⨁ f`. -/
@[reassoc]
theorem mapBiproduct_inv_naturality :
    (biproduct.map fun j ↦ α.app (f j)) ≫ (G'.mapBiproduct f).inv =
      (G.mapBiproduct f).inv ≫ α.app (⨁ f) := by
  rw [Iso.comp_inv_eq, Category.assoc, mapBiproduct_hom_naturality, Iso.inv_hom_id_assoc]
  -- the two sides are `biproduct.map` over the families `G.obj ∘ f` and `fun j ↦ G.obj (f j)`
  rfl

end

variable {E : Type*} [Category* E] (F : J → E ⥤ C) [HasBiproduct F] {K K' : E}
  [PreservesBiproduct F ((evaluation E C).obj K)] [PreservesBiproduct F ((evaluation E C).obj K')]

/-- **Naturality of evaluation on a biproduct of functors.** For a family `F` of functors and a
morphism `f : K ⟶ K'`, identifying the values of `⨁ F` at `K` and at `K'` with the biproducts of
the values of the `F j` (`Functor.mapBiproduct` of the evaluation functors) turns `(⨁ F).map f`
into the biproduct of the `(F j).map f`. -/
@[reassoc]
theorem evaluation_mapBiproduct_hom_naturality (f : K ⟶ K') :
    (⨁ F).map f ≫ (((evaluation E C).obj K').mapBiproduct F).hom =
      (((evaluation E C).obj K).mapBiproduct F).hom ≫
        biproduct.map (f := fun j ↦ ((evaluation E C).obj K).obj (F j))
          (g := fun j ↦ ((evaluation E C).obj K').obj (F j)) fun j ↦ (F j).map f :=
  mapBiproduct_hom_naturality F ((evaluation E C).map f)

/-- **Naturality of evaluation on a biproduct of functors**, for the inverses: the biproduct of
the `(F j).map f`, followed by the inverse identification at `K'`, is the inverse identification
at `K` followed by `(⨁ F).map f`. -/
@[reassoc]
theorem evaluation_mapBiproduct_inv_naturality (f : K ⟶ K') :
    biproduct.map (f := fun j ↦ ((evaluation E C).obj K).obj (F j))
        (g := fun j ↦ ((evaluation E C).obj K').obj (F j)) (fun j ↦ (F j).map f) ≫
        (((evaluation E C).obj K').mapBiproduct F).inv =
      (((evaluation E C).obj K).mapBiproduct F).inv ≫ (⨁ F).map f :=
  mapBiproduct_inv_naturality F ((evaluation E C).map f)

end CategoryTheory.Functor

end
