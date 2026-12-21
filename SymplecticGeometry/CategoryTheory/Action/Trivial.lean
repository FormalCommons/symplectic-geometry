/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.CategoryTheory.Action.FunctorLift

/-!
# The functor of trivial actions

For a monoid `G` and a category `V`, Mathlib's `Action.trivial G X` is the object `X` of `V` with
the action of `G` by which every element acts as the identity. Every morphism of `V` is then
equivariant, so these actions form a functor `Action.trivialFunctor V G : V ⥤ Action V G`.
It is Tau Ceti's lift `CategoryTheory.Functor.toAction` of the identity functor of `V`, with the
trivial action on every object; so it is a section of the forgetful functor `Action.forget V G`,
by identities, as Tau Ceti's `CategoryTheory.Functor.toActionCompForgetIso` gives.

It is the counterpart, for actions on objects of any category, of Mathlib's
`Rep.trivialFunctor : ModuleCat k ⥤ Rep k G`.

## Main definitions

* `Action.trivialFunctor V G`: the functor `V ⥤ Action V G` of trivial actions.
-/

public section

open CategoryTheory

namespace Action

variable (V : Type*) [Category* V] (G : Type*) [Monoid G]

/-- **The functor of trivial actions**: it sends an object `X` of `V` to `Action.trivial G X`,
on which every element of `G` acts as the identity, and a morphism of `V` to itself, which is
equivariant for these actions. -/
-- Exposed so that the objects and morphisms underlying its values are definitionally those it
-- starts from.
@[expose]
def trivialFunctor : V ⥤ Action V G :=
  -- Every element of `G` acts by the identity on both sides.
  (𝟭 V).toAction (fun _ ↦ 1) fun _ _ _ f ↦
    (Category.id_comp f).trans (Category.comp_id f).symm

@[simp]
lemma trivialFunctor_obj (X : V) : (trivialFunctor V G).obj X = trivial G X := (rfl)

/-- The object underlying `(trivialFunctor V G).obj X` is `X`. -/
-- Not `@[simp]`: `simp` proves it by `trivialFunctor_obj` and `Action.trivial_V`.
lemma trivialFunctor_obj_V (X : V) : ((trivialFunctor V G).obj X).V = X := (rfl)

/-- Every element of `G` acts on `(trivialFunctor V G).obj X` as the identity. -/
@[simp]
lemma trivialFunctor_obj_ρ_apply (X : V) (g : G) : ((trivialFunctor V G).obj X).ρ g = 1 := (rfl)

@[simp]
lemma trivialFunctor_map_hom {X Y : V} (f : X ⟶ Y) : ((trivialFunctor V G).map f).hom = f :=
  (rfl)

end Action

end
