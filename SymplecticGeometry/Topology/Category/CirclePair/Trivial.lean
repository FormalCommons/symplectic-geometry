/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.CategoryTheory.Action.Trivial
public import SymplecticGeometry.Topology.Category.CirclePair

/-!
# Topological pairs with the trivial action of the circle

Every topological pair `(X, A)` is a circle pair for the trivial action of `Circle`, by which each
`g` acts as the identity of the pair; it is jointly continuous, being the projection
`Circle × X → X`. So the functor `Action.trivialFunctor TopPair Circle` of trivial
actions lifts to the functor `SymplecticGeometry.CirclePair.trivial : TopPair ⥤ CirclePair`,
whose objects are Mathlib's trivial actions `Action.trivial Circle`, and which is a section of the
forgetful functor:
`SymplecticGeometry.CirclePair.trivialCompForgetIso : trivial ⋙ forget ≅ 𝟭 TopPair`, by
identities.

## Main definitions and results

* `SymplecticGeometry.CirclePair.trivial`: the functor `TopPair ⥤ CirclePair` of the trivial
  actions.
* `SymplecticGeometry.CirclePair.act_trivial_obj`: `Circle` acts on `trivial.obj Q` by the
  identity.
* `SymplecticGeometry.CirclePair.forget_obj_trivial_obj` and
  `SymplecticGeometry.CirclePair.forget_map_trivial_map`: the pair and the maps underlying
  `trivial` are those that it starts from, and
  `SymplecticGeometry.CirclePair.trivialCompForgetIso` is the isomorphism of functors that they
  give.
* `SymplecticGeometry.CirclePair.homMkTrivial`: a map of pairs from the pair of a circle pair `P`
  to a pair `Q` that does not change under the action of `Circle` on `P` is a morphism of circle
  pairs `P ⟶ trivial.obj Q`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §8.1 (pairs of
  spaces with a circle action) and Definition 8.4.2 (the obstruction space with the trivial
  action).
-/

public noncomputable section

open CategoryTheory

universe u

namespace SymplecticGeometry

namespace CirclePair

/-- **The trivial action of the circle**, as the functor `TopPair ⥤ CirclePair` that gives every
pair the trivial action of `Circle` (Mathlib's `Action.trivial`), and every map of pairs, which is
then equivariant, as a morphism of circle pairs. It is the lift of
`Action.trivialFunctor TopPair Circle` to circle pairs, since these actions are
jointly continuous. -/
-- Exposed so that the pairs and maps underlying it are definitionally those it starts from.
@[expose]
def trivial : TopPair.{u} ⥤ CirclePair.{u} :=
  isContinuousAction.lift (Action.trivialFunctor TopPair.{u} Circle) fun Q ↦
    -- Every `g` acts by the identity of `Q`, so the action is the projection `Circle × Q → Q`.
    (isContinuousAction_iff _).2 <| by simpa using continuous_id.comp continuous_snd

/-- The pair underlying the circle pair `trivial.obj Q` is `Q`. -/
@[simp]
lemma forget_obj_trivial_obj (Q : TopPair.{u}) : forget.obj (trivial.obj Q) = Q := (rfl)

/-- `Circle` acts on the circle pair `trivial.obj Q` by the identity of `Q`. -/
@[simp]
lemma act_trivial_obj (Q : TopPair.{u}) (g : Circle) :
    act (trivial.obj Q) g = 𝟙 (forget.obj (trivial.obj Q)) := by
  rw [act_def]
  exact (congrArg End.asHom (Action.trivialFunctor_obj_ρ_apply TopPair Circle Q g)).trans
    (End.one_asHom _)

-- Not `@[simp]`: the rewritten map `f` keeps `forget.obj (trivial.obj Q)` and
-- `forget.obj (trivial.obj Q')` as the objects of the composites around it, which agree with `Q`
-- and `Q'` only after unfolding `trivial` and `forget`, so `Category.comp_id` and
-- the `cancelIso` simproc no longer match. `simp` would then fail on
-- `forget.map (trivial.map e.hom) ≫ forget.map (trivial.map e.inv) = 𝟙 _` and on
-- `forget.map (trivial.map f) ≫ 𝟙 _ = forget.map (trivial.map f)`, which it proves through
-- `cancelIso` and `Category.comp_id` while this lemma is untagged.
/-- The map of pairs underlying `trivial.map f` is `f`. -/
lemma forget_map_trivial_map {Q Q' : TopPair.{u}} (f : Q ⟶ Q') :
    Eq (α := Q ⟶ Q') (forget.map (trivial.map f)) f :=
  (rfl)

/-- **The trivial action is a section of the forgetful functor**: the pair underlying the circle
pair `trivial.obj Q` is `Q`, so that `trivial ⋙ forget` is isomorphic to the identity functor
of `TopPair`, by identities. -/
def trivialCompForgetIso : trivial.{u} ⋙ forget ≅ 𝟭 TopPair.{u} :=
  Iso.refl _

-- Not `@[simp]`: rewriting a component to `𝟙 Q` inside a composite leaves the composite's objects
-- as `(trivial ⋙ forget).obj Q` and `(𝟭 TopPair).obj Q`, which agree with `Q` only after
-- unfolding `trivial` and `forget`, so `Category.id_comp`, `Category.comp_id` and
-- `Iso.hom_inv_id_app` no longer match, and `simp` would fail on
-- `trivialCompForgetIso.hom.app Q ≫ trivialCompForgetIso.inv.app Q = 𝟙 _`, which it proves
-- through `Iso.hom_inv_id_app` while this lemma is untagged.
/-- The components of `trivialCompForgetIso` are identities. -/
lemma trivialCompForgetIso_hom_app (Q : TopPair.{u}) :
    Eq (α := Q ⟶ Q) (trivialCompForgetIso.hom.app Q) (𝟙 Q) :=
  (rfl)

-- Not `@[simp]`, for the reason given at `trivialCompForgetIso_hom_app`.
/-- The inverses of the components of `trivialCompForgetIso` are identities. -/
lemma trivialCompForgetIso_inv_app (Q : TopPair.{u}) :
    Eq (α := Q ⟶ Q) (trivialCompForgetIso.inv.app Q) (𝟙 Q) :=
  (rfl)

/-- A map of pairs `f` from the pair underlying a circle pair `P` to a pair `Q`, which does not
change under the action of `Circle` on `P`, as a morphism of circle pairs from `P` to the circle
pair `trivial.obj Q`. -/
def homMkTrivial {P : CirclePair.{u}} {Q : TopPair.{u}} (f : forget.obj P ⟶ Q)
    (hf : ∀ g : Circle, act P g ≫ f = f) : P ⟶ trivial.obj Q :=
  homMk (Q := trivial.obj Q) (f : forget.obj P ⟶ forget.obj (trivial.obj Q)) fun g ↦ by
    rw [act_trivial_obj]
    -- `f` is typed as a map into `Q`, which is `forget.obj (trivial.obj Q)` by definition, so
    -- `rw [Category.comp_id]` cannot see the composite.
    exact (hf g).trans (Category.comp_id f).symm

-- Not `@[simp]`, for the reason given at `forget_map_trivial_map`: `simp` would fail on
-- `forget.map (homMkTrivial f hf) ≫ 𝟙 _ = forget.map (homMkTrivial f hf)`.
/-- The map of pairs underlying `homMkTrivial f hf` is `f`. -/
lemma forget_map_homMkTrivial {P : CirclePair.{u}} {Q : TopPair.{u}} (f : forget.obj P ⟶ Q)
    (hf : ∀ g : Circle, act P g ≫ f = f) :
    Eq (α := forget.obj P ⟶ Q) (forget.map (homMkTrivial f hf)) f :=
  forget_map_homMk _ _

end CirclePair

end SymplecticGeometry

end
