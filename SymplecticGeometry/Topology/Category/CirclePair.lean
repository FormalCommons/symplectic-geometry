/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.Topology.Category.TopPair.Action

/-!
# Topological pairs with a continuous action of the circle

A *circle pair* is a topological pair `(X, A)` with an action of `Circle` on `X` that is jointly
continuous, as a map `Circle × X → X`, and that preserves `A`. Its morphisms are the
equivariant maps of pairs. They form the category `SymplecticGeometry.CirclePair`, the full
subcategory of Mathlib's category `Action TopPair Circle` of actions of `Circle` on objects of
`TopPair` on the objects whose action on the ambient space is jointly continuous
(`SymplecticGeometry.CirclePair.isContinuousAction`). An object of `Action TopPair Circle` only
asks that each `g : Circle` act by a map of pairs, so that the action is continuous in the point
for each fixed `g`; joint continuity is what equivariant homology needs.

Mathlib's `ContAction V G` is the same construction for a concrete category `V` with a forgetful
functor to `TopCat`. `TopPair` is not given such a structure, and the space on which the action
must be continuous is the ambient space `TopPair.fst`, so the property is stated directly here.

## Main definitions

* `SymplecticGeometry.CirclePair.isContinuousAction`: the property of an object of
  `Action TopPair Circle` that the action on the ambient space is jointly continuous.
* `SymplecticGeometry.CirclePair`: the full subcategory of `Action TopPair Circle` that it cuts
  out.
* `SymplecticGeometry.CirclePair.forget`: the forgetful functor `CirclePair ⥤ TopPair`, which is
  faithful.
* `SymplecticGeometry.CirclePair.act P g`: the map of pairs `forget.obj P ⟶ forget.obj P` by which
  `g : Circle` acts; the statements about the action are written through it.
* `SymplecticGeometry.CirclePair.mulAction P`: the same action as a `MulAction` on the ambient
  space, jointly continuous (`SymplecticGeometry.CirclePair.continuousSMul`); not an instance.
* `SymplecticGeometry.CirclePair.of X S hS`: the circle pair `(X, S)` of a space `X` with
  `[MulAction Circle X] [ContinuousSMul Circle X]` and an invariant subset `S`, read off Tau Ceti's
  functor `TopPair.ofSubsetActionFunctor`.
* `SymplecticGeometry.CirclePair.homMk`: the morphism of circle pairs given by an equivariant map
  of the underlying pairs, and `SymplecticGeometry.CirclePair.ofHom`, the morphism
  `of X S hS ⟶ of Y T hT` given by an equivariant continuous map `X → Y` sending `S` into `T`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §8.1 (pairs of
  spaces with a circle action).
-/

public noncomputable section

open CategoryTheory

universe u

namespace SymplecticGeometry

namespace CirclePair

/-- The property of an action of `Circle` on a topological pair `(X, A)` that the action on the
ambient space `X` is jointly continuous, as a map `Circle × X → X`. -/
def isContinuousAction : ObjectProperty (Action TopPair.{u} Circle) := fun P ↦
  Continuous fun p : Circle × P.V.fst ↦ TopPair.Hom.fst (P.ρ p.1).asHom p.2

/-- An action of `Circle` on a pair has the property `isContinuousAction` exactly when it is
jointly continuous on the ambient space. -/
lemma isContinuousAction_iff (P : Action TopPair.{u} Circle) :
    isContinuousAction P ↔
      Continuous fun p : Circle × P.V.fst ↦ TopPair.Hom.fst (P.ρ p.1).asHom p.2 :=
  Iff.rfl

end CirclePair

/-- The category of circle pairs: topological pairs `(X, A)` with an action of `Circle` on `X`
that is jointly continuous and preserves `A`, and equivariant maps of pairs. It is the full
subcategory of `Action TopPair Circle` on the jointly continuous actions. -/
abbrev CirclePair : Type (u + 1) := CirclePair.isContinuousAction.{u}.FullSubcategory

namespace CirclePair

/-- The forgetful functor from circle pairs to topological pairs. -/
-- Exposed so that the statements about `of` and `ofHom` below can type `forget.obj (of X S hS)`
-- as `TopPair.ofSubset S`.
@[expose]
def forget : CirclePair.{u} ⥤ TopPair.{u} :=
  isContinuousAction.ι ⋙ Action.forget TopPair.{u} Circle

/-- The pair underlying a circle pair is the object of its action. -/
lemma forget_obj (P : CirclePair.{u}) : forget.obj P = P.obj.V := (rfl)

/-- The map of pairs underlying a morphism of circle pairs is that of its morphism of actions. -/
lemma forget_map {P Q : CirclePair.{u}} (f : P ⟶ Q) : forget.map f = f.hom.hom := (rfl)

instance : forget.{u}.Faithful :=
  inferInstanceAs (isContinuousAction.ι ⋙ Action.forget TopPair.{u} Circle).Faithful

/-- Two morphisms of circle pairs are equal once their maps of ambient spaces are. -/
@[ext]
lemma hom_ext {P Q : CirclePair.{u}} {f f' : P ⟶ Q}
    (h : TopPair.Hom.fst (forget.map f) = TopPair.Hom.fst (forget.map f')) : f = f' :=
  forget.map_injective (TopPair.hom_ext_of_fst _ h)

/-- The map of pairs by which `g : Circle` acts on the pair underlying a circle pair. -/
def act (P : CirclePair.{u}) (g : Circle) : forget.obj P ⟶ forget.obj P :=
  (P.obj.ρ g).asHom

lemma act_def (P : CirclePair.{u}) (g : Circle) : act P g = (P.obj.ρ g).asHom := (rfl)

/-- The unit of `Circle` acts on a circle pair by the identity. -/
@[simp]
lemma act_one (P : CirclePair.{u}) : act P 1 = 𝟙 _ := by
  rw [act_def, Action.ρ_one, End.one_asHom]
  -- `forget.obj P` is `P.obj.V` by definition (`forget_obj`); `rw [forget_obj]` cannot rewrite
  -- the object of `𝟙`, since the type of the goal depends on it.
  rfl

/-- The action of a product `g * h` on a circle pair is that of `h` followed by that of `g`. -/
@[reassoc]
lemma act_mul (P : CirclePair.{u}) (g h : Circle) : act P (g * h) = act P h ≫ act P g := by
  rw [act_def, act_def, act_def, map_mul, End.mul_asHom]
  -- The two sides differ only in writing the objects of the composite as `forget.obj P` or as
  -- `P.obj.V`, equal by definition (`forget_obj`); `rw` cannot rewrite them.
  rfl

/-- The unit of `Circle` fixes every point of the ambient space of a circle pair. -/
lemma act_one_apply (P : CirclePair.{u}) (x : (forget.obj P).fst) :
    TopPair.Hom.fst (act P 1) x = x := by
  simp

/-- On the ambient space of a circle pair, `g * h` acts by acting with `h` and then with `g`. -/
@[simp]
lemma act_mul_apply (P : CirclePair.{u}) (g h : Circle) (x : (forget.obj P).fst) :
    TopPair.Hom.fst (act P (g * h)) x =
      TopPair.Hom.fst (act P g) (TopPair.Hom.fst (act P h) x) := by
  simp [act_mul]

/-- The action of `Circle` on the ambient space of a circle pair is jointly continuous. -/
lemma continuous_act (P : CirclePair.{u}) :
    Continuous fun p : Circle × (forget.obj P).fst ↦ TopPair.Hom.fst (act P p.1) p.2 :=
  (isContinuousAction_iff _).1 P.property

/-- The action of `Circle` on a circle pair preserves the subspace. -/
lemma mapsTo_act_range (P : CirclePair.{u}) (g : Circle) :
    Set.MapsTo (TopPair.Hom.fst (act P g)) (Set.range (forget.obj P).map)
      (Set.range (forget.obj P).map) := by
  rintro _ ⟨a, rfl⟩
  exact ⟨TopPair.Hom.snd (act P g) a, TopPair.Hom.w_apply _ a⟩

/-- The action of `Circle` on the ambient space of a circle pair, as a `MulAction`. It is not an
instance: on `of X S hS` it would be a second action of `Circle` on `X`, equal to the given one
only after unfolding. -/
@[implicit_reducible]
def mulAction (P : CirclePair.{u}) : MulAction Circle (forget.obj P).fst where
  smul g x := TopPair.Hom.fst (act P g) x
  one_smul := act_one_apply P
  mul_smul := act_mul_apply P

lemma smul_def (P : CirclePair.{u}) (g : Circle) (x : (forget.obj P).fst) :
    letI := mulAction P
    g • x = TopPair.Hom.fst (act P g) x :=
  (rfl)

/-- The action `mulAction P` on the ambient space of a circle pair is jointly continuous. -/
lemma continuousSMul (P : CirclePair.{u}) :
    letI := mulAction P
    ContinuousSMul Circle (forget.obj P).fst :=
  letI := mulAction P
  ⟨continuous_act P⟩

/-- A morphism of circle pairs commutes with the actions of `Circle`. -/
@[reassoc]
lemma act_comp_forget_map {P Q : CirclePair.{u}} (f : P ⟶ Q) (g : Circle) :
    act P g ≫ forget.map f = forget.map f ≫ act Q g :=
  f.hom.comm g

/-- A morphism of circle pairs commutes with the actions of `Circle` on the ambient spaces,
pointwise. -/
@[simp]
lemma forget_map_act_apply {P Q : CirclePair.{u}} (f : P ⟶ Q) (g : Circle)
    (x : (forget.obj P).fst) :
    TopPair.Hom.fst (forget.map f) (TopPair.Hom.fst (act P g) x) =
      TopPair.Hom.fst (act Q g) (TopPair.Hom.fst (forget.map f) x) := by
  rw [← TopCat.comp_app, ← TopPair.Hom.fst_comp, act_comp_forget_map, TopPair.Hom.fst_comp,
    TopCat.comp_app]

/-- The morphism of circle pairs given by a map of the underlying pairs that commutes with the
actions of `Circle`. -/
def homMk {P Q : CirclePair.{u}} (f : forget.obj P ⟶ forget.obj Q)
    (hf : ∀ g : Circle, act P g ≫ f = f ≫ act Q g) : P ⟶ Q :=
  ObjectProperty.homMk ⟨f, hf⟩

@[simp]
lemma forget_map_homMk {P Q : CirclePair.{u}} (f : forget.obj P ⟶ forget.obj Q)
    (hf : ∀ g : Circle, act P g ≫ f = f ≫ act Q g) :
    forget.map (homMk f hf) = f :=
  (rfl)

section Of

variable (X : TopCat.{u}) [MulAction Circle X] [ContinuousSMul Circle X] (S : Set X)
  (hS : ∀ g : Circle, Set.MapsTo (g • ·) S S)

/-- The circle pair `(X, S)` of a space `X` with a jointly continuous action of `Circle` and a
subset `S` that the action preserves. -/
@[expose]
def of : CirclePair.{u} where
  obj := Action.FunctorCategoryEquivalence.inverse.obj (TopPair.ofSubsetActionFunctor X Circle S hS)
  property := by
    refine (isContinuousAction_iff _).2 <| (continuous_smul (M := Circle) (X := X)).congr fun p ↦ ?_
    exact (TopPair.ofSubsetActionFunctor_map_fst_apply X Circle S hS p.1 p.2).symm

@[simp]
lemma forget_obj_of : forget.obj (of X S hS) = TopPair.ofSubset S := (rfl)

/-- In the circle pair `(X, S)`, an element of `Circle` acts on `X` by `g • ·`. -/
@[simp]
lemma of_act_fst_apply (g : Circle) (x : X) :
    TopPair.Hom.fst (act (of X S hS) g) x = g • x :=
  TopPair.ofSubsetActionFunctor_map_fst_apply X Circle S hS g x

/-- In the circle pair `(X, S)`, an element `g` of `Circle` acts by the map of pairs induced by
`g • ·`. -/
lemma of_act (g : Circle) :
    act (of X S hS) g =
      TopPair.ofSubsetMap (TopCat.ofHom ⟨(g • · : X → X), continuous_const_smul g⟩) (hS g) :=
  (rfl)

variable {X S hS} {Y Z : TopCat.{u}} [MulAction Circle Y] [ContinuousSMul Circle Y]
  [MulAction Circle Z] [ContinuousSMul Circle Z] {T : Set Y}
  {hT : ∀ g : Circle, Set.MapsTo (g • ·) T T}
  {U : Set Z} {hU : ∀ g : Circle, Set.MapsTo (g • ·) U U}

/-- The morphism of circle pairs `(X, S) ⟶ (Y, T)` given by a continuous map `f : X → Y` that
commutes with the actions of `Circle` and sends `S` into `T`. -/
def ofHom (f : X ⟶ Y) (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x)
    (hfS : Set.MapsTo f S T) : of X S hS ⟶ of Y T hT :=
  homMk (TopPair.ofSubsetMap f hfS) fun g ↦ by
    rw [of_act, of_act]
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
      (ConcreteCategory.hom_ext _ _ fun x ↦ by simp [hf])

@[simp]
lemma forget_map_ofHom (f : X ⟶ Y) (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x)
    (hfS : Set.MapsTo f S T) :
    forget.map (ofHom (hS := hS) (hT := hT) f hf hfS) = TopPair.ofSubsetMap f hfS :=
  (rfl)

@[simp]
lemma ofHom_id (hf : ∀ (g : Circle) (x : X), (𝟙 X : X ⟶ X) (g • x) = g • (𝟙 X : X ⟶ X) x)
    (hfS : Set.MapsTo (𝟙 X : X ⟶ X) S S) :
    ofHom (hS := hS) (hT := hS) (𝟙 X) hf hfS = 𝟙 (of X S hS) := by
  ext1
  exact congrArg TopPair.Hom.fst
    ((TopPair.ofSubsetMap_id hfS).trans (forget.map_id (of X S hS)).symm)

@[reassoc]
lemma ofHom_comp (f : X ⟶ Y) (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x)
    (hfS : Set.MapsTo f S T) (f' : Y ⟶ Z) (hf' : ∀ (g : Circle) (y : Y), f' (g • y) = g • f' y)
    (hf'T : Set.MapsTo f' T U) :
    ofHom (hS := hS) (hT := hT) f hf hfS ≫ ofHom (hT := hU) f' hf' hf'T =
      ofHom (f ≫ f') (fun g x ↦ by simp [hf, hf']) (hf'T.comp hfS) := by
  ext1
  rw [Functor.map_comp, forget_map_ofHom, forget_map_ofHom, forget_map_ofHom]
  exact congrArg TopPair.Hom.fst (TopPair.ofSubsetMap_comp _ _ _ _ _).symm

end Of

end CirclePair

end SymplecticGeometry

end
