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
public import SymplecticGeometry.Topology.Category.TopPair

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
* `SymplecticGeometry.CirclePair.ofSpace X`: the absolute circle pair `of X ∅ _`, with empty
  subspace, and `SymplecticGeometry.CirclePair.ofSpaceHom`, the morphism
  `ofSpace X ⟶ ofSpace Y` given by an equivariant continuous map `X → Y`. Its ambient space is
  read as `X` through `SymplecticGeometry.CirclePair.ofSpaceHomeomorph`, the case of
  `ofHomeomorph` below.
* `SymplecticGeometry.CirclePair.ofSpaceLift`: the morphism `ofSpace X ⟶ P` to any circle pair
  given by an equivariant continuous map from `X` to the ambient space of `P`.
* `SymplecticGeometry.CirclePair.point`: the one-point circle pair, a terminal object
  (`SymplecticGeometry.CirclePair.isTerminalPoint`), with the morphisms
  `SymplecticGeometry.CirclePair.toPoint P` to it.
* `SymplecticGeometry.CirclePair.ofActionFunctor X S hS hGS`: for a further action of a monoid
  `G` on `X` by continuous maps, commuting with that of `Circle` and preserving `S`, the circle
  pair `of X S hS` with the action of `G` by `ofHom`, as a functor `SingleObj G ⥤ CirclePair`,
  the counterpart of Tau Ceti's `TopPair.ofSubsetActionFunctor`;
  `SymplecticGeometry.CirclePair.ofActionFunctorHom`, the map of these functors induced by a
  continuous map that commutes with both actions and maps the subsets into each other; and
  `SymplecticGeometry.CirclePair.ofActionFunctorMap`, its case of the identity of `X` for
  `S ⊆ T`.
* `SymplecticGeometry.CirclePair.supportPairPresheaf X Z hZ hGZ`: for a monotone family
  `K ↦ Z_K` of subsets of `X`, indexed by a preorder, whose complements both actions preserve,
  the functors `ofActionFunctor` of the pairs `(X, X ∖ Z_K)`, contravariant in `K`. It is the
  circle-pair counterpart of Tau Ceti's `TauCeti.ImplicitAtlas.supportPairPresheaf`, whose
  construction it follows, indexed by any preorder rather than by the compact sets of a space;
  equivariant presheaves of circle pairs, such as the deformation circle pairs of
  `SymplecticGeometry.Topology.ImplicitAtlas.Circle.VirtualComplex.Basic`, take their functor and
  presheaf laws from it.
* `SymplecticGeometry.CirclePair.prod`: the product functor `CirclePair × TopPair ⥤ CirclePair`.
  It sends a circle pair `P` with pair `(Y, Y')` and a pair `Q` with pair `(Z, Z')` to the circle
  pair `(Y × Z, Y' × Z ∪ Y × Z')` (`prodObj`), on which `Circle` acts on `Y` as on `P` and
  trivially on `Z` (`prodMulAction`, not an instance). As in Tau Ceti's `TopCat.shufflePair`, the
  ambient space is the product `Y ⊗ Z` of `TopCat` and the subspace is Tau Ceti's
  `TopPair.prodSubspace`, the union of the preimages under the projections
  `CartesianMonoidalCategory.fst` and `CartesianMonoidalCategory.snd`. It sends a pair of
  morphisms to the product `⊗ₘ` of their maps of ambient spaces (`prodMap`), as in
  `TopCat.shufflePair_naturality`, so that Tau Ceti's lemmas about these products apply.
* `SymplecticGeometry.CirclePair.prodAssoc P Q Q'`: the associator
  `prodObj (prodObj P Q) Q' ≅ prodObj P (TopPair.ofSubset (Q.prodSubspace Q'))` of the product
  with two pairs on which `Circle` acts trivially. On ambient spaces it is the associator `α_` of
  `TopCat` (`forget_map_prodAssoc_hom`), and it is natural in the three factors
  (`prodAssoc_hom_naturality`).
* `SymplecticGeometry.CirclePair.ofHomeomorph`, `SymplecticGeometry.CirclePair.prodObjHomeomorph`
  and `SymplecticGeometry.CirclePair.prodHomeomorph`: the identity of `X`, or of `Y × Z`, read as a
  homeomorphism from the ambient space of `forget.obj (of X S hS)`, `forget.obj (prodObj P Q)` or
  `forget.obj (prod.obj (P, Q))`. These types agree with `X` or `Y × Z` only after unfolding, so
  `simp` cannot pass a point from one to the other. Each pointwise `simp` lemma therefore comes in
  two forms: one for points typed as `X` or `Y × Z` (such as `of_act_fst_apply`), and a primed one
  for points typed as the ambient space (such as `of_act_fst_apply'`), which goes through these
  homeomorphisms. With them, `ext x; simp` proves `ofHom_comp` and `prodMap_comp`. Lemmas such
  as `ofHomeomorph_apply`, `fst_prodObjHomeomorph` and `prodHomeomorph_def` give the values of
  these homeomorphisms; they are not `@[simp]`.

  Where the right side of such a lemma has a type other than that of its left side, such as `X`
  against the ambient space of `forget.obj (of X S hS)`, the equation is stated in the type of
  the right side, by `Eq (α := X) …`, and the left side stays as `simp` meets it. `simp` closes
  a goal `a = a` only when the type of the equation is that of `a` without unfolding plain
  (semireducible) definitions such as `CirclePair.forget` and `CirclePair.of`, so an equation in
  the ambient space would stay open, and `simp only` would not prove the lemma's own statement.
  A goal stated in the ambient space would stay open in the same way after the rewrite. So for
  each such ambient space there is a `simp` lemma, proved by `Iff.rfl`, that retypes an equation
  between points of `X` or `Y × Z` (or between subsets) stated in it as one in `X` or `Y × Z`,
  such as `forget_obj_of_fst_eq_iff` and `forget_obj_prodObj_fst_eq_iff`; where the right sides
  of the primed lemmas are typed as points of the ambient space of another circle pair, a primed
  lemma retypes the equation to that space. With them, plain `simp` closes such goals in either
  type. `simp` indexes these lemmas by the type of the equation, so each applies only to
  equations in its own ambient space.

  At a concrete space `X = TopCat.of Y`, `simp` first reduces the codomain `↑(TopCat.of Y)` in
  the type of the coercion of `ofHomeomorph X S hS` or `ofSpaceHomeomorph X` to `Y`, while the
  index of a simp lemma keeps that codomain as a projection, which does not match `Y`. So a
  `@[simp]` lemma about such a coercion at `TopCat.of Y` marks the type of the coercion with
  `no_index`, as in `DFunLike.coe (F := no_index _) (ofSpaceHomeomorph (TopCat.of Y)) x`; see
  `CirclePair.ofSpaceHomeomorph_freeOrbitOne`, and the note on the same cause in
  `SymplecticGeometry.Topology.Category.TopCat.Monoidal`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §8.1 (pairs of
  spaces with a circle action).
-/

public noncomputable section

open CategoryTheory MonoidalCategory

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
      (Set.range (forget.obj P).map) :=
  TopPair.mapsTo_range_map (act P g)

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

/-- An equation between points of `X`, read in the ambient space of `forget.obj (of X S hS)`, is
one in `X`. As a `simp` lemma it retypes such an equation, so that `simp` closes it once its two
sides agree, as said in the module docstring. -/
@[simp]
lemma forget_obj_of_fst_eq_iff (a b : X) : Eq (α := (forget.obj (of X S hS)).fst) a b ↔ a = b :=
  Iff.rfl

/-- An equation between subsets of `X`, read as subsets of the ambient space of
`forget.obj (of X S hS)`, is one between subsets of `X`, as in `forget_obj_of_fst_eq_iff`. -/
@[simp]
lemma forget_obj_of_fst_set_eq_iff (A B : Set X) :
    Eq (α := Set (forget.obj (of X S hS)).fst) A B ↔ A = B :=
  Iff.rfl

/-- The subspace of the pair underlying the circle pair `(X, S)` is `S`. -/
@[simp]
lemma range_forget_obj_of_map :
    Eq (α := Set X) (Set.range (α := (forget.obj (of X S hS)).fst) (forget.obj (of X S hS)).map)
      S :=
  TopPair.range_ofSubset_map

/-- In the circle pair `(X, S)`, an element of `Circle` acts on `X` by `g • ·`. -/
@[simp]
lemma of_act_fst_apply (g : Circle) (x : X) :
    Eq (α := X) (TopPair.Hom.fst (act (of X S hS) g) x) (g • x) :=
  TopPair.ofSubsetActionFunctor_map_fst_apply X Circle S hS g x

/-- In the circle pair `(X, S)`, an element `g` of `Circle` acts by the map of pairs induced by
`g • ·`. -/
lemma of_act (g : Circle) :
    act (of X S hS) g =
      TopPair.ofSubsetMap (TopCat.ofHom ⟨(g • · : X → X), continuous_const_smul g⟩) (hS g) :=
  (rfl)

/-- The ambient space of the circle pair `(X, S)` is `X`: the identity of `X`, read as a
homeomorphism from the ambient space of `forget.obj (of X S hS)`. The two types agree only after
unfolding `forget` and `of`, so the lemmas about points of that ambient space, such as those that
`ext` produces, go through it (`of_act_fst_apply'`, `forget_map_ofHom_fst_apply'`). -/
def ofHomeomorph : (forget.obj (of X S hS)).fst ≃ₜ X :=
  Homeomorph.refl X

-- Not `@[simp]`: the right side puts a point typed as one space where the other is expected,
-- which `simp` cannot see through, as said in the module docstring.
lemma ofHomeomorph_apply (x : (forget.obj (of X S hS)).fst) : ofHomeomorph X S hS x = x :=
  (rfl)

lemma ofHomeomorph_symm_apply (x : X) : (ofHomeomorph X S hS).symm x = x :=
  (rfl)

/-- In the circle pair `(X, S)`, an element `g` of `Circle` acts on a point `x` of the ambient
space by `g • ·` on `X`, read through `ofHomeomorph`. Unlike `of_act_fst_apply`, this applies to
`x` typed as a point of the ambient space of `forget.obj (of X S hS)`. -/
@[simp]
lemma of_act_fst_apply' (g : Circle) (x : (forget.obj (of X S hS)).fst) :
    TopPair.Hom.fst (act (of X S hS) g) x =
      (ofHomeomorph X S hS).symm (g • ofHomeomorph X S hS x) :=
  of_act_fst_apply X S hS g x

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

-- Not `@[simp]`: it changes the type of the map from `forget.obj (of X S hS) ⟶ _` to
-- `TopPair.ofSubset S ⟶ _`, after which the pointwise lemmas below no longer match.
lemma forget_map_ofHom (f : X ⟶ Y) (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x)
    (hfS : Set.MapsTo f S T) :
    forget.map (ofHom (hS := hS) (hT := hT) f hf hfS) = TopPair.ofSubsetMap f hfS :=
  (rfl)

/-- On ambient spaces, `ofHom f hf hfS` is `f`. -/
@[simp]
lemma forget_map_ofHom_fst_apply (f : X ⟶ Y) (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x)
    (hfS : Set.MapsTo f S T) (x : X) :
    Eq (α := Y) (TopPair.Hom.fst (forget.map (ofHom (hS := hS) (hT := hT) f hf hfS)) x) (f x) :=
  TopPair.ofSubsetMap_fst_apply f hfS x

/-- On ambient spaces, `ofHom f hf hfS` is `f`, read through `ofHomeomorph`. Unlike
`forget_map_ofHom_fst_apply`, this applies to `x` typed as a point of the ambient space of
`forget.obj (of X S hS)`. -/
@[simp]
lemma forget_map_ofHom_fst_apply' (f : X ⟶ Y) (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x)
    (hfS : Set.MapsTo f S T) (x : (forget.obj (of X S hS)).fst) :
    TopPair.Hom.fst (forget.map (ofHom (hS := hS) (hT := hT) f hf hfS)) x =
      (ofHomeomorph Y T hT).symm (f (ofHomeomorph X S hS x)) :=
  forget_map_ofHom_fst_apply f hf hfS x

@[simp]
lemma ofHom_id (hf : ∀ (g : Circle) (x : X), (𝟙 X : X ⟶ X) (g • x) = g • (𝟙 X : X ⟶ X) x)
    (hfS : Set.MapsTo (𝟙 X : X ⟶ X) S S) :
    ofHom (hS := hS) (hT := hS) (𝟙 X) hf hfS = 𝟙 (of X S hS) := by
  ext x
  simp

@[reassoc]
lemma ofHom_comp (f : X ⟶ Y) (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x)
    (hfS : Set.MapsTo f S T) (f' : Y ⟶ Z) (hf' : ∀ (g : Circle) (y : Y), f' (g • y) = g • f' y)
    (hf'T : Set.MapsTo f' T U) :
    ofHom (hS := hS) (hT := hT) f hf hfS ≫ ofHom (hT := hU) f' hf' hf'T =
      ofHom (f ≫ f') (fun g x ↦ by simp [hf, hf']) (hf'T.comp hfS) := by
  ext x
  simp

end Of

section OfSpace

variable (X : TopCat.{u}) [MulAction Circle X] [ContinuousSMul Circle X]

/-- The absolute circle pair `(X, ∅)` of a space `X` with a jointly continuous action of
`Circle`. -/
@[expose]
def ofSpace : CirclePair.{u} :=
  of X ∅ fun _ ↦ Set.mapsTo_empty _ _

lemma ofSpace_def : ofSpace X = of X ∅ fun _ ↦ Set.mapsTo_empty _ _ := (rfl)

lemma forget_obj_ofSpace : forget.obj (ofSpace X) = TopPair.ofSubset (∅ : Set X) := (rfl)

/-- An equation between points of `X`, read in the ambient space of `forget.obj (ofSpace X)`, is
one in `X`, as in `forget_obj_of_fst_eq_iff`. -/
@[simp]
lemma forget_obj_ofSpace_fst_eq_iff (a b : X) :
    Eq (α := (forget.obj (ofSpace X)).fst) a b ↔ a = b :=
  Iff.rfl

/-- The subspace of the absolute circle pair `(X, ∅)` is empty. -/
instance isEmpty_forget_obj_ofSpace_snd : IsEmpty (forget.obj (ofSpace X)).snd :=
  inferInstanceAs (IsEmpty (∅ : Set X))

/-- The ambient space of the circle pair `(X, ∅)` is `X`: the identity of `X`, read as a
homeomorphism from the ambient space of `forget.obj (ofSpace X)`, as `ofHomeomorph` is for
`of X S hS`. -/
def ofSpaceHomeomorph : (forget.obj (ofSpace X)).fst ≃ₜ X :=
  ofHomeomorph X ∅ fun _ ↦ Set.mapsTo_empty _ _

-- Not `@[simp]`, for the reason given at `ofHomeomorph_apply`.
lemma ofSpaceHomeomorph_apply (x : (forget.obj (ofSpace X)).fst) : ofSpaceHomeomorph X x = x :=
  (rfl)

lemma ofSpaceHomeomorph_symm_apply (x : X) : (ofSpaceHomeomorph X).symm x = x :=
  (rfl)

/-- In the circle pair `(X, ∅)`, an element of `Circle` acts on `X` by `g • ·`. -/
@[simp]
lemma ofSpace_act_fst_apply (g : Circle) (x : X) :
    Eq (α := X) (TopPair.Hom.fst (act (ofSpace X) g) x) (g • x) :=
  of_act_fst_apply X ∅ (fun _ ↦ Set.mapsTo_empty _ _) g x

/-- In the circle pair `(X, ∅)`, an element `g` of `Circle` acts on a point `x` of the ambient
space by `g • ·` on `X`, read through `ofSpaceHomeomorph`. Unlike `ofSpace_act_fst_apply`, this
applies to `x` typed as a point of the ambient space of `forget.obj (ofSpace X)`. -/
@[simp]
lemma ofSpace_act_fst_apply' (g : Circle) (x : (forget.obj (ofSpace X)).fst) :
    TopPair.Hom.fst (act (ofSpace X) g) x =
      (ofSpaceHomeomorph X).symm (g • ofSpaceHomeomorph X x) :=
  ofSpace_act_fst_apply X g x

variable {X} {Y Z : TopCat.{u}} [MulAction Circle Y] [ContinuousSMul Circle Y]
  [MulAction Circle Z] [ContinuousSMul Circle Z]

/-- The morphism of absolute circle pairs `(X, ∅) ⟶ (Y, ∅)` given by a continuous map
`f : X → Y` that commutes with the actions of `Circle`. -/
def ofSpaceHom (f : X ⟶ Y) (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x) :
    ofSpace X ⟶ ofSpace Y :=
  ofHom f hf (Set.mapsTo_empty _ _)

lemma ofSpaceHom_def (f : X ⟶ Y) (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x) :
    ofSpaceHom f hf = ofHom f hf (Set.mapsTo_empty _ _) :=
  (rfl)

-- Not `@[simp]`, for the reason given at `forget_map_ofHom`.
lemma forget_map_ofSpaceHom (f : X ⟶ Y) (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x) :
    forget.map (ofSpaceHom f hf) = TopPair.ofSubsetMap f (Set.mapsTo_empty _ _) :=
  (rfl)

/-- On ambient spaces, `ofSpaceHom f hf` is `f`. -/
@[simp]
lemma forget_map_ofSpaceHom_fst_apply (f : X ⟶ Y)
    (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x) (x : X) :
    Eq (α := Y) (TopPair.Hom.fst (forget.map (ofSpaceHom f hf)) x) (f x) :=
  forget_map_ofHom_fst_apply f hf (Set.mapsTo_empty _ _) x

/-- On ambient spaces, `ofSpaceHom f hf` is `f`, read through `ofSpaceHomeomorph`. Unlike
`forget_map_ofSpaceHom_fst_apply`, this applies to `x` typed as a point of the ambient space of
`forget.obj (ofSpace X)`. -/
@[simp]
lemma forget_map_ofSpaceHom_fst_apply' (f : X ⟶ Y)
    (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x) (x : (forget.obj (ofSpace X)).fst) :
    TopPair.Hom.fst (forget.map (ofSpaceHom f hf)) x =
      (ofSpaceHomeomorph Y).symm (f (ofSpaceHomeomorph X x)) :=
  forget_map_ofSpaceHom_fst_apply f hf x

@[simp]
lemma ofSpaceHom_id (hf : ∀ (g : Circle) (x : X), (𝟙 X : X ⟶ X) (g • x) = g • (𝟙 X : X ⟶ X) x) :
    ofSpaceHom (𝟙 X) hf = 𝟙 (ofSpace X) := by
  ext x
  simp

@[reassoc]
lemma ofSpaceHom_comp (f : X ⟶ Y) (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x)
    (f' : Y ⟶ Z) (hf' : ∀ (g : Circle) (y : Y), f' (g • y) = g • f' y) :
    ofSpaceHom f hf ≫ ofSpaceHom f' hf' =
      ofSpaceHom (f ≫ f') (fun g x ↦ by simp [hf, hf']) := by
  ext x
  simp

variable {P : CirclePair.{u}}

/-- The morphism of circle pairs `(X, ∅) ⟶ P` given by a continuous map `f` from `X` to the
ambient space of `P` that commutes with the actions of `Circle`. -/
def ofSpaceLift (f : X ⟶ (forget.obj P).fst)
    (hf : ∀ (g : Circle) (x : X), f (g • x) = TopPair.Hom.fst (act P g) (f x)) :
    ofSpace X ⟶ P :=
  homMk (TopPair.ofSubsetLift f (Set.mapsTo_empty _ _)) fun g ↦
    TopPair.hom_ext_of_fst _ <| ConcreteCategory.hom_ext _ _ fun x ↦ by
      have hF (y : (forget.obj (ofSpace X)).fst) :
          TopPair.Hom.fst (TopPair.ofSubsetLift f (Set.mapsTo_empty _ _)) y =
            f (ofSpaceHomeomorph X y) :=
        TopPair.ofSubsetLift_fst_apply _ _ y
      -- No `rw` here: the source of `TopPair.ofSubsetLift` is `TopPair.ofSubset ∅`, while the
      -- composites of the goal take it to be `forget.obj (ofSpace X)`, and the two agree only
      -- after unfolding `ofSpace`, so rewriting gives a motive that is not type correct.
      refine ((ConcreteCategory.congr_hom (TopPair.Hom.fst_comp _ _) x).trans ?_).trans
        (ConcreteCategory.congr_hom (TopPair.Hom.fst_comp _ _) x).symm
      exact (hF _).trans (((congrArg f ((congrArg (ofSpaceHomeomorph X)
        (ofSpace_act_fst_apply' X g x)).trans (Homeomorph.apply_symm_apply _ _))).trans
          (hf g _)).trans (congrArg _ (hF x).symm))

/-- On ambient spaces, `ofSpaceLift f hf` is `f`. -/
@[simp]
lemma forget_map_ofSpaceLift_fst_apply (f : X ⟶ (forget.obj P).fst)
    (hf : ∀ (g : Circle) (x : X), f (g • x) = TopPair.Hom.fst (act P g) (f x)) (x : X) :
    TopPair.Hom.fst (forget.map (ofSpaceLift f hf)) x = f x :=
  TopPair.ofSubsetLift_fst_apply _ _ x

/-- On ambient spaces, `ofSpaceLift f hf` is `f`, read through `ofSpaceHomeomorph`. Unlike
`forget_map_ofSpaceLift_fst_apply`, this applies to `x` typed as a point of the ambient space of
`forget.obj (ofSpace X)`. -/
@[simp]
lemma forget_map_ofSpaceLift_fst_apply' (f : X ⟶ (forget.obj P).fst)
    (hf : ∀ (g : Circle) (x : X), f (g • x) = TopPair.Hom.fst (act P g) (f x))
    (x : (forget.obj (ofSpace X)).fst) :
    TopPair.Hom.fst (forget.map (ofSpaceLift f hf)) x = f (ofSpaceHomeomorph X x) :=
  forget_map_ofSpaceLift_fst_apply f hf x

/-- A morphism of circle pairs `(X, ∅) ⟶ P` is `ofSpaceLift f hf` as soon as its map of
ambient spaces is `f`: the morphism that `ofSpaceLift` gives is unique. -/
lemma eq_ofSpaceLift (f : X ⟶ (forget.obj P).fst)
    (hf : ∀ (g : Circle) (x : X), f (g • x) = TopPair.Hom.fst (act P g) (f x))
    (φ : ofSpace X ⟶ P) (h : ∀ x : X, TopPair.Hom.fst (forget.map φ) x = f x) :
    φ = ofSpaceLift f hf := by
  ext x
  rw [forget_map_ofSpaceLift_fst_apply', ofSpaceHomeomorph_apply]
  -- `x` is a point of `X`: the ambient space of `forget.obj (ofSpace X)` is `X` by definition.
  exact h x

/-- Precomposing `ofSpaceLift f' hf'` with `ofSpaceHom f hf` lifts the composite `f ≫ f'`. -/
@[reassoc]
lemma ofSpaceHom_comp_ofSpaceLift (f : X ⟶ Y)
    (hf : ∀ (g : Circle) (x : X), f (g • x) = g • f x) (f' : Y ⟶ (forget.obj P).fst)
    (hf' : ∀ (g : Circle) (y : Y), f' (g • y) = TopPair.Hom.fst (act P g) (f' y)) :
    ofSpaceHom f hf ≫ ofSpaceLift f' hf' =
      ofSpaceLift (f ≫ f') (fun g x ↦ by simp [hf, hf']) := by
  ext x
  simp

/-- Postcomposing `ofSpaceLift f hf` with a morphism `φ : P ⟶ Q` lifts the composite of `f`
with the map of ambient spaces of `φ`. -/
@[reassoc]
lemma ofSpaceLift_comp {Q : CirclePair.{u}} (f : X ⟶ (forget.obj P).fst)
    (hf : ∀ (g : Circle) (x : X), f (g • x) = TopPair.Hom.fst (act P g) (f x)) (φ : P ⟶ Q) :
    ofSpaceLift f hf ≫ φ =
      ofSpaceLift (f ≫ TopPair.Hom.fst (forget.map φ)) (fun g x ↦ by simp [hf]) := by
  ext x
  simp

end OfSpace

section Point

/-- **The one-point circle pair** `(pt, pt)`: the point, with the trivial action of `Circle`, and
the whole point as subspace. It is a terminal object of `CirclePair` (`isTerminalPoint`). -/
def point : CirclePair.{u} :=
  of (TopCat.of PUnit.{u + 1}) Set.univ fun _ ↦ Set.mapsTo_univ _ _

/-- The morphism from a circle pair to the one-point circle pair, the constant map; it is the only
one (`hom_ext_point`). -/
def toPoint (P : CirclePair.{u}) : P ⟶ point :=
  homMk (TopPair.toOfSubset (TopCat.ofHom (ContinuousMap.const _ PUnit.unit))
      (Set.mapsTo_univ _ _))
    fun _ ↦ TopPair.hom_ext_of_fst _ (TopCat.ext fun _ ↦ rfl)

-- The ambient space of `point` is `PUnit` by unfolding, so any two of its points are equal by
-- `rfl`; the same holds in `toPoint` above.
/-- Any two morphisms to the one-point circle pair are equal. -/
lemma hom_ext_point {P : CirclePair.{u}} (f f' : P ⟶ point) : f = f' :=
  hom_ext (TopCat.ext fun _ ↦ rfl)

/-- The one-point circle pair is a terminal object of `CirclePair`. -/
def isTerminalPoint : Limits.IsTerminal point.{u} :=
  Limits.IsTerminal.ofUniqueHom toPoint fun _ _ ↦ hom_ext_point _ _

/-- A morphism of circle pairs followed by the morphism to the one-point circle pair is the
morphism to the one-point circle pair. -/
@[reassoc (attr := simp)]
lemma comp_toPoint {P Q : CirclePair.{u}} (f : P ⟶ Q) : f ≫ toPoint Q = toPoint P :=
  hom_ext_point _ _

/-- The morphism from the one-point circle pair to itself is its identity. -/
@[simp]
lemma toPoint_point : toPoint point.{u} = 𝟙 point :=
  hom_ext_point _ _

end Point

section OfAction

variable {G : Type*} [Monoid G] (X : TopCat.{u}) [MulAction Circle X] [ContinuousSMul Circle X]
  [MulAction G X] [ContinuousConstSMul G X] [SMulCommClass G Circle X]

/-- **A circle pair with a commuting action of a monoid `G`.** For a space `X` with a jointly
continuous action of `Circle` and a commuting action of `G` by continuous maps, and a subset `S`
that both actions preserve, the circle pair `(X, S)` of `of X S hS`, on which `g : G` acts by the
morphism of circle pairs `ofHom` induced by `g • ·`, as a functor `SingleObj G ⥤ CirclePair`. It
is the circle-pair counterpart of Tau Ceti's `TopPair.ofSubsetActionFunctor`. -/
-- Exposed so that its values are definitionally the circle pairs `of X S hS`: maps of functors
-- out of and into it typecheck only then.
@[expose]
def ofActionFunctor (S : Set X) (hS : ∀ g : Circle, Set.MapsTo (g • ·) S S)
    (hGS : ∀ g : G, Set.MapsTo (g • ·) S S) : SingleObj G ⥤ CirclePair.{u} :=
  SingleObj.functor
    { toFun g := .of <| ofHom (hS := hS) (hT := hS)
        (TopCat.ofHom ⟨(g • · : X → X), continuous_const_smul g⟩) (fun z x ↦ smul_comm g z x)
        (hGS g)
      map_one' := End.ext <| by ext x; simp
      map_mul' g h := End.ext <| by ext x; simp [mul_smul] }

variable (S T U : Set X) (hS : ∀ g : Circle, Set.MapsTo (g • ·) S S)
  (hT : ∀ g : Circle, Set.MapsTo (g • ·) T T) (hU : ∀ g : Circle, Set.MapsTo (g • ·) U U)
  (hGS : ∀ g : G, Set.MapsTo (g • ·) S S) (hGT : ∀ g : G, Set.MapsTo (g • ·) T T)
  (hGU : ∀ g : G, Set.MapsTo (g • ·) U U)

@[simp]
lemma ofActionFunctor_obj (Y : SingleObj G) : (ofActionFunctor X S hS hGS).obj Y = of X S hS :=
  (rfl)

/-- An equation between points of `X`, read in the ambient space of the value of
`ofActionFunctor X S hS hGS`, is one in `X`, as in `forget_obj_of_fst_eq_iff`. -/
@[simp]
lemma forget_obj_ofActionFunctor_obj_fst_eq_iff (Y : SingleObj G) (a b : X) :
    Eq (α := (forget.obj ((ofActionFunctor X S hS hGS).obj Y)).fst) a b ↔ a = b :=
  Iff.rfl

/-- An equation between points of the ambient space of `forget.obj (of X S hS)`, read in that of
the value of `ofActionFunctor X S hS hGS`, is one in the former. Unlike
`forget_obj_ofActionFunctor_obj_fst_eq_iff`, this applies to points typed as those of the ambient
space of `forget.obj (of X S hS)`, such as the right sides of the primed lemmas below. -/
@[simp]
lemma forget_obj_ofActionFunctor_obj_fst_eq_iff' (Y : SingleObj G)
    (a b : (forget.obj (of X S hS)).fst) :
    Eq (α := (forget.obj ((ofActionFunctor X S hS hGS).obj Y)).fst) a b ↔ a = b :=
  Iff.rfl

/-- An element `g` of `G` acts on the circle pair `(X, S)` by the morphism `ofHom` induced by
`g • ·`. -/
lemma ofActionFunctor_map (g : G) :
    (ofActionFunctor X S hS hGS).map (X := SingleObj.star _) (Y := SingleObj.star _) g =
      ofHom (hS := hS) (hT := hS) (TopCat.ofHom ⟨(g • · : X → X), continuous_const_smul g⟩)
        (fun z x ↦ smul_comm g z x) (hGS g) :=
  (rfl)

/-- An element `g` of `G` acts on the pair `(X, S)` underlying the circle pair by the map of
pairs induced by `g • ·`. -/
-- Not `@[simp]`: it changes the type of the map to one out of `TopPair.ofSubset S`, after which
-- the pointwise lemmas below no longer match, as for `forget_map_ofHom`.
lemma forget_map_ofActionFunctor_map (g : G) :
    forget.map ((ofActionFunctor X S hS hGS).map (X := SingleObj.star _) (Y := SingleObj.star _)
      g) = TopPair.ofSubsetMap (TopCat.ofHom ⟨(g • · : X → X), continuous_const_smul g⟩) (hGS g) :=
  (rfl)

/-- An element `g` of `G` acts on the ambient space of the circle pair `(X, S)` by `g • ·`. -/
@[simp]
lemma forget_map_ofActionFunctor_map_fst_apply (g : G) (x : X) :
    Eq (α := X) (TopPair.Hom.fst (forget.map ((ofActionFunctor X S hS hGS).map
      (X := SingleObj.star _) (Y := SingleObj.star _) g)) x) (g • x) :=
  TopPair.ofSubsetMap_fst_apply _ (hGS g) x

/-- An element `g` of `G` acts on the ambient space of the circle pair `(X, S)` by `g • ·`, read
through `ofHomeomorph`. Unlike `forget_map_ofActionFunctor_map_fst_apply`, this applies to `x`
typed as a point of the ambient space of the value of the functor. -/
@[simp]
lemma forget_map_ofActionFunctor_map_fst_apply' (g : G)
    (x : (forget.obj ((ofActionFunctor X S hS hGS).obj (SingleObj.star _))).fst) :
    Eq (α := (forget.obj (of X S hS)).fst)
      (TopPair.Hom.fst (forget.map ((ofActionFunctor X S hS hGS).map (X := SingleObj.star _)
        (Y := SingleObj.star _) g)) x)
      ((ofHomeomorph X S hS).symm (g • ofHomeomorph X S hS x)) :=
  forget_map_ofActionFunctor_map_fst_apply X S hS hGS g x

section Hom

variable {X} {Y Z : TopCat.{u}} [MulAction Circle Y] [ContinuousSMul Circle Y] [MulAction G Y]
  [ContinuousConstSMul G Y] [SMulCommClass G Circle Y] [MulAction Circle Z]
  [ContinuousSMul Circle Z] [MulAction G Z] [ContinuousConstSMul G Z] [SMulCommClass G Circle Z]
  {S : Set X} {T : Set Y} {U : Set Z} {hS : ∀ g : Circle, Set.MapsTo (g • ·) S S}
  {hT : ∀ g : Circle, Set.MapsTo (g • ·) T T} {hU : ∀ g : Circle, Set.MapsTo (g • ·) U U}
  {hGS : ∀ g : G, Set.MapsTo (g • ·) S S} {hGT : ∀ g : G, Set.MapsTo (g • ·) T T}
  {hGU : ∀ g : G, Set.MapsTo (g • ·) U U}

/-- **The map of circle pairs with an action of `G` induced by an equivariant map.** A continuous
map `f : X → Y` that commutes with the actions of `Circle` and of `G` and sends `S` into `T`, as
a morphism `ofActionFunctor X S hS hGS ⟶ ofActionFunctor Y T hT hGT` whose components are the
morphism of circle pairs `ofHom f hf hfS`. -/
def ofActionFunctorHom (f : X ⟶ Y) (hf : ∀ (z : Circle) (x : X), f (z • x) = z • f x)
    (hGf : ∀ (g : G) (x : X), f (g • x) = g • f x) (hfS : Set.MapsTo f S T) :
    ofActionFunctor X S hS hGS ⟶ ofActionFunctor Y T hT hGT :=
  SingleObj.natTrans (ofHom f hf hfS) fun (g : G) ↦ by
    rw [ofActionFunctor_map, ofActionFunctor_map]
    -- Both composites are `ofHom` of `x ↦ f (g • x) = g • f x`.
    let a := TopCat.ofHom ⟨(g • · : X → X), continuous_const_smul g⟩
    let b := TopCat.ofHom ⟨(g • · : Y → Y), continuous_const_smul g⟩
    refine (ofHom_comp a (fun z x ↦ smul_comm g z x) (hGS g) f hf hfS).trans
      (Eq.trans ?_ (ofHom_comp f hf hfS b (fun z y ↦ smul_comm g z y) (hGT g)).symm)
    ext x
    simp [a, b, hGf]

lemma ofActionFunctorHom_app (f : X ⟶ Y) (hf : ∀ (z : Circle) (x : X), f (z • x) = z • f x)
    (hGf : ∀ (g : G) (x : X), f (g • x) = g • f x) (hfS : Set.MapsTo f S T) (P : SingleObj G) :
    (ofActionFunctorHom (hS := hS) (hT := hT) (hGS := hGS) (hGT := hGT) f hf hGf hfS).app P =
      ofHom f hf hfS :=
  (rfl)

/-- The map of pairs underlying `ofActionFunctorHom f hf hGf hfS` is the one induced by `f`. -/
-- Not `@[simp]`: it changes the type of the map to one out of `TopPair.ofSubset S`, after which
-- the pointwise lemmas below no longer match, as for `forget_map_ofHom`.
lemma forget_map_ofActionFunctorHom_app (f : X ⟶ Y)
    (hf : ∀ (z : Circle) (x : X), f (z • x) = z • f x)
    (hGf : ∀ (g : G) (x : X), f (g • x) = g • f x) (hfS : Set.MapsTo f S T) (P : SingleObj G) :
    forget.map ((ofActionFunctorHom (hS := hS) (hT := hT) (hGS := hGS) (hGT := hGT) f hf hGf
      hfS).app P) = TopPair.ofSubsetMap f hfS :=
  (rfl)

/-- On ambient spaces, `ofActionFunctorHom f hf hGf hfS` is `f`. -/
@[simp]
lemma forget_map_ofActionFunctorHom_app_fst_apply (f : X ⟶ Y)
    (hf : ∀ (z : Circle) (x : X), f (z • x) = z • f x)
    (hGf : ∀ (g : G) (x : X), f (g • x) = g • f x) (hfS : Set.MapsTo f S T) (P : SingleObj G)
    (x : X) :
    Eq (α := Y) (TopPair.Hom.fst (forget.map ((ofActionFunctorHom (hS := hS) (hT := hT)
      (hGS := hGS) (hGT := hGT) f hf hGf hfS).app P)) x) (f x) :=
  TopPair.ofSubsetMap_fst_apply f hfS x

/-- On ambient spaces, `ofActionFunctorHom f hf hGf hfS` is `f`, read through `ofHomeomorph`.
Unlike `forget_map_ofActionFunctorHom_app_fst_apply`, this applies to `x` typed as a point of the
ambient space of the value of the source functor. -/
@[simp]
lemma forget_map_ofActionFunctorHom_app_fst_apply' (f : X ⟶ Y)
    (hf : ∀ (z : Circle) (x : X), f (z • x) = z • f x)
    (hGf : ∀ (g : G) (x : X), f (g • x) = g • f x) (hfS : Set.MapsTo f S T) (P : SingleObj G)
    (x : (forget.obj ((ofActionFunctor X S hS hGS).obj P)).fst) :
    Eq (α := (forget.obj (of Y T hT)).fst)
      (TopPair.Hom.fst (forget.map ((ofActionFunctorHom (hS := hS) (hT := hT) (hGS := hGS)
        (hGT := hGT) f hf hGf hfS).app P)) x)
      ((ofHomeomorph Y T hT).symm (f (ofHomeomorph X S hS x))) :=
  forget_map_ofActionFunctorHom_app_fst_apply f hf hGf hfS P x

/-- `ofActionFunctorHom` sends the identity of `X` to the identity. -/
@[simp]
lemma ofActionFunctorHom_id (hS' : Set.MapsTo (𝟙 X : X ⟶ X) S S) :
    ofActionFunctorHom (hS := hS) (hT := hS) (hGS := hGS) (hGT := hGS) (𝟙 X) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) hS' = 𝟙 _ := by
  ext : 2
  exact ofHom_id (fun _ _ ↦ rfl) hS'

@[reassoc]
lemma ofActionFunctorHom_comp (f : X ⟶ Y) (hf : ∀ (z : Circle) (x : X), f (z • x) = z • f x)
    (hGf : ∀ (g : G) (x : X), f (g • x) = g • f x) (hfS : Set.MapsTo f S T) (f' : Y ⟶ Z)
    (hf' : ∀ (z : Circle) (y : Y), f' (z • y) = z • f' y)
    (hGf' : ∀ (g : G) (y : Y), f' (g • y) = g • f' y) (hf'T : Set.MapsTo f' T U) :
    ofActionFunctorHom (hS := hS) (hT := hT) (hGS := hGS) (hGT := hGT) f hf hGf hfS ≫
        ofActionFunctorHom (hS := hT) (hT := hU) (hGS := hGT) (hGT := hGU) f' hf' hGf' hf'T =
      ofActionFunctorHom (f ≫ f') (fun z x ↦ by simp [hf, hf']) (fun g x ↦ by simp [hGf, hGf'])
        (hf'T.comp hfS) := by
  ext : 2
  exact ofHom_comp f hf hfS f' hf' hf'T

end Hom

variable {S T U}

/-- For subsets `S ⊆ T` that both actions preserve, the identity of `X`, as a morphism of circle
pairs `(X, S) ⟶ (X, T)` that commutes with the actions of `G` (`ofActionFunctorHom` of `𝟙 X`). -/
def ofActionFunctorMap (h : S ⊆ T) : ofActionFunctor X S hS hGS ⟶ ofActionFunctor X T hT hGT :=
  ofActionFunctorHom (𝟙 X) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h

lemma ofActionFunctorMap_app (h : S ⊆ T) (Y : SingleObj G) :
    (ofActionFunctorMap X hS hT hGS hGT h).app Y = ofHom (𝟙 X) (fun _ _ ↦ rfl) h :=
  (rfl)

/-- The map of pairs underlying `ofActionFunctorMap` is the one induced by the identity of `X`. -/
-- Not `@[simp]`: it changes the type of the map to one out of `TopPair.ofSubset S`, after which
-- the pointwise lemmas below no longer match, as for `forget_map_ofHom`.
lemma forget_map_ofActionFunctorMap_app (h : S ⊆ T) (Y : SingleObj G) :
    forget.map ((ofActionFunctorMap X hS hT hGS hGT h).app Y) = TopPair.ofSubsetMap (𝟙 X) h :=
  (rfl)

/-- On ambient spaces, `ofActionFunctorMap` is the identity of `X`. -/
@[simp]
lemma forget_map_ofActionFunctorMap_app_fst_apply (h : S ⊆ T) (Y : SingleObj G) (x : X) :
    Eq (α := X) (TopPair.Hom.fst (forget.map ((ofActionFunctorMap X hS hT hGS hGT h).app Y)) x)
      x :=
  TopPair.ofSubsetMap_fst_apply (𝟙 X) h x

/-- On ambient spaces, `ofActionFunctorMap` is the identity of `X`, read through `ofHomeomorph`.
Unlike `forget_map_ofActionFunctorMap_app_fst_apply`, this applies to `x` typed as a point of the
ambient space of the value of the source functor. -/
@[simp]
lemma forget_map_ofActionFunctorMap_app_fst_apply' (h : S ⊆ T) (Y : SingleObj G)
    (x : (forget.obj ((ofActionFunctor X S hS hGS).obj Y)).fst) :
    Eq (α := (forget.obj (of X T hT)).fst)
      (TopPair.Hom.fst (forget.map ((ofActionFunctorMap X hS hT hGS hGT h).app Y)) x)
      ((ofHomeomorph X T hT).symm (ofHomeomorph X S hS x)) :=
  forget_map_ofActionFunctorMap_app_fst_apply X hS hT hGS hGT h Y x

@[simp]
lemma ofActionFunctorMap_refl : ofActionFunctorMap X hS hS hGS hGS subset_rfl = 𝟙 _ :=
  ofActionFunctorHom_id _

@[reassoc (attr := simp)]
lemma ofActionFunctorMap_comp_ofActionFunctorMap (h : S ⊆ T) (h' : T ⊆ U) :
    ofActionFunctorMap X hS hT hGS hGT h ≫ ofActionFunctorMap X hT hU hGT hGU h' =
      ofActionFunctorMap X hS hU hGS hGU (h.trans h') :=
  -- The right side of `ofActionFunctorHom_comp` is `ofActionFunctorHom (𝟙 X ≫ 𝟙 X) …`, which is
  -- `ofActionFunctorHom (𝟙 X) …` by definition in `TopCat`. A rewrite cannot do this step: the
  -- proof arguments `fun _ _ ↦ rfl` typecheck only up to unfolding `𝟙 X`.
  ofActionFunctorHom_comp (𝟙 X) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) h (𝟙 X) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) h'

/-- **The circle pairs along an equivariant family of supports.** For a space `X` with a jointly
continuous action of `Circle` and a commuting action of a monoid `G` by continuous maps, and a
monotone family `K ↦ Z_K` of subsets of `X`, indexed by a preorder, whose complements both actions
preserve, the circle pairs `(X, X ∖ Z_K)` with the action of `G` (`ofActionFunctor`), as a
contravariant functor of `K` whose maps are induced by the identity of `X`
(`ofActionFunctorMap`). It is the circle-pair counterpart of Tau Ceti's
`TauCeti.ImplicitAtlas.supportPairPresheaf`, indexed by any preorder rather than by the compact
sets of a space. -/
-- Exposed so that its values are definitionally the functors `ofActionFunctor`: maps out of and
-- into them typecheck only then.
@[expose]
def supportPairPresheaf {ι : Type*} [Preorder ι] (Z : ι →o Set X)
    (hZ : ∀ (g : Circle) (K : ι), Set.MapsTo (g • ·) (Z K)ᶜ (Z K)ᶜ)
    (hGZ : ∀ (g : G) (K : ι), Set.MapsTo (g • ·) (Z K)ᶜ (Z K)ᶜ) :
    ιᵒᵖ ⥤ (SingleObj G ⥤ CirclePair.{u}) where
  obj K := ofActionFunctor X (Z K.unop)ᶜ (hZ · K.unop) (hGZ · K.unop)
  map h := ofActionFunctorMap X _ _ _ _ (Set.compl_subset_compl.2 (Z.monotone (leOfHom h.unop)))
  map_id _ := ofActionFunctorMap_refl X _ _
  map_comp _ _ := (ofActionFunctorMap_comp_ofActionFunctorMap X _ _ _ _ _ _ _ _).symm

variable {ι : Type*} [Preorder ι] (Z : ι →o Set X)
  (hZ : ∀ (g : Circle) (K : ι), Set.MapsTo (g • ·) (Z K)ᶜ (Z K)ᶜ)
  (hGZ : ∀ (g : G) (K : ι), Set.MapsTo (g • ·) (Z K)ᶜ (Z K)ᶜ)

@[simp]
lemma supportPairPresheaf_obj (K : ιᵒᵖ) :
    (supportPairPresheaf X Z hZ hGZ).obj K =
      ofActionFunctor X (Z K.unop)ᶜ (hZ · K.unop) (hGZ · K.unop) :=
  (rfl)

/-- An equation between points of `X`, read in the ambient space of a value of
`supportPairPresheaf X Z hZ hGZ`, is one in `X`, as in `forget_obj_of_fst_eq_iff`. -/
@[simp]
lemma forget_obj_supportPairPresheaf_obj_obj_fst_eq_iff (K : ιᵒᵖ) (Y : SingleObj G) (a b : X) :
    Eq (α := (forget.obj (((supportPairPresheaf X Z hZ hGZ).obj K).obj Y)).fst) a b ↔ a = b :=
  Iff.rfl

/-- An equation between points of the ambient space of `forget.obj (of X (Z K.unop)ᶜ _)`, read in
that of a value of `supportPairPresheaf X Z hZ hGZ` at `K`, is one in the former, as in
`forget_obj_ofActionFunctor_obj_fst_eq_iff'`. -/
@[simp]
lemma forget_obj_supportPairPresheaf_obj_obj_fst_eq_iff' (K : ιᵒᵖ) (Y : SingleObj G)
    (a b : (forget.obj (of X (Z K.unop)ᶜ (hZ · K.unop))).fst) :
    Eq (α := (forget.obj (((supportPairPresheaf X Z hZ hGZ).obj K).obj Y)).fst) a b ↔ a = b :=
  Iff.rfl

-- Not `@[simp]`: it changes the type of the map to one between the functors `ofActionFunctor`,
-- after which `simp` applies neither the pointwise lemmas below nor those of
-- `ofActionFunctorMap`, and no longer simplifies `f ≫ 𝟙 _` either.
lemma supportPairPresheaf_map {K L : ιᵒᵖ} (h : K ⟶ L) :
    (supportPairPresheaf X Z hZ hGZ).map h =
      ofActionFunctorMap X _ _ _ _ (Set.compl_subset_compl.2 (Z.monotone (leOfHom h.unop))) :=
  (rfl)

/-- On ambient spaces, the maps of `supportPairPresheaf` are the identity of `X`. -/
@[simp]
lemma forget_map_supportPairPresheaf_map_app_fst_apply {K L : ιᵒᵖ} (h : K ⟶ L)
    (Y : SingleObj G) (x : X) :
    Eq (α := X) (TopPair.Hom.fst (forget.map (((supportPairPresheaf X Z hZ hGZ).map h).app Y)) x)
      x :=
  forget_map_ofActionFunctorMap_app_fst_apply X _ _ _ _ _ Y x

/-- On ambient spaces, the maps of `supportPairPresheaf` are the identity of `X`, read through
`ofHomeomorph`. Unlike `forget_map_supportPairPresheaf_map_app_fst_apply`, this applies to `x`
typed as a point of the ambient space of the value of the source functor. -/
@[simp]
lemma forget_map_supportPairPresheaf_map_app_fst_apply' {K L : ιᵒᵖ} (h : K ⟶ L)
    (Y : SingleObj G) (x : (forget.obj (((supportPairPresheaf X Z hZ hGZ).obj K).obj Y)).fst) :
    Eq (α := (forget.obj (of X (Z L.unop)ᶜ (hZ · L.unop))).fst)
      (TopPair.Hom.fst (forget.map (((supportPairPresheaf X Z hZ hGZ).map h).app Y)) x)
      ((ofHomeomorph X (Z L.unop)ᶜ (hZ · L.unop)).symm
        (ofHomeomorph X (Z K.unop)ᶜ (hZ · K.unop) x)) :=
  forget_map_supportPairPresheaf_map_app_fst_apply X Z hZ hGZ h Y x

end OfAction

section Prod

variable (P : CirclePair.{u}) (Q : TopPair.{u})

/-- The action of `Circle` on the product `Y ⊗ Z` of `TopCat`, for a circle pair `P` with ambient
space `Y` and a pair `Q` with ambient space `Z`, that acts on `Y` as `P` does and trivially on
`Z`. It is not an instance: where `Circle` also acts on `Z`, it would compete with the product
action `Prod.mulAction`. -/
@[implicit_reducible]
def prodMulAction : MulAction Circle ((forget.obj P).fst ⊗ Q.fst : TopCat.{u}) where
  smul g x := (TopPair.Hom.fst (act P g) x.1, x.2)
  one_smul x := Prod.ext (act_one_apply P x.1) rfl
  mul_smul g h x := Prod.ext (act_mul_apply P g h x.1) rfl

/-- Under `prodMulAction P Q`, `g • (y, z) = (g • y, z)`, with `g • y` the action of `g` on `P`. -/
lemma prodMulAction_smul (g : Circle) (x : ((forget.obj P).fst ⊗ Q.fst : TopCat.{u})) :
    letI := prodMulAction P Q
    g • x = (TopPair.Hom.fst (act P g) x.1, x.2) :=
  (rfl)

/-- The action `prodMulAction P Q` is jointly continuous. -/
lemma prodContinuousSMul :
    letI := prodMulAction P Q
    ContinuousSMul Circle ((forget.obj P).fst ⊗ Q.fst : TopCat.{u}) :=
  letI := prodMulAction P Q
  ⟨(((continuous_act P).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
    (continuous_snd.comp continuous_snd)).congr fun p ↦ (prodMulAction_smul P Q p.1 p.2).symm⟩

/-- The action `prodMulAction P Q` preserves the subspace `Y' × Z ∪ Y × Z'` of `Y × Z`, which is
`TopPair.prodSubspace`. -/
lemma mapsTo_prodMulAction_smul (g : Circle) :
    letI := prodMulAction P Q
    Set.MapsTo (g • ·) ((forget.obj P).prodSubspace Q)
      ((forget.obj P).prodSubspace Q) :=
  -- `g • (y, z)` is `(act P g y, z)` by definition (`prodMulAction_smul`).
  fun _ hx ↦ hx.imp (fun h ↦ mapsTo_act_range P g h) id

/-- The circle pair `(Y × Z, Y' × Z ∪ Y × Z')` of a circle pair `P`, with pair `(Y, Y')`, and a
topological pair `Q`, with pair `(Z, Z')`, with `Circle` acting on the factor `Y` only; the
object of `prod` at `(P, Q)`. -/
-- Exposed so that other files can type the ambient space of `forget.obj (prodObj P Q)` as
-- `Y ⊗ Z`, as `forget_obj_prodObj` states.
@[expose]
def prodObj : CirclePair.{u} :=
  letI := prodMulAction P Q
  letI := prodContinuousSMul P Q
  of ((forget.obj P).fst ⊗ Q.fst) ((forget.obj P).prodSubspace Q) (mapsTo_prodMulAction_smul P Q)

/-- The pair underlying `prodObj P Q`, for a circle pair `P` with pair `(Y, Y')` and a pair `Q`
with pair `(Z, Z')`, is `(Y × Z, Y' × Z ∪ Y × Z')`. -/
lemma forget_obj_prodObj :
    forget.obj (prodObj P Q) = TopPair.ofSubset ((forget.obj P).prodSubspace Q) :=
  (rfl)

/-- An equation between points of `Y × Z`, read in the ambient space of `forget.obj (prodObj P Q)`,
for a circle pair `P` with ambient space `Y` and a pair `Q` with ambient space `Z`, is one in
`Y × Z`, as in `forget_obj_of_fst_eq_iff`. -/
@[simp]
lemma forget_obj_prodObj_fst_eq_iff (a b : (forget.obj P).fst × Q.fst) :
    Eq (α := (forget.obj (prodObj P Q)).fst) a b ↔ a = b :=
  Iff.rfl

/-- An equation between subsets of the product `Y ⊗ Z` of `TopCat`, read as subsets of the ambient
space of `forget.obj (prodObj P Q)`, is one between subsets of `Y ⊗ Z`, as in
`forget_obj_of_fst_set_eq_iff`. -/
@[simp]
lemma forget_obj_prodObj_fst_set_eq_iff (A B : Set ((forget.obj P).fst ⊗ Q.fst : TopCat.{u})) :
    Eq (α := Set (forget.obj (prodObj P Q)).fst) A B ↔ A = B :=
  Iff.rfl

/-- The subspace of the pair underlying `prodObj P Q` is `TopPair.prodSubspace`. -/
@[simp]
lemma range_forget_obj_prodObj_map :
    Eq (α := Set ((forget.obj P).fst ⊗ Q.fst : TopCat.{u}))
      (Set.range (α := (forget.obj (prodObj P Q)).fst) (forget.obj (prodObj P Q)).map)
      ((forget.obj P).prodSubspace Q) :=
  TopPair.range_ofSubset_map

/-- On `prodObj P Q`, an element `g` of `Circle` acts by `(y, z) ↦ (g • y, z)`, where `g • y` is
the action of `g` on `P`. -/
@[simp]
lemma act_prodObj_fst_apply (g : Circle) (x : (forget.obj P).fst × Q.fst) :
    Eq (α := (forget.obj P).fst × Q.fst) (TopPair.Hom.fst (act (prodObj P Q) g) x)
      (TopPair.Hom.fst (act P g) x.1, x.2) :=
  letI := prodMulAction P Q
  letI := prodContinuousSMul P Q
  (of_act_fst_apply ((forget.obj P).fst ⊗ Q.fst) _ _ g x).trans (prodMulAction_smul P Q g x)

/-- The ambient space of `prodObj P Q`, for a circle pair `P` with ambient space `Y` and a pair
`Q` with ambient space `Z`, is `Y × Z`: the identity, read as a homeomorphism. The two types agree
only after unfolding, so the lemmas about points of the ambient space of `forget.obj (prodObj P Q)`,
such as those that `ext` produces, go through it (`act_prodObj_fst_apply'`,
`forget_map_prodMap_fst_apply'`). -/
def prodObjHomeomorph : (forget.obj (prodObj P Q)).fst ≃ₜ (forget.obj P).fst × Q.fst :=
  Homeomorph.refl _

-- Not `@[simp]`: they would rewrite the results of `act_prodObj_fst_apply'` and
-- `forget_map_prodMap_fst_apply'` before `Homeomorph.symm_apply_apply` can cancel them, and
-- `prodObjHomeomorph_symm_apply` retypes a point as `ofHomeomorph_apply` does.
lemma fst_prodObjHomeomorph (x : (forget.obj (prodObj P Q)).fst) :
    (prodObjHomeomorph P Q x).1 = x.1 :=
  (rfl)

lemma snd_prodObjHomeomorph (x : (forget.obj (prodObj P Q)).fst) :
    (prodObjHomeomorph P Q x).2 = x.2 :=
  (rfl)

lemma prodObjHomeomorph_symm_apply (x : (forget.obj P).fst × Q.fst) :
    (prodObjHomeomorph P Q).symm x = x :=
  (rfl)

/-- On `prodObj P Q`, an element `g` of `Circle` acts by `(y, z) ↦ (g • y, z)`, read through
`prodObjHomeomorph`. Unlike `act_prodObj_fst_apply`, this applies to `x` typed as a point of the
ambient space of `forget.obj (prodObj P Q)`. -/
@[simp]
lemma act_prodObj_fst_apply' (g : Circle) (x : (forget.obj (prodObj P Q)).fst) :
    TopPair.Hom.fst (act (prodObj P Q) g) x = (prodObjHomeomorph P Q).symm
      (TopPair.Hom.fst (act P g) (prodObjHomeomorph P Q x).1, (prodObjHomeomorph P Q x).2) :=
  act_prodObj_fst_apply P Q g x

variable {P Q} {P' : CirclePair.{u}} {Q' : TopPair.{u}}

/-- The morphism `prodObj P Q ⟶ prodObj P' Q'` of a morphism `f : P ⟶ P'` of circle pairs and a
morphism `f' : Q ⟶ Q'` of pairs: the product `⊗ₘ` of their maps of ambient spaces. -/
def prodMap (f : P ⟶ P') (f' : Q ⟶ Q') : prodObj P Q ⟶ prodObj P' Q' :=
  letI := prodMulAction P Q
  letI := prodContinuousSMul P Q
  letI := prodMulAction P' Q'
  letI := prodContinuousSMul P' Q'
  ofHom (TopPair.Hom.fst (forget.map f) ⊗ₘ TopPair.Hom.fst f')
    (fun g x ↦ Prod.ext (forget_map_act_apply f g x.1) rfl)
    (TopCat.mapsTo_tensorHom_preimage_union _ _ (TopPair.mapsTo_range_map _)
      (TopPair.mapsTo_range_map _))

/-- The map of pairs underlying `prodMap f f'` is induced by the product `⊗ₘ` of the maps of
ambient spaces of `f` and `f'`. -/
lemma forget_map_prodMap (f : P ⟶ P') (f' : Q ⟶ Q') :
    forget.map (prodMap f f') =
      TopPair.ofSubsetMap (TopPair.Hom.fst (forget.map f) ⊗ₘ TopPair.Hom.fst f')
        (TopCat.mapsTo_tensorHom_preimage_union _ _ (TopPair.mapsTo_range_map _)
          (TopPair.mapsTo_range_map _)) :=
  (rfl)

/-- On ambient spaces, `prodMap f f'` is `Prod.map` of the maps of `f` and `f'`. -/
@[simp]
lemma forget_map_prodMap_fst_apply (f : P ⟶ P') (f' : Q ⟶ Q')
    (x : (forget.obj P).fst × Q.fst) :
    Eq (α := (forget.obj P').fst × Q'.fst) (TopPair.Hom.fst (forget.map (prodMap f f')) x)
      (TopPair.Hom.fst (forget.map f) x.1, TopPair.Hom.fst f' x.2) := by
  rw [forget_map_prodMap]
  exact (TopPair.ofSubsetMap_fst_apply (X := (forget.obj P).fst ⊗ Q.fst) _ _ x).trans
    (TopCat.tensor_apply _ _ x)

/-- On ambient spaces, `prodMap f f'` is `Prod.map` of the maps of `f` and `f'`, read through
`prodObjHomeomorph`. Unlike `forget_map_prodMap_fst_apply`, this applies to `x` typed as a point of
the ambient space of `forget.obj (prodObj P Q)`. -/
@[simp]
lemma forget_map_prodMap_fst_apply' (f : P ⟶ P') (f' : Q ⟶ Q')
    (x : (forget.obj (prodObj P Q)).fst) :
    TopPair.Hom.fst (forget.map (prodMap f f')) x = (prodObjHomeomorph P' Q').symm
      (TopPair.Hom.fst (forget.map f) (prodObjHomeomorph P Q x).1,
        TopPair.Hom.fst f' (prodObjHomeomorph P Q x).2) :=
  forget_map_prodMap_fst_apply f f' x

@[simp]
lemma prodMap_id : prodMap (𝟙 P) (𝟙 Q) = 𝟙 (prodObj P Q) := by
  ext x
  simp

@[reassoc]
lemma prodMap_comp {P'' : CirclePair.{u}} {Q'' : TopPair.{u}} (f : P ⟶ P') (f' : Q ⟶ Q')
    (g : P' ⟶ P'') (g' : Q' ⟶ Q'') :
    prodMap (f ≫ g) (f' ≫ g') = prodMap f f' ≫ prodMap g g' := by
  ext x
  simp

end Prod

section Assoc

variable (P : CirclePair.{u}) (Q Q' : TopPair.{u})

/-- For a circle pair `P` with pair `(Y, Y')` and pairs `Q = (Z, Z')`, `Q' = (W, W')`, a point
`((y, z), w)` lies in the subspace `(Y' × Z ∪ Y × Z') × W ∪ (Y × Z) × W'` of
`prodObj (prodObj P Q) Q'` exactly when its image `(y, (z, w))` under the associator lies in the
subspace `Y' × (Z × W) ∪ Y × (Z' × W ∪ Z × W')` of
`prodObj P (TopPair.ofSubset (Q.prodSubspace Q'))`. -/
lemma mem_prodSubspace_prodObj_iff (x : ((forget.obj (prodObj P Q)).fst ⊗ Q'.fst : TopCat.{u})) :
    x ∈ (forget.obj (prodObj P Q)).prodSubspace Q' ↔
      (α_ (forget.obj P).fst Q.fst Q'.fst).hom x ∈
        (forget.obj P).prodSubspace (TopPair.ofSubset (Q.prodSubspace Q')) := by
  simp only [TopPair.prodSubspace, range_forget_obj_prodObj_map, TopPair.range_ofSubset_map]
  exact (Set.ext_iff.1 (TopCat.preimage_associator_hom_preimage_union _ _ _ _ _ _) x).symm

/-- The associator of the product of a circle pair with two topological pairs: for a circle pair
`P` with pair `(Y, Y')` and pairs `Q = (Z, Z')`, `Q' = (W, W')`, the isomorphism of circle pairs
from `prodObj (prodObj P Q) Q'` to `prodObj P (Q × Q')`, where `Q × Q'` is the pair
`(Z × W, Z' × W ∪ Z × W')`, given on ambient spaces by the associator `((y, z), w) ↦ (y, (z, w))`
of `TopCat`. It commutes with the actions of `Circle`, since `Circle` acts on the factor `Y`
only. -/
def prodAssoc :
    prodObj (prodObj P Q) Q' ≅ prodObj P (TopPair.ofSubset (Q.prodSubspace Q')) :=
  ObjectProperty.isoMk _ <| Action.mkIso
    { hom := TopPair.ofSubsetMap (α_ (forget.obj P).fst Q.fst Q'.fst).hom
        fun x ↦ (mem_prodSubspace_prodObj_iff P Q Q' x).1
      inv := TopPair.ofSubsetMap (α_ (forget.obj P).fst Q.fst Q'.fst).inv
        fun x ↦ (mem_prodSubspace_prodObj_iff P Q Q'
          ((α_ (forget.obj P).fst Q.fst Q'.fst).inv x)).2
      hom_inv_id := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (Set.mapsTo_id _)
        (Iso.hom_inv_id _)).trans (TopPair.ofSubsetMap_id _)
      inv_hom_id := (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (Set.mapsTo_id _)
        (Iso.inv_hom_id _)).trans (TopPair.ofSubsetMap_id _) }
    -- The equivariance is that of `ofHom` of the associator: `Circle` acts on the factor `Y` only.
    fun g ↦
      letI := prodMulAction (prodObj P Q) Q'
      letI := prodContinuousSMul (prodObj P Q) Q'
      letI := prodMulAction P (TopPair.ofSubset (Q.prodSubspace Q'))
      letI := prodContinuousSMul P (TopPair.ofSubset (Q.prodSubspace Q'))
      (ofHom (S := (forget.obj (prodObj P Q)).prodSubspace Q')
        (T := (forget.obj P).prodSubspace (TopPair.ofSubset (Q.prodSubspace Q')))
        (hS := mapsTo_prodMulAction_smul (prodObj P Q) Q')
        (hT := mapsTo_prodMulAction_smul P (TopPair.ofSubset (Q.prodSubspace Q')))
        (α_ (forget.obj P).fst Q.fst Q'.fst).hom
        (fun g x ↦ by
          simp only [prodMulAction_smul]
          exact (congrArg (fun p ↦ (α_ (forget.obj P).fst Q.fst Q'.fst).hom (p, x.2))
            (act_prodObj_fst_apply P Q g x.1)).trans TopCat.associator_hom_apply)
        fun x ↦ (mem_prodSubspace_prodObj_iff P Q Q' x).1).hom.comm g

/-- An equation between points of `(Y × Z) × W`, read in the ambient space of
`forget.obj (prodObj (prodObj P Q) Q')`, is one in `(Y × Z) × W`. `forget_obj_prodObj_fst_eq_iff`
retypes it only to `Y' × W`, where `Y'` is the ambient space of `forget.obj (prodObj P Q)`. -/
@[simp]
lemma forget_obj_prodObj_prodObj_fst_eq_iff (a b : ((forget.obj P).fst × Q.fst) × Q'.fst) :
    Eq (α := (forget.obj (prodObj (prodObj P Q) Q')).fst) a b ↔ a = b :=
  Iff.rfl

/-- An equation between points of `Y × (Z × W)`, read in the ambient space of
`forget.obj (prodObj P (TopPair.ofSubset (Q.prodSubspace Q')))`, is one in `Y × (Z × W)`.
`forget_obj_prodObj_fst_eq_iff` retypes it only to `Y × (Z ⊗ W)`, with the product `⊗` of
`TopCat`. -/
@[simp]
lemma forget_obj_prodObj_ofSubset_prodSubspace_fst_eq_iff
    (a b : (forget.obj P).fst × (Q.fst × Q'.fst)) :
    Eq (α := (forget.obj (prodObj P (TopPair.ofSubset (Q.prodSubspace Q')))).fst) a b ↔ a = b :=
  Iff.rfl

-- Not `@[simp]`, as for `forget_map_ofHom`.
/-- The map of pairs underlying `(prodAssoc P Q Q').hom` is induced by the associator of
`TopCat`. -/
lemma forget_map_prodAssoc_hom :
    forget.map (prodAssoc P Q Q').hom =
      TopPair.ofSubsetMap (α_ (forget.obj P).fst Q.fst Q'.fst).hom
        fun x ↦ (mem_prodSubspace_prodObj_iff P Q Q' x).1 :=
  (rfl)

-- Not `@[simp]`, as for `forget_map_ofHom`.
/-- The map of pairs underlying `(prodAssoc P Q Q').inv` is induced by the inverse of the
associator of `TopCat`. -/
lemma forget_map_prodAssoc_inv :
    forget.map (prodAssoc P Q Q').inv =
      TopPair.ofSubsetMap (α_ (forget.obj P).fst Q.fst Q'.fst).inv
        fun x ↦ (mem_prodSubspace_prodObj_iff P Q Q'
          ((α_ (forget.obj P).fst Q.fst Q'.fst).inv x)).2 :=
  (rfl)

/-- On ambient spaces, `(prodAssoc P Q Q').hom` sends `((y, z), w)` to `(y, (z, w))`. -/
@[simp]
lemma forget_map_prodAssoc_hom_fst_apply (x : ((forget.obj P).fst × Q.fst) × Q'.fst) :
    Eq (α := (forget.obj P).fst × (Q.fst × Q'.fst))
      (TopPair.Hom.fst (forget.map (prodAssoc P Q Q').hom) x) (x.1.1, (x.1.2, x.2)) :=
  (TopPair.ofSubsetMap_fst_apply _ _ _).trans TopCat.associator_hom_apply

/-- On ambient spaces, `(prodAssoc P Q Q').inv` sends `(y, (z, w))` to `((y, z), w)`. -/
@[simp]
lemma forget_map_prodAssoc_inv_fst_apply (x : (forget.obj P).fst × (Q.fst × Q'.fst)) :
    Eq (α := ((forget.obj P).fst × Q.fst) × Q'.fst)
      (TopPair.Hom.fst (forget.map (prodAssoc P Q Q').inv) x) ((x.1, x.2.1), x.2.2) :=
  (TopPair.ofSubsetMap_fst_apply _ _ _).trans TopCat.associator_inv_apply

/-- On ambient spaces, `(prodAssoc P Q Q').hom` sends `((y, z), w)` to `(y, (z, w))`, read through
`prodObjHomeomorph`. Unlike `forget_map_prodAssoc_hom_fst_apply`, this applies to `x` typed as a
point of the ambient space of `forget.obj (prodObj (prodObj P Q) Q')`. -/
@[simp]
lemma forget_map_prodAssoc_hom_fst_apply' (x : (forget.obj (prodObj (prodObj P Q) Q')).fst) :
    TopPair.Hom.fst (forget.map (prodAssoc P Q Q').hom) x =
      (prodObjHomeomorph P (TopPair.ofSubset (Q.prodSubspace Q'))).symm
        ((prodObjHomeomorph P Q (prodObjHomeomorph (prodObj P Q) Q' x).1).1,
          ((prodObjHomeomorph P Q (prodObjHomeomorph (prodObj P Q) Q' x).1).2,
            (prodObjHomeomorph (prodObj P Q) Q' x).2)) :=
  forget_map_prodAssoc_hom_fst_apply P Q Q' x

/-- On ambient spaces, `(prodAssoc P Q Q').inv` sends `(y, (z, w))` to `((y, z), w)`, read through
`prodObjHomeomorph`. Unlike `forget_map_prodAssoc_inv_fst_apply`, this applies to `x` typed as a
point of the ambient space of `forget.obj (prodObj P (TopPair.ofSubset (Q.prodSubspace Q')))`. -/
@[simp]
lemma forget_map_prodAssoc_inv_fst_apply'
    (x : (forget.obj (prodObj P (TopPair.ofSubset (Q.prodSubspace Q')))).fst) :
    TopPair.Hom.fst (forget.map (prodAssoc P Q Q').inv) x =
      (prodObjHomeomorph (prodObj P Q) Q').symm ((prodObjHomeomorph P Q).symm
        ((prodObjHomeomorph P _ x).1, (prodObjHomeomorph P _ x).2.1),
          (prodObjHomeomorph P _ x).2.2) :=
  forget_map_prodAssoc_inv_fst_apply P Q Q' x

variable {P Q Q'} {P₂ : CirclePair.{u}} {Q₂ Q₂' : TopPair.{u}}

/-- The associator `prodAssoc` is natural: for morphisms `f : P ⟶ P₂` of circle pairs and
`g : Q ⟶ Q₂`, `g' : Q' ⟶ Q₂'` of pairs, it carries `prodMap (prodMap f g) g'` to the product of
`f` with the map of pairs `Q × Q' ⟶ Q₂ × Q₂'` induced by `g ⊗ₘ g'`. -/
@[reassoc]
lemma prodAssoc_hom_naturality (f : P ⟶ P₂) (g : Q ⟶ Q₂) (g' : Q' ⟶ Q₂') :
    prodMap (prodMap f g) g' ≫ (prodAssoc P₂ Q₂ Q₂').hom =
      (prodAssoc P Q Q').hom ≫ prodMap f
        (TopPair.ofSubsetMap (TopPair.Hom.fst g ⊗ₘ TopPair.Hom.fst g')
          (TopCat.mapsTo_tensorHom_preimage_union _ _ (TopPair.mapsTo_range_map g)
            (TopPair.mapsTo_range_map g'))) := by
  ext x
  simp only [Functor.map_comp, TopPair.Hom.fst_comp, TopCat.hom_comp, ContinuousMap.comp_apply,
    forget_map_prodMap_fst_apply', forget_map_prodAssoc_hom_fst_apply', Homeomorph.apply_symm_apply,
    EmbeddingLike.apply_eq_iff_eq]
  refine Prod.ext rfl ?_
  -- The second component is the image of a point of `Z × W` under the map of pairs induced by
  -- `g ⊗ₘ g'`; `dsimp only` reduces the projections, so that its value can be read off.
  dsimp only
  exact ((TopPair.ofSubsetMap_fst_apply (X := Q.fst ⊗ Q'.fst) (B := Q.prodSubspace Q')
    (TopPair.Hom.fst g ⊗ₘ TopPair.Hom.fst g') _ (_, _)).trans (TopCat.tensor_apply _ _ _)).symm

/-- The associator `prodAssoc` is natural in the circle pair: for a morphism `f : P ⟶ P₂` of
circle pairs, it carries `prodMap (prodMap f (𝟙 Q)) (𝟙 Q')` to `prodMap f (𝟙 _)`. -/
@[reassoc]
lemma prodAssoc_hom_naturality_left (f : P ⟶ P₂) :
    prodMap (prodMap f (𝟙 Q)) (𝟙 Q') ≫ (prodAssoc P₂ Q Q').hom =
      (prodAssoc P Q Q').hom ≫ prodMap f (𝟙 _) := by
  rw [prodAssoc_hom_naturality]
  congr 2
  simp only [TopPair.Hom.fst_id, id_tensorHom_id]
  exact TopPair.ofSubsetMap_id _

end Assoc

/-- The product of a circle pair `P`, with pair `(Y, Y')`, and a topological pair `Q`, with pair
`(Z, Z')`, on which `Circle` acts trivially: the circle pair `(Y × Z, Y' × Z ∪ Y × Z')`
(`prodObj`), with `Circle` acting on the factor `Y` only. On morphisms it is the product of the
maps of ambient spaces (`prodMap`). -/
-- Exposed so that `prod.obj X` is `prodObj X.1 X.2` by definition in other files too.
@[expose]
def prod : CirclePair.{u} × TopPair.{u} ⥤ CirclePair.{u} where
  obj X := prodObj X.1 X.2
  map f := prodMap f.1 f.2
  map_id _ := prodMap_id
  map_comp f f' := prodMap_comp f.1 f.2 f'.1 f'.2

@[simp]
lemma prod_obj (X : CirclePair.{u} × TopPair.{u}) : prod.obj X = prodObj X.1 X.2 := (rfl)

-- Not `@[simp]`, as for `forget_map_ofHom`: `prodMap f.1 f.2` has another type, on which the
-- pointwise lemmas about `prod.map f` below no longer match.
lemma prod_map {X Y : CirclePair.{u} × TopPair.{u}} (f : X ⟶ Y) : prod.map f = prodMap f.1 f.2 :=
  (rfl)

variable (X : CirclePair.{u} × TopPair.{u})

/-- The pair underlying the product of a circle pair `P`, with pair `(Y, Y')`, and a pair `Q`,
with pair `(Z, Z')`, is `(Y × Z, Y' × Z ∪ Y × Z')`. -/
lemma forget_obj_prod_obj :
    forget.obj (prod.obj X) = TopPair.ofSubset ((forget.obj X.1).prodSubspace X.2) :=
  forget_obj_prodObj X.1 X.2

/-- An equation between points of `Y × Z`, read in the ambient space of
`forget.obj (prod.obj X)`, is one in `Y × Z`, as in `forget_obj_prodObj_fst_eq_iff`. -/
@[simp]
lemma forget_obj_prod_obj_fst_eq_iff (a b : (forget.obj X.1).fst × X.2.fst) :
    Eq (α := (forget.obj (prod.obj X)).fst) a b ↔ a = b :=
  Iff.rfl

/-- On the product of a circle pair `P` and a pair `Q`, an element `g` of `Circle` acts by
`(y, z) ↦ (g • y, z)`, where `g • y` is the action of `g` on `P`. -/
@[simp]
lemma act_prod_obj_fst_apply (g : Circle) (x : (forget.obj X.1).fst × X.2.fst) :
    Eq (α := (forget.obj X.1).fst × X.2.fst) (TopPair.Hom.fst (act (prod.obj X) g) x)
      (TopPair.Hom.fst (act X.1 g) x.1, x.2) :=
  act_prodObj_fst_apply X.1 X.2 g x

/-- The ambient space of the product of a circle pair `P`, with ambient space `Y`, and a pair
`Q`, with ambient space `Z`, is `Y × Z`: `prodObjHomeomorph P Q`, typed for `prod.obj (P, Q)`. -/
def prodHomeomorph : (forget.obj (prod.obj X)).fst ≃ₜ (forget.obj X.1).fst × X.2.fst :=
  prodObjHomeomorph X.1 X.2

-- Not `@[simp]`: `prodObjHomeomorph X.1 X.2` has the domain `forget.obj (prodObj X.1 X.2)`, as
-- for `prod_map`. The lemmas after it are not `@[simp]` for the reasons at `fst_prodObjHomeomorph`.
lemma prodHomeomorph_def : prodHomeomorph X = prodObjHomeomorph X.1 X.2 :=
  (rfl)

lemma fst_prodHomeomorph (x : (forget.obj (prod.obj X)).fst) : (prodHomeomorph X x).1 = x.1 :=
  (rfl)

lemma snd_prodHomeomorph (x : (forget.obj (prod.obj X)).fst) : (prodHomeomorph X x).2 = x.2 :=
  (rfl)

lemma prodHomeomorph_symm_apply (x : (forget.obj X.1).fst × X.2.fst) :
    (prodHomeomorph X).symm x = x :=
  (rfl)

/-- On the product of a circle pair `P` and a pair `Q`, an element `g` of `Circle` acts by
`(y, z) ↦ (g • y, z)`, read through `prodHomeomorph`. Unlike `act_prod_obj_fst_apply`, this applies
to `x` typed as a point of the ambient space of `forget.obj (prod.obj X)`. -/
@[simp]
lemma act_prod_obj_fst_apply' (g : Circle) (x : (forget.obj (prod.obj X)).fst) :
    TopPair.Hom.fst (act (prod.obj X) g) x = (prodHomeomorph X).symm
      (TopPair.Hom.fst (act X.1 g) (prodHomeomorph X x).1, (prodHomeomorph X x).2) :=
  act_prodObj_fst_apply X.1 X.2 g x

variable {X} {Y : CirclePair.{u} × TopPair.{u}}

/-- The product of a morphism `f.1 : P ⟶ P'` of circle pairs and a morphism `f.2 : Q ⟶ Q'` of
pairs is the map of pairs induced by the product `⊗ₘ` of their maps of ambient spaces. -/
lemma forget_map_prod_map (f : X ⟶ Y) :
    forget.map (prod.map f) =
      TopPair.ofSubsetMap (TopPair.Hom.fst (forget.map f.1) ⊗ₘ TopPair.Hom.fst f.2)
        (TopCat.mapsTo_tensorHom_preimage_union _ _ (TopPair.mapsTo_range_map _)
          (TopPair.mapsTo_range_map _)) :=
  forget_map_prodMap f.1 f.2

/-- On ambient spaces, the product of a morphism `f.1 : P ⟶ P'` of circle pairs and a morphism
`f.2 : Q ⟶ Q'` of pairs is `Prod.map` of their maps. -/
@[simp]
lemma forget_map_prod_map_fst_apply (f : X ⟶ Y) (x : (forget.obj X.1).fst × X.2.fst) :
    Eq (α := (forget.obj Y.1).fst × Y.2.fst) (TopPair.Hom.fst (forget.map (prod.map f)) x)
      (TopPair.Hom.fst (forget.map f.1) x.1, TopPair.Hom.fst f.2 x.2) :=
  forget_map_prodMap_fst_apply f.1 f.2 x

/-- On ambient spaces, the product of a morphism `f.1 : P ⟶ P'` of circle pairs and a morphism
`f.2 : Q ⟶ Q'` of pairs is `Prod.map` of their maps, read through `prodHomeomorph`. Unlike
`forget_map_prod_map_fst_apply`, this applies to `x` typed as a point of the ambient space of
`forget.obj (prod.obj X)`. -/
@[simp]
lemma forget_map_prod_map_fst_apply' (f : X ⟶ Y) (x : (forget.obj (prod.obj X)).fst) :
    TopPair.Hom.fst (forget.map (prod.map f)) x = (prodHomeomorph Y).symm
      (TopPair.Hom.fst (forget.map f.1) (prodHomeomorph X x).1,
        TopPair.Hom.fst f.2 (prodHomeomorph X x).2) :=
  forget_map_prodMap_fst_apply f.1 f.2 x

end CirclePair

end SymplecticGeometry

end
