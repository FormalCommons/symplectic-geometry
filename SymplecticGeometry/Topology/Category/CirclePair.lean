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
* `SymplecticGeometry.CirclePair.prod`: the product functor `CirclePair × TopPair ⥤ CirclePair`.
  It sends a circle pair `P` with pair `(Y, Y')` and a pair `Q` with pair `(Z, Z')` to the circle
  pair `(Y × Z, Y' × Z ∪ Y × Z')` (`prodObj`), on which `Circle` acts on `Y` as on `P` and
  trivially on `Z` (`prodMulAction`, not an instance). As in Tau Ceti's `TopCat.shufflePair`, the
  ambient space is the product `Y ⊗ Z` of `TopCat` and the subspace is Tau Ceti's
  `TopPair.prodSubspace`, the union of the preimages under the projections
  `CartesianMonoidalCategory.fst` and `CartesianMonoidalCategory.snd`. It sends a pair of
  morphisms to the product `⊗ₘ` of their maps of ambient spaces (`prodMap`), as in
  `TopCat.shufflePair_naturality`, so that Tau Ceti's lemmas about these products apply.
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
    TopPair.Hom.fst (forget.map (ofHom (hS := hS) (hT := hT) f hf hfS)) x = f x :=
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

/-- On `prodObj P Q`, an element `g` of `Circle` acts by `(y, z) ↦ (g • y, z)`, where `g • y` is
the action of `g` on `P`. -/
@[simp]
lemma act_prodObj_fst_apply (g : Circle) (x : (forget.obj P).fst × Q.fst) :
    TopPair.Hom.fst (act (prodObj P Q) g) x = (TopPair.Hom.fst (act P g) x.1, x.2) :=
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
    TopPair.Hom.fst (forget.map (prodMap f f')) x =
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

/-- On the product of a circle pair `P` and a pair `Q`, an element `g` of `Circle` acts by
`(y, z) ↦ (g • y, z)`, where `g • y` is the action of `g` on `P`. -/
@[simp]
lemma act_prod_obj_fst_apply (g : Circle) (x : (forget.obj X.1).fst × X.2.fst) :
    TopPair.Hom.fst (act (prod.obj X) g) x = (TopPair.Hom.fst (act X.1 g) x.1, x.2) :=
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
    TopPair.Hom.fst (forget.map (prod.map f)) x =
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
