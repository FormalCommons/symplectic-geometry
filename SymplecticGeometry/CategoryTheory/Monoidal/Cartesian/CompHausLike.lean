/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.CompHausLike.Cartesian
public import TauCeti.Topology.Category.LightProfinite.Cartesian

/-!
# Points of the cartesian monoidal structure on `CompHausLike P`

When the predicate `P` holds for binary products and for the one-point space, Mathlib's
`CompHausLike.cartesianMonoidalCategory` makes `CompHausLike P` a cartesian monoidal category, with
the product of spaces as tensor product. Mathlib keeps it a definition, and makes it an instance
for `LightProfinite`; this library makes it one for `CompHaus`. This file computes the structure
morphisms on points, for every such `P`, under that structure.

The underlying space of `A ⊗ B` is `A × B` only up to unfolding the structure, so a pair
`(a, b) : A × B` does not have the type `↑(A ⊗ B)` for `simp`. Points of `A ⊗ B` are therefore
written `CompHausLike.prodMk a b`, and their coordinates `fst A B p` and `snd A B p`, with the
projections of the cartesian monoidal structure. In this normal form the lemmas chain:

* `CompHausLike.fst_prodMk`, `CompHausLike.snd_prodMk` and `CompHausLike.prodMk_fst_snd` say
  that `prodMk` and the projections are inverse to each other;
* `CompHausLike.lift_apply`, `CompHausLike.tensorHom_apply`, `CompHausLike.whiskerLeft_apply`,
  `CompHausLike.whiskerRight_apply`, and the lemmas for the unitors and the associator, such as
  `CompHausLike.associator_hom_apply`, compute the structure morphisms at any point as a
  `prodMk` of coordinates, so that `simp` goes on through a composite of them;
* `CompHausLike.toUnit_snd_apply` and `CompHausLike.toUnit_fst_apply` identify the coordinate in
  the unit, so that `simp` closes the round trips of the unitors on points;
* the unit has a `Unique` instance, and `CompHausLike.tensorUnit_eq_iff` lets `simp` equate any
  two of its points, such as two coordinates in the unit;
* `CompHausLike.tensorObj_ext`, `CompHausLike.prodMk_induction` and `CompHausLike.hom_ext₃`
  reduce statements about points of products to statements about coordinates.

The homeomorphism `CompHausLike.tensorObjHomeomorph` identifies `A ⊗ B` with the product space.

`CompHausLike.prodMk` and its lemmas generalize Tau Ceti's `LightProfinite.prodMk` and its lemmas,
in `TauCeti/Topology/Category/LightProfinite/Cartesian.lean`, from light profinite sets to every
`CompHausLike P`, and the proofs of `CompHausLike.prodMk_induction` and `CompHausLike.hom_ext₃`
follow those of `LightProfinite.prodMk_induction` and `LightProfinite.hom_ext₃`.
The two constructions agree, and the `simp` lemma `LightProfinite.prodMk_eq_compHausLike_prodMk`
rewrites Tau Ceti's `LightProfinite.prodMk` to `CompHausLike.prodMk`. It sits in this file so that
every file with these lemmas has it too, and then has one normal form for points of products of
light profinite sets: the lemmas of this file serve for them as well, and could replace Tau Ceti's
set there. The computations of the structure
morphisms are adapted from `TopCat.tensor_apply` and its neighbours in
`Mathlib/Topology/Category/TopCat/Monoidal.lean`, and from `FintypeCat.tensorHom_apply` and its
neighbours in Tau Ceti's `TauCeti/CategoryTheory/Monoidal/Cartesian/FintypeCat.lean`.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace CompHausLike

variable {P : TopCat.{u} → Prop} [∀ X Y : CompHausLike.{u} P, HasProp P (X × Y)]
  [HasProp P PUnit.{u + 1}]

attribute [local instance] cartesianMonoidalCategory

/-- The point of the tensor product `A ⊗ B` in `CompHausLike P` with coordinates `a` and `b`. -/
@[expose] def prodMk {A B : CompHausLike.{u} P} (a : A) (b : B) : ↑(A ⊗ B) :=
  (a, b)

variable {A B : CompHausLike.{u} P}

@[simp]
theorem fst_prodMk (a : A) (b : B) : fst A B (prodMk a b) = a :=
  rfl

@[simp]
theorem snd_prodMk (a : A) (b : B) : snd A B (prodMk a b) = b :=
  rfl

@[simp]
theorem prodMk_fst_snd (p : ↑(A ⊗ B)) : prodMk (fst A B p) (snd A B p) = p :=
  rfl

@[simp]
theorem prodMk_inj {a a' : A} {b b' : B} : prodMk a b = prodMk a' b' ↔ a = a' ∧ b = b' :=
  Prod.mk_inj

/-- Every point of a tensor product in `CompHausLike P` is a pair of coordinates. -/
@[elab_as_elim]
theorem prodMk_induction {motive : ↑(A ⊗ B) → Prop} (h : ∀ a b, motive (prodMk a b))
    (p : ↑(A ⊗ B)) : motive p :=
  prodMk_fst_snd p ▸ h _ _

/-- Two points of a tensor product in `CompHausLike P` are equal if their coordinates are. -/
@[ext]
theorem tensorObj_ext {p q : ↑(A ⊗ B)} (h₁ : fst A B p = fst A B q) (h₂ : snd A B p = snd A B q) :
    p = q := by
  rw [← prodMk_fst_snd p, ← prodMk_fst_snd q, h₁, h₂]

/-- Morphisms out of a triple tensor product in `CompHausLike P` agree if they agree at every
point. -/
theorem hom_ext₃ {C W : CompHausLike.{u} P} {f g : A ⊗ (B ⊗ C) ⟶ W}
    (h : ∀ a b c, f (prodMk a (prodMk b c)) = g (prodMk a (prodMk b c))) : f = g := by
  refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
  induction p using prodMk_induction with | h a p
  induction p using prodMk_induction with | h b c
  exact h a b c

/-- The underlying space of the tensor product `A ⊗ B` in `CompHausLike P` is the product space
`A × B`. -/
noncomputable def tensorObjHomeomorph (A B : CompHausLike.{u} P) : ↑(A ⊗ B) ≃ₜ A × B :=
  Homeomorph.refl _

@[simp]
theorem tensorObjHomeomorph_apply (A B : CompHausLike.{u} P) (p : ↑(A ⊗ B)) :
    tensorObjHomeomorph A B p = (fst A B p, snd A B p) :=
  (rfl)

@[simp]
theorem tensorObjHomeomorph_symm_apply (A B : CompHausLike.{u} P) (x : A × B) :
    (tensorObjHomeomorph A B).symm x = prodMk x.1 x.2 :=
  (rfl)

@[simp]
protected theorem lift_apply {X : CompHausLike.{u} P} (f : X ⟶ A) (g : X ⟶ B) (x : X) :
    lift f g x = prodMk (f x) (g x) :=
  rfl

@[simp]
theorem tensorHom_apply {W X Y Z : CompHausLike.{u} P} (f : W ⟶ X) (g : Y ⟶ Z) (p : ↑(W ⊗ Y)) :
    (f ⊗ₘ g) p = prodMk (f (fst W Y p)) (g (snd W Y p)) :=
  rfl

@[simp]
theorem whiskerLeft_apply (X : CompHausLike.{u} P) {Y Z : CompHausLike.{u} P} (f : Y ⟶ Z)
    (p : ↑(X ⊗ Y)) :
    (X ◁ f) p = prodMk (fst X Y p) (f (snd X Y p)) :=
  rfl

@[simp]
theorem whiskerRight_apply {Y Z : CompHausLike.{u} P} (f : Y ⟶ Z) (X : CompHausLike.{u} P)
    (p : ↑(Y ⊗ X)) :
    (f ▷ X) p = prodMk (f (fst Y X p)) (snd Y X p) :=
  rfl

/-- The monoidal unit of `CompHausLike P` has exactly one point, since its underlying space is
`PUnit`. -/
instance : Unique ↑(𝟙_ (CompHausLike.{u} P)) :=
  inferInstanceAs (Unique PUnit.{u + 1})

/-- Any two points of the monoidal unit of `CompHausLike P` are equal. Mathlib's
`eq_iff_true_of_subsingleton` is not a `simp` lemma, so this special case of it lets `simp`
close such equations, as between `toUnit X x` and `toUnit Y y`. -/
@[simp]
theorem tensorUnit_eq_iff (a b : ↑(𝟙_ (CompHausLike.{u} P))) : a = b ↔ True :=
  eq_iff_true_of_subsingleton a b

@[simp]
theorem leftUnitor_hom_apply {X : CompHausLike.{u} P} (p : ↑(𝟙_ (CompHausLike.{u} P) ⊗ X)) :
    (λ_ X).hom p = snd _ X p :=
  rfl

@[simp]
theorem leftUnitor_inv_apply {X : CompHausLike.{u} P} (x : X) :
    (λ_ X).inv x = prodMk (toUnit X x) x :=
  rfl

@[simp]
theorem rightUnitor_hom_apply {X : CompHausLike.{u} P} (p : ↑(X ⊗ 𝟙_ (CompHausLike.{u} P))) :
    (ρ_ X).hom p = fst X _ p :=
  rfl

@[simp]
theorem rightUnitor_inv_apply {X : CompHausLike.{u} P} (x : X) :
    (ρ_ X).inv x = prodMk x (toUnit X x) :=
  rfl

/-- The map to the unit sends the second coordinate of a point `p` of `𝟙_ ⊗ X` to its first
coordinate. With `leftUnitor_hom_apply` and `leftUnitor_inv_apply`, it lets `simp` close
`(λ_ X).inv ((λ_ X).hom p) = p`. -/
@[simp]
theorem toUnit_snd_apply {X : CompHausLike.{u} P} (p : ↑(𝟙_ (CompHausLike.{u} P) ⊗ X)) :
    toUnit X (snd _ X p) = fst _ X p :=
  rfl

/-- The map to the unit sends the first coordinate of a point `p` of `X ⊗ 𝟙_` to its second
coordinate. With `rightUnitor_hom_apply` and `rightUnitor_inv_apply`, it lets `simp` close
`(ρ_ X).inv ((ρ_ X).hom p) = p`. -/
@[simp]
theorem toUnit_fst_apply {X : CompHausLike.{u} P} (p : ↑(X ⊗ 𝟙_ (CompHausLike.{u} P))) :
    toUnit X (fst X _ p) = snd X _ p :=
  rfl

@[simp]
theorem associator_hom_apply {X Y Z : CompHausLike.{u} P} (p : ↑((X ⊗ Y) ⊗ Z)) :
    (α_ X Y Z).hom p =
      prodMk (fst X Y (fst _ Z p)) (prodMk (snd X Y (fst _ Z p)) (snd _ Z p)) :=
  rfl

@[simp]
theorem associator_inv_apply {X Y Z : CompHausLike.{u} P} (p : ↑(X ⊗ (Y ⊗ Z))) :
    (α_ X Y Z).inv p =
      prodMk (prodMk (fst X _ p) (fst Y Z (snd X _ p))) (snd Y Z (snd X _ p)) :=
  rfl

end CompHausLike

namespace LightProfinite

variable {X Y : LightProfinite.{u}}

/-- Tau Ceti's point `LightProfinite.prodMk x y` of `X ⊗ Y` is `CompHausLike.prodMk x y`. -/
@[simp]
theorem prodMk_eq_compHausLike_prodMk (x : X) (y : Y) : prodMk x y = CompHausLike.prodMk x y :=
  rfl

end LightProfinite

end
