/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import SymplecticGeometry.CategoryTheory.NatIso

/-!
# Dividing a functor by a faithful functor, with equalities of arrows

Let `F : C ⥤ E` be a functor, `G : D ⥤ E` a faithful functor and `obj : C → D` a map of objects
with `G.obj (obj X) = F.obj X`. Mathlib's `CategoryTheory.Functor.Faithful.div F G obj h_obj map
h_map` is the functor `C ⥤ D` that sends `X` to `obj X` and an arrow `f` to `map f`, for arrows
`map f` whose image under `G` is `F.map f`, up to the equalities of objects (an `HEq`). This
file adds what is needed to use it with equalities of arrows instead. In the namespace
`CategoryTheory.Functor.Faithful`:

* `divHom F G obj h_obj f`: the arrow `F.map f`, read between the objects `G.obj (obj X)` and
  `G.obj (obj Y)`. It is the arrow of `f` under `F` with its objects replaced by the equal objects
  `G.obj (obj X)` (`CategoryTheory.Functor.copyObj`), so it keeps identities and composites
  (`divHom_id`, `divHom_comp`), and it is `F.map f` transported along `h_obj` (`divHom_eq`); an
  arrow `map f` whose image under `G` is `divHom f` is one that `Faithful.div` accepts
  (`heq_of_map_eq_divHom`).
* `div_obj`, `div_map`: the objects and arrows of `Faithful.div`.
* `fullyFaithfulDiv`: `Faithful.div F G obj h_obj map h_map` is fully faithful when `F` is
  faithful and each arrow `obj X ⟶ obj Y` has an arrow `X ⟶ Y` whose image under `F` is its image
  under `G`.

A functor into a category whose arrows are arrows of another one with a property, such as a
wide subgroupoid, sending each object to one with the same image, is built this way.
-/

@[expose] public section

namespace CategoryTheory

namespace Functor.Faithful

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] (F : C ⥤ E) (G : D ⥤ E)
  (obj : C → D) (h_obj : ∀ X, G.obj (obj X) = F.obj X) {X Y : C}

/-- The arrow `F.map f`, for `f : X ⟶ Y`, read between the objects `G.obj (obj X)` and
`G.obj (obj Y)`, which are equal to `F.obj X` and `F.obj Y` (`h_obj`): the arrow of `f` under `F`
with its objects replaced by those (`CategoryTheory.Functor.copyObj`), which is `F.map f`
transported along `h_obj` (`divHom_eq`). -/
def divHom (f : X ⟶ Y) : G.obj (obj X) ⟶ G.obj (obj Y) :=
  (F.copyObj (fun X ↦ G.obj (obj X)) fun X ↦ eqToIso (h_obj X).symm).map f

theorem divHom_def (f : X ⟶ Y) :
    divHom F G obj h_obj f =
      (F.copyObj (fun X ↦ G.obj (obj X)) fun X ↦ eqToIso (h_obj X).symm).map f :=
  (rfl)

/-- `divHom F G obj h_obj f` is `F.map f` transported along `h_obj`. -/
theorem divHom_eq (f : X ⟶ Y) :
    divHom F G obj h_obj f = eqToHom (h_obj X) ≫ F.map f ≫ eqToHom (h_obj Y).symm := by
  rw [divHom_def]
  exact Functor.copyObj_eqToIso_map _ _ _ f

/-- `divHom F G obj h_obj` keeps identities, as the functor it is built from does. -/
@[simp]
theorem divHom_id (X : C) : divHom F G obj h_obj (𝟙 X) = 𝟙 _ := by
  -- The objects of the copy are `G.obj (obj X)` by definition (`Functor.copyObj_obj`); the
  -- identity depends on them, so that lemma does not rewrite the result of `map_id`.
  rw [divHom_def]
  exact Functor.map_id _ X

/-- `divHom F G obj h_obj` keeps composites, as the functor it is built from does. -/
@[simp]
theorem divHom_comp {Z : C} (f : X ⟶ Y) (f' : Y ⟶ Z) :
    divHom F G obj h_obj (f ≫ f') = divHom F G obj h_obj f ≫ divHom F G obj h_obj f' := by
  simp only [divHom_def]
  exact Functor.map_comp _ f f'

/-- `divHom F G obj h_obj f` is `F.map f` up to the equalities of objects `h_obj`. -/
theorem divHom_heq (f : X ⟶ Y) : divHom F G obj h_obj f ≍ F.map f :=
  (conj_eqToHom_iff_heq _ _ (h_obj X) (h_obj Y)).1 (divHom_eq F G obj h_obj f)

variable {F G obj h_obj} in
/-- An arrow whose image under `G` is `divHom F G obj h_obj f` has the image `F.map f` up to the
equalities of objects, as the arrows of `Faithful.div` must. -/
theorem heq_of_map_eq_divHom {g : obj X ⟶ obj Y} {f : X ⟶ Y}
    (h : G.map g = divHom F G obj h_obj f) : G.map g ≍ F.map f :=
  (heq_of_eq h).trans (divHom_heq F G obj h_obj f)

variable [G.Faithful] {F G obj h_obj} {map : ∀ {X Y}, (X ⟶ Y) → (obj X ⟶ obj Y)}
  {h_map : ∀ {X Y} {f : X ⟶ Y}, G.map (map f) ≍ F.map f}

@[simp]
theorem div_obj (X : C) : (Faithful.div F G obj h_obj @map @h_map).obj X = obj X :=
  (rfl)

@[simp]
theorem div_map (f : X ⟶ Y) : (Faithful.div F G obj h_obj @map @h_map).map f = map f :=
  (rfl)

/-- **A divided functor is fully faithful** when `F` is faithful and each arrow
`g : obj X ⟶ obj Y` has an arrow `preimage g : X ⟶ Y` whose image under `F` is that of `g` under
`G`, up to the equalities of objects: `preimage g` is then the preimage of `g`. -/
@[simps preimage]
def fullyFaithfulDiv [F.Faithful] (preimage : ∀ {X Y}, (obj X ⟶ obj Y) → (X ⟶ Y))
    (h_preimage : ∀ {X Y} (g : obj X ⟶ obj Y), F.map (preimage g) ≍ G.map g) :
    (Faithful.div F G obj h_obj @map @h_map).FullyFaithful where
  preimage := preimage
  map_preimage g := G.map_injective (eq_of_heq (h_map.trans (h_preimage g)))
  preimage_map f := F.map_injective (eq_of_heq ((h_preimage (map f)).trans h_map))

end Functor.Faithful

end CategoryTheory

end
