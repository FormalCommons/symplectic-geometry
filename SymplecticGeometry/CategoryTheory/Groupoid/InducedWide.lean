/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid

/-!
# Wide subgroupoids pulled back along a map of objects

For a map `F : C → D` to a groupoid `D` and a condition `P` on the arrows `F x ⟶ F y`, which may
depend on `x` and `y` and not only on `F x` and `F y`, the arrows from `x` to `y` of
`CategoryTheory.InducedWideGroupoid.Hom F P` are the arrows `F x ⟶ F y` of `D` with the
condition. When the condition holds for identities and is closed under composites and inverses
(`CategoryTheory.InducedWideGroupoid.IsClosed`), they are the arrows of a groupoid structure on
`C`, `CategoryTheory.InducedWideGroupoid.groupoid F P`, with the identities, composites and
inverses of `D` (`InducedWideGroupoid.toHom_id`, `InducedWideGroupoid.toHom_comp`,
`InducedWideGroupoid.toHom_inv`), and an arrow is determined by its arrow of `D`
(`InducedWideGroupoid.hom_ext`). A type whose groupoid structure is defined as
`InducedWideGroupoid.groupoid F P` gets these lemmas for its own arrows.

This is Mathlib's `CategoryTheory.InducedWideCategory`, for a groupoid `D`, with a condition on
the arrows that may depend on the objects of `C`, where Mathlib's is a `MorphismProperty` of
`D`; the structure of the arrows and the names of its fields follow Mathlib's
`CategoryTheory.InducedWideCategory.Hom`. The groupoid structure is put on `C` itself rather
than on a type synonym, so that the lemmas above apply to the arrows of a type that takes it as
its instance. Mathlib's `CategoryTheory.Subgroupoid` of the groupoid `InducedCategory D F` would
give the same arrows, but its groupoid lives on the subtype of its objects, not on `C`.
-/

@[expose] public section

namespace CategoryTheory

universe v u₁ u₂

namespace InducedWideGroupoid

variable {C : Type u₁} {D : Type u₂} [Groupoid.{v} D] (F : C → D)
  (P : ∀ ⦃x y : C⦄, (F x ⟶ F y) → Prop)

/-- An arrow from `x` to `y` of the groupoid `InducedWideGroupoid.groupoid F P`: an arrow
`F x ⟶ F y` of `D` that satisfies `P`. -/
@[ext]
structure Hom (x y : C) : Type v where
  /-- The underlying arrow of `D`. -/
  toHom : F x ⟶ F y
  /-- The underlying arrow satisfies the condition. -/
  property : P toHom

/-- A condition on the arrows `F x ⟶ F y` that holds for the identities and is closed under
composites and inverses, so that the arrows that satisfy it form a groupoid. -/
class IsClosed : Prop where
  /-- The identities satisfy the condition. -/
  id_mem (x : C) : P (𝟙 (F x))
  /-- A composite of arrows that satisfy the condition satisfies it. -/
  comp_mem {x y z : C} {f : F x ⟶ F y} {g : F y ⟶ F z} : P f → P g → P (f ≫ g)
  /-- The inverse of an arrow that satisfies the condition satisfies it. -/
  inv_mem {x y : C} {f : F x ⟶ F y} : P f → P (inv f)

variable [IsClosed F P]

/-- **The wide subgroupoid pulled back along `F`**, as a groupoid structure on `C`: the arrows
`x ⟶ y` are the arrows `F x ⟶ F y` that satisfy `P` (`InducedWideGroupoid.Hom F P x y`), with
the identities, composites and inverses of `D`. -/
abbrev groupoid : Groupoid.{v} C where
  Hom := Hom F P
  id x := ⟨𝟙 (F x), IsClosed.id_mem (P := P) x⟩
  comp e e' := ⟨e.toHom ≫ e'.toHom, IsClosed.comp_mem (P := P) e.property e'.property⟩
  inv e := ⟨Groupoid.inv e.toHom,
    Groupoid.inv_eq_inv e.toHom ▸ IsClosed.inv_mem (P := P) e.property⟩
  id_comp e := Hom.ext (Category.id_comp e.toHom)
  comp_id e := Hom.ext (Category.comp_id e.toHom)
  assoc e e' e'' := Hom.ext (Category.assoc e.toHom e'.toHom e''.toHom)
  inv_comp e := Hom.ext (Groupoid.inv_comp e.toHom)
  comp_inv e := Hom.ext (Groupoid.comp_inv e.toHom)

variable {F P}

variable {x y z : C}

/-- Two arrows of `InducedWideGroupoid.groupoid F P` are equal when their arrows of `D` are. -/
@[ext]
theorem hom_ext {e e' : letI := groupoid F P; x ⟶ y} (h : Hom.toHom e = Hom.toHom e') :
    e = e' :=
  Hom.ext h

variable (F P x) in
/-- The identity of `InducedWideGroupoid.groupoid F P` is that of `D`. -/
@[simp]
theorem toHom_id : letI := groupoid F P; Hom.toHom (𝟙 x) = 𝟙 (F x) :=
  (rfl)

/-- A composite in `InducedWideGroupoid.groupoid F P` is the composite in `D`. -/
@[simp]
theorem toHom_comp (e : letI := groupoid F P; x ⟶ y) (e' : letI := groupoid F P; y ⟶ z) :
    letI := groupoid F P; Hom.toHom (e ≫ e') = Hom.toHom e ≫ Hom.toHom e' :=
  (rfl)

/-- The inverse in `InducedWideGroupoid.groupoid F P` is the inverse in `D`. -/
@[simp]
theorem toHom_inv (e : letI := groupoid F P; x ⟶ y) :
    letI := groupoid F P; Hom.toHom (inv e) = inv (Hom.toHom e) := by
  let := groupoid F P
  rw [← Groupoid.inv_eq_inv, ← Groupoid.inv_eq_inv]
  -- `Groupoid.inv e` is the field `inv` of `groupoid F P`, whose `toHom` is
  -- `Groupoid.inv (Hom.toHom e)`.
  rfl

end InducedWideGroupoid

end CategoryTheory
