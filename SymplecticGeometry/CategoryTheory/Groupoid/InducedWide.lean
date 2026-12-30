/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Groupoid.Subgroupoid

/-!
# Wide subgroupoids of an induced groupoid, as groupoid structures on the objects

For a map `F : C → D` to a groupoid `D`, a wide subgroupoid `S` of the induced groupoid
`CategoryTheory.InducedCategory D F` (a `CategoryTheory.Subgroupoid` with
`CategoryTheory.Subgroupoid.IsWide`) chooses, for each `x y : C`, a set of arrows `F x ⟶ F y`
that may depend on `x` and `y` and not only on `F x` and `F y`.
`CategoryTheory.InducedWideGroupoid.groupoid S hS` is the groupoid structure on `C` itself whose
arrows `x ⟶ y` are the elements of `S.arrows x y`, with the identities, composites and inverses
of `D` (`InducedWideGroupoid.val_hom_id`, `InducedWideGroupoid.val_hom_comp`,
`InducedWideGroupoid.val_hom_inv`); an arrow is determined by its arrow of `D`
(`InducedWideGroupoid.hom_ext`). A type whose groupoid structure is defined as
`InducedWideGroupoid.groupoid S hS` gets these lemmas for its own arrows.
`CategoryTheory.InducedWideGroupoid.inclusion S hS` is the functor to `InducedCategory D F` that
is the identity on objects and forgets that an arrow lies in `S`; it is faithful
(`InducedWideGroupoid.faithful_inclusion`).

Mathlib's groupoid of a subgroupoid, `CategoryTheory.Subgroupoid.coe`, lives on the subtype
`S.objs` of the objects; for a wide subgroupoid that subtype is all of `C`, but its objects are
pairs and not the elements of `C`. Mathlib puts the quiver of a subgroupoid on the objects
themselves (`CategoryTheory.Subgroupoid.asWideQuiver`); `InducedWideGroupoid.groupoid S hS` is
the groupoid with the same arrows. It also follows Mathlib's `CategoryTheory.InducedWideCategory`,
whose arrows are the arrows of `D` with a condition, there a `MorphismProperty` of `D`.
-/

@[expose] public section

namespace CategoryTheory

universe v u₁ u₂

variable {C : Type u₁} {D : Type u₂}

namespace InducedWideGroupoid

variable [Groupoid.{v} D] {F : C → D} (S : Subgroupoid (InducedCategory D F)) (hS : S.IsWide)

/-- **The groupoid structure on `C` of a wide subgroupoid** `S` of `InducedCategory D F`: the
arrows `x ⟶ y` are the elements of `S.arrows x y`, as for the quiver
`CategoryTheory.Subgroupoid.asWideQuiver`, with the identities, composites and inverses of
`InducedCategory D F`, which are those of `D`. -/
@[instance_reducible]
def groupoid : Groupoid.{v} C where
  Hom x y := S.arrows x y
  id x := ⟨𝟙 _, hS.id_mem x⟩
  comp e e' := ⟨e.val ≫ e'.val, S.mul e.property e'.property⟩
  inv e := ⟨Groupoid.inv e.val, S.inv e.property⟩
  id_comp e := Subtype.ext (Category.id_comp e.val)
  comp_id e := Subtype.ext (Category.comp_id e.val)
  assoc e e' e'' := Subtype.ext (Category.assoc e.val e'.val e''.val)
  inv_comp e := Subtype.ext (Groupoid.inv_comp e.val)
  comp_inv e := Subtype.ext (Groupoid.comp_inv e.val)

variable {S hS} {x y z : C}

/-- Two arrows of `InducedWideGroupoid.groupoid S hS` are equal when their arrows of `D` are. -/
@[ext]
theorem hom_ext {e e' : letI := groupoid S hS; x ⟶ y} (h : e.val.hom = e'.val.hom) : e = e' :=
  Subtype.ext (InducedCategory.hom_ext h)

variable (S hS x) in
/-- The identity of `InducedWideGroupoid.groupoid S hS` is that of `D`. -/
@[simp]
theorem val_hom_id : letI := groupoid S hS; (𝟙 x : x ⟶ x).val.hom = 𝟙 (F x) :=
  (rfl)

/-- A composite in `InducedWideGroupoid.groupoid S hS` is the composite in `D`. -/
@[simp]
theorem val_hom_comp (e : letI := groupoid S hS; x ⟶ y) (e' : letI := groupoid S hS; y ⟶ z) :
    letI := groupoid S hS; (e ≫ e').val.hom = e.val.hom ≫ e'.val.hom :=
  (rfl)

/-- The inverse in `InducedWideGroupoid.groupoid S hS` is the inverse in `D`. -/
@[simp]
theorem val_hom_inv (e : letI := groupoid S hS; x ⟶ y) :
    letI := groupoid S hS; (inv e).val.hom = inv e.val.hom := by
  let := groupoid S hS
  refine IsIso.eq_inv_of_hom_inv_id ?_
  rw [← val_hom_comp, IsIso.hom_inv_id, val_hom_id]

variable (S hS) in
/-- **The inclusion of `InducedWideGroupoid.groupoid S hS` in `InducedCategory D F`**: the
identity on objects, sending an arrow, an element of `S.arrows x y`, to that arrow of
`InducedCategory D F`. -/
@[simps]
def inclusion : letI := groupoid S hS; C ⥤ InducedCategory D F :=
  letI := groupoid S hS
  { obj x := x
    map e := e.val }

/-- The inclusion of `InducedWideGroupoid.groupoid S hS` in `InducedCategory D F` is faithful:
an arrow is determined by its arrow of `D`. -/
instance faithful_inclusion : letI := groupoid S hS; (inclusion S hS).Faithful :=
  letI := groupoid S hS
  { map_injective h := hom_ext (congrArg (·.hom) h) }

/-- The inclusion followed by `inducedFunctor F` sends an arrow of
`InducedWideGroupoid.groupoid S hS` to its arrow of `D`. -/
theorem inclusion_comp_inducedFunctor_map (e : letI := groupoid S hS; x ⟶ y) :
    letI := groupoid S hS; (inclusion S hS ⋙ inducedFunctor F).map e = e.val.hom :=
  (rfl)

end InducedWideGroupoid

end CategoryTheory
