/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Final

/-!
# Isomorphisms of colimits from isomorphisms on a final subdiagram

For a final functor `L : J ⥤ D` and a natural transformation `β : F ⟶ G` of functors `D ⥤ C`,
the comparison map `colimit.pre F L` from the colimit of `L ⋙ F` to that of `F` is an isomorphism
(Mathlib's `CategoryTheory.Functor.Final.colimitIso`), and likewise for `G`. These comparison maps
intertwine the maps of colimits induced by `whiskerLeft L β` and by `β`, so `colimMap β` is an
isomorphism as soon as `β` is an isomorphism after whiskering with `L`, that is, at the objects
`L.obj j`.

## Main results

* `CategoryTheory.Functor.Final.isIso_colimMap`: for `L` final, `colimMap β` is an isomorphism
  when `whiskerLeft L β` is.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor.Final

open Limits

variable {J : Type u₁} [Category.{v₁} J] {D : Type u₂} [Category.{v₂} D]
  {C : Type u₃} [Category.{v₃} C]

/-- For a final functor `L : J ⥤ D`, a natural transformation `β : F ⟶ G` of functors `D ⥤ C`
induces an isomorphism of colimits as soon as its whiskering `whiskerLeft L β` is an
isomorphism. -/
theorem isIso_colimMap (L : J ⥤ D) [L.Final] {F G : D ⥤ C} [HasColimit F] [HasColimit G]
    (β : F ⟶ G) [IsIso (whiskerLeft L β)] : IsIso (colimMap β) := by
  -- the form of Mathlib's `colimit.pre_map` for single colimits
  have e : colimit.pre F L ≫ colimMap β = colimMap (whiskerLeft L β) ≫ colimit.pre G L := by
    ext
    simp
  have : IsIso (colimit.pre F L ≫ colimMap β) := by
    rw [e]
    infer_instance
  exact IsIso.of_isIso_comp_left (colimit.pre F L) (colimMap β)

end CategoryTheory.Functor.Final

end
