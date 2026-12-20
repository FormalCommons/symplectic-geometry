/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.PrincipalSeg
public import Mathlib.Order.Interval.Set.InitialSeg

/-!
# Latching objects at the greatest element of a partial order

For a diagram `F : I ⥤ C` over a partial order `I` with a greatest element, the latching object
`latchingObj F` is the colimit of the restriction `latchingDiagram F` of `F` to `Set.Iio ⊤`, and
the latching map `latchingMap F : latchingObj F ⟶ F.obj ⊤` is induced by the maps
`F.obj i ⟶ F.obj ⊤`. The restriction and the cocone that induces the latching map are Mathlib's
`(Set.principalSegIio ⊤).monotone.functor ⋙ F` and `(Set.principalSegIio ⊤).cocone F`.

## Main definitions

* `SymplecticGeometry.latchingDiagram`, `SymplecticGeometry.latchingObj`,
  `SymplecticGeometry.latchingMap`: the latching diagram, object and map at `⊤`.

## Main results

* `SymplecticGeometry.ι_latchingMap`: the latching map restricts to `F.obj i ⟶ F.obj ⊤` on each
  colimit injection.
-/

public section

open CategoryTheory Limits

namespace SymplecticGeometry

variable {C : Type*} [Category* C] {I : Type*} [PartialOrder I] [OrderTop I]

/-- The restriction of a diagram over `I` to the elements strictly below `⊤`. -/
abbrev latchingDiagram (F : I ⥤ C) : Set.Iio (⊤ : I) ⥤ C :=
  (Set.principalSegIio ⊤).monotone.functor ⋙ F

/-- The latching object of `F` at `⊤`: the colimit of `F` over the elements strictly below
`⊤`. -/
noncomputable abbrev latchingObj (F : I ⥤ C) [HasColimit (latchingDiagram F)] : C :=
  colimit (latchingDiagram F)

/-- The latching map `latchingObj F ⟶ F.obj ⊤`, induced by the maps `F.obj i ⟶ F.obj ⊤`. -/
noncomputable def latchingMap (F : I ⥤ C) [HasColimit (latchingDiagram F)] :
    latchingObj F ⟶ F.obj ⊤ :=
  colimit.desc _ ((Set.principalSegIio ⊤).cocone F)

@[reassoc (attr := simp)]
theorem ι_latchingMap (F : I ⥤ C) [HasColimit (latchingDiagram F)] (i : Set.Iio (⊤ : I)) :
    colimit.ι (latchingDiagram F) i ≫ latchingMap F = F.map (homOfLE le_top) :=
  (colimit.ι_desc _ _).trans (PrincipalSeg.cocone_ι_app _ _ _)

/-- The colimit injections of `latchingDiagram F` are compatible with the maps
`F.obj i ⟶ F.obj i'`. -/
@[reassoc (attr := simp)]
theorem map_comp_ι_latchingDiagram (F : I ⥤ C) [HasColimit (latchingDiagram F)] {i i' : I}
    (h : i ≤ i') (hi' : i' < ⊤) :
    F.map (homOfLE h) ≫ colimit.ι (latchingDiagram F) ⟨i', hi'⟩ =
      colimit.ι (latchingDiagram F) ⟨i, h.trans_lt hi'⟩ :=
  colimit.w (latchingDiagram F)
    (homOfLE (show (⟨i, h.trans_lt hi'⟩ : Set.Iio (⊤ : I)) ≤ ⟨i', hi'⟩ from h))

end SymplecticGeometry

end
