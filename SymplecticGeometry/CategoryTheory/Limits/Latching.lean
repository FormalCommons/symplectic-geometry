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
# Latching objects and maps over a partial order

For a diagram `F : I ⥤ C` over a partial order `I` and a point `b : I`, the latching object
`latchingObj F b` is the colimit of the restriction `latchingDiagram F b` of `F` to `Set.Iio b`,
and the latching map `latchingMap F b : latchingObj F b ⟶ F.obj b` is induced by the maps
`F.obj i ⟶ F.obj b` for `i < b`. The restriction and the cocone that induces the latching map
are Mathlib's `(Set.principalSegIio b).monotone.functor ⋙ F` and
`(Set.principalSegIio b).cocone F`.

## Main definitions

* `SymplecticGeometry.latchingDiagram`, `SymplecticGeometry.latchingObj`,
  `SymplecticGeometry.latchingMap`: the latching diagram, object and map at a point `b`.

## Main results

* `SymplecticGeometry.ι_latchingMap`: the latching map restricts to `F.obj i ⟶ F.obj b` on each
  colimit injection.
-/

public section

open CategoryTheory Limits

namespace SymplecticGeometry

variable {C : Type*} [Category* C] {I : Type*} [PartialOrder I]

/-- The restriction of a diagram over `I` to the elements strictly below `b`. -/
abbrev latchingDiagram (F : I ⥤ C) (b : I) : Set.Iio b ⥤ C :=
  (Set.principalSegIio b).monotone.functor ⋙ F

/-- The latching object of `F` at `b`: the colimit of `F` over the elements strictly below
`b`. -/
noncomputable abbrev latchingObj (F : I ⥤ C) (b : I) [HasColimit (latchingDiagram F b)] : C :=
  colimit (latchingDiagram F b)

/-- The latching map `latchingObj F b ⟶ F.obj b`, induced by the maps `F.obj i ⟶ F.obj b` for
`i < b`. -/
noncomputable def latchingMap (F : I ⥤ C) (b : I) [HasColimit (latchingDiagram F b)] :
    latchingObj F b ⟶ F.obj b :=
  colimit.desc _ ((Set.principalSegIio b).cocone F)

@[reassoc (attr := simp)]
theorem ι_latchingMap (F : I ⥤ C) (b : I) [HasColimit (latchingDiagram F b)] (i : Set.Iio b) :
    colimit.ι (latchingDiagram F b) i ≫ latchingMap F b = F.map (homOfLE i.property.le) :=
  (colimit.ι_desc _ _).trans (PrincipalSeg.cocone_ι_app _ _ _)

/-- The colimit injections of `latchingDiagram F b` are compatible with the maps
`F.obj i ⟶ F.obj i'`. -/
@[reassoc (attr := simp)]
theorem map_comp_ι_latchingDiagram (F : I ⥤ C) {b : I} [HasColimit (latchingDiagram F b)]
    {i i' : I} (h : i ≤ i') (hi' : i' < b) :
    F.map (homOfLE h) ≫ colimit.ι (latchingDiagram F b) ⟨i', hi'⟩ =
      colimit.ι (latchingDiagram F b) ⟨i, h.trans_lt hi'⟩ :=
  colimit.w (latchingDiagram F b)
    (homOfLE (show (⟨i, h.trans_lt hi'⟩ : Set.Iio b) ≤ ⟨i', hi'⟩ from h))

end SymplecticGeometry

end
