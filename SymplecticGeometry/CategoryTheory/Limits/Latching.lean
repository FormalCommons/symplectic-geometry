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
`F.latchingObj b` is the colimit of the restriction `F.latchingDiagram b` of `F` to `Set.Iio b`,
and the latching map `F.latchingMap b : F.latchingObj b ⟶ F.obj b` is induced by the maps
`F.obj i ⟶ F.obj b` for `i < b`. The restriction and the cocone that induces the latching map
are Mathlib's `(Set.principalSegIio b).monotone.functor ⋙ F` and
`(Set.principalSegIio b).cocone F`.

## Main definitions

* `CategoryTheory.Functor.latchingDiagram`, `CategoryTheory.Functor.latchingObj`,
  `CategoryTheory.Functor.latchingMap`: the latching diagram, object and map at a point `b`.

## Main results

* `CategoryTheory.Functor.ι_latchingMap`: the latching map restricts to `F.obj i ⟶ F.obj b` on
  each colimit injection.
* `CategoryTheory.Functor.map_comp_ι_app_latchingDiagram`: the components of any cocone over
  `F.latchingDiagram b` are compatible with the maps `F.obj i ⟶ F.obj i'`.
-/

public section

namespace CategoryTheory.Functor

open Limits

variable {C : Type*} [Category* C] {I : Type*} [PartialOrder I]

/-- The restriction of a diagram over `I` to the elements strictly below `b`. -/
abbrev latchingDiagram (F : I ⥤ C) (b : I) : Set.Iio b ⥤ C :=
  (Set.principalSegIio b).monotone.functor ⋙ F

/-- The latching object of `F` at `b`: the colimit of `F` over the elements strictly below
`b`. -/
noncomputable abbrev latchingObj (F : I ⥤ C) (b : I) [HasColimit (F.latchingDiagram b)] : C :=
  colimit (F.latchingDiagram b)

/-- The latching map `F.latchingObj b ⟶ F.obj b`, induced by the maps `F.obj i ⟶ F.obj b` for
`i < b`. -/
noncomputable def latchingMap (F : I ⥤ C) (b : I) [HasColimit (F.latchingDiagram b)] :
    F.latchingObj b ⟶ F.obj b :=
  colimit.desc _ ((Set.principalSegIio b).cocone F)

@[reassoc (attr := simp)]
theorem ι_latchingMap (F : I ⥤ C) (b : I) [HasColimit (F.latchingDiagram b)] (i : Set.Iio b) :
    colimit.ι (F.latchingDiagram b) i ≫ F.latchingMap b = F.map (homOfLE i.property.le) :=
  (colimit.ι_desc _ _).trans (PrincipalSeg.cocone_ι_app _ _ _)

/-- The components of a cocone over `F.latchingDiagram b` are compatible with the maps
`F.obj i ⟶ F.obj i'`. -/
@[reassoc]
theorem map_comp_ι_app_latchingDiagram (F : I ⥤ C) {b : I} (c : Cocone (F.latchingDiagram b))
    {i i' : I} (h : i ≤ i') (hi' : i' < b) :
    F.map (homOfLE h) ≫ c.ι.app ⟨i', hi'⟩ = c.ι.app ⟨i, h.trans_lt hi'⟩ :=
  c.w (homOfLE (show (⟨i, h.trans_lt hi'⟩ : Set.Iio b) ≤ ⟨i', hi'⟩ from h))

/-- The colimit injections of `F.latchingDiagram b` are compatible with the maps
`F.obj i ⟶ F.obj i'`. -/
@[reassoc (attr := simp)]
theorem map_comp_ι_latchingDiagram (F : I ⥤ C) {b : I} [HasColimit (F.latchingDiagram b)]
    {i i' : I} (h : i ≤ i') (hi' : i' < b) :
    F.map (homOfLE h) ≫ colimit.ι (F.latchingDiagram b) ⟨i', hi'⟩ =
      colimit.ι (F.latchingDiagram b) ⟨i, h.trans_lt hi'⟩ :=
  F.map_comp_ι_app_latchingDiagram (colimit.cocone _) h hi'

end CategoryTheory.Functor

end
