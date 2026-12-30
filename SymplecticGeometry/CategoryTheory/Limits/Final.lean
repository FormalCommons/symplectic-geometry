/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Final
import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Final functors: full essentially surjective functors, and isomorphisms of colimits

Let `L : J ⥤ D` be a final functor and `β : F ⟶ G` a natural transformation of functors
`D ⥤ C`. A colimit cocone of `F` stays a colimit cocone after whiskering with `L` (Mathlib's
`CategoryTheory.Functor.Final.isColimitWhiskerEquiv`), and likewise for `G`. So a map between the
cocone points of colimit cocones of `F` and `G` that is compatible with `β` is an isomorphism as
soon as `β` is an isomorphism at the objects `L.obj j`: isomorphisms are stable under colimits of
shape `J` (Mathlib's `MorphismProperty.IsStableUnderColimitsOfShape.isomorphisms`). In particular
`colimMap β` is an isomorphism when `whiskerLeft L β` is.

A full and essentially surjective functor `L : J ⥤ D` is both final and initial: for an object
`d` of `D`, pick `j` with an isomorphism `e : L.obj j ≅ d`; by fullness every object of the comma
category `StructuredArrow d L` receives a morphism from the one given by `e.inv`, and every
object of `CostructuredArrow L d` maps to the one given by `e.hom`, so both are connected.

## Main results

* `CategoryTheory.Functor.final_of_full_of_essSurj`,
  `CategoryTheory.Functor.initial_of_full_of_essSurj`: a full and essentially surjective functor
  is final and initial.
* `CategoryTheory.Functor.Final.isIso_of_isColimit`: for `L` final, a map of colimit cocones
  compatible with `β` is an isomorphism when `β` is one at each `L.obj j`.
* `CategoryTheory.Functor.Final.isIso_colimMap`: for `L` final, `colimMap β` is an isomorphism
  when `whiskerLeft L β` is.
* `CategoryTheory.Functor.Initial.limitIso_hom_π`: for `L` initial, Mathlib's comparison
  `limitIso L G : limit (L ⋙ G) ≅ limit G` commutes with the projections, the counterpart of
  Mathlib's `CategoryTheory.Functor.Final.ι_colimitIso_hom`.
* `CategoryTheory.Functor.Initial.limIso_hom_app_π`: the same for the components of Mathlib's
  natural isomorphism `limIso L : (whiskeringLeft _ _ _).obj L ⋙ lim ≅ lim`.
-/

public section

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Functor

open Limits

variable {J : Type u₁} [Category.{v₁} J] {D : Type u₂} [Category.{v₂} D]
  {C : Type u₃} [Category.{v₃} C]

/-- A full and essentially surjective functor is final. -/
theorem final_of_full_of_essSurj (L : J ⥤ D) [L.Full] [L.EssSurj] : L.Final where
  out d :=
    let e := L.objObjPreimageIso d
    have : Nonempty (StructuredArrow d L) := ⟨.mk e.inv⟩
    let φ (x : StructuredArrow d L) : StructuredArrow.mk e.inv ⟶ x :=
      StructuredArrow.homMk (L.preimage (e.hom ≫ x.hom))
    zigzag_isConnected fun x y ↦ (Zigzag.of_inv (φ x)).trans (Zigzag.of_hom (φ y))

/-- A full and essentially surjective functor is initial. -/
theorem initial_of_full_of_essSurj (L : J ⥤ D) [L.Full] [L.EssSurj] : L.Initial where
  out d :=
    let e := L.objObjPreimageIso d
    have : Nonempty (CostructuredArrow L d) := ⟨.mk e.hom⟩
    let φ (x : CostructuredArrow L d) : x ⟶ CostructuredArrow.mk e.hom :=
      CostructuredArrow.homMk (L.preimage (x.hom ≫ e.inv))
    zigzag_isConnected fun x y ↦ (Zigzag.of_hom (φ x)).trans (Zigzag.of_inv (φ y))

namespace Final

/-- Let `L : J ⥤ D` be final, `β : F ⟶ G` a natural transformation of functors `D ⥤ C`, and `c`,
`d` colimit cocones of `F` and `G`. A map `φ : c.pt ⟶ d.pt` with
`c.ι.app X ≫ φ = β.app X ≫ d.ι.app X` for every `X` is an isomorphism as soon as every component
`β.app (L.obj j)` is one. -/
theorem isIso_of_isColimit (L : J ⥤ D) [L.Final] {F G : D ⥤ C} {c : Cocone F} {d : Cocone G}
    (hc : IsColimit c) (hd : IsColimit d) (β : F ⟶ G) (φ : c.pt ⟶ d.pt)
    (hφ : ∀ X, c.ι.app X ≫ φ = β.app X ≫ d.ι.app X) (hβ : ∀ j, IsIso (β.app (L.obj j))) :
    IsIso φ :=
  MorphismProperty.colimitsOfShape_le (J := J) _
    (.mk' _ _ _ _ ((isColimitWhiskerEquiv L _).symm hc) ((isColimitWhiskerEquiv L _).symm hd)
      (whiskerLeft L β) hβ _ fun _ ↦ hφ _)

/-- For a final functor `L : J ⥤ D`, a natural transformation `β : F ⟶ G` of functors `D ⥤ C`
induces an isomorphism of colimits as soon as its whiskering `whiskerLeft L β` is an
isomorphism. -/
theorem isIso_colimMap (L : J ⥤ D) [L.Final] {F G : D ⥤ C} [HasColimit F] [HasColimit G]
    (β : F ⟶ G) [IsIso (whiskerLeft L β)] : IsIso (colimMap β) :=
  isIso_of_isColimit L (colimit.isColimit F) (colimit.isColimit G) β _ (ι_colimMap β)
    fun j ↦ by simpa using NatIso.isIso_app_of_isIso (whiskerLeft L β) j

end Final

namespace Initial

/-- For an initial functor `L : J ⥤ D` and `G : D ⥤ C`, Mathlib's comparison
`limitIso L G : limit (L ⋙ G) ≅ limit G`, followed by the projection of `limit G` to
`G.obj (L.obj j)`, is the projection of `limit (L ⋙ G)` to `(L ⋙ G).obj j`. -/
@[reassoc (attr := simp)]
theorem limitIso_hom_π (L : J ⥤ D) [L.Initial] (G : D ⥤ C) [HasLimit G] (j : J) :
    (limitIso L G).hom ≫ limit.π G (L.obj j) = limit.π (L ⋙ G) j := by
  rw [limitIso_hom, IsIso.inv_comp_eq, limit.pre_π]

/-- For an initial functor `L : J ⥤ D` and `G : D ⥤ C`, the component at `G` of Mathlib's
comparison `limIso L : (whiskeringLeft _ _ _).obj L ⋙ lim ≅ lim`, followed by the projection of
`limit G` to `G.obj (L.obj j)`, is the projection of `limit (L ⋙ G)` to `(L ⋙ G).obj j`. -/
@[reassoc (attr := simp)]
theorem limIso_hom_app_π (L : J ⥤ D) [L.Initial] [HasLimitsOfShape D C] [HasLimitsOfShape J C]
    (G : D ⥤ C) (j : J) :
    (limIso L).hom.app G ≫ limit.π G (L.obj j) = limit.π (L ⋙ G) j :=
  limitIso_hom_π L G j

end Initial

end CategoryTheory.Functor

end
