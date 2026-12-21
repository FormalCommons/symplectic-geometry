/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.PrincipalSeg
public import Mathlib.Order.Interval.Set.InitialSeg
public import SymplecticGeometry.Order.Interval.Set.OrderEmbedding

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
* `CategoryTheory.Functor.latchingDiagramIso`: for an order embedding `f : J ↪o I` with `f b = b'`
  whose range contains every element below `b'`, and a diagram `G` over `J` isomorphic to the
  restriction of `F` along `f`, the latching diagram of `F` at `b'`, reindexed along
  `OrderEmbedding.iioOrderIso`, is isomorphic to that of `G` at `b`.

## Main results

* `CategoryTheory.Functor.ι_latchingMap`: the latching map restricts to `F.obj i ⟶ F.obj b` on
  each colimit injection.
* `CategoryTheory.Functor.map_comp_ι_app_latchingDiagram`: the components of any cocone over
  `F.latchingDiagram b` are compatible with the maps `F.obj i ⟶ F.obj i'`.
* `CategoryTheory.Functor.latchingMapArrowIso`: the latching map at a point depends only on the
  elements below it. For an order embedding `f : J ↪o I` with `f b = b'` whose range contains
  every element below `b'`, and a diagram `G` over `J` isomorphic to the restriction of `F`
  along `f`, the latching map of `G` at `b` is isomorphic as an arrow to that of `F` at `b'`.
  This covers the restriction of `F` to a subposet that contains everything below a point, and
  the transport of `F` along an order isomorphism. It goes through the order isomorphism
  `OrderEmbedding.iioOrderIso` between the elements below `b` and those below `b'`. In the same
  setting, `CategoryTheory.Functor.hasColimit_latchingDiagram_of_iso` says that `F` has a
  latching object at `b'` when `G` has one at `b`.
* `CategoryTheory.Functor.latchingMapCompArrowIso`: a functor `G` that preserves the colimit
  defining the latching object of `F` at `b` carries the latching map of `F` at `b` to that of
  `F ⋙ G`, up to isomorphism of arrows.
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

section Embedding

variable {J : Type*} [PartialOrder J] (f : J ↪o I) {b : J} {b' : I} (hb : f b = b')
  (hf : ∀ i < b', ∃ j, f j = i)

variable {F : I ⥤ C} {G : J ⥤ C} (φ : G ≅ f.monotone.functor ⋙ F)

/-- For an order embedding `f : J ↪o I` with `f b = b'`, whose range contains every element below
`b'`, and an isomorphism `φ` from `G : J ⥤ C` to the restriction of `F : I ⥤ C` along `f`, the
latching diagram of `F` at `b'`, reindexed along `OrderEmbedding.iioOrderIso`, is isomorphic to
the latching diagram of `G` at `b`, by `φ⁻¹` at each `j < b`. -/
noncomputable def latchingDiagramIso :
    (f.iioOrderIso hb hf).equivalence.functor ⋙ F.latchingDiagram b' ≅ G.latchingDiagram b :=
  isoWhiskerRight (H := Monotone.functor
        (f := fun j : Set.Iio b ↦ (⟨f j, hb ▸ f.lt_iff_lt.2 j.property⟩ : Set.Iio b'))
        fun _ _ h ↦ f.monotone h)
      (NatIso.ofComponents (fun j ↦ eqToIso (f.iioOrderIso_apply hb hf j))
        fun _ ↦ Subsingleton.elim _ _) (F.latchingDiagram b') ≪≫
    (NatIso.ofComponents (fun j : Set.Iio b ↦ φ.app j.val)
      fun {j₁ j₂} g ↦ φ.hom.naturality (homOfLE (leOfHom g) : j₁.val ⟶ j₂.val)).symm

/-- The object of the latching diagram of `F` at `b'` at the image of `j < b` under
`OrderEmbedding.iioOrderIso` is the object of the restriction of `F` along `f` at `j`. Both sides
are written as the endpoints of the components of `Functor.latchingDiagramIso` and `φ`, so that an
`eqToHom` along this equation composes with those components without unfolding. -/
lemma latchingDiagram_obj_iioOrderIso (j : Set.Iio b) :
    (F.latchingDiagram b').obj ((f.iioOrderIso hb hf).equivalence.functor.obj j) =
      (f.monotone.functor ⋙ F).obj j.val :=
  congrArg F.obj (f.coe_iioOrderIso_apply hb hf j)

/-- The component of `Functor.latchingDiagramIso` at `j < b` is `φ⁻¹` at `j`, after the
identification `Functor.latchingDiagram_obj_iioOrderIso`. -/
@[simp]
lemma latchingDiagramIso_hom_app (j : Set.Iio b) :
    (latchingDiagramIso f hb hf φ).hom.app j =
      eqToHom (latchingDiagram_obj_iioOrderIso f hb hf j) ≫ φ.inv.app j.val := by
  simp only [latchingDiagramIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    isoWhiskerRight_hom, whiskerRight_app, NatIso.ofComponents_inv_app, comp_map, Iso.app_inv]
  exact congrArg (· ≫ _) ((congrArg F.map
    (Subsingleton.elim _ (eqToHom (f.coe_iioOrderIso_apply hb hf j)))).trans (eqToHom_map F _))

/-- The component of the inverse of `Functor.latchingDiagramIso` at `j < b` is `φ` at `j`,
followed by the inverse of the identification `Functor.latchingDiagram_obj_iioOrderIso`. -/
@[simp]
lemma latchingDiagramIso_inv_app (j : Set.Iio b) :
    (latchingDiagramIso f hb hf φ).inv.app j =
      φ.hom.app j.val ≫ eqToHom (latchingDiagram_obj_iioOrderIso f hb hf j).symm := by
  simp only [latchingDiagramIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    isoWhiskerRight_inv, whiskerRight_app, NatIso.ofComponents_hom_app, comp_map, Iso.app_hom]
  exact congrArg (_ ≫ ·) ((congrArg F.map
    (Subsingleton.elim _ (eqToHom (f.coe_iioOrderIso_apply hb hf j).symm))).trans (eqToHom_map F _))

include hb hf φ in
/-- For an order embedding `f : J ↪o I` with `f b = b'`, whose range contains every element below
`b'`, and an isomorphism from `G : J ⥤ C` to the restriction of `F : I ⥤ C` along `f`, the
latching object of `F` at `b'` exists when that of `G` at `b` does. -/
lemma hasColimit_latchingDiagram_of_iso [HasColimit (G.latchingDiagram b)] :
    HasColimit (F.latchingDiagram b') :=
  have := hasColimit_of_iso (latchingDiagramIso f hb hf φ)
  hasColimit_of_equivalence_comp (f.iioOrderIso hb hf).equivalence

variable [HasColimit (G.latchingDiagram b)] [HasColimit (F.latchingDiagram b')]

/-- The latching map of a diagram at a point depends only on the elements below that point: for
an order embedding `f : J ↪o I` with `f b = b'`, whose range contains every element below `b'`,
and an isomorphism `φ` from `G : J ⥤ C` to the restriction of `F : I ⥤ C` along `f`, the
latching map of `G` at `b` is isomorphic as an arrow to the latching map of `F` at `b'`, by `φ`
at `b` on targets. -/
noncomputable def latchingMapArrowIso :
    Arrow.mk (G.latchingMap b) ≅ Arrow.mk (F.latchingMap b') :=
  Arrow.isoMk
    (HasColimit.isoOfEquivalence (f.iioOrderIso hb hf).equivalence
      (latchingDiagramIso f hb hf φ))
    (φ.app b ≪≫ eqToIso (congrArg F.obj hb)) (colimit.hom_ext fun j ↦ by
      simp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom,
        HasColimit.ι_isoOfEquivalence_hom_assoc, latchingDiagramIso_inv_app, Category.assoc]
      rw [ι_latchingMap, ι_latchingMap_assoc, Iso.trans_hom, Iso.app_hom, eqToIso.hom,
        NatTrans.naturality_assoc, cancel_epi, comp_map, ← eqToHom_map F hb, ← F.map_comp]
      -- the `eqToHom` along `latchingDiagram_obj_iioOrderIso` is `F.map` of an `eqToHom` in `I`
      exact (congrArg (· ≫ _) (eqToHom_map F (f.coe_iioOrderIso_apply hb hf j).symm).symm).trans
        ((F.map_comp _ _).symm.trans (congrArg F.map (Subsingleton.elim _ _))))

@[simp]
lemma latchingMapArrowIso_hom_right :
    (latchingMapArrowIso f hb hf φ).hom.right = φ.hom.app b ≫ eqToHom (congrArg F.obj hb) :=
  Arrow.isoMk_hom_right _ _ _

@[simp]
lemma latchingMapArrowIso_inv_right :
    (latchingMapArrowIso f hb hf φ).inv.right = eqToHom (congrArg F.obj hb.symm) ≫ φ.inv.app b :=
  Arrow.isoMk_inv_right _ _ _

/-- On the colimit injection at `j < b`, the map of latching objects of
`Functor.latchingMapArrowIso` is `φ` at `j` followed by the colimit injection at `f j`. -/
@[reassoc (attr := simp)]
lemma ι_latchingMapArrowIso_hom_left (j : Set.Iio b) :
    colimit.ι (G.latchingDiagram b) j ≫ (latchingMapArrowIso f hb hf φ).hom.left =
      φ.hom.app j.val ≫
        colimit.ι (F.latchingDiagram b') ⟨f j, hb ▸ f.lt_iff_lt.2 j.property⟩ := by
  simp only [latchingMapArrowIso, Arrow.mk_left, Arrow.isoMk_hom_left,
    HasColimit.ι_isoOfEquivalence_hom, latchingDiagramIso_inv_app, Category.assoc]
  -- the `eqToHom` along `latchingDiagram_obj_iioOrderIso` is that of
  -- `colimit.eqToHom_comp_ι`, up to proof irrelevance
  exact congrArg (_ ≫ ·) (colimit.eqToHom_comp_ι _ (f.iioOrderIso_apply hb hf j))

/-- On the colimit injection at `f j`, for `j < b`, the inverse map of latching objects of
`Functor.latchingMapArrowIso` is `φ⁻¹` at `j` followed by the colimit injection at `j`. -/
@[reassoc (attr := simp)]
lemma ι_latchingMapArrowIso_inv_left (j : Set.Iio b) :
    colimit.ι (F.latchingDiagram b') ⟨f j, hb ▸ f.lt_iff_lt.2 j.property⟩ ≫
        (latchingMapArrowIso f hb hf φ).inv.left =
      φ.inv.app j.val ≫ colimit.ι (G.latchingDiagram b) j := by
  rw [← cancel_mono (latchingMapArrowIso f hb hf φ).hom.left]
  simp

end Embedding

section Comp

variable {D : Type*} [Category* D] (F : I ⥤ C) (G : C ⥤ D) (b : I)
  [HasColimit (F.latchingDiagram b)] [HasColimit ((F ⋙ G).latchingDiagram b)]
  [PreservesColimit (F.latchingDiagram b) G]

/-- If `G` preserves the colimit defining the latching object of `F` at `b`, the latching map of
`F ⋙ G` at `b` is isomorphic as an arrow to the image under `G` of the latching map of `F` at
`b`, by the identity of `G.obj (F.obj b)` on targets. -/
noncomputable def latchingMapCompArrowIso :
    Arrow.mk ((F ⋙ G).latchingMap b) ≅ Arrow.mk (G.map (F.latchingMap b)) :=
  Arrow.isoMk (preservesColimitIso G (F.latchingDiagram b)).symm (Iso.refl _)
    (colimit.hom_ext fun i ↦ by
      -- `(F ⋙ G).latchingDiagram b` is `F.latchingDiagram b ⋙ G` up to reassociation
      refine (ι_preservesColimitIso_inv_assoc G (F.latchingDiagram b) i _).trans ?_
      simp [← G.map_comp])

@[simp]
lemma latchingMapCompArrowIso_hom_left :
    (latchingMapCompArrowIso F G b).hom.left = (preservesColimitIso G (F.latchingDiagram b)).inv :=
  (rfl)

@[simp]
lemma latchingMapCompArrowIso_inv_left :
    (latchingMapCompArrowIso F G b).inv.left = (preservesColimitIso G (F.latchingDiagram b)).hom :=
  (rfl)

@[simp]
lemma latchingMapCompArrowIso_hom_right :
    (latchingMapCompArrowIso F G b).hom.right = 𝟙 _ :=
  (rfl)

@[simp]
lemma latchingMapCompArrowIso_inv_right :
    (latchingMapCompArrowIso F G b).inv.right = 𝟙 _ :=
  (rfl)

end Comp

end CategoryTheory.Functor

end
