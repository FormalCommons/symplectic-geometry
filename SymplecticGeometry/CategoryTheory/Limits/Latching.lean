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
* `CategoryTheory.Functor.latchingMapArrowIso`: the latching map at a point depends only on the
  elements below it. For an order embedding `f : J ↪o I` with `f b = b'` whose range contains
  every element below `b'`, and a diagram `G` over `J` isomorphic to the restriction of `F`
  along `f`, the latching map of `G` at `b` is isomorphic as an arrow to that of `F` at `b'`.
  This covers the restriction of `F` to a subposet that contains everything below a point, and
  the transport of `F` along an order isomorphism. It goes through the order isomorphism
  `OrderEmbedding.iioOrderIso` between the elements below `b` and those below `b'`.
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

/-- An order embedding `f : J ↪o I` with `f b = b'`, whose range contains every element below
`b'`, restricts to an order isomorphism from the elements below `b` to the elements below
`b'`. -/
@[expose]
noncomputable def _root_.OrderEmbedding.iioOrderIso : Set.Iio b ≃o Set.Iio b' :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun j ↦ ⟨f j, hb ▸ f.lt_iff_lt.2 j.property⟩)
      fun _ _ ↦ f.le_iff_le)
    fun i ↦ by
      obtain ⟨j, hj⟩ := hf i i.property
      exact ⟨⟨j, f.lt_iff_lt.1 (hb ▸ hj ▸ i.property)⟩, Subtype.ext hj⟩

@[simp]
lemma _root_.OrderEmbedding.coe_iioOrderIso_apply (j : Set.Iio b) :
    (f.iioOrderIso hb hf j : I) = f j :=
  (rfl)

variable {F : I ⥤ C} {G : J ⥤ C} (φ : G ≅ f.monotone.functor ⋙ F)
  [HasColimit (G.latchingDiagram b)] [HasColimit (F.latchingDiagram b')]

/-- The latching map of a diagram at a point depends only on the elements below that point: for
an order embedding `f : J ↪o I` with `f b = b'`, whose range contains every element below `b'`,
and an isomorphism `φ` from `G : J ⥤ C` to the restriction of `F : I ⥤ C` along `f`, the
latching map of `G` at `b` is isomorphic as an arrow to the latching map of `F` at `b'`, by `φ`
at `b` on targets. -/
noncomputable def latchingMapArrowIso :
    Arrow.mk (G.latchingMap b) ≅ Arrow.mk (F.latchingMap b') :=
  Arrow.isoMk
    (HasColimit.isoOfEquivalence (f.iioOrderIso hb hf).equivalence
      (NatIso.ofComponents
        (fun j ↦
          { hom := φ.hom.app j.val
            inv := φ.inv.app j.val
            hom_inv_id := φ.hom_inv_id_app j.val
            inv_hom_id := φ.inv_hom_id_app j.val })
        fun {j₁ j₂} g ↦ φ.hom.naturality (homOfLE (leOfHom g) : j₁.val ⟶ j₂.val)).symm)
    (φ.app b ≪≫ eqToIso (congrArg F.obj hb)) (colimit.hom_ext fun j ↦ by
      subst hb
      simp
      -- the two maps differ only in the proofs of the inequalities, and the index of the
      -- colimit injection, which is `f.iioOrderIso rfl hf j`, whose value is `f j` by definition
      rfl)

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
      φ.hom.app j.val ≫ colimit.ι (F.latchingDiagram b') (f.iioOrderIso hb hf j) := by
  simp [latchingMapArrowIso]
  -- the image of `j` under the equivalence of `f.iioOrderIso hb hf` is `f.iioOrderIso hb hf j`
  -- by definition
  rfl

/-- On the colimit injection at `f j`, for `j < b`, the inverse map of latching objects of
`Functor.latchingMapArrowIso` is `φ⁻¹` at `j` followed by the colimit injection at `j`. -/
@[reassoc (attr := simp)]
lemma ι_latchingMapArrowIso_inv_left (j : Set.Iio b) :
    colimit.ι (F.latchingDiagram b') (f.iioOrderIso hb hf j) ≫
        (latchingMapArrowIso f hb hf φ).inv.left =
      φ.inv.app j.val ≫ colimit.ι (G.latchingDiagram b) j := by
  have h : (colimit.ι (F.latchingDiagram b') (f.iioOrderIso hb hf j) ≫
      (latchingMapArrowIso f hb hf φ).inv.left) ≫ (latchingMapArrowIso f hb hf φ).hom.left =
        colimit.ι (F.latchingDiagram b') (f.iioOrderIso hb hf j) := by
    rw [Category.assoc, Arrow.inv_hom_id_left]
    exact Category.comp_id _
  refine (cancel_mono (latchingMapArrowIso f hb hf φ).hom.left).1 (h.trans ?_)
  exact ((Category.assoc _ _ _).trans ((congrArg (φ.inv.app j.val ≫ ·)
    (ι_latchingMapArrowIso_hom_left f hb hf φ j)).trans (φ.inv_hom_id_app_assoc j.val _))).symm

end Embedding

end CategoryTheory.Functor

end
