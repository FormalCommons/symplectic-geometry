/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic
public import SymplecticGeometry.Topology.ContinuousMap.Basic

/-!
# Restriction of morphisms of `TopCat` to subsets

A morphism `f : Y ⟶ X` of `TopCat` that maps a subset `B` of `Y` into a subset `A` of `X`
restricts to a morphism `TopCat.restrictOfSubsetPreimage f h : TopCat.of B ⟶ TopCat.of A`, the
restriction `ContinuousMap.restrictMapsTo` of `f` (`TopCat.restrictOfSubsetPreimage_def`).
Followed by the inclusion of `A`, it is the inclusion of `B` followed by `f`. The restriction of
the identity is the inclusion `ContinuousMap.inclusion`, restrictions compose along composites
of maps, and they commute with inclusions of subsets on both sides. The inclusion of a subset,
as a morphism of `TopCat`, is injective (`TopCat.injective_ofHom_subtypeVal`) and inducing
(`TopCat.isInducing_ofHom_subtypeVal`).
-/

public section

open CategoryTheory

universe u

namespace TopCat

/-- The inclusion `A → Y` of a subset of a topological space, as a morphism of `TopCat`, is
injective. -/
lemma injective_ofHom_subtypeVal {Y : Type u} [TopologicalSpace Y] (A : Set Y) :
    Function.Injective (ofHom (ContinuousMap.subtypeVal A)) :=
  Subtype.val_injective

/-- The inclusion `A → Y` of a subset of a topological space, as a morphism of `TopCat`, is
inducing. -/
lemma isInducing_ofHom_subtypeVal {Y : Type u} [TopologicalSpace Y] (A : Set Y) :
    Topology.IsInducing (ofHom (ContinuousMap.subtypeVal A)) :=
  Topology.IsInducing.subtypeVal

variable {X Y : TopCat.{u}}

/-- The restriction of a morphism `f : Y ⟶ X` to a subset `B` of `Y` that `f` maps into a
subset `A` of `X`, as a morphism from `B` to `A`: the restriction
`ContinuousMap.restrictMapsTo` of `f`. -/
@[expose] def restrictOfSubsetPreimage (f : Y ⟶ X) {A : Set X} {B : Set Y}
    (h : B ⊆ f ⁻¹' A) : TopCat.of ↥B ⟶ TopCat.of ↥A :=
  ofHom (f.hom.restrictMapsTo (Set.mapsTo_iff_subset_preimage.2 h))

/-- The restriction of `f` is `ContinuousMap.restrictMapsTo` of its underlying continuous map. -/
lemma restrictOfSubsetPreimage_def (f : Y ⟶ X) {A : Set X} {B : Set Y} (h : B ⊆ f ⁻¹' A) :
    restrictOfSubsetPreimage f h =
      ofHom (f.hom.restrictMapsTo (Set.mapsTo_iff_subset_preimage.2 h)) :=
  (rfl)

/-- The restriction of a continuous map `f`, as a morphism of `TopCat`, is
`ContinuousMap.restrictMapsTo` of `f`. -/
lemma restrictOfSubsetPreimage_ofHom {X' Y' : Type u} [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(Y', X')) {A : Set X'} {B : Set Y'} (h : B ⊆ f ⁻¹' A) :
    restrictOfSubsetPreimage (ofHom f) h =
      ofHom (f.restrictMapsTo (Set.mapsTo_iff_subset_preimage.2 h)) :=
  (rfl)

/-- The restriction of `f` sends a point of `B` to its image under `f`. -/
-- The map is read in `C(B, A)` rather than `C(↑(TopCat.of B), ↑(TopCat.of A))`: `simp`
-- reduces `(TopCat.of B).carrier` to `B` in goals but not in the keys of a lemma, so it finds
-- the lemma only in this form.
@[simp]
lemma coe_restrictOfSubsetPreimage_apply (f : Y ⟶ X) {A : Set X} {B : Set Y}
    (h : B ⊆ f ⁻¹' A) (y : ↥B) :
    (DFunLike.coe (F := C(B, A)) (ConcreteCategory.hom (restrictOfSubsetPreimage f h)) y : X) =
      f y :=
  (rfl)

/-- The restriction of `f`, followed by the inclusion of `A`, is the inclusion of `B` followed
by `f`. -/
@[reassoc (attr := simp)]
lemma restrictOfSubsetPreimage_comp_ofHom_subtypeVal (f : Y ⟶ X) {A : Set X} {B : Set Y}
    (h : B ⊆ f ⁻¹' A) :
    restrictOfSubsetPreimage f h ≫ ofHom (ContinuousMap.subtypeVal A) =
      ofHom (ContinuousMap.subtypeVal B) ≫ f :=
  (rfl)

/-- The restriction of the identity from `B` to `A ⊇ B` is the inclusion of `B` into `A`. -/
@[simp]
lemma restrictOfSubsetPreimage_id {A B : Set X} (h : B ⊆ A) :
    restrictOfSubsetPreimage (𝟙 X) (A := A) (B := B) h = ofHom (ContinuousMap.inclusion h) :=
  (rfl)

/-- The restriction of a composite `f ≫ g` is the restriction of `f` followed by that of `g`. -/
lemma restrictOfSubsetPreimage_comp {Z : TopCat.{u}} (f : Y ⟶ X) (g : X ⟶ Z) {A : Set Z}
    {B : Set X} {C : Set Y} (hB : B ⊆ g ⁻¹' A) (hC : C ⊆ f ⁻¹' B) :
    restrictOfSubsetPreimage (f ≫ g) (hC.trans (Set.preimage_mono hB)) =
      restrictOfSubsetPreimage f hC ≫ restrictOfSubsetPreimage g hB :=
  (rfl)

/-- The inclusion of `B'` into `B`, followed by the restriction of `f` from `B` to `A`, is the
restriction of `f` from `B'` to `A`. -/
@[reassoc (attr := simp)]
lemma ofHom_inclusion_comp_restrictOfSubsetPreimage (f : Y ⟶ X) {A : Set X} {B B' : Set Y}
    (hB : B' ⊆ B) (h : B ⊆ f ⁻¹' A) :
    ofHom (ContinuousMap.inclusion hB) ≫ restrictOfSubsetPreimage f h =
      restrictOfSubsetPreimage f (hB.trans h) :=
  (rfl)

/-- The restriction of `f` from `B` to `A`, followed by the inclusion of `A` into `A'`, is the
restriction of `f` from `B` to `A'`. -/
@[reassoc (attr := simp)]
lemma restrictOfSubsetPreimage_comp_ofHom_inclusion (f : Y ⟶ X) {A A' : Set X} {B : Set Y}
    (hA : A ⊆ A') (h : B ⊆ f ⁻¹' A) :
    restrictOfSubsetPreimage f h ≫ ofHom (ContinuousMap.inclusion hA) =
      restrictOfSubsetPreimage f (h.trans (Set.preimage_mono hA)) :=
  (rfl)

end TopCat

end
