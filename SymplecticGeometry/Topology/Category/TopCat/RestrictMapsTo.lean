/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Category.TopCat.Basic
public import SymplecticGeometry.Topology.Category.TopCat.Opens
public import SymplecticGeometry.Topology.ContinuousMap.Basic
import TauCeti.Topology.Category.TopCat.Fiber

/-!
# Restriction of morphisms of `TopCat` to subsets

A morphism `f : Y ⟶ X` of `TopCat` that maps a subset `B` of `Y` into a subset `A` of `X`
restricts to a morphism `TopCat.restrictMapsTo f h : TopCat.of B ⟶ TopCat.of A`, the
restriction `ContinuousMap.restrictMapsTo` of `f` (`TopCat.restrictMapsTo_def`).
Followed by the inclusion of `A`, it is the inclusion of `B` followed by `f`. The restriction of
the identity is the inclusion `ContinuousMap.inclusion`, restrictions compose along composites
of maps, and they commute with inclusions of subsets on both sides. The inclusion of a subset,
as a morphism of `TopCat`, is injective (`TopCat.injective_ofHom_subtypeVal`) and inducing
(`TopCat.isInducing_ofHom_subtypeVal`).

For a commutative square `p₁ ≫ i = j ≫ p` and an open `U` of the target of `i` and `p`, the map
`j` sends `p₁⁻¹ (i⁻¹ U)` into `p⁻¹ U` (`TopologicalSpace.Opens.mapsTo_map_obj_map_obj_of_comp_eq`,
Tau Ceti's `TopCat.Hom.mapsTo_preimage_of_comp_eq_comp` with the sets written as opens), and the
restrictions `TopologicalSpace.Opens.ofHomRestrictPreimage` over `U` of `p₁`, `i` and `p`, and the
restriction of `j`, form a commutative square
(`TopologicalSpace.Opens.ofHomRestrictPreimage_comp_ofHomRestrictPreimage_of_comp_eq`).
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
@[expose] def restrictMapsTo (f : Y ⟶ X) {A : Set X} {B : Set Y} (h : Set.MapsTo f B A) :
    TopCat.of ↥B ⟶ TopCat.of ↥A :=
  ofHom (f.hom.restrictMapsTo h)

/-- The restriction of `f` is `ContinuousMap.restrictMapsTo` of its underlying continuous map. -/
lemma restrictMapsTo_def (f : Y ⟶ X) {A : Set X} {B : Set Y} (h : Set.MapsTo f B A) :
    restrictMapsTo f h = ofHom (f.hom.restrictMapsTo h) :=
  (rfl)

/-- The restriction of a continuous map `f`, as a morphism of `TopCat`, is
`ContinuousMap.restrictMapsTo` of `f`. -/
lemma restrictMapsTo_ofHom {X' Y' : Type u} [TopologicalSpace X'] [TopologicalSpace Y']
    (f : C(Y', X')) {A : Set X'} {B : Set Y'} (h : Set.MapsTo f B A) :
    restrictMapsTo (ofHom f) h = ofHom (f.restrictMapsTo h) :=
  (rfl)

/-- The restriction of `f` sends a point of `B` to its image under `f`. -/
-- The map is read in `C(B, A)` rather than `C(↑(TopCat.of B), ↑(TopCat.of A))`: `simp`
-- reduces `(TopCat.of B).carrier` to `B` in goals but not in the keys of a lemma, so it finds
-- the lemma only in this form.
@[simp]
lemma coe_restrictMapsTo_apply (f : Y ⟶ X) {A : Set X} {B : Set Y} (h : Set.MapsTo f B A)
    (y : ↥B) :
    (DFunLike.coe (F := C(B, A)) (ConcreteCategory.hom (restrictMapsTo f h)) y : X) = f y :=
  (rfl)

/-- The restriction of `f`, followed by the inclusion of `A`, is the inclusion of `B` followed
by `f`. -/
@[reassoc (attr := simp)]
lemma restrictMapsTo_comp_ofHom_subtypeVal (f : Y ⟶ X) {A : Set X} {B : Set Y}
    (h : Set.MapsTo f B A) :
    restrictMapsTo f h ≫ ofHom (ContinuousMap.subtypeVal A) =
      ofHom (ContinuousMap.subtypeVal B) ≫ f :=
  (rfl)

/-- The restriction of the identity from `B` to `A ⊇ B` is the inclusion of `B` into `A`. -/
-- The hypothesis is the `Set.MapsTo` of the left-hand side, so that `simp` can fill it in; it is
-- `B ⊆ A` once `𝟙 X` is unfolded.
@[simp]
lemma restrictMapsTo_id {A B : Set X} (h : Set.MapsTo (𝟙 X) B A) :
    restrictMapsTo (𝟙 X) h = ofHom (ContinuousMap.inclusion h) :=
  (rfl)

/-- The restriction of a composite `f ≫ g` is the restriction of `f` followed by that of `g`. -/
lemma restrictMapsTo_comp {Z : TopCat.{u}} (f : Y ⟶ X) (g : X ⟶ Z) {A : Set Z}
    {B : Set X} {C : Set Y} (hB : Set.MapsTo g B A) (hC : Set.MapsTo f C B) :
    restrictMapsTo (f ≫ g) (hB.comp hC) = restrictMapsTo f hC ≫ restrictMapsTo g hB :=
  (rfl)

/-- The inclusion of `B'` into `B`, followed by the restriction of `f` from `B` to `A`, is the
restriction of `f` from `B'` to `A`. -/
@[reassoc (attr := simp)]
lemma ofHom_inclusion_comp_restrictMapsTo (f : Y ⟶ X) {A : Set X} {B B' : Set Y}
    (hB : B' ⊆ B) (h : Set.MapsTo f B A) :
    ofHom (ContinuousMap.inclusion hB) ≫ restrictMapsTo f h = restrictMapsTo f (h.mono_left hB) :=
  (rfl)

/-- The restriction of `f` from `B` to `A`, followed by the inclusion of `A` into `A'`, is the
restriction of `f` from `B` to `A'`. -/
@[reassoc (attr := simp)]
lemma restrictMapsTo_comp_ofHom_inclusion (f : Y ⟶ X) {A A' : Set X} {B : Set Y}
    (hA : A ⊆ A') (h : Set.MapsTo f B A) :
    restrictMapsTo f h ≫ ofHom (ContinuousMap.inclusion hA) = restrictMapsTo f (h.mono_right hA) :=
  (rfl)

end TopCat

namespace TopologicalSpace.Opens

/-- For a commutative square `p₁ ≫ i = j ≫ p` of continuous maps and an open `U` of `X`, the map `j`
sends `p₁⁻¹ (i⁻¹ U)` into `p⁻¹ U`. This is Tau Ceti's `TopCat.Hom.mapsTo_preimage_of_comp_eq_comp`
with the sets written as opens, the form in which `TopologicalSpace.Opens.ofHomRestrictPreimage`
takes them. -/
theorem mapsTo_map_obj_map_obj_of_comp_eq {Y₁ Y X₁ X : TopCat.{u}} {j : Y₁ ⟶ Y} {p : Y ⟶ X}
    {p₁ : Y₁ ⟶ X₁} {i : X₁ ⟶ X} (h : p₁ ≫ i = j ≫ p) (U : Opens X) :
    Set.MapsTo j ((Opens.map p₁).obj ((Opens.map i).obj U)) ((Opens.map p).obj U) :=
  j.mapsTo_preimage_of_comp_eq_comp h.symm (Set.mapsTo_preimage i U)

/-- For a commutative square `p₁ ≫ i = j ≫ p` of continuous maps and an open `U` of `X`, where
`j` maps `p₁⁻¹ (i⁻¹ U)` into `p⁻¹ U`, the restrictions `p₁⁻¹ (i⁻¹ U) ⟶ i⁻¹ U` of `p₁`,
`i⁻¹ U ⟶ U` of `i`, `p₁⁻¹ (i⁻¹ U) ⟶ p⁻¹ U` of `j` and `p⁻¹ U ⟶ U` of `p` form a commutative
square. -/
theorem ofHomRestrictPreimage_comp_ofHomRestrictPreimage_of_comp_eq {Y₁ Y X₁ X : TopCat.{u}}
    {j : Y₁ ⟶ Y} {p : Y ⟶ X} {p₁ : Y₁ ⟶ X₁} {i : X₁ ⟶ X} (h : p₁ ≫ i = j ≫ p) (U : Opens X)
    (hj : Set.MapsTo j ((Opens.map p₁).obj ((Opens.map i).obj U)) ((Opens.map p).obj U)) :
    ((Opens.map i).obj U).ofHomRestrictPreimage p₁ ≫ U.ofHomRestrictPreimage i =
      TopCat.restrictMapsTo j hj ≫ U.ofHomRestrictPreimage p := by
  ext y
  exact ConcreteCategory.congr_hom h y.val

end TopologicalSpace.Opens

end
