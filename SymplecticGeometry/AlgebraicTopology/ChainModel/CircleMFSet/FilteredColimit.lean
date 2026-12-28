/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Collared
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.FilteredColimit
public import TauCeti.CategoryTheory.Functor.OfSequence

/-!
# Filtered colimits of circle MF-sets over a fixed space

For a filtered diagram `F : J ⥤ CircleMFSet` and continuous equivariant maps from the spaces of
its terms to a space `E`, compatible with the maps of spaces of the diagram
(`SymplecticGeometry.CircleMFSet.SpaceCocone F E`), the circle MF-set
`SymplecticGeometry.CircleMFSet.filteredColimit F c hE` has space `E` and, as bases, the filtered
colimit `SymplecticGeometry.MFSet.filteredColimit` of the bases of the diagram. Its map at a class
of indices is the map of the chosen representative, followed by the map to `E`.

The circle cell of an index of a term, composed with the map to `E`
(`SymplecticGeometry.CircleCell.postcomp`), is a circle cell into `E`. A morphism `f : j ⟶ k` of
the index category gives a morphism of these circle cells, with the shift of `F.map f`
(`SymplecticGeometry.CircleMFSet.SpaceCocone.cellHom`, built from
`SymplecticGeometry.CircleMFSet.Hom.cellHom` and `SymplecticGeometry.CircleCell.Hom.postcomp`).
Along a cospan that identifies two indices, one of these followed by the inverse of the other
(`SymplecticGeometry.CircleMFSet.SpaceCocone.cospanHom`) has as isomorphism of bases the
comparison isomorphism `SymplecticGeometry.MFSet.cellComparison` of the cells, and so the
comparison isomorphisms of cells of the filtered colimit of the bases are the isomorphisms of bases
of morphisms of circle cells into `E` (`SymplecticGeometry.CircleMFSet.toColimitHom`). In a
filtered diagram, `SymplecticGeometry.CircleMFSet.SpaceCocone.cospanHom` does not depend on the
cospan (`SymplecticGeometry.CircleMFSet.SpaceCocone.cospanHom_eq_cospanHom`), so the shifts of
`SymplecticGeometry.CircleMFSet.toColimitHom` can be computed along any cospan
(`SymplecticGeometry.CircleMFSet.toColimitHom_shift_apply`); the proof refines two cospans to a
common one by `CategoryTheory.IsFiltered.bowtie`, as that of
`SymplecticGeometry.MFSet.cellMap_comp_inv_cellMap_eq` does. The face shift of a class is the
face shift of its representative plus the shift of `SymplecticGeometry.CircleMFSet.toColimitHom`
at the face index (`SymplecticGeometry.CircleMFSet.filteredColimit_faceShift`). Only the maps to
`E` and the shifts are new here: the indices, cells and face identifications are those of
`SymplecticGeometry.MFSet.filteredColimit`. That the orbit projection of `E` is a principal bundle
is a hypothesis `hE`, in the form of the field `exists_principalBundle` of a circle MF-set.

The morphisms `SymplecticGeometry.CircleMFSet.filteredColimitι` from the terms have the given
maps to `E` as maps of spaces and `SymplecticGeometry.MFSet.filteredColimitι` as morphisms of
bases; they commute with the morphisms of the diagram, are injective on indices when the morphisms
of the diagram are (`SymplecticGeometry.CircleMFSet.filteredColimitι_map_injective`), and a
morphism from a circle MF-set with finitely many indices into the colimit factors through one of
them, given a lift of its map of spaces through an injective map to `E`
(`SymplecticGeometry.CircleMFSet.exists_comp_filteredColimitι_eq`). Collared bases pass to the
colimit (`SymplecticGeometry.CircleMFSet.hasCollaredCells_filteredColimit_base`).

For a sequence `f n : Y n ⟶ Y (n + 1)`, the diagram is `CategoryTheory.Functor.ofSequence f`;
`SymplecticGeometry.CircleMFSet.SpaceCocone.ofSequence` builds its cocone of spaces from maps
`p n` with `p (n + 1) ∘ f n = p n`, and `SymplecticGeometry.CircleMFSet.ofSequenceι` are the
morphisms from the terms, with `SymplecticGeometry.CircleMFSet.comp_ofSequenceι_succ`,
`SymplecticGeometry.CircleMFSet.ofSequenceι_map_injective` and
`SymplecticGeometry.CircleMFSet.exists_comp_ofSequenceι_eq`, the analogues of the statements of the
same names for MF-sets. The proof of `SymplecticGeometry.CircleMFSet.SpaceCocone.ofSequence`
follows that of `SymplecticGeometry.MFSet.ofSequence_map_injective`, with Tau Ceti's
`CategoryTheory.Functor.ofSequence_map_homOfLE_le_succ` for the inductive step.

Pardon builds saturated circle MF-sets as such colimits [Pardon2016, §8.7].

## Main definitions

* `SymplecticGeometry.CircleMFSet.SpaceCocone`: compatible equivariant maps from the spaces of a
  diagram of circle MF-sets to a space.
* `SymplecticGeometry.CircleMFSet.SpaceCocone.cellHom`,
  `SymplecticGeometry.CircleMFSet.SpaceCocone.cospanHom`,
  `SymplecticGeometry.CircleMFSet.SpaceCocone.cellComparisonHom`,
  `SymplecticGeometry.CircleMFSet.toColimitHom`: the morphisms of circle cells into `E` whose
  isomorphisms of bases are those of the diagram of bases and of its filtered colimit.
* `SymplecticGeometry.CircleMFSet.filteredColimit`,
  `SymplecticGeometry.CircleMFSet.filteredColimitι`: the colimit over `E` of a filtered diagram,
  and the morphisms into it.
* `SymplecticGeometry.CircleMFSet.ofSequenceι`: the morphisms from the terms of a sequence to its
  colimit.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory Bundle MulAction TauCeti

namespace SymplecticGeometry

open OrderedTriangulation

namespace CircleMFSet

universe u v

variable {J : Type} [Category.{u} J] (F : J ⥤ CircleMFSet.{v})
  (E : Type v) [TopologicalSpace E] [MulAction Circle E]

/-- A **cocone of spaces** under a diagram `F` of circle MF-sets with point `E`: continuous
equivariant maps `app j` from the spaces of the terms of `F` to `E`, such that
`app k ∘ (F.map f).spaceMap = app j` for every `f : j ⟶ k`. -/
structure SpaceCocone where
  /-- The map from the space of each term to `E`. -/
  app (j : J) : C((F.obj j).space, E)
  /-- The maps are equivariant. -/
  app_smul (j : J) (g : Circle) (x : (F.obj j).space) : app j (g • x) = g • app j x
  /-- The maps commute with the maps of spaces of the diagram. -/
  app_spaceMap {j k : J} (f : j ⟶ k) (x : (F.obj j).space) :
    app k (Hom.spaceMap (F.map f) x) = app j x

variable {F E} (c : SpaceCocone F E)

namespace SpaceCocone

/-- The map to `E` from a term of the diagram is the map from a later term, after the map of
spaces of the morphism of the diagram. -/
theorem app_comp_spaceMap {j k : J} (f : j ⟶ k) :
    (c.app k).comp (Hom.spaceMap (F.map f)) = c.app j :=
  ContinuousMap.ext (c.app_spaceMap f)

/-- Along a morphism `f : j ⟶ k` of the index category, the morphism of circle cells into `E`
from the circle cell of `i` to that of its image under `F.map f`, both composed with the maps to
`E`: the morphism of circle cells `Hom.cellHom (F.map f) i`, composed with `c.app k`. Its
isomorphism of bases is that of `F.map f` at `i` (`SpaceCocone.cellHom_baseIso`) and its shift is
that of `F.map f` at `i` (`SpaceCocone.cellHom_shift_apply`). -/
def cellHom {j k : J} (f : j ⟶ k) (i : (F.obj j).base.ι) :
    ((F.obj j).circleCell i).postcomp (c.app j) ⟶
      ((F.obj k).circleCell ((Hom.base (F.map f)).map i)).postcomp (c.app k) :=
  eqToHom (by rw [← c.app_comp_spaceMap f, CircleCell.postcomp_postcomp]) ≫
    CircleCell.Hom.postcomp (Hom.cellHom (F.map f) i) (c.app_smul k)

@[simp]
theorem cellHom_baseIso {j k : J} (f : j ⟶ k) (i : (F.obj j).base.ι) :
    CircleCell.Hom.baseIso (c.cellHom f i) = (Hom.base (F.map f)).iso i := by
  rw [cellHom, CircleCell.comp_baseIso, CircleCell.eqToHom_baseIso,
    CircleCell.Hom.postcomp_baseIso, Hom.cellHom_baseIso]
  -- The two circle cells have the same base by definition, which `rw` does not see through.
  erw [eqToHom_refl, Category.id_comp]

@[simp]
theorem cellHom_shift_apply {j k : J} (f : j ⟶ k) (i : (F.obj j).base.ι)
    (n : (F.obj j).base.cell i) :
    CircleCell.Hom.shift (c.cellHom f i) n = Hom.shift (F.map f) i n := by
  rw [cellHom, CircleCell.comp_shift_apply, CircleCell.eqToHom_shift_apply, zero_add,
    CircleCell.Hom.postcomp_shift, Hom.cellHom_shift, CircleCell.eqToHom_baseIso]
  -- The two circle cells have the same base by definition, which `rw` does not see through.
  erw [eqToHom_refl, CategoryTheory.id_apply]

/-- Along a cospan `f : j ⟶ k`, `g : j' ⟶ k` of the index category that sends indices `i` and
`i'` to the same index, the morphism of circle cells into `E` from the circle cell of `i` to that
of `i'`: `SpaceCocone.cellHom` along `f`, followed by the inverse of `SpaceCocone.cellHom` along
`g`. -/
def cospanHom {j j' k : J} (f : j ⟶ k) (g : j' ⟶ k) {i : (F.obj j).base.ι}
    {i' : (F.obj j').base.ι}
    (h : ((F ⋙ baseFunctor).map f).map i = ((F ⋙ baseFunctor).map g).map i') :
    ((F.obj j).circleCell i).postcomp (c.app j) ⟶ ((F.obj j').circleCell i').postcomp (c.app j') :=
  c.cellHom f i ≫ eqToHom (congrArg (fun x => ((F.obj k).circleCell x).postcomp (c.app k)) h) ≫
    inv (c.cellHom g i')

/-- The isomorphism of bases of `SpaceCocone.cospanHom` is the isomorphism of cells along `f`
followed by the inverse of the one along `g`. -/
theorem cospanHom_baseIso {j j' k : J} (f : j ⟶ k) (g : j' ⟶ k) {i : (F.obj j).base.ι}
    {i' : (F.obj j').base.ι}
    (h : ((F ⋙ baseFunctor).map f).map i = ((F ⋙ baseFunctor).map g).map i') :
    CircleCell.Hom.baseIso (c.cospanHom f g h) =
      MFSet.cellMap (F ⋙ baseFunctor) f rfl ≫ inv (MFSet.cellMap (F ⋙ baseFunctor) g h.symm) := by
  rw [cospanHom, CircleCell.comp_baseIso, CircleCell.comp_baseIso, CircleCell.inv_baseIso,
    cellHom_baseIso, cellHom_baseIso, CircleCell.eqToHom_baseIso, MFSet.cellMap_rfl,
    MFSet.cellMap_def, IsIso.inv_comp, inv_eqToHom]
  -- The morphisms of bases of `F ⋙ baseFunctor` are those of `F` (`baseFunctor_map`), and the two
  -- `eqToHom` are between the same cells, both by definition.
  rfl

/-- The shift of `SpaceCocone.cospanHom` at a point is the shift of `F.map f` there, minus the
shift of `F.map g` at its image. -/
theorem cospanHom_shift_apply {j j' k : J} (f : j ⟶ k) (g : j' ⟶ k) {i : (F.obj j).base.ι}
    {i' : (F.obj j').base.ι}
    (h : ((F ⋙ baseFunctor).map f).map i = ((F ⋙ baseFunctor).map g).map i')
    (n : (F.obj j).base.cell i) :
    CircleCell.Hom.shift (c.cospanHom f g h) n = Hom.shift (F.map f) i n -
      Hom.shift (F.map g) i' (CircleCell.Hom.baseIso (c.cospanHom f g h) n) := by
  rw [cospanHom, CircleCell.comp_shift_apply, CircleCell.comp_shift_apply,
    CircleCell.eqToHom_shift_apply, CircleCell.inv_shift_apply, cellHom_shift_apply,
    cellHom_shift_apply, zero_add, sub_eq_add_neg, CircleCell.comp_baseIso,
    CircleCell.comp_baseIso, CircleCell.inv_baseIso, CategoryTheory.comp_apply,
    CategoryTheory.comp_apply]

/-- The comparison morphism of circle cells into `E` of two indices of terms of the diagram with
the same class: `SpaceCocone.cospanHom` along the cospan that
`SymplecticGeometry.MFSet.cellComparison` chooses. In a filtered diagram, its isomorphism of bases
is that comparison isomorphism of cells (`SpaceCocone.cellComparisonHom_baseIso`), and it does not
depend on the chosen cospan (`SpaceCocone.cellComparisonHom_eq`). -/
def cellComparisonHom {j j' : J} {i : (F.obj j).base.ι} {i' : (F.obj j').base.ι}
    (h : ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k),
      ((F ⋙ baseFunctor).map f).map i = ((F ⋙ baseFunctor).map g).map i') :
    ((F.obj j).circleCell i).postcomp (c.app j) ⟶ ((F.obj j').circleCell i').postcomp (c.app j') :=
  c.cospanHom h.choose_spec.choose h.choose_spec.choose_spec.choose
    h.choose_spec.choose_spec.choose_spec

/-- The definition of `SpaceCocone.cellComparisonHom`. -/
theorem cellComparisonHom_def {j j' : J} {i : (F.obj j).base.ι} {i' : (F.obj j').base.ι}
    (h : ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k),
      ((F ⋙ baseFunctor).map f).map i = ((F ⋙ baseFunctor).map g).map i') :
    c.cellComparisonHom h = c.cospanHom h.choose_spec.choose h.choose_spec.choose_spec.choose
      h.choose_spec.choose_spec.choose_spec :=
  (rfl)

/-- `SpaceCocone.cospanHom` along equal cospans agree. -/
theorem cospanHom_congr {j j' k : J} {f f' : j ⟶ k} {g g' : j' ⟶ k} (hf : f = f') (hg : g = g')
    {i : (F.obj j).base.ι} {i' : (F.obj j').base.ι}
    (h : ((F ⋙ baseFunctor).map f).map i = ((F ⋙ baseFunctor).map g).map i')
    (h' : ((F ⋙ baseFunctor).map f').map i = ((F ⋙ baseFunctor).map g').map i') :
    c.cospanHom f g h = c.cospanHom f' g' h' := by
  subst hf hg
  rfl

/-- Composing both legs of the cospan with a morphism `a : k ⟶ l` of the index category does not
change `SpaceCocone.cospanHom`. -/
theorem cospanHom_comp {j j' k l : J} (f : j ⟶ k) (g : j' ⟶ k) (a : k ⟶ l)
    {i : (F.obj j).base.ι} {i' : (F.obj j').base.ι}
    (h : ((F ⋙ baseFunctor).map f).map i = ((F ⋙ baseFunctor).map g).map i') :
    c.cospanHom f g h = c.cospanHom (f ≫ a) (g ≫ a)
      (by rw [Functor.map_comp, Functor.map_comp, MFSet.comp_map, MFSet.comp_map, h]) := by
  have hb : CircleCell.Hom.baseIso (c.cospanHom f g h) =
      CircleCell.Hom.baseIso (c.cospanHom (f ≫ a) (g ≫ a)
        (by rw [Functor.map_comp, Functor.map_comp, MFSet.comp_map, MFSet.comp_map, h])) := by
    rw [cospanHom_baseIso, cospanHom_baseIso]
    have e : ∀ {A B C D : PLCell} (x : A ⟶ C) (y : B ⟶ C) (z : C ⟶ D),
        x ≫ inv y = (x ≫ z) ≫ inv (y ≫ z) := fun x y z => by simp
    rw [e _ _ (MFSet.cellMap (F ⋙ baseFunctor) a
      (by rw [Functor.map_comp, MFSet.comp_map] : _ = ((F ⋙ baseFunctor).map (f ≫ a)).map i))]
    simp only [MFSet.cellMap_comp]
  refine CircleCell.hom_ext hb (funext fun n => ?_)
  rw [cospanHom_shift_apply, cospanHom_shift_apply, ← hb, F.map_comp, F.map_comp,
    comp_shift_apply, comp_shift_apply]
  -- The two shifts of `F.map a` are taken at the same point of the cell of the common index.
  have key : ∀ (x x' : (F.obj k).base.ι) (hx : x = x') (p : (F.obj k).base.cell x)
      (p' : (F.obj k).base.cell x'),
      eqToHom (congrArg (F.obj k).base.cell hx) p = p' →
        Hom.shift (F.map a) x p = Hom.shift (F.map a) x' p' := by
    rintro x _ rfl p _ rfl
    rw [eqToHom_refl, CategoryTheory.id_apply]
  rw [key ((Hom.base (F.map f)).map i) ((Hom.base (F.map g)).map i') h _ _ ?_]
  · abel
  · -- The isomorphism of cells of `F.map g` at `i'`, after the inverse of the one along `g`, is
    -- the identification of the cells of the two equal indices.
    have hg : inv (MFSet.cellMap (F ⋙ baseFunctor) g h.symm) ≫ ((F ⋙ baseFunctor).map g).iso i' =
        eqToHom (congrArg (F.obj k).base.cell h) := by
      rw [MFSet.cellMap_def, IsIso.inv_comp, inv_eqToHom, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]
    have hn := ConcreteCategory.congr_hom hg ((Hom.base (F.map f)).iso i n)
    rw [CategoryTheory.comp_apply] at hn
    rw [cospanHom_baseIso, CategoryTheory.comp_apply, MFSet.cellMap_rfl]
    -- The morphisms of bases of `F ⋙ baseFunctor` are those of `F` (`baseFunctor_map`).
    exact hn.symm

variable [IsFiltered J]

/-- In a filtered diagram, the isomorphism of bases of `SpaceCocone.cospanHom` is the comparison
isomorphism of cells `SymplecticGeometry.MFSet.cellComparison`. -/
theorem cospanHom_baseIso_eq_cellComparison {j j' k : J} (f : j ⟶ k) (g : j' ⟶ k)
    {i : (F.obj j).base.ι} {i' : (F.obj j').base.ι}
    (h : ((F ⋙ baseFunctor).map f).map i = ((F ⋙ baseFunctor).map g).map i') :
    CircleCell.Hom.baseIso (c.cospanHom f g h) =
      MFSet.cellComparison (F ⋙ baseFunctor) ⟨k, f, g, h⟩ := by
  rw [cospanHom_baseIso, MFSet.cellComparison_eq _ _ f g rfl h.symm]

@[simp]
theorem cellComparisonHom_baseIso {j j' : J} {i : (F.obj j).base.ι} {i' : (F.obj j').base.ι}
    (h : ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k),
      ((F ⋙ baseFunctor).map f).map i = ((F ⋙ baseFunctor).map g).map i') :
    CircleCell.Hom.baseIso (c.cellComparisonHom h) = MFSet.cellComparison (F ⋙ baseFunctor) h :=
  c.cospanHom_baseIso_eq_cellComparison _ _ _

/-- In a filtered diagram, `SpaceCocone.cospanHom` does not depend on the cospan along which it is
taken. -/
theorem cospanHom_eq_cospanHom {j j' k k' : J} (f : j ⟶ k) (g : j' ⟶ k) (f' : j ⟶ k')
    (g' : j' ⟶ k') {i : (F.obj j).base.ι} {i' : (F.obj j').base.ι}
    (h : ((F ⋙ baseFunctor).map f).map i = ((F ⋙ baseFunctor).map g).map i')
    (h' : ((F ⋙ baseFunctor).map f').map i = ((F ⋙ baseFunctor).map g').map i') :
    c.cospanHom f g h = c.cospanHom f' g' h' := by
  obtain ⟨s, α, β, hα, hβ⟩ := IsFiltered.bowtie f f' g g'
  rw [c.cospanHom_comp f g α, c.cospanHom_comp f' g' β]
  exact c.cospanHom_congr hα hβ _ _

/-- In a filtered diagram, `SpaceCocone.cellComparisonHom` is `SpaceCocone.cospanHom` along any
cospan of the index category that sends the two indices to a common index. -/
theorem cellComparisonHom_eq {j j' k : J} {i : (F.obj j).base.ι} {i' : (F.obj j').base.ι}
    (h : ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k),
      ((F ⋙ baseFunctor).map f).map i = ((F ⋙ baseFunctor).map g).map i')
    (f : j ⟶ k) (g : j' ⟶ k)
    (hfg : ((F ⋙ baseFunctor).map f).map i = ((F ⋙ baseFunctor).map g).map i') :
    c.cellComparisonHom h = c.cospanHom f g hfg :=
  c.cospanHom_eq_cospanHom _ _ _ _ _ _

end SpaceCocone

variable [IsFiltered J]

/-- The morphism of circle cells into `E` from the circle cell of an index `i` of `F.obj j` to
the circle cell of the chosen representative of its class `x` in the colimit of the indices of
the bases: `SpaceCocone.cellComparisonHom` of `i` and the representative. Its isomorphism of
bases is `SymplecticGeometry.MFSet.toColimitCell`
(`SymplecticGeometry.CircleMFSet.toColimitHom_baseIso`). -/
def toColimitHom {j : J} (i : (F.obj j).base.ι)
    {x : ((F ⋙ baseFunctor) ⋙ MFSet.indexFunctor).ColimitType}
    (h : ((F ⋙ baseFunctor) ⋙ MFSet.indexFunctor).ιColimitType j i = x) :
    ((F.obj j).circleCell i).postcomp (c.app j) ⟶
      ((F.obj (MFSet.colimitRep (F ⋙ baseFunctor) x).1).circleCell
        (MFSet.colimitRep (F ⋙ baseFunctor) x).2).postcomp
        (c.app (MFSet.colimitRep (F ⋙ baseFunctor) x).1) :=
  c.cellComparisonHom ((Functor.ιColimitType_eq_iff_of_isFiltered _ _ _).1
    (h.trans (MFSet.ιColimitType_colimitRep _ x).symm))

/-- The definition of `SymplecticGeometry.CircleMFSet.toColimitHom`. -/
theorem toColimitHom_def {j : J} (i : (F.obj j).base.ι)
    {x : ((F ⋙ baseFunctor) ⋙ MFSet.indexFunctor).ColimitType}
    (h : ((F ⋙ baseFunctor) ⋙ MFSet.indexFunctor).ιColimitType j i = x) :
    toColimitHom c i h = c.cellComparisonHom ((Functor.ιColimitType_eq_iff_of_isFiltered _ _ _).1
      (h.trans (MFSet.ιColimitType_colimitRep _ x).symm)) :=
  (rfl)

@[simp]
theorem toColimitHom_baseIso {j : J} (i : (F.obj j).base.ι)
    {x : ((F ⋙ baseFunctor) ⋙ MFSet.indexFunctor).ColimitType}
    (h : ((F ⋙ baseFunctor) ⋙ MFSet.indexFunctor).ιColimitType j i = x) :
    CircleCell.Hom.baseIso (toColimitHom c i h) = MFSet.toColimitCell (F ⋙ baseFunctor) i h := by
  rw [toColimitHom_def, SpaceCocone.cellComparisonHom_baseIso, MFSet.toColimitCell_def]

/-- `SymplecticGeometry.CircleMFSet.toColimitHom` is `SpaceCocone.cospanHom` along any cospan of
the index category that sends `i` and the chosen representative of its class to a common index. -/
theorem toColimitHom_eq {j k : J} (i : (F.obj j).base.ι)
    {x : ((F ⋙ baseFunctor) ⋙ MFSet.indexFunctor).ColimitType}
    (h : ((F ⋙ baseFunctor) ⋙ MFSet.indexFunctor).ιColimitType j i = x)
    (f : j ⟶ k) (g : (MFSet.colimitRep (F ⋙ baseFunctor) x).1 ⟶ k)
    (hfg : ((F ⋙ baseFunctor).map f).map i =
      ((F ⋙ baseFunctor).map g).map (MFSet.colimitRep (F ⋙ baseFunctor) x).2) :
    toColimitHom c i h = c.cospanHom f g hfg :=
  c.cellComparisonHom_eq _ f g hfg

/-- The shift of `SymplecticGeometry.CircleMFSet.toColimitHom` at a point, computed along any
cospan `(f, g)` of the index category that sends `i` and the chosen representative of its class
to a common index: the shift of `F.map f` there, minus the shift of `F.map g` at its image under
`SymplecticGeometry.MFSet.toColimitCell`. -/
theorem toColimitHom_shift_apply {j k : J} (i : (F.obj j).base.ι)
    {x : ((F ⋙ baseFunctor) ⋙ MFSet.indexFunctor).ColimitType}
    (h : ((F ⋙ baseFunctor) ⋙ MFSet.indexFunctor).ιColimitType j i = x)
    (f : j ⟶ k) (g : (MFSet.colimitRep (F ⋙ baseFunctor) x).1 ⟶ k)
    (hfg : ((F ⋙ baseFunctor).map f).map i =
      ((F ⋙ baseFunctor).map g).map (MFSet.colimitRep (F ⋙ baseFunctor) x).2)
    (n : (F.obj j).base.cell i) :
    CircleCell.Hom.shift (toColimitHom c i h) n = Hom.shift (F.map f) i n -
      Hom.shift (F.map g) (MFSet.colimitRep (F ⋙ baseFunctor) x).2
        (MFSet.toColimitCell (F ⋙ baseFunctor) i h n) := by
  rw [toColimitHom_eq c i h f g hfg, c.cospanHom_shift_apply, ← toColimitHom_eq c i h f g hfg,
    toColimitHom_baseIso]

variable [ContinuousSMul Circle E]
  (hE : ∃ A : MapFiber.Atlas Circle (Quotient.mk (orbitRel Circle E)),
    letI := A.fiberBundle
    PrincipalBundle Circle (OrbitFiber Circle E))

variable (F) in
/-- The **filtered colimit over `E`** of a filtered diagram `F` of circle MF-sets, along a cocone
of spaces `c` with point `E`: the circle MF-set with space `E` whose bases are the filtered
colimit `SymplecticGeometry.MFSet.filteredColimit` of the bases of `F`, whose map at a class of
indices is the map of its chosen representative followed by the map to `E`, and whose face shift
at a class is the face shift of its representative plus the shift of
`SymplecticGeometry.CircleMFSet.toColimitHom` at the face index. -/
@[expose, implicit_reducible]
def filteredColimit : CircleMFSet.{v} where
  base := MFSet.filteredColimit (F ⋙ baseFunctor)
  space := E
  exists_principalBundle := hE
  map x := (c.app _).comp ((F.obj _).map (MFSet.colimitRep (F ⋙ baseFunctor) x).2)
  faceShift x s y := (F.obj _).faceShift (MFSet.colimitRep (F ⋙ baseFunctor) x).2 s y +
    CircleCell.Hom.shift (toColimitHom c _ rfl) ((F.obj _).base.faceIso _ s y)
  isPLMap_faceShift x s := isPLMap_addCircle_add.comp (((F.obj _).isPLMap_faceShift _ s).prodMk
    ((CircleCell.Hom.isPLMap_shift (toColimitHom c _ rfl)).comp (PLCell.Iso.isPLMap _)))
  smul_map_faceIso x s y := by
    rw [AddCircle.toCircle_add, mul_smul]
    have h := CircleCell.Hom.smul_map_baseIso (toColimitHom c _ rfl)
      ((F.obj _).base.faceIso (MFSet.colimitRep (F ⋙ baseFunctor) x).2 s y)
    rw [toColimitHom_baseIso, CircleCell.postcomp_map_apply, circleCell_map] at h
    -- The face identification of the filtered colimit of the bases is that of the representative
    -- followed by `toColimitCell`, by `MFSet.filteredColimit_faceIso`.
    rw [MFSet.filteredColimit_faceIso, CategoryTheory.comp_apply]
    -- `h` is stated for the circle cell of the representative of the class of the face index of
    -- the representative of `x`, which is the face index of `x` in the filtered colimit of the
    -- bases by definition (`MFSet.filteredColimit_faceIdx`).
    erw [h]
    rw [CircleCell.postcomp_map_apply, circleCell_map, ← c.app_smul, (F.obj _).smul_map_faceIso]
    -- The map of `x` is that of its representative followed by `c.app`, by definition.
    rfl


@[simp]
theorem filteredColimit_base :
    (filteredColimit F c hE).base = MFSet.filteredColimit (F ⋙ baseFunctor) :=
  (rfl)

@[simp]
theorem filteredColimit_space : (filteredColimit F c hE).space = E :=
  (rfl)

/-- The map of the filtered colimit at a class of indices is the map of its chosen
representative, followed by the map to `E`. -/
theorem filteredColimit_map_apply (x : (filteredColimit F c hE).base.ι)
    (n : (filteredColimit F c hE).base.cell x) :
    (filteredColimit F c hE).map x n =
      c.app _ ((F.obj _).map (MFSet.colimitRep (F ⋙ baseFunctor) x).2 n) :=
  (rfl)

/-- The face shift of the filtered colimit at a class of indices is the face shift of its chosen
representative plus the shift of `SymplecticGeometry.CircleMFSet.toColimitHom` at the face index
of the representative. -/
theorem filteredColimit_faceShift (x : (filteredColimit F c hE).base.ι)
    (s : ((F.obj (MFSet.colimitRep (F ⋙ baseFunctor) x).1).base.cell
      (MFSet.colimitRep (F ⋙ baseFunctor) x).2).Idx)
    (y : ((F.obj (MFSet.colimitRep (F ⋙ baseFunctor) x).1).base.cell
      (MFSet.colimitRep (F ⋙ baseFunctor) x).2).face s) :
    (filteredColimit F c hE).faceShift x s y =
      (F.obj _).faceShift (MFSet.colimitRep (F ⋙ baseFunctor) x).2 s y +
        CircleCell.Hom.shift (toColimitHom c _ rfl) ((F.obj _).base.faceIso _ s y) :=
  (rfl)

/-- Collared bases pass to the filtered colimit over `E`. -/
theorem hasCollaredCells_filteredColimit_base (hF : ∀ j, (F.obj j).base.HasCollaredCells) :
    (filteredColimit F c hE).base.HasCollaredCells :=
  MFSet.hasCollaredCells_filteredColimit hF

variable (F) in
/-- The morphism from the term `F.obj j` to the filtered colimit over `E`: the map of spaces is
the map of the cocone of spaces, the morphism of bases is
`SymplecticGeometry.MFSet.filteredColimitι`, and the shift at an index is that of
`SymplecticGeometry.CircleMFSet.toColimitHom`. -/
@[expose]
def filteredColimitι (j : J) : F.obj j ⟶ filteredColimit F c hE where
  spaceMap := c.app j
  spaceMap_smul := c.app_smul j
  base := MFSet.filteredColimitι (F ⋙ baseFunctor) j
  shift i := CircleCell.Hom.shift (toColimitHom c i rfl)
  isPLMap_shift i := CircleCell.Hom.isPLMap_shift (toColimitHom c i rfl)
  smul_map i n := by
    have h := CircleCell.Hom.smul_map_baseIso (toColimitHom c i rfl) n
    rw [toColimitHom_baseIso] at h
    exact h

@[simp]
theorem filteredColimitι_spaceMap (j : J) :
    Hom.spaceMap (filteredColimitι F c hE j) = c.app j :=
  (rfl)

@[simp]
theorem filteredColimitι_base (j : J) :
    Hom.base (filteredColimitι F c hE j) = MFSet.filteredColimitι (F ⋙ baseFunctor) j :=
  (rfl)

/-- The shift of the morphism from `F.obj j` to the filtered colimit over `E` at an index is the
shift of `SymplecticGeometry.CircleMFSet.toColimitHom`. -/
theorem filteredColimitι_shift_apply (j : J) (i : (F.obj j).base.ι) (n : (F.obj j).base.cell i) :
    Hom.shift (filteredColimitι F c hE j) i n = CircleCell.Hom.shift (toColimitHom c i rfl) n :=
  (rfl)

/-- The morphisms to the filtered colimit over `E` commute with the morphisms of the diagram. -/
@[reassoc (attr := simp)]
theorem map_comp_filteredColimitι {j k : J} (f : j ⟶ k) :
    F.map f ≫ filteredColimitι F c hE k = filteredColimitι F c hE j :=
  hom_ext (ContinuousMap.ext (c.app_spaceMap f))
    (MFSet.map_comp_filteredColimitι (F ⋙ baseFunctor) f)

variable (F) in
/-- The cocone of a filtered diagram of circle MF-sets over its filtered colimit over `E`. -/
@[expose, simps]
def filteredColimitCocone : Limits.Cocone F where
  pt := filteredColimit F c hE
  ι.app j := filteredColimitι F c hE j
  ι.naturality j k f := by simp

/-- In a filtered diagram of circle MF-sets whose morphisms are injective on indices, the
morphisms into the filtered colimit over `E` are injective on indices. -/
theorem filteredColimitι_map_injective
    (hF : ∀ ⦃j k : J⦄ (f : j ⟶ k), Function.Injective (Hom.base (F.map f)).map) (j : J) :
    Function.Injective (Hom.base (filteredColimitι F c hE j)).map :=
  MFSet.filteredColimitι_map_injective hF j

/-- In a filtered diagram of circle MF-sets whose morphisms are injective on indices, let `φ` be a
morphism from a circle MF-set with finitely many indices to the filtered colimit over `E`. If the
maps `c.app j` are injective, and the map of spaces of `φ` lifts through each `c.app j` as
`q j`, then `φ` factors through the morphism from some term `F.obj j`, by a morphism whose map of
spaces is `q j`. -/
theorem exists_comp_filteredColimitι_eq
    (hF : ∀ ⦃j k : J⦄ (f : j ⟶ k), Function.Injective (Hom.base (F.map f)).map)
    (hc : ∀ j, Function.Injective (c.app j)) {X : CircleMFSet.{v}} [Finite X.base.ι]
    (φ : X ⟶ filteredColimit F c hE) (q : ∀ j, C(X.space, (F.obj j).space))
    (hq : ∀ j x, c.app j (q j x) = Hom.spaceMap φ x) :
    ∃ (j : J) (g : X ⟶ F.obj j), Hom.spaceMap g = q j ∧ g ≫ filteredColimitι F c hE j = φ := by
  obtain ⟨j, b, hb⟩ := MFSet.exists_comp_filteredColimitι_eq hF (Hom.base φ)
  obtain ⟨φs, hφs, φb, φh, hφh, hφm⟩ := φ
  subst hb
  refine ⟨j, ⟨q j, fun g x => hc j ?_, b,
    fun i y => φh i y - Hom.shift (filteredColimitι F c hE j) (b.map i) (b.iso i y),
    fun i => isPLMap_addCircle_sub.comp ((hφh i).prodMk
      ((Hom.isPLMap_shift (filteredColimitι F c hE j) _).comp (PLCell.Iso.isPLMap (b.iso i)))),
    fun i y => hc j ?_⟩,
    rfl, hom_ext (ContinuousMap.ext (hq j)) rfl⟩
  · rw [c.app_smul, hq, hq]
    exact hφs g x
  · have hι := Hom.smul_map (filteredColimitι F c hE j) (b.map i) (b.iso i y)
    -- The morphism of bases of `φ` is `b ≫ MFSet.filteredColimitι _ j`, whose image index and
    -- isomorphism of cells at `i` are those of `b` followed by those of the morphism of bases
    -- of `filteredColimitι F c hE j`, by `MFSet.comp_map` and `MFSet.comp_iso`.
    have hφ := hφm i y
    rw [MFSet.comp_iso] at hφ
    -- The composite in `MFSet.comp_iso` is stated with its target cell up to definitional
    -- equality, which `rw` does not see through.
    erw [CategoryTheory.comp_apply] at hφ
    rw [filteredColimitι_spaceMap] at hι
    rw [c.app_smul, hq, ← hφ, ← hι, smul_smul, ← AddCircle.toCircle_add, sub_add_cancel]
    -- The image index of `i` under `b ≫ _` is that under `b` followed by `_`, by `MFSet.comp_map`.
    rfl

section Sequence

variable {Y : ℕ → CircleMFSet.{v}} (f : ∀ n, Y n ⟶ Y (n + 1))

/-- In the diagram of a sequence of morphisms of circle MF-sets that are injective on indices,
every morphism is injective on indices. -/
theorem ofSequence_map_base_injective (hf : ∀ n, Function.Injective (Hom.base (f n)).map)
    ⦃m n : ℕ⦄ (g : m ⟶ n) : Function.Injective (Hom.base ((Functor.ofSequence f).map g)).map := by
  rw [← baseFunctor_map, Functor.map_ofSequence_map]
  exact MFSet.ofSequence_map_injective _ hf g

/-- The cocone of spaces under the diagram of a sequence of morphisms `f n : Y n ⟶ Y (n + 1)` of
circle MF-sets given by continuous equivariant maps `p n` from the spaces of the terms to `E`
with `p (n + 1) ∘ (f n).spaceMap = p n`. -/
@[expose]
def SpaceCocone.ofSequence (p : ∀ n, C((Y n).space, E))
    (hp : ∀ n (g : Circle) (x : (Y n).space), p n (g • x) = g • p n x)
    (hpf : ∀ n x, p (n + 1) (Hom.spaceMap (f n) x) = p n x) :
    SpaceCocone (Functor.ofSequence f) E where
  app := p
  app_smul := hp
  app_spaceMap {m n} g x := by
    rw [Subsingleton.elim g (homOfLE (leOfHom g))]
    induction n, leOfHom g using Nat.le_induction with
    | base =>
      rw [Subsingleton.elim (homOfLE _) (𝟙 m), CategoryTheory.Functor.map_id, id_spaceMap,
        ContinuousMap.id_apply]
    | succ n hmn ih =>
      rw [Functor.ofSequence_map_homOfLE_le_succ f hmn, comp_spaceMap, ContinuousMap.comp_apply,
        hpf]
      exact ih (homOfLE hmn)

omit [ContinuousSMul Circle E] in
@[simp]
theorem SpaceCocone.ofSequence_app (p : ∀ n, C((Y n).space, E))
    (hp : ∀ n (g : Circle) (x : (Y n).space), p n (g • x) = g • p n x)
    (hpf : ∀ n x, p (n + 1) (Hom.spaceMap (f n) x) = p n x) (n : ℕ) :
    (SpaceCocone.ofSequence f p hp hpf).app n = p n :=
  (rfl)

variable (c : SpaceCocone (Functor.ofSequence f) E)
  (hE : ∃ A : MapFiber.Atlas Circle (Quotient.mk (orbitRel Circle E)),
    letI := A.fiberBundle
    PrincipalBundle Circle (OrbitFiber Circle E))

/-- The morphism from the term `Y n` of a sequence of morphisms of circle MF-sets to the colimit
of the sequence over `E`: the morphism `SymplecticGeometry.CircleMFSet.filteredColimitι` at `n`,
with source `Y n`. -/
def ofSequenceι (n : ℕ) : Y n ⟶ filteredColimit (Functor.ofSequence f) c hE :=
  filteredColimitι (Functor.ofSequence f) c hE n

theorem ofSequenceι_def (n : ℕ) :
    ofSequenceι f c hE n = filteredColimitι (Functor.ofSequence f) c hE n :=
  (rfl)

/-- The morphism from `Y (n + 1)` to the colimit of a sequence over `E`, after `f n`, is the
morphism from `Y n`. -/
@[reassoc (attr := simp)]
theorem comp_ofSequenceι_succ (n : ℕ) :
    f n ≫ ofSequenceι f c hE (n + 1) = ofSequenceι f c hE n := by
  have h := map_comp_filteredColimitι c hE (homOfLE (Nat.le_add_right n 1))
  rwa [Functor.ofSequence_map_homOfLE_succ] at h

/-- For a sequence of morphisms of circle MF-sets that are injective on indices, the morphism from
each term to the colimit of the sequence over `E` is injective on indices. -/
theorem ofSequenceι_map_injective (hf : ∀ n, Function.Injective (Hom.base (f n)).map) (n : ℕ) :
    Function.Injective (Hom.base (ofSequenceι f c hE n)).map :=
  filteredColimitι_map_injective c hE (ofSequence_map_base_injective f hf) n

/-- For a sequence of morphisms of circle MF-sets that are injective on indices, let `φ` be a
morphism from a circle MF-set with finitely many indices to the colimit of the sequence over `E`.
If the maps `c.app n` are injective, and the map of spaces of `φ` lifts through each `c.app n` as
`q n`, then `φ` factors through the morphism from some term `Y n`, by a morphism whose map of
spaces is `q n`. -/
theorem exists_comp_ofSequenceι_eq (hf : ∀ n, Function.Injective (Hom.base (f n)).map)
    (hc : ∀ n, Function.Injective (c.app n)) {X : CircleMFSet.{v}} [Finite X.base.ι]
    (φ : X ⟶ filteredColimit (Functor.ofSequence f) c hE) (q : ∀ n, C(X.space, (Y n).space))
    (hq : ∀ n x, c.app n (q n x) = Hom.spaceMap φ x) :
    ∃ (n : ℕ) (g : X ⟶ Y n), Hom.spaceMap g = q n ∧ g ≫ ofSequenceι f c hE n = φ :=
  exists_comp_filteredColimitι_eq c hE (ofSequence_map_base_injective f hf) hc φ q hq

end Sequence

end CircleMFSet

end SymplecticGeometry

end
