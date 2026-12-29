/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.CellComparison
public import SymplecticGeometry.CategoryTheory.Limits.Types.ColimitTypeFiltered
import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Restrict
import TauCeti.CategoryTheory.Functor.OfSequence

/-!
# Filtered colimits of MF-sets

The **filtered colimit** `SymplecticGeometry.MFSet.filteredColimit F` of a diagram
`F : J ⥤ MFSet` over a filtered category `J : Type u` has as indices the colimit
`(F ⋙ SymplecticGeometry.MFSet.indexFunctor).ColimitType` of the types of indices, Mathlib's
colimit of a functor to types, whose equality over a filtered category is described by
`CategoryTheory.Functor.ιColimitType_eq_iff_of_isFiltered`. The cell of a class is the cell of a
chosen representative `SymplecticGeometry.MFSet.colimitRep`, an index has the isomorphism
`SymplecticGeometry.MFSet.toColimitCell`, a comparison isomorphism, from its cell to the cell of
the representative of its class, and the face indices and identifications are those of the
representative, followed by these isomorphisms. The morphisms
`SymplecticGeometry.MFSet.filteredColimitι` send an index to its class, and form the cocone
`SymplecticGeometry.MFSet.filteredColimitCocone`. Injectivity of the maps of indices is not
assumed. This cocone is a colimit cocone, so that the category of MF-sets has colimits of shape
`J`.

For a cocone `c` over `F`, the morphism `SymplecticGeometry.MFSet.filteredColimit.desc F c` sends a
class of indices to the image of its chosen representative under the corresponding leg of `c`,
with the isomorphism of cells of that leg at the representative. It does not depend on the
representative: two indices with the same class have the same image under the legs of `c`
(`SymplecticGeometry.MFSet.map_eq_map_of_ιColimitType_eq`), and the legs of `c` turn the
comparison isomorphism of their cells into the identity, up to the cast along that equality of
indices (`SymplecticGeometry.MFSet.cellComparison_comp_iso`). This is what makes `desc` compatible
with the face identifications and a morphism of cocones. Uniqueness holds since every class of
indices is the image of its representative
(`SymplecticGeometry.MFSet.filteredColimit.hom_ext`).

When the morphisms of the diagram are injective on indices, so are the morphisms
`SymplecticGeometry.MFSet.filteredColimitι` into the filtered colimit
(`SymplecticGeometry.MFSet.filteredColimitι_map_injective`). This follows from the same statement
for filtered colimits of types, `CategoryTheory.Functor.ιColimitType_injective_of_isFiltered`
(in `SymplecticGeometry.CategoryTheory.Limits.Types.ColimitTypeFiltered`). In
particular, each term of a sequence of morphisms injective on indices has a morphism injective on
indices into the colimit of the sequence
(`SymplecticGeometry.MFSet.ofSequenceι_map_injective`), since the morphisms of the diagram of the
sequence are composites of those of the sequence
(`SymplecticGeometry.MFSet.ofSequence_map_injective`, from Tau Ceti's
`CategoryTheory.MorphismProperty.ofSequence_map_mem`). The diagram of the sequence,
`SymplecticGeometry.MFSet.sequenceDiagram`, is indexed by `ULift ℕ`, so that it is a diagram of
MF-sets in every universe. The morphism from its term `Y n` to the colimit is
`SymplecticGeometry.MFSet.ofSequenceι`, whose source is `Y n` itself rather than the term of the
diagram at `⟨n⟩`, which is `Y n` only after unfolding. So `simp` and `reassoc` apply to its
composites with the morphisms of the sequence (`SymplecticGeometry.MFSet.comp_ofSequenceι_succ`),
and two morphisms out of the colimit are equal when their composites with these morphisms are
(`SymplecticGeometry.MFSet.ofSequence_hom_ext`).

Along morphisms injective on indices, a morphism from an MF-set with finitely many indices to the
filtered colimit factors through a term of the diagram
(`SymplecticGeometry.MFSet.exists_comp_filteredColimitι_eq`): its finitely many image indices
are images of indices of a single term
(`SymplecticGeometry.MFSet.exists_forall_mem_range_filteredColimitι_map`, from the same statement
for filtered colimits of types,
`CategoryTheory.Limits.Types.FilteredColimit.jointly_surjective_of_isColimit_of_hasCardinalLT`),
and a morphism whose indices lie in the range of a morphism injective on indices factors through it
(`SymplecticGeometry.MFSet.exists_comp_eq_of_injective`). The same holds for the colimit of a
sequence (`SymplecticGeometry.MFSet.exists_comp_ofSequenceι_eq`).

Pardon uses such colimits, along injections, to build saturated MF-sets [Pardon2016, §8.7].

## Main definitions

* `SymplecticGeometry.MFSet.indexFunctor`: the functor that sends an MF-set to its indices.
* `SymplecticGeometry.MFSet.filteredColimit`, `SymplecticGeometry.MFSet.filteredColimitCocone`:
  the filtered colimit of a filtered diagram of MF-sets, and its cocone.
* `SymplecticGeometry.MFSet.filteredColimit.desc`: the morphism from the filtered colimit to the
  point of a cocone.
* `SymplecticGeometry.MFSet.filteredColimit.isColimit`: the filtered colimit cocone is a colimit.
* `SymplecticGeometry.MFSet.sequenceDiagram`: the diagram indexed by `ULift ℕ` of a sequence of
  morphisms of MF-sets.
* `SymplecticGeometry.MFSet.ofSequenceι`: the morphism from a term of a sequence to its colimit.

## Main results

* `SymplecticGeometry.MFSet.ιColimitType_faceIdx_toColimitCell`,
  `SymplecticGeometry.MFSet.faceIso_comp_toColimitCell`: the isomorphisms to the cells of the
  representatives are compatible with the face indices and the face identifications; they give
  the axioms of the filtered colimit and the compatibility of the morphisms of its cocone.
* `SymplecticGeometry.MFSet.filteredColimit.hom_ext`: morphisms out of the filtered colimit are
  equal when their composites with the morphisms of the cocone are.
* `SymplecticGeometry.MFSet.filteredColimitι_desc`: `desc` is a morphism of cocones.
* `SymplecticGeometry.MFSet.hasColimitsOfShape_of_isFiltered`: the category of MF-sets has
  colimits of shape `J` for every filtered `J : Type u`.
* `SymplecticGeometry.MFSet.filteredColimitι_map_injective`: along morphisms injective on indices,
  the morphisms into the filtered colimit are injective on indices.
* `SymplecticGeometry.MFSet.ofSequenceι_map_injective`: the same for the colimit of a sequence
  of morphisms injective on indices.
* `SymplecticGeometry.MFSet.exists_comp_filteredColimitι_eq`: along morphisms injective on
  indices, a morphism from an MF-set with finitely many indices to the filtered colimit factors
  through a term of the diagram.
* `SymplecticGeometry.MFSet.exists_comp_ofSequenceι_eq`: the same for the colimit of a sequence
  of morphisms injective on indices.
* `SymplecticGeometry.MFSet.comp_ofSequenceι_succ`: the morphisms from the terms of a sequence
  to its colimit commute with the morphisms of the sequence.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace MFSet

universe u v

/-! ### Filtered colimits -/

/-- The functor that sends an MF-set to its type of indices, and a morphism of MF-sets to its map
of indices.

The body is exposed and `implicit_reducible`, so that `(F ⋙ indexFunctor).obj j` unfolds to
`(F.obj j).ι` when implicit arguments are unified. -/
@[expose, implicit_reducible]
def indexFunctor : MFSet.{u} ⥤ Type u where
  obj Y := Y.ι
  map f := TypeCat.ofHom f.map

/-- The type of indices of an MF-set. -/
@[simp]
theorem indexFunctor_obj (Y : MFSet.{u}) : indexFunctor.obj Y = Y.ι :=
  (rfl)

variable {Y Z : MFSet.{u}} in
/-- The map of indices of a morphism of MF-sets. -/
@[simp]
theorem indexFunctor_map_apply (f : Y ⟶ Z) (i : Y.ι) : indexFunctor.map f i = f.map i :=
  (rfl)

section FilteredColimit

variable {J : Type u} [Category.{v} J] (F : J ⥤ MFSet.{u})

/-- A chosen representative of a class of indices in the colimit of the types of indices of a
diagram of MF-sets: an object `j` of the index category and an index of `F.obj j`. -/
def colimitRep (x : (F ⋙ indexFunctor).ColimitType) : (j : J) × (F.obj j).ι :=
  ⟨(Functor.ιColimitType_jointly_surjective _ x).choose,
    (Functor.ιColimitType_jointly_surjective _ x).choose_spec.choose⟩

/-- The chosen representative of a class of indices represents it. -/
@[simp]
theorem ιColimitType_colimitRep (x : (F ⋙ indexFunctor).ColimitType) :
    (F ⋙ indexFunctor).ιColimitType (colimitRep F x).1 (colimitRep F x).2 = x :=
  (Functor.ιColimitType_jointly_surjective _ x).choose_spec.choose_spec

/-- The class of the image of an index under `F.map f` is the class of the index. -/
@[simp]
theorem ιColimitType_map_map {j k : J} (f : j ⟶ k) (i : (F.obj j).ι) :
    (F ⋙ indexFunctor).ιColimitType k ((F.map f).map i) =
      (F ⋙ indexFunctor).ιColimitType j i :=
  (F ⋙ indexFunctor).ιColimitType_map f i

variable [IsFiltered J]

/-- In a filtered diagram of MF-sets, the isomorphism from the cell of an index `i` of `F.obj j`
to the cell of the chosen representative of its class `x`: the comparison isomorphism
`SymplecticGeometry.MFSet.cellComparison` of `i` with the representative. -/
def toColimitCell {j : J} (i : (F.obj j).ι) {x : (F ⋙ indexFunctor).ColimitType}
    (h : (F ⋙ indexFunctor).ιColimitType j i = x) :
    (F.obj j).cell i ⟶ (F.obj (colimitRep F x).1).cell (colimitRep F x).2 :=
  cellComparison F ((Functor.ιColimitType_eq_iff_of_isFiltered _ _ _).1
    (h.trans (ιColimitType_colimitRep F x).symm))

/-- The definition of `SymplecticGeometry.MFSet.toColimitCell`. -/
theorem toColimitCell_def {j : J} (i : (F.obj j).ι) {x : (F ⋙ indexFunctor).ColimitType}
    (h : (F ⋙ indexFunctor).ιColimitType j i = x) :
    toColimitCell F i h = cellComparison F
      ((Functor.ιColimitType_eq_iff_of_isFiltered _ _ _).1
        (h.trans (ιColimitType_colimitRep F x).symm)) :=
  (rfl)

/-- The isomorphism from the cell of the chosen representative of `x` to the cell of the chosen
representative of `y`, given that the representative of `x` has class `y`, is the isomorphism
`eqToHom` along the equality `x = y`. -/
theorem toColimitCell_colimitRep (x : (F ⋙ indexFunctor).ColimitType)
    {y : (F ⋙ indexFunctor).ColimitType}
    (h : (F ⋙ indexFunctor).ιColimitType (colimitRep F x).1 (colimitRep F x).2 = y) :
    toColimitCell F (colimitRep F x).2 h =
      eqToHom (congrArg (fun z => (F.obj (colimitRep F z).1).cell (colimitRep F z).2)
        ((ιColimitType_colimitRep F x).symm.trans h)) := by
  obtain rfl : x = y := (ιColimitType_colimitRep F x).symm.trans h
  rw [toColimitCell_def, cellComparison_self, eqToHom_refl]

/-- The isomorphism to the cell of the representative of `x`, followed by the isomorphism
`eqToHom` along `x = y`, is the isomorphism to the cell of the representative of `y`. -/
@[reassoc (attr := simp)]
theorem toColimitCell_comp_eqToHom {j : J} (i : (F.obj j).ι)
    {x y : (F ⋙ indexFunctor).ColimitType} (h : (F ⋙ indexFunctor).ιColimitType j i = x)
    (e : x = y) :
    toColimitCell F i h ≫
        eqToHom (congrArg (fun z => (F.obj (colimitRep F z).1).cell (colimitRep F z).2) e) =
      toColimitCell F i (h.trans e) := by
  subst e
  simp

/-- The isomorphism `eqToHom` along `i = i'`, followed by the isomorphism from the cell of `i'` to
the cell of the representative of its class, is the isomorphism from the cell of `i`. -/
@[reassoc (attr := simp)]
theorem eqToHom_comp_toColimitCell {j : J} {i i' : (F.obj j).ι} (e : i = i')
    {x : (F ⋙ indexFunctor).ColimitType} (h : (F ⋙ indexFunctor).ιColimitType j i' = x) :
    eqToHom (congrArg (F.obj j).cell e) ≫ toColimitCell F i' h =
      toColimitCell F i ((congrArg _ e).trans h) := by
  subst e
  simp

/-- A comparison isomorphism of cells, followed by the isomorphism to the cell of the
representative, is the isomorphism to the cell of the representative. -/
@[reassoc (attr := simp)]
theorem cellComparison_comp_toColimitCell {j j' : J} {i : (F.obj j).ι} {i' : (F.obj j').ι}
    (h : ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k), (F.map f).map i = (F.map g).map i')
    {x : (F ⋙ indexFunctor).ColimitType} (h' : (F ⋙ indexFunctor).ιColimitType j' i' = x) :
    cellComparison F h ≫ toColimitCell F i' h' =
      toColimitCell F i (((Functor.ιColimitType_eq_iff_of_isFiltered _ _ _).2 h).trans h') :=
  cellComparison_comp F _ _ _

/-- The isomorphism of cells of `F.map f` at `i`, followed by the isomorphism from the cell of
its image to the cell of the representative, is the isomorphism from the cell of `i`. -/
@[reassoc (attr := simp)]
theorem iso_comp_toColimitCell {j k : J} (f : j ⟶ k) (i : (F.obj j).ι)
    {x : (F ⋙ indexFunctor).ColimitType}
    (h : (F ⋙ indexFunctor).ιColimitType k ((F.map f).map i) = x) :
    (F.map f).iso i ≫ toColimitCell F ((F.map f).map i) h =
      toColimitCell F i ((ιColimitType_map_map F f i).symm.trans h) := by
  rw [← cellComparison_map F f ⟨k, f, 𝟙 k, by simp⟩, cellComparison_comp_toColimitCell]

/-- The face index of `i` at `s` has the class of the face index of the representative of the
class of `i`, at the image of `s` under the isomorphism to the cell of the representative. -/
theorem ιColimitType_faceIdx_toColimitCell {j : J} (i : (F.obj j).ι)
    {x : (F ⋙ indexFunctor).ColimitType} (h : (F ⋙ indexFunctor).ιColimitType j i = x)
    (s : ((F.obj j).cell i).Idx) :
    (F ⋙ indexFunctor).ιColimitType j ((F.obj j).faceIdx i s) =
      (F ⋙ indexFunctor).ιColimitType (colimitRep F x).1
        ((F.obj (colimitRep F x).1).faceIdx (colimitRep F x).2
          ((toColimitCell F i h).idxIso s)) :=
  (Functor.ιColimitType_eq_iff_of_isFiltered _ _ _).2
    (exists_map_faceIdx_eq_map_faceIdx_cellComparison F _ s)

/-- The isomorphisms to the cells of the representatives are compatible with the face
identifications: the identification of the face of the cell of `i` at `s`, followed by the
isomorphism to the cell of the representative, is the face at `s` of the isomorphism to the cell
of the representative of the class of `i`, followed by the identification of the face of that
cell, and by the isomorphism to the cell of the representative of its class. -/
theorem faceIso_comp_toColimitCell {j : J} (i : (F.obj j).ι)
    {x y : (F ⋙ indexFunctor).ColimitType} (h : (F ⋙ indexFunctor).ιColimitType j i = x)
    (s : ((F.obj j).cell i).Idx)
    (h' : (F ⋙ indexFunctor).ιColimitType (colimitRep F x).1
      ((F.obj (colimitRep F x).1).faceIdx (colimitRep F x).2 ((toColimitCell F i h).idxIso s)) =
        y) :
    (F.obj j).faceIso i s ≫
        toColimitCell F _ ((ιColimitType_faceIdx_toColimitCell F i h s).trans h') =
      (toColimitCell F i h).face s ≫
        (F.obj (colimitRep F x).1).faceIso (colimitRep F x).2 ((toColimitCell F i h).idxIso s) ≫
          toColimitCell F _ h' := by
  have hc := (Functor.ιColimitType_eq_iff_of_isFiltered _ _ _).1
    (h.trans (ιColimitType_colimitRep F x).symm)
  rw [← cellComparison_comp_toColimitCell F
    (exists_map_faceIdx_eq_map_faceIdx_cellComparison F hc s) h', ← Category.assoc,
    faceIso_comp_cellComparison, Category.assoc]
  -- `toColimitCell F i h` is `cellComparison F hc` by definition; it cannot be rewritten, since
  -- the face index in the last factor depends on it.
  rfl

/-- The **filtered colimit** of a diagram `F : J ⥤ MFSet` over a filtered category: its indices
are the classes of indices in the colimit of the types of indices of the diagram; the cell of a
class is the cell of its chosen representative `SymplecticGeometry.MFSet.colimitRep`; the face
index of a class at a stratum is the class of the face index of the representative, and the face
identification is that of the representative followed by the comparison isomorphism
`SymplecticGeometry.MFSet.toColimitCell` to the cell of the representative of that class.

The body is exposed and `implicit_reducible`, so that the indices and the cells of the filtered
colimit unfold to the classes and to the cells of their representatives when implicit arguments
are unified. -/
@[expose, implicit_reducible]
def filteredColimit : MFSet.{u} where
  ι := (F ⋙ indexFunctor).ColimitType
  cell x := (F.obj (colimitRep F x).1).cell (colimitRep F x).2
  faceIdx x s := (F ⋙ indexFunctor).ιColimitType _ ((F.obj _).faceIdx (colimitRep F x).2 s)
  faceIso x s := (F.obj _).faceIso (colimitRep F x).2 s ≫ toColimitCell F _ rfl
  faceIdx_top x := by rw [faceIdx_top, ιColimitType_colimitRep]
  faceIso_top x := by
    rw [faceIso_top, Category.assoc, eqToHom_comp_toColimitCell F (faceIdx_top _ _).symm,
      toColimitCell_colimitRep]
  faceIdx_faceIdx x s t := by
    rw [PLCell.comp_idxIso, OrderIso.trans_apply, ← ιColimitType_faceIdx_toColimitCell,
      faceIdx_faceIdx]
  faceIso_faceIso x s t := by
    rw [PLCell.Iso.face_comp]
    simp only [Category.assoc]
    rw [← eqToHom_naturality_assoc (C := PLCell.{u}) ((F.obj _).faceIso _),
      eqToHom_comp_toColimitCell_assoc,
      ← reassoc_of% faceIso_comp_toColimitCell, reassoc_of% faceIso_comp_faceIso,
      eqToHom_comp_toColimitCell_assoc, toColimitCell_comp_eqToHom]
    -- The equalities of strata and of indices that the `eqToHom` above are taken along.
    all_goals simp [PLCell.comp_idxIso, ← ιColimitType_faceIdx_toColimitCell]

/-- The indices of the filtered colimit are the classes in the colimit of the types of indices. -/
@[simp]
theorem filteredColimit_ι : (filteredColimit F).ι = (F ⋙ indexFunctor).ColimitType :=
  (rfl)

/-- The cell of a class of indices in the filtered colimit is the cell of its chosen
representative. -/
@[simp]
theorem filteredColimit_cell (x : (filteredColimit F).ι) :
    (filteredColimit F).cell x = (F.obj (colimitRep F x).1).cell (colimitRep F x).2 :=
  (rfl)

/-- The face index of a class in the filtered colimit is the class of the face index of its
chosen representative. -/
@[simp]
theorem filteredColimit_faceIdx (x : (filteredColimit F).ι)
    (s : ((filteredColimit F).cell x).Idx) :
    (filteredColimit F).faceIdx x s =
      (F ⋙ indexFunctor).ιColimitType _ ((F.obj _).faceIdx (colimitRep F x).2 s) :=
  (rfl)

/-- The face identification of a class in the filtered colimit is that of its chosen
representative, followed by the isomorphism to the cell of the representative of the face
index. -/
theorem filteredColimit_faceIso (x : (filteredColimit F).ι)
    (s : ((filteredColimit F).cell x).Idx) :
    (filteredColimit F).faceIso x s =
      (F.obj _).faceIso (colimitRep F x).2 s ≫ toColimitCell F _ rfl :=
  (rfl)

/-- The morphism from `F.obj j` to the filtered colimit: it sends an index to its class, with the
isomorphism from its cell to the cell of the representative of the class. -/
@[expose]
def filteredColimitι (j : J) : F.obj j ⟶ filteredColimit F where
  map i := (F ⋙ indexFunctor).ιColimitType j i
  iso i := toColimitCell F i rfl
  map_faceIdx i s := ιColimitType_faceIdx_toColimitCell F i rfl s
  faceIso_comp_iso i s := by
    rw [faceIso_comp_toColimitCell F i rfl s (ιColimitType_faceIdx_toColimitCell F i rfl s).symm,
      filteredColimit_faceIso, Category.assoc]
    -- The last `eqToHom` is along an equality of cells of the filtered colimit, which are those
    -- of the representatives by definition.
    exact congrArg (_ ≫ _ ≫ ·)
      (toColimitCell_comp_eqToHom F _ rfl (ιColimitType_faceIdx_toColimitCell F i rfl s).symm).symm

/-- The morphism to the filtered colimit sends an index to its class. -/
@[simp]
theorem filteredColimitι_map (j : J) (i : (F.obj j).ι) :
    (filteredColimitι F j).map i = (F ⋙ indexFunctor).ιColimitType j i :=
  (rfl)

/-- The isomorphism of cells of the morphism to the filtered colimit at an index is the
isomorphism to the cell of the representative of its class. -/
@[simp]
theorem filteredColimitι_iso (j : J) (i : (F.obj j).ι) :
    (filteredColimitι F j).iso i = toColimitCell F i rfl :=
  (rfl)

/-- The morphisms to the filtered colimit commute with the morphisms of the diagram. -/
@[reassoc (attr := simp)]
theorem map_comp_filteredColimitι {j k : J} (f : j ⟶ k) :
    F.map f ≫ filteredColimitι F k = filteredColimitι F j :=
  -- The cells of the filtered colimit are those of the representatives by definition, so the
  -- isomorphisms of cells of the two sides are composites of `toColimitCell` and `eqToHom`.
  hom_ext (fun i => ιColimitType_map_map F f i) fun i =>
    (Category.assoc _ _ _).trans <|
      (congrArg _ (toColimitCell_comp_eqToHom F _ rfl (ιColimitType_map_map F f i))).trans
        (iso_comp_toColimitCell F f i _)

/-- The cocone of a filtered diagram of MF-sets over its filtered colimit, with the morphisms
`SymplecticGeometry.MFSet.filteredColimitι`. -/
@[expose, simps]
def filteredColimitCocone : Limits.Cocone F where
  pt := filteredColimit F
  ι.app j := filteredColimitι F j
  ι.naturality j k f := by simp

end FilteredColimit

variable {J : Type u} [Category.{v} J] (F : J ⥤ MFSet.{u})

section Cocone

variable {F} (c : Limits.Cocone F)

/-- Two indices of a diagram of MF-sets with the same class in the colimit of the types of indices
have the same image under the legs of a cocone. -/
theorem map_eq_map_of_ιColimitType_eq {j j' : J} {i : (F.obj j).ι} {i' : (F.obj j').ι}
    (h : (F ⋙ indexFunctor).ιColimitType j i = (F ⋙ indexFunctor).ιColimitType j' i') :
    (c.ι.app j).map i = (c.ι.app j').map i' :=
  congrArg ((F ⋙ indexFunctor).descColimitType
    ((F ⋙ indexFunctor).coconeTypesEquiv.symm (indexFunctor.mapCocone c))) h

/-- The isomorphism of cells along a morphism `f : j ⟶ k` of the index category, followed by the
isomorphism of cells of the leg of a cocone at `k`, is the isomorphism of cells of the leg at `j`,
followed by the cast along the equality of indices. -/
theorem cellMap_comp_iso {j k : J} (f : j ⟶ k) {i : (F.obj j).ι} {i' : (F.obj k).ι}
    (h : (F.map f).map i = i') :
    cellMap F f h ≫ (c.ι.app k).iso i' =
      (c.ι.app j).iso i ≫
        eqToHom (congrArg c.pt.cell
          ((Hom.congr_map (c.w f) i).symm.trans (congrArg (c.ι.app k).map h))) := by
  subst h
  rw [cellMap_rfl, ← comp_iso]
  exact Hom.congr_iso (c.w f) i

variable [IsFilteredOrEmpty J]

/-- In a filtered diagram of MF-sets, the comparison isomorphism of the cells of two indices with a
common image, followed by the isomorphism of cells of the leg of a cocone at the second, is the
isomorphism of cells of the leg at the first, followed by the cast along the equality of their
images. -/
theorem cellComparison_comp_iso {j j' : J} {i : (F.obj j).ι} {i' : (F.obj j').ι}
    (h : ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k), (F.map f).map i = (F.map g).map i') :
    cellComparison F h ≫ (c.ι.app j').iso i' =
      (c.ι.app j).iso i ≫ eqToHom (congrArg c.pt.cell (map_eq_map_of_ιColimitType_eq c
        (h.elim fun _ ⟨f, g, hfg⟩ => Functor.ιColimitType_eq_of_map_eq_map _ _ _ f g hfg))) := by
  obtain ⟨k, f, g, hfg⟩ := id h
  have hg : (c.ι.app j').iso i' = cellMap F g hfg.symm ≫ (c.ι.app k).iso ((F.map f).map i) ≫
      eqToHom (congrArg c.pt.cell
        ((Hom.congr_map (c.w g) i').symm.trans
          (congrArg (c.ι.app k).map hfg.symm)).symm) := by
    rw [reassoc_of% cellMap_comp_iso c g hfg.symm, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  rw [hg, cellComparison_comp_cellMap_assoc F h f g rfl hfg.symm, reassoc_of% cellMap_comp_iso c f]
  simp

end Cocone

section FilteredColimit

variable [IsFiltered J]

/-- The isomorphism from the cell of an index to the cell of the chosen representative of its
class, followed by the isomorphism of cells of the leg of a cocone at the representative, is the
isomorphism of cells of the leg at the index, followed by the cast along the equality of their
images. -/
theorem toColimitCell_comp_iso (c : Limits.Cocone F) {j : J} (i : (F.obj j).ι)
    {x : (F ⋙ indexFunctor).ColimitType} (h : (F ⋙ indexFunctor).ιColimitType j i = x) :
    toColimitCell F i h ≫ (c.ι.app (colimitRep F x).1).iso (colimitRep F x).2 =
      (c.ι.app j).iso i ≫ eqToHom (congrArg c.pt.cell
        (map_eq_map_of_ιColimitType_eq c (h.trans (ιColimitType_colimitRep F x).symm))) := by
  rw [toColimitCell_def, cellComparison_comp_iso]

namespace filteredColimit

/-- The morphism from the filtered colimit of a filtered diagram of MF-sets to the point of a
cocone `c`: it sends a class of indices to the image of its chosen representative under the leg of
`c` there, with the isomorphism of cells of that leg at the representative. -/
@[expose]
def desc (c : Limits.Cocone F) : filteredColimit F ⟶ c.pt where
  map x := (c.ι.app (colimitRep F x).1).map (colimitRep F x).2
  iso x := (c.ι.app (colimitRep F x).1).iso (colimitRep F x).2
  -- The face index of a class is, by definition, the class of the face index of its
  -- representative.
  map_faceIdx x s :=
    (map_eq_map_of_ιColimitType_eq c (ιColimitType_colimitRep F _)).trans
      ((c.ι.app (colimitRep F x).1).map_faceIdx (colimitRep F x).2 s)
  faceIso_comp_iso x s := by
    rw [filteredColimit_faceIso, Category.assoc,
      toColimitCell_comp_iso F c _ (x := (filteredColimit F).faceIdx x s) rfl,
      reassoc_of% Hom.faceIso_comp_iso]
    simp

/-- The morphism to the point of a cocone sends a class to the image of its chosen
representative. -/
@[simp]
theorem desc_map (c : Limits.Cocone F) (x : (filteredColimit F).ι) :
    (desc F c).map x = (c.ι.app (colimitRep F x).1).map (colimitRep F x).2 :=
  (rfl)

/-- The isomorphism of cells of the morphism to the point of a cocone at a class is that of the
leg of the cocone at its chosen representative. -/
@[simp]
theorem desc_iso (c : Limits.Cocone F) (x : (filteredColimit F).ι) :
    (desc F c).iso x = (c.ι.app (colimitRep F x).1).iso (colimitRep F x).2 :=
  (rfl)

variable {F} in
/-- Two morphisms out of the filtered colimit of a filtered diagram of MF-sets are equal when
their composites with the morphisms `SymplecticGeometry.MFSet.filteredColimitι` are. -/
@[ext 1100]
theorem hom_ext {V : MFSet.{u}} {φ ψ : filteredColimit F ⟶ V}
    (h : ∀ j, filteredColimitι F j ≫ φ = filteredColimitι F j ≫ ψ) : φ = ψ := by
  -- Every class is the class of its chosen representative.
  have hmap : ∀ x, φ.map x = ψ.map x := fun x => by
    have e := Hom.congr_map (h (colimitRep F x).1) (colimitRep F x).2
    rwa [comp_map, comp_map, filteredColimitι_map, ιColimitType_colimitRep] at e
  refine MFSet.hom_ext hmap fun x => ?_
  have key : ∀ (y : (filteredColimit F).ι)
      (e : (F ⋙ indexFunctor).ιColimitType (colimitRep F x).1 (colimitRep F x).2 = y),
      toColimitCell F (colimitRep F x).2 e ≫ φ.iso y ≫ eqToHom (congrArg V.cell (hmap y)) =
        toColimitCell F (colimitRep F x).2 e ≫ ψ.iso y := by
    rintro y rfl
    have e := Hom.congr_iso (h (colimitRep F x).1) (colimitRep F x).2
    simp only [comp_iso, filteredColimitι_iso] at e
    rw [← Category.assoc]
    refine (congrArg (· ≫ _) e).trans ?_
    -- The two casts are along equalities of cells that hold by definition of the filtered
    -- colimit, so they are composed as terms rather than rewritten.
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans <|
      (congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)
  have := key x (ιColimitType_colimitRep F x)
  rwa [toColimitCell_colimitRep, eqToHom_refl, Category.id_comp, Category.id_comp] at this

end filteredColimit

/-- The morphism from the filtered colimit to the point of a cocone `c` is a morphism of cocones:
its composite with the morphism from `F.obj j` is the leg of `c` at `j`. -/
@[reassoc (attr := simp)]
theorem filteredColimitι_desc (c : Limits.Cocone F) (j : J) :
    filteredColimitι F j ≫ filteredColimit.desc F c = c.ι.app j :=
  hom_ext (fun i => map_eq_map_of_ιColimitType_eq c (ιColimitType_colimitRep F _)) fun i => by
    rw [comp_iso, filteredColimitι_iso, filteredColimit.desc_iso]
    refine (congrArg (· ≫ _) (toColimitCell_comp_iso F c i rfl)).trans ?_
    -- The two casts are along equalities of cells that hold by definition of the filtered
    -- colimit, so they are composed as terms rather than rewritten.
    exact (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans <|
      (congrArg (_ ≫ ·) (eqToHom_refl _ _)).trans (Category.comp_id _)

/-- The cocone of a filtered diagram of MF-sets over its filtered colimit is a colimit cocone. -/
def filteredColimit.isColimit : Limits.IsColimit (filteredColimitCocone F) where
  desc c := desc F c
  fac c j := filteredColimitι_desc F c j
  uniq c _ hm := hom_ext fun j => (hm j).trans (filteredColimitι_desc F c j).symm

/-- The morphism that the colimit cocone `filteredColimit.isColimit F` gives to the point of a
cocone `c` is `filteredColimit.desc F c`. -/
@[simp]
theorem filteredColimit.isColimit_desc (c : Limits.Cocone F) :
    (filteredColimit.isColimit F).desc c = filteredColimit.desc F c :=
  (rfl)

/-- The category of MF-sets has colimits of shape `J` for every filtered category `J : Type u`. -/
instance hasColimitsOfShape_of_isFiltered : Limits.HasColimitsOfShape J MFSet.{u} where
  has_colimit F := ⟨⟨⟨filteredColimitCocone F, filteredColimit.isColimit F⟩⟩⟩

variable {F} in
/-- In a filtered diagram of MF-sets whose morphisms are injective on indices, the morphisms into
the filtered colimit are injective on indices. -/
theorem filteredColimitι_map_injective
    (hF : ∀ ⦃j k : J⦄ (f : j ⟶ k), Function.Injective (F.map f).map) (j : J) :
    Function.Injective (filteredColimitι F j).map := fun a b h => by
  rw [filteredColimitι_map, filteredColimitι_map] at h
  refine (F ⋙ indexFunctor).ιColimitType_injective_of_isFiltered
    (fun _ _ f x y hxy => hF f ?_) j h
  rwa [Functor.comp_map, indexFunctor_map_apply, indexFunctor_map_apply] at hxy

variable {F} in
/-- In a filtered diagram of MF-sets, finitely many indices of the filtered colimit are images of
indices of a single term of the diagram. -/
theorem exists_forall_mem_range_filteredColimitι_map {α : Type*} [Finite α]
    (x : α → (filteredColimit F).ι) :
    ∃ j, ∀ a, x a ∈ Set.range (filteredColimitι F j).map := by
  have : IsCardinalFiltered J Cardinal.aleph0.{0} := (isCardinalFiltered_aleph0_iff J).2 ‹_›
  obtain ⟨j, y, hy⟩ := Limits.Types.FilteredColimit.jointly_surjective_of_isColimit_of_hasCardinalLT
    _ ((Functor.CoconeTypes.isColimit_iff _).1 (F ⋙ indexFunctor).isColimit_coconeTypes).some
    ((hasCardinalLT_aleph0_iff _).2 ‹_›) x
  exact ⟨j, fun a => ⟨y a, by simpa [filteredColimitι_map] using hy a⟩⟩

variable {F} in
/-- In a filtered diagram of MF-sets whose morphisms are injective on indices, a morphism from an
MF-set with finitely many indices to the filtered colimit factors through the morphism
`SymplecticGeometry.MFSet.filteredColimitι` from some term of the diagram. -/
theorem exists_comp_filteredColimitι_eq
    (hF : ∀ ⦃j k : J⦄ (f : j ⟶ k), Function.Injective (F.map f).map) {X : MFSet.{u}}
    [Finite X.ι] (φ : X ⟶ filteredColimit F) :
    ∃ (j : J) (g : X ⟶ F.obj j), g ≫ filteredColimitι F j = φ := by
  obtain ⟨j, hj⟩ := exists_forall_mem_range_filteredColimitι_map φ.map
  obtain ⟨g, hg⟩ := exists_comp_eq_of_injective _ (filteredColimitι_map_injective hF j) φ hj
  exact ⟨j, g, hg⟩

end FilteredColimit

section Sequence

variable {Y : ℕ → MFSet.{u}} (f : ∀ n, Y n ⟶ Y (n + 1))

/-- In the diagram of a sequence of morphisms of MF-sets that are injective on indices, every
morphism is injective on indices. -/
theorem ofSequence_map_injective (hf : ∀ n, Function.Injective (f n).map) {m n : ℕ}
    (g : m ⟶ n) : Function.Injective ((Functor.ofSequence f).map g).map := by
  let W : MorphismProperty MFSet.{u} := fun _ _ g ↦ Function.Injective g.map
  have : W.IsMultiplicative :=
    { id_mem := fun _ a b h ↦ by rwa [id_map, id_map] at h
      comp_mem := fun _ _ hf hg a b h ↦ by
        rw [comp_map, comp_map] at h
        exact hf (hg h) }
  exact W.ofSequence_map_mem hf g

/-- The diagram indexed by `ULift ℕ` of a sequence of morphisms `f n : Y n ⟶ Y (n + 1)` of
MF-sets. Indexing by `ULift ℕ` makes it a diagram over a category in the universe of the MF-sets,
so that it has a filtered colimit. -/
abbrev sequenceDiagram : ULift.{u} ℕ ⥤ MFSet.{u} :=
  ULift.orderIso.{u, 0}.equivalence.functor ⋙ Functor.ofSequence f

/-- The morphism from the term `Y n` of a sequence of morphisms of MF-sets to the colimit of the
sequence: the morphism `SymplecticGeometry.MFSet.filteredColimitι` at `⟨n⟩`, with source `Y n`. -/
def ofSequenceι (n : ℕ) : Y n ⟶ filteredColimit (sequenceDiagram f) :=
  filteredColimitι (sequenceDiagram f) ⟨n⟩

theorem ofSequenceι_def (n : ℕ) :
    ofSequenceι f n = filteredColimitι (sequenceDiagram f) ⟨n⟩ :=
  (rfl)

variable {f} in
/-- Two morphisms out of the colimit of a sequence of MF-sets are equal when their composites
with the morphisms `ofSequenceι f n` are. -/
@[ext 1200]
theorem ofSequence_hom_ext {V : MFSet.{u}} {φ ψ : filteredColimit (sequenceDiagram f) ⟶ V}
    (h : ∀ n, ofSequenceι f n ≫ φ = ofSequenceι f n ≫ ψ) : φ = ψ :=
  filteredColimit.hom_ext fun ⟨n⟩ => h n

/-- In the diagram indexed by `ULift ℕ` of a sequence of morphisms of MF-sets that are injective on
indices, every morphism is injective on indices. -/
theorem sequenceDiagram_map_injective (hf : ∀ n, Function.Injective (f n).map)
    ⦃m n : ULift.{u} ℕ⦄ (g : m ⟶ n) : Function.Injective ((sequenceDiagram f).map g).map := by
  rw [Functor.comp_map]
  exact ofSequence_map_injective f hf _

/-- The morphism from `Y (n + 1)` to the colimit of a sequence, after `f n`, is the morphism from
`Y n`. -/
@[reassoc (attr := simp)]
theorem comp_ofSequenceι_succ (n : ℕ) : f n ≫ ofSequenceι f (n + 1) = ofSequenceι f n := by
  have h := map_comp_filteredColimitι (sequenceDiagram f)
    (homOfLE (show (⟨n⟩ : ULift.{u} ℕ) ≤ ⟨n + 1⟩ from ULift.up_le.2 (Nat.le_succ n)))
  rw [Functor.comp_map] at h
  rw [ofSequenceι_def, ofSequenceι_def, ← h, ← Functor.ofSequence_map_homOfLE_succ f n]
  exact congrArg (fun φ => (Functor.ofSequence f).map φ ≫ _) (Subsingleton.elim _ _)

/-- For a sequence of morphisms of MF-sets that are injective on indices, the morphism from each
term to the colimit of the sequence is injective on indices. -/
theorem ofSequenceι_map_injective (hf : ∀ n, Function.Injective (f n).map) (n : ℕ) :
    Function.Injective (ofSequenceι f n).map :=
  filteredColimitι_map_injective (sequenceDiagram_map_injective f hf) _

/-- For a sequence of morphisms of MF-sets that are injective on indices, a morphism from an
MF-set with finitely many indices to the colimit of the sequence factors through the morphism
from some term of the sequence. -/
theorem exists_comp_ofSequenceι_eq (hf : ∀ n, Function.Injective (f n).map)
    {X : MFSet.{u}} [Finite X.ι] (φ : X ⟶ filteredColimit (sequenceDiagram f)) :
    ∃ (n : ℕ) (g : X ⟶ Y n), g ≫ ofSequenceι f n = φ := by
  obtain ⟨⟨n⟩, g, hg⟩ := exists_comp_filteredColimitι_eq (sequenceDiagram_map_injective f hf) φ
  -- The term of the diagram at `⟨n⟩` is `Y n` by definition of `Functor.ofSequence`.
  exact ⟨n, g, by rwa [ofSequenceι_def]⟩

end Sequence

end MFSet

end SymplecticGeometry

end
