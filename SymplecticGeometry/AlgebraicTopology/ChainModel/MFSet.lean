/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.Cones
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.Simplex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoProd

/-!
# MF-sets

An **MF-set** is a set of indices `Y.ι` with a cell `Y.cell i` for each index, such that every
face of every cell is identified with the cell of another index: for each stratum `s` of
`Y.cell i` there are an index `Y.faceIdx i s` and an isomorphism of cells
`Y.faceIso i s : PLCell.Iso ((Y.cell i).face s) (Y.cell (Y.faceIdx i s))`. These identifications
are required to be strictly transitive: the face of `Y.cell i` at its greatest stratum is
identified with `Y.cell i` itself, through `PLCell.faceTopIso`, and identifying a face of a face
in two steps gives the identification of the face, through `PLCell.faceFaceIso`. Both conditions
are stated with the isomorphisms `eqToHom` of the groupoid of cells (`PLCell.instGroupoid`) along
the equalities of indices that they require.

A morphism of MF-sets `f : Y ⟶ Z` is a map of indices `f.map` with an isomorphism of cells
`f.iso i : PLCell.Iso (Y.cell i) (Z.cell (f.map i))` for each index, compatible with the face
identifications: `f.map` sends the face index of `i` at `s` to that of `f.map i` at the image
of `s`, and the face of `f.iso i` at `s` (`PLCell.Iso.face`) intertwines the face
identifications. MF-sets and their morphisms form a category.

The standard simplicial MF-set `SymplecticGeometry.MFSet.simplicial` has an index for each
natural number `n`, with the standard simplex `PLCell.simplex n` as its cell; the face of a
standard simplex at a nonempty set of vertices is identified with a standard simplex by
`PLCell.simplexFaceIso`, whose transitivity identities are the two axioms.

For a diagram `F : J ⥤ MFSet` over a filtered category, two indices `i` of `F.obj j` and `i'` of
`F.obj j'` with a common image `(F.map f).map i = (F.map g).map i'`, that is, with the same image
in the colimit of the types of indices, have isomorphic cells: the comparison isomorphism
`SymplecticGeometry.MFSet.cellComparison` is the isomorphism of cells of `F.map f` at `i`,
followed by the inverse of that of `F.map g` at `i'`. It does not depend on the cospan
`(f, g)`: two cospans have a common refinement by Mathlib's `CategoryTheory.IsFiltered.bowtie`,
and pushing a cospan forward does not change the composite, since the isomorphisms of cells along
the morphisms of `J` (`SymplecticGeometry.MFSet.cellMap`) compose. Injectivity of the maps of
indices is not assumed. These comparisons are what one needs to glue the cells of a filtered
colimit of MF-sets, as in the colimits of MF-sets that Pardon uses to build saturated
MF-sets [Pardon2016, §8.7].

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
`SymplecticGeometry.MFSet.filteredColimitCocone`. Here too injectivity is not assumed.

The pushout of morphisms `f : X ⟶ Y` and `g : X ⟶ Z` with `f.map` injective,
`SymplecticGeometry.MFSet.pushout`, glues `Y` onto `Z` along `X`: its indices are those of `Y`
outside the range of `f.map` and those of `Z`. An index `f.map x` of `Y` goes to the index
`g.map x`, its cell being compared with the cell there through the inverse of `f.iso x` followed
by `g.iso x`, where `x` is unique since `f.map` is injective. Such gluings attach new cells along
cells that are already there, as in the construction of saturated MF-sets [Pardon2016, §8.7].

The product of MF-sets `SymplecticGeometry.MFSet.prod Y Z` has the pairs of indices as indices,
the product cells `(Y.cell i).prod (Z.cell j)` as cells, and the pairs of face indices as face
indices. The face of a product cell at a stratum `(s, t)` is identified with the product of the
faces by `PLCell.faceProdIso`, and then with the cell of its index by the product of the face
identifications of `Y` and `Z` (`PLCell.Iso.prod`); the two axioms follow from those of the
factors through the identities of `PLCell.faceProdIso` with `PLCell.faceTopIso`, with
`PLCell.faceFaceIso` and with products of isomorphisms. Morphisms `f : Y ⟶ Y'` and
`g : Z ⟶ Z'` have the product `SymplecticGeometry.MFSet.prodMap f g`, which acts by
`Prod.map` on indices and by products of isomorphisms on cells; it preserves identities and
composition. This is the product of MF-sets of Pardon [Pardon2016, §8.7.1].

MF-sets are the index sets of the chain models of Pardon [Pardon2016, §8.7.1]: their chains are
generated by the pairs of an index and a map from its cell to a space, and the differential reads
the faces of a cell through the face identifications. Nothing here is specific to a particular
application of these chain models.

## Main definitions

* `SymplecticGeometry.MFSet`: an MF-set.
* `SymplecticGeometry.MFSet.Hom`: a morphism of MF-sets.
* `SymplecticGeometry.MFSet.Hom.id`, `SymplecticGeometry.MFSet.Hom.comp`: the identity and the
  composite of morphisms.
* `SymplecticGeometry.MFSet.instCategory`: the category of MF-sets.
* `SymplecticGeometry.MFSet.simplicial`: the standard simplicial MF-set.
* `SymplecticGeometry.MFSet.cellMap`: in a diagram of MF-sets, the isomorphism of cells along a
  morphism of the index category.
* `SymplecticGeometry.MFSet.cellComparison`: in a filtered diagram of MF-sets, the comparison
  isomorphism of the cells of two indices with the same image in the colimit.
* `SymplecticGeometry.MFSet.indexFunctor`: the functor that sends an MF-set to its indices.
* `SymplecticGeometry.MFSet.filteredColimit`, `SymplecticGeometry.MFSet.filteredColimitCocone`:
  the filtered colimit of a filtered diagram of MF-sets, and its cocone.
* `SymplecticGeometry.MFSet.pushout`, with `SymplecticGeometry.MFSet.pushout.inl`,
  `SymplecticGeometry.MFSet.pushout.inr` and `SymplecticGeometry.MFSet.pushout.desc`: the pushout
  of morphisms of MF-sets along a morphism that is injective on indices.
* `SymplecticGeometry.MFSet.prod`: the product of MF-sets.
* `SymplecticGeometry.MFSet.prodMap`: the product of morphisms of MF-sets.

## Main results

* `SymplecticGeometry.MFSet.faceIso_top`, `SymplecticGeometry.MFSet.faceIso_faceIso`: the two
  axioms of the face identifications; `SymplecticGeometry.MFSet.faceIso_comp_faceIso` states the
  second as a rewriting rule.
* `SymplecticGeometry.MFSet.Hom.ext`: morphisms are equal when their maps of indices and their
  isomorphisms of cells agree, up to the cast along the equality of indices.
* `SymplecticGeometry.MFSet.Hom.faceIso_comp_iso`: the compatibility of a morphism with the face
  identifications, which `SymplecticGeometry.MFSet.Hom.comp` inherits from its factors.
* `SymplecticGeometry.MFSet.cellMap_comp`, `SymplecticGeometry.MFSet.faceIso_comp_cellMap`: the
  isomorphisms of cells along morphisms of the index category compose, and are compatible with
  the face identifications.
* `SymplecticGeometry.MFSet.cellComparison_eq`: the comparison isomorphism does not depend on the
  cospan along which it is taken.
* `SymplecticGeometry.MFSet.cellComparison_self`, `SymplecticGeometry.MFSet.cellComparison_comp`,
  `SymplecticGeometry.MFSet.cellComparison_map`: the comparison of an index with itself is the
  identity, comparisons compose, and the comparison with an image under `F.map f` is the
  isomorphism of cells of `F.map f`.
* `SymplecticGeometry.MFSet.exists_map_faceIdx_eq_map_faceIdx_cellComparison`,
  `SymplecticGeometry.MFSet.faceIso_comp_cellComparison`: the comparison isomorphisms are
  compatible with the face indices and the face identifications.
* `SymplecticGeometry.MFSet.ιColimitType_faceIdx_toColimitCell`,
  `SymplecticGeometry.MFSet.faceIso_comp_toColimitCell`: the isomorphisms to the cells of the
  representatives are compatible with the face indices and the face identifications; they give
  the axioms of the filtered colimit and the compatibility of the morphisms of its cocone.
* `SymplecticGeometry.MFSet.pushout.isColimit`, `SymplecticGeometry.MFSet.pushout.isPushout`,
  `SymplecticGeometry.MFSet.hasPushout_of_injective`: the pushout cocone is a colimit, so its
  square is a pushout square and pushouts along morphisms injective on indices exist.
* `SymplecticGeometry.MFSet.prod_faceIso`: the face identifications of the product.
* `SymplecticGeometry.MFSet.prodMap_id`, `SymplecticGeometry.MFSet.prodMap_comp`: the product
  of morphisms preserves identities and composition.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u v

/-- An **MF-set**: a type of indices `ι`, a cell `cell i` for each index, and for each index `i`
and each stratum `s` of `cell i` an index `faceIdx i s` and an isomorphism of cells `faceIso i s`
from the face of `cell i` at `s` to the cell of `faceIdx i s`, such that

* at the greatest stratum, the face index of `i` is `i` and the identification is
  `PLCell.faceTopIso`;
* for a stratum `t` of the face of `cell i` at `s`, the face index of `faceIdx i s` at the image
  of `t` under `faceIso i s` is the face index of `i` at `t`, and the identification of the face
  of the face at `t` obtained in two steps, through the face of `faceIso i s` at `t`, is the
  identification of the face of `cell i` at `t`, through `PLCell.faceFaceIso`.

Both identities between isomorphisms of cells hold after the isomorphisms `eqToHom` along the
identities of indices. -/
structure MFSet where
  /-- The type of indices. -/
  ι : Type u
  /-- The cell of each index. -/
  cell : ι → PLCell.{u}
  /-- The index of the face of the cell of `i` at the stratum `s`. -/
  faceIdx : (i : ι) → (cell i).Idx → ι
  /-- The identification of the face of the cell of `i` at the stratum `s` with the cell of its
  index. -/
  faceIso : (i : ι) → (s : (cell i).Idx) → PLCell.Iso ((cell i).face s) (cell (faceIdx i s))
  /-- The face of a cell at its greatest stratum has the index of the cell. -/
  faceIdx_top : ∀ i, faceIdx i ⊤ = i
  /-- The face of a cell at its greatest stratum is identified with the cell through
  `PLCell.faceTopIso`, followed by the cast along `faceIdx i ⊤ = i`. -/
  faceIso_top : ∀ i,
    faceIso i ⊤ = (cell i).faceTopIso ≫ eqToHom (congrArg cell (faceIdx_top i).symm)
  /-- The face index, at the image of a stratum `t` of the face at `s`, of the face index at `s`
  is the face index at `t`. -/
  faceIdx_faceIdx : ∀ i s t, faceIdx (faceIdx i s) ((faceIso i s).idxIso t) = faceIdx i t.val
  /-- The strict transitivity of the face identifications: the identification at the image of `t`
  of the face at `s`, after the face at `t` of the identification at `s`, is the identification
  at `t.val` after `PLCell.faceFaceIso`, followed by the cast along the equality of indices. -/
  faceIso_faceIso : ∀ i s t,
    (faceIso i s).face t ≫ faceIso (faceIdx i s) ((faceIso i s).idxIso t) ≫
      eqToHom (congrArg cell (faceIdx_faceIdx i s t)) =
      (cell i).faceFaceIso s t ≫ faceIso i t.val

namespace MFSet

variable (Y : MFSet.{u})

attribute [simp] faceIdx_top faceIso_top faceIdx_faceIdx

/-- The strict transitivity of the face identifications, as a rewriting rule for the composite of
the face at `t` of the identification at `s` with the identification at the image of `t`. -/
@[simp]
theorem faceIso_comp_faceIso (i : Y.ι) (s : (Y.cell i).Idx) (t : ((Y.cell i).face s).Idx) :
    (Y.faceIso i s).face t ≫ Y.faceIso (Y.faceIdx i s) ((Y.faceIso i s).idxIso t) =
      (Y.cell i).faceFaceIso s t ≫ Y.faceIso i t.val ≫
        eqToHom (congrArg Y.cell (Y.faceIdx_faceIdx i s t).symm) := by
  rw [← Category.assoc, ← Y.faceIso_faceIso]
  simp

/-! ### Morphisms -/

variable {Y} {Z W V : MFSet.{u}}

/-- A **morphism of MF-sets** from `Y` to `Z`: a map of indices `map` and, for each index `i`, an
isomorphism of cells `iso i` from the cell of `i` to that of `map i`, compatible with the face
identifications: `map` sends the face index of `i` at `s` to the face index of `map i` at the
image of `s`, and the identification of the face at `s` followed by `iso` of its index is the
face of `iso i` at `s` followed by the identification of the face of `Z.cell (map i)` at the
image of `s`, up to the cast along the equality of indices. -/
structure Hom (Y Z : MFSet.{u}) where
  /-- The map of indices. -/
  map : Y.ι → Z.ι
  /-- The isomorphism of cells at each index. -/
  iso : (i : Y.ι) → PLCell.Iso (Y.cell i) (Z.cell (map i))
  /-- The map of indices sends the face index of `i` at `s` to the face index of `map i` at the
  image of `s`. -/
  map_faceIdx : ∀ i s, map (Y.faceIdx i s) = Z.faceIdx (map i) ((iso i).idxIso s)
  /-- The isomorphisms of cells are compatible with the face identifications: the identification
  of the face at `s` followed by the isomorphism of cells at its index is the face at `s` of the
  isomorphism of cells at `i` followed by the identification of the face at the image of `s`, up
  to the cast along the equality of indices. -/
  faceIso_comp_iso : ∀ i s,
    Y.faceIso i s ≫ iso (Y.faceIdx i s) =
      (iso i).face s ≫ Z.faceIso (map i) ((iso i).idxIso s) ≫
        eqToHom (congrArg Z.cell (map_faceIdx i s).symm)

namespace Hom

attribute [simp] map_faceIdx

/-- Two morphisms of MF-sets are equal when their maps of indices agree, and their isomorphisms
of cells agree after the isomorphism `eqToHom` along the equality of indices. -/
@[ext (iff := false)]
theorem ext {f g : Hom Y Z} (hmap : ∀ i, f.map i = g.map i)
    (hiso : ∀ i, f.iso i ≫ eqToHom (congrArg Z.cell (hmap i)) = g.iso i) :
    f = g := by
  obtain ⟨f, φ, _, _⟩ := f
  obtain ⟨g, ψ, _, _⟩ := g
  obtain rfl : f = g := funext hmap
  obtain rfl : φ = ψ := funext fun i => by simpa using hiso i
  rfl

/-- The identity morphism of an MF-set: the identity of indices, with the identities of cells. -/
@[expose]
protected def id (Y : MFSet.{u}) : Hom Y Y where
  map i := i
  iso i := 𝟙 (Y.cell i)
  map_faceIdx i s := by rw [PLCell.id_idxIso, OrderIso.refl_apply]
  faceIso_comp_iso i s := by simp [PLCell.Iso.face_id]

/-- The composite of morphisms of MF-sets: the composite of the maps of indices, with the
composites of the isomorphisms of cells. -/
@[expose]
protected def comp (f : Hom Y Z) (g : Hom Z W) : Hom Y W where
  map i := g.map (f.map i)
  iso i := (f.iso i ≫ g.iso (f.map i) : Y.cell i ⟶ W.cell (g.map (f.map i)))
  map_faceIdx i s := by
    rw [f.map_faceIdx, g.map_faceIdx, PLCell.comp_idxIso, OrderIso.trans_apply]
  faceIso_comp_iso i s := by
    -- Move the isomorphisms of cells of `f`, then of `g`, across the face identifications.
    rw [reassoc_of% f.faceIso_comp_iso, ← eqToHom_naturality (f := Z.cell)
        (g := fun j => W.cell (g.map j)) g.iso (f.map_faceIdx i s).symm,
      reassoc_of% g.faceIso_comp_iso, PLCell.Iso.face_comp]
    -- What is left differs only by `eqToHom` along equalities of strata and of indices.
    simp [← eqToHom_naturality_assoc (C := PLCell.{u}) (W.faceIso _)]

end Hom

/-- MF-sets and their morphisms form a category. -/
instance instCategory : Category.{u} MFSet.{u} where
  Hom := MFSet.Hom
  id := MFSet.Hom.id
  comp := MFSet.Hom.comp
  -- In each law the maps of indices agree by definition, so the `eqToHom` are along `rfl`.
  id_comp f := Hom.ext (fun _ => rfl) fun i => by simp [Hom.comp, Hom.id]
  comp_id f := Hom.ext (fun _ => rfl) fun i => by simp [Hom.comp, Hom.id]
  assoc f g h := Hom.ext (fun _ => rfl) fun i => by simp [Hom.comp]

/-- Two morphisms of MF-sets are equal when their maps of indices agree, and their isomorphisms
of cells agree after the cast along the equality of indices. -/
@[ext (iff := false)]
theorem hom_ext {f g : Y ⟶ Z} (hmap : ∀ i, f.map i = g.map i)
    (hiso : ∀ i, f.iso i ≫ eqToHom (congrArg Z.cell (hmap i)) = g.iso i) :
    f = g :=
  Hom.ext hmap hiso

@[simp]
theorem id_map (Y : MFSet.{u}) (i : Y.ι) : Hom.map (𝟙 Y) i = i :=
  (rfl)

@[simp]
theorem id_iso (Y : MFSet.{u}) (i : Y.ι) : Hom.iso (𝟙 Y) i = 𝟙 (Y.cell i) :=
  (rfl)

@[simp]
theorem comp_map (f : Y ⟶ Z) (g : Z ⟶ W) (i : Y.ι) : (f ≫ g).map i = g.map (f.map i) :=
  (rfl)

@[simp]
theorem comp_iso (f : Y ⟶ Z) (g : Z ⟶ W) (i : Y.ι) :
    (f ≫ g).iso i = (f.iso i ≫ g.iso (f.map i) : Y.cell i ⟶ W.cell (g.map (f.map i))) :=
  (rfl)

/-! ### Comparison of cells in a filtered diagram -/

namespace Hom

/-- Equal morphisms of MF-sets have equal maps of indices. -/
theorem congr_map {f g : Y ⟶ Z} (h : f = g) (i : Y.ι) : f.map i = g.map i := by
  rw [h]

/-- Equal morphisms of MF-sets have equal isomorphisms of cells, up to the isomorphism `eqToHom`
along the equality of indices. -/
theorem congr_iso {f g : Y ⟶ Z} (h : f = g) (i : Y.ι) :
    f.iso i = g.iso i ≫ eqToHom (congrArg Z.cell (congr_map h i).symm) := by
  subst h
  simp

end Hom

section Filtered

variable {J : Type*} [Category J] (F : J ⥤ MFSet.{u})

/-- For a diagram `F` of MF-sets, the isomorphism of cells along a morphism `f : j ⟶ k` of the
index category from the cell of an index `i` of `F.obj j` to the cell of an index `i'` of
`F.obj k` to which `F.map f` sends `i`: the isomorphism of cells of `F.map f` at `i`, followed
by the isomorphism `eqToHom` along `(F.map f).map i = i'`. -/
def cellMap {j k : J} (f : j ⟶ k) {i : (F.obj j).ι} {i' : (F.obj k).ι}
    (h : (F.map f).map i = i') : (F.obj j).cell i ⟶ (F.obj k).cell i' :=
  (F.map f).iso i ≫ eqToHom (congrArg (F.obj k).cell h)

/-- The definition of `SymplecticGeometry.MFSet.cellMap`. -/
theorem cellMap_def {j k : J} (f : j ⟶ k) {i : (F.obj j).ι} {i' : (F.obj k).ι}
    (h : (F.map f).map i = i') :
    cellMap F f h = (F.map f).iso i ≫ eqToHom (congrArg (F.obj k).cell h) :=
  (rfl)

/-- The isomorphism of cells along `f` to the image of `i` is the isomorphism of cells of `F.map f`
at `i`. -/
@[simp]
theorem cellMap_rfl {j k : J} (f : j ⟶ k) (i : (F.obj j).ι) :
    cellMap F f (rfl : (F.map f).map i = _) = (F.map f).iso i := by
  simp [cellMap_def]

/-- The isomorphisms of cells along equal morphisms of the index category agree. -/
theorem cellMap_congr {j k : J} {f g : j ⟶ k} (hfg : f = g) {i : (F.obj j).ι}
    {i' : (F.obj k).ι} (hf : (F.map f).map i = i') (hg : (F.map g).map i = i') :
    cellMap F f hf = cellMap F g hg := by
  subst hfg
  rfl

/-- The isomorphism of cells along `f` to `i'`, followed by the isomorphism `eqToHom` along
`i' = i''`, is the isomorphism of cells along `f` to `i''`. -/
@[reassoc (attr := simp)]
theorem cellMap_comp_eqToHom {j k : J} (f : j ⟶ k) {i : (F.obj j).ι} {i' i'' : (F.obj k).ι}
    (h : (F.map f).map i = i') (e : i' = i'') :
    cellMap F f h ≫ eqToHom (congrArg (F.obj k).cell e) = cellMap F f (h.trans e) := by
  subst e
  simp

/-- The isomorphism of cells along an identity is the isomorphism `eqToHom`. -/
@[simp]
theorem cellMap_id {j : J} {i i' : (F.obj j).ι} (h : (F.map (𝟙 j)).map i = i') :
    cellMap F (𝟙 j) h = eqToHom (congrArg (F.obj j).cell (by simpa using h)) := by
  subst h
  simp only [cellMap_rfl, Hom.congr_iso (F.map_id j), id_iso]
  exact Category.id_comp _

/-- The isomorphisms of cells along morphisms of the index category compose. -/
@[reassoc (attr := simp)]
theorem cellMap_comp {j k l : J} (f : j ⟶ k) (g : k ⟶ l) {i : (F.obj j).ι} {i' : (F.obj k).ι}
    {i'' : (F.obj l).ι} (hf : (F.map f).map i = i') (hg : (F.map g).map i' = i'') :
    cellMap F f hf ≫ cellMap F g hg =
      cellMap F (f ≫ g) (by rw [F.map_comp, comp_map, hf, hg]) := by
  subst hf hg
  rw [cellMap_rfl, cellMap_rfl, cellMap_def]
  -- Replace `F.map (f ≫ g)` by the composite, whose map of indices is the composite by definition.
  have key : ∀ (φ : F.obj j ⟶ F.obj l) (_ : φ = F.map f ≫ F.map g)
      (p : φ.map i = (F.map g).map ((F.map f).map i)),
      (F.map f).iso i ≫ (F.map g).iso ((F.map f).map i) =
        (φ.iso i : (F.obj j).cell i ⟶ _) ≫ eqToHom (congrArg (F.obj l).cell p) := by
    rintro φ rfl _
    exact (Category.comp_id _).symm
  exact key _ (F.map_comp f g) (by rw [F.map_comp, comp_map])

/-- The face index of `i` at `s` is sent by `F.map f` to the face index of `i'` at the image of
`s` under the isomorphism of cells along `f`. -/
theorem map_faceIdx_cellMap {j k : J} (f : j ⟶ k) {i : (F.obj j).ι} {i' : (F.obj k).ι}
    (h : (F.map f).map i = i') (s : ((F.obj j).cell i).Idx) :
    (F.map f).map ((F.obj j).faceIdx i s) = (F.obj k).faceIdx i' ((cellMap F f h).idxIso s) := by
  subst h
  simp

/-- The isomorphisms of cells along a morphism of the index category are compatible with the face
identifications: the identification of the face of the cell of `i` at `s`, followed by the
isomorphism of cells along `f` at the face index, is the face at `s` of the isomorphism of cells
along `f` at `i`, followed by the identification of the face at the image of `s`. -/
theorem faceIso_comp_cellMap {j k : J} (f : j ⟶ k) {i : (F.obj j).ι} {i' : (F.obj k).ι}
    (h : (F.map f).map i = i') (s : ((F.obj j).cell i).Idx) :
    (F.obj j).faceIso i s ≫ cellMap F f (map_faceIdx_cellMap F f h s) =
      (cellMap F f h).face s ≫ (F.obj k).faceIso i' ((cellMap F f h).idxIso s) := by
  subst h
  -- Replace `cellMap F f rfl` by the isomorphism of cells of `F.map f`, which it equals.
  have key : ∀ (c : (F.obj j).cell i ⟶ (F.obj k).cell ((F.map f).map i))
      (_ : c = (F.map f).iso i)
      (p : (F.map f).map ((F.obj j).faceIdx i s) = (F.obj k).faceIdx _ (c.idxIso s)),
      (F.obj j).faceIso i s ≫ cellMap F f p =
        c.face s ≫ (F.obj k).faceIso ((F.map f).map i) (c.idxIso s) := by
    rintro c rfl p
    rw [cellMap_def, ← Category.assoc, Hom.faceIso_comp_iso]
    simp
  exact key _ (cellMap_rfl F f i) _

variable [IsFilteredOrEmpty J]

/-- In a filtered diagram of MF-sets, the comparison of two cells through a common image does not
depend on the cospan of the index category along which it is taken: for indices `i` of `F.obj j`
and `i'` of `F.obj j'` sent to a common index by `f : j ⟶ k` and `g : j' ⟶ k`, and by
`f' : j ⟶ k'` and `g' : j' ⟶ k'`, the two composites of an isomorphism of cells with the inverse
of another agree. -/
theorem cellMap_comp_inv_cellMap_eq {j j' k k' : J} {i : (F.obj j).ι} {i' : (F.obj j').ι}
    (f : j ⟶ k) (g : j' ⟶ k) (f' : j ⟶ k') (g' : j' ⟶ k') {x : (F.obj k).ι}
    {x' : (F.obj k').ι} (hf : (F.map f).map i = x) (hg : (F.map g).map i' = x)
    (hf' : (F.map f').map i = x') (hg' : (F.map g').map i' = x') :
    cellMap F f hf ≫ inv (cellMap F g hg) = cellMap F f' hf' ≫ inv (cellMap F g' hg') := by
  obtain ⟨s, α, β, hα, hβ⟩ := IsFiltered.bowtie f f' g g'
  -- Push both cospans forward to the common index `(F.map (f ≫ α)).map i` of `F.obj s`.
  have ha : (F.map α).map x = (F.map (f ≫ α)).map i := by rw [F.map_comp, comp_map, hf]
  have hb : (F.map β).map x' = (F.map (f ≫ α)).map i := by
    rw [hα, F.map_comp, comp_map, hf']
  have e : ∀ {A B C D : PLCell.{u}} (a : A ⟶ C) (b : B ⟶ C) (c : C ⟶ D),
      a ≫ inv b = (a ≫ c) ≫ inv (b ≫ c) := fun a b c => by simp
  rw [e _ _ (cellMap F α ha), e _ _ (cellMap F β hb)]
  simp only [cellMap_comp]
  rw [cellMap_congr F hα _ (by rw [← hα])]
  congr 1
  rw [IsIso.inv_eq_inv]
  exact cellMap_congr F hβ _ _

/-- In a filtered diagram `F` of MF-sets, the **comparison isomorphism** of cells between an index
`i` of `F.obj j` and an index `i'` of `F.obj j'` that have a common image
`(F.map f).map i = (F.map g).map i'` under some `f : j ⟶ k` and `g : j' ⟶ k`, that is, the same
image in the colimit of the types of indices: the isomorphism of cells of `F.map f` at `i`,
followed by the inverse of that of `F.map g` at `i'`, along a cospan `(f, g)` chosen in `h`. It
does not depend on the cospan (`SymplecticGeometry.MFSet.cellComparison_eq`). -/
def cellComparison {j j' : J} {i : (F.obj j).ι} {i' : (F.obj j').ι}
    (h : ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k), (F.map f).map i = (F.map g).map i') :
    (F.obj j).cell i ⟶ (F.obj j').cell i' :=
  cellMap F h.choose_spec.choose rfl ≫
    inv (cellMap F h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.symm)

/-- The comparison isomorphism of cells is the composite along any cospan of the index category
that sends the two indices to a common index. -/
theorem cellComparison_eq {j j' k : J} {i : (F.obj j).ι} {i' : (F.obj j').ι}
    (h : ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k), (F.map f).map i = (F.map g).map i')
    (f : j ⟶ k) (g : j' ⟶ k) {x : (F.obj k).ι} (hf : (F.map f).map i = x)
    (hg : (F.map g).map i' = x) :
    cellComparison F h = cellMap F f hf ≫ inv (cellMap F g hg) :=
  cellMap_comp_inv_cellMap_eq F _ _ _ _ _ _ _ _

/-- The comparison isomorphism of cells, followed by the isomorphism of cells along `g`, is the
isomorphism of cells along `f`, for any cospan `(f, g)` of the index category that sends the two
indices to a common index. -/
@[reassoc]
theorem cellComparison_comp_cellMap {j j' k : J} {i : (F.obj j).ι} {i' : (F.obj j').ι}
    (h : ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k), (F.map f).map i = (F.map g).map i')
    (f : j ⟶ k) (g : j' ⟶ k) {x : (F.obj k).ι} (hf : (F.map f).map i = x)
    (hg : (F.map g).map i' = x) :
    cellComparison F h ≫ cellMap F g hg = cellMap F f hf := by
  rw [cellComparison_eq F h f g hf hg, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

/-- The comparison isomorphism of the cell of `i` with itself is the identity. -/
@[simp]
theorem cellComparison_self {j : J} {i : (F.obj j).ι}
    (h : ∃ (k : J) (f : j ⟶ k) (g : j ⟶ k), (F.map f).map i = (F.map g).map i) :
    cellComparison F h = 𝟙 _ := by
  rw [cellComparison_eq F h (𝟙 j) (𝟙 j) rfl rfl, IsIso.hom_inv_id]

/-- The comparison isomorphism of the cell of `i` with the cell of its image under `F.map f` is
the isomorphism of cells of `F.map f` at `i`. -/
@[simp]
theorem cellComparison_map {j k : J} (f : j ⟶ k) {i : (F.obj j).ι}
    (h : ∃ (l : J) (f' : j ⟶ l) (g : k ⟶ l),
      (F.map f').map i = (F.map g).map ((F.map f).map i)) :
    cellComparison F h = (F.map f).iso i := by
  rw [cellComparison_eq F h f (𝟙 k) rfl (by simp), cellMap_id, cellMap_rfl, inv_eqToHom,
    eqToHom_refl, Category.comp_id]

/-- The comparison isomorphisms of cells compose. -/
@[reassoc]
theorem cellComparison_comp {j j' j'' : J} {i : (F.obj j).ι} {i' : (F.obj j').ι}
    {i'' : (F.obj j'').ι}
    (h : ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k), (F.map f).map i = (F.map g).map i')
    (h' : ∃ (k : J) (f : j' ⟶ k) (g : j'' ⟶ k), (F.map f).map i' = (F.map g).map i'')
    (h'' : ∃ (k : J) (f : j ⟶ k) (g : j'' ⟶ k), (F.map f).map i = (F.map g).map i'') :
    cellComparison F h ≫ cellComparison F h' = cellComparison F h'' := by
  obtain ⟨k, f, g, hfg⟩ := id h
  obtain ⟨k', f', g', hfg'⟩ := id h'
  obtain ⟨l, u, u', hu⟩ := IsFiltered.span g f'
  -- Compare all three through the common image `(F.map (g ≫ u)).map i'` in `F.obj l`.
  have h₁ : (F.map (f ≫ u)).map i = (F.map (g ≫ u)).map i' := by
    rw [F.map_comp, F.map_comp, comp_map, comp_map, hfg]
  have h₂ : (F.map (f' ≫ u')).map i' = (F.map (g ≫ u)).map i' := by rw [hu]
  have h₃ : (F.map (g' ≫ u')).map i'' = (F.map (g ≫ u)).map i' := by
    rw [hu, F.map_comp, F.map_comp, comp_map, comp_map, hfg']
  rw [cellComparison_eq F h (f ≫ u) (g ≫ u) h₁ rfl,
    cellComparison_eq F h' (f' ≫ u') (g' ≫ u') h₂ h₃,
    cellComparison_eq F h'' (f ≫ u) (g' ≫ u') h₁ h₃, cellMap_congr F hu rfl h₂]
  simp


/-- The face indices of `i` at `s` and of `i'` at the image of `s` under the comparison
isomorphism have a common image under a cospan of the index category: in the colimit of the
types of indices they agree. -/
theorem exists_map_faceIdx_eq_map_faceIdx_cellComparison {j j' : J} {i : (F.obj j).ι}
    {i' : (F.obj j').ι}
    (h : ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k), (F.map f).map i = (F.map g).map i')
    (s : ((F.obj j).cell i).Idx) :
    ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k), (F.map f).map ((F.obj j).faceIdx i s) =
      (F.map g).map ((F.obj j').faceIdx i' ((cellComparison F h).idxIso s)) := by
  obtain ⟨k, f, g, hfg⟩ := id h
  have hc : cellComparison F h ≫ cellMap F g hfg.symm = cellMap F f rfl :=
    cellComparison_comp_cellMap F h f g rfl hfg.symm
  refine ⟨k, f, g, ?_⟩
  rw [map_faceIdx_cellMap F f rfl, map_faceIdx_cellMap F g hfg.symm, ← hc, PLCell.comp_idxIso,
    OrderIso.trans_apply]

/-- The comparison isomorphisms of cells are compatible with the face identifications: the
identification of the face of the cell of `i` at `s`, followed by the comparison isomorphism of
the face indices, is the face at `s` of the comparison isomorphism of `i` and `i'`, followed by
the identification of the face of the cell of `i'` at the image of `s`. -/
theorem faceIso_comp_cellComparison {j j' : J} {i : (F.obj j).ι} {i' : (F.obj j').ι}
    (h : ∃ (k : J) (f : j ⟶ k) (g : j' ⟶ k), (F.map f).map i = (F.map g).map i')
    (s : ((F.obj j).cell i).Idx) :
    (F.obj j).faceIso i s ≫
        cellComparison F (exists_map_faceIdx_eq_map_faceIdx_cellComparison F h s) =
      (cellComparison F h).face s ≫
        (F.obj j').faceIso i' ((cellComparison F h).idxIso s) := by
  obtain ⟨k, f, g, hfg⟩ := id h
  have hc : cellComparison F h ≫ cellMap F g hfg.symm = cellMap F f rfl :=
    cellComparison_comp_cellMap F h f g rfl hfg.symm
  have hu : (cellMap F g hfg.symm).idxIso ((cellComparison F h).idxIso s) =
      (cellMap F f rfl).idxIso s := by
    rw [← hc, PLCell.comp_idxIso, OrderIso.trans_apply]
  have hB := (map_faceIdx_cellMap F g hfg.symm ((cellComparison F h).idxIso s)).trans
    (congrArg ((F.obj k).faceIdx _) hu)
  rw [cellComparison_eq F _ f g (map_faceIdx_cellMap F f rfl s) hB,
    reassoc_of% faceIso_comp_cellMap, ← cancel_mono (cellMap F g hB), Category.assoc,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id, ← cellMap_comp_eqToHom F g
      (map_faceIdx_cellMap F g hfg.symm _) (congrArg ((F.obj k).faceIdx _) hu)]
  simp only [Category.assoc]
  rw [reassoc_of% faceIso_comp_cellMap,
    eqToHom_naturality (C := PLCell.{u}) ((F.obj k).faceIso _) hu]
  -- What is left is the face at `s` of the composite `cellMap F f rfl`, read through `face_comp`.
  have key : ∀ (a : (F.obj j).cell i ⟶ (F.obj k).cell ((F.map f).map i))
      (_ : cellComparison F h ≫ cellMap F g hfg.symm = a)
      (e : (cellMap F g hfg.symm).idxIso ((cellComparison F h).idxIso s) = a.idxIso s),
      a.face s ≫ (F.obj k).faceIso _ (a.idxIso s) =
        (cellComparison F h).face s ≫
          (cellMap F g hfg.symm).face ((cellComparison F h).idxIso s) ≫
            eqToHom (congrArg ((F.obj k).cell _).face e) ≫ (F.obj k).faceIso _ (a.idxIso s) := by
    rintro a rfl e
    rw [PLCell.Iso.face_comp, Category.assoc, Category.assoc]
  exact key _ hc hu

end Filtered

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

/-! ### The standard simplicial MF-set -/

/-- The **standard simplicial MF-set**: its indices are the natural numbers, the cell of `n` is
the standard simplex `PLCell.simplex n`, and the face of `PLCell.simplex n` at a nonempty set `V`
of vertices has the index `V.card - 1`, with which it is identified through
`PLCell.simplexFaceIso n V`, the isomorphism that keeps the order of the vertices.

As for `PLCell.simplex`, the body is exposed and `implicit_reducible`, so that a natural number
is accepted as an index and `(simplicial.cell n).Idx` unfolds to `(PLCell.simplex n).Idx` when
implicit arguments are unified. -/
@[expose, implicit_reducible]
def simplicial : MFSet.{0} where
  ι := ℕ
  cell := PLCell.simplex
  faceIdx _ V := V.val.card - 1
  faceIso := PLCell.simplexFaceIso
  faceIdx_top _ := (PLCell.simplex_dim ⊤).symm.trans PLCell.simplex_dim_top
  faceIso_top n := by
    rw [← PLCell.simplexFaceIso_top_comp_eqToHom, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
  faceIdx_faceIdx n V W := congrArg (· - 1) (PLCell.card_coe_simplexFaceIso_idxIso_apply V W)
  faceIso_faceIso n V W := PLCell.simplexFaceIso_face_comp_simplexFaceIso V W

/-- The indices of the standard simplicial MF-set are the natural numbers. -/
@[simp]
theorem simplicial_ι : simplicial.ι = ℕ :=
  (rfl)

/-- The cell of `n` in the standard simplicial MF-set is the standard `n`-simplex. -/
@[simp]
theorem simplicial_cell (n : ℕ) : simplicial.cell n = PLCell.simplex n :=
  (rfl)

/-- In the standard simplicial MF-set, the face of the standard `n`-simplex at a nonempty set `V`
of vertices has the index `V.card - 1`. -/
@[simp]
theorem simplicial_faceIdx (n : ℕ) (V : (PLCell.simplex n).Idx) :
    simplicial.faceIdx n V = V.val.card - 1 :=
  (rfl)

/-- In the standard simplicial MF-set, the face of the standard `n`-simplex at `V` is identified
with the standard simplex of dimension `V.card - 1` by `PLCell.simplexFaceIso n V`. -/
@[simp]
theorem simplicial_faceIso (n : ℕ) (V : (PLCell.simplex n).Idx) :
    simplicial.faceIso n V = PLCell.simplexFaceIso n V :=
  (rfl)

/-! ### Pushouts along morphisms injective on indices -/

section Pushout

/-- The indices of the pushout of `f : X ⟶ Y` and of a morphism `X ⟶ Z`: those of `Y` outside the
range of `f.map`, and those of `Z`. -/
abbrev PushoutIdx {X : MFSet.{u}} (f : X ⟶ Y) (Z : MFSet.{u}) : Type u :=
  {j : Y.ι // j ∉ Set.range f.map} ⊕ Z.ι

/-- The cell of an index of the pushout: the cell of `Y` or of `Z` that it comes from. It is
reducible, so that the cell of `.inl j` unfolds to `Y.cell j.val` and that of `.inr k` to
`Z.cell k` when implicit arguments are unified. -/
@[expose, reducible]
def pushoutCell {X : MFSet.{u}} (f : X ⟶ Y) (Z : MFSet.{u}) : PushoutIdx f Z → PLCell.{u}
  | .inl j => Y.cell j.val
  | .inr k => Z.cell k

variable {X : MFSet.{u}} (f : X ⟶ Y) (g : X ⟶ Z)

open Classical in
/-- The index in the pushout of an index `j` of `Y`, with the isomorphism of cells from the cell of
`j` to its cell. For `j` in the range of `f.map`, with a chosen preimage `x`, it is the index of
`g.map x`, through the inverse of `f.iso x` followed by `g.iso x`; the preimage is unique when
`f.map` is injective. For `j` outside the range of `f.map`, it is the index `j` itself, through
the identity. -/
def pushoutInlData (j : Y.ι) : Σ p : PushoutIdx f Z, Y.cell j ⟶ pushoutCell f Z p :=
  if h : j ∈ Set.range f.map then
    ⟨.inr (g.map h.choose),
      eqToHom (congrArg Y.cell h.choose_spec.symm) ≫ inv (f.iso h.choose) ≫ g.iso h.choose⟩
  else ⟨.inl ⟨j, h⟩, 𝟙 _⟩

/-- When `f.map` is injective, the index `f.map x` goes to the index of `g.map x` in the pushout,
through the inverse of `f.iso x` followed by `g.iso x`. -/
@[simp]
theorem pushoutInlData_map (hf : Function.Injective f.map) (x : X.ι) :
    pushoutInlData f g (f.map x) = ⟨.inr (g.map x), inv (f.iso x) ≫ g.iso x⟩ := by
  have key : ∀ c (e : f.map c = f.map x),
      (⟨.inr (g.map c), eqToHom (congrArg Y.cell e.symm) ≫ inv (f.iso c) ≫ g.iso c⟩ :
        Σ p : PushoutIdx f Z, Y.cell (f.map x) ⟶ pushoutCell f Z p) =
        ⟨.inr (g.map x), inv (f.iso x) ≫ g.iso x⟩ := by
    intro c e
    obtain rfl := hf e
    simp
  have h : f.map x ∈ Set.range f.map := ⟨x, rfl⟩
  rw [pushoutInlData, dite_eq_left h]
  exact key _ h.choose_spec

/-- An index outside the range of `f.map` goes to itself in the pushout, through the identity. -/
@[simp]
theorem pushoutInlData_of_notMem {j : Y.ι} (h : j ∉ Set.range f.map) :
    pushoutInlData f g j = ⟨.inl ⟨j, h⟩, 𝟙 _⟩ := by
  rw [pushoutInlData, dite_eq_right h]

/-- The identity of the cell of an index `j` of `Y` outside the range of `f.map`, read as an
isomorphism to the cell of `j` in the pushout, is the identity on strata. -/
private theorem pushoutCell_inl_idxIso_id {j : Y.ι} (h : j ∉ Set.range f.map)
    (s : (Y.cell j).Idx) :
    PLCell.Iso.idxIso (X := Y.cell j) (Y := pushoutCell f Z (.inl ⟨j, h⟩)) (𝟙 (Y.cell j)) s =
      s :=
  DFunLike.congr_fun (PLCell.id_idxIso (Y.cell j)) s

/-- When `pushoutInlData f g j = ⟨p, φ⟩`, its isomorphism of cells is `φ`, followed by the
isomorphism `eqToHom` along the equality of the indices. -/
theorem pushoutInlData_snd_eq {j : Y.ι} {p : PushoutIdx f Z}
    {φ : Y.cell j ⟶ pushoutCell f Z p} (h : pushoutInlData f g j = ⟨p, φ⟩) :
    (pushoutInlData f g j).2 =
      φ ≫ eqToHom (congrArg (pushoutCell f Z) (congrArg Sigma.fst h).symm) := by
  generalize pushoutInlData f g j = d at h ⊢
  subst h
  simp

/-- The face index in the pushout: at an index `j` of `Y`, the index in the pushout of the face
index of `j` in `Y`, and that of `Z` at an index of `Z`. -/
@[expose]
def pushoutFaceIdx : (p : PushoutIdx f Z) → (pushoutCell f Z p).Idx → PushoutIdx f Z
  | .inl j, s => (pushoutInlData f g (Y.faceIdx j.val s)).1
  | .inr k, s => .inr (Z.faceIdx k s)

/-- The face identification in the pushout: at an index `j` of `Y`, that of `Y` followed by the
isomorphism of cells of `pushoutInlData` at its face index, and that of `Z` at an index of `Z`. -/
@[expose]
def pushoutFaceIso : (p : PushoutIdx f Z) → (s : (pushoutCell f Z p).Idx) →
    PLCell.Iso ((pushoutCell f Z p).face s) (pushoutCell f Z (pushoutFaceIdx f g p s))
  | .inl j, s => Y.faceIso j.val s ≫ (pushoutInlData f g (Y.faceIdx j.val s)).2
  | .inr k, s => Z.faceIso k s

/-- In the pushout, the face index of an index `j` of `Y` at `s` is the index in the pushout of
the face index of `j` in `Y`. -/
@[simp]
theorem pushoutFaceIdx_inl (j : {j : Y.ι // j ∉ Set.range f.map}) (s : (Y.cell j.val).Idx) :
    pushoutFaceIdx f g (.inl j) s = (pushoutInlData f g (Y.faceIdx j.val s)).1 :=
  (rfl)

/-- In the pushout, the face index of an index `k` of `Z` at `s` is that of `Z`. -/
@[simp]
theorem pushoutFaceIdx_inr (k : Z.ι) (s : (Z.cell k).Idx) :
    pushoutFaceIdx f g (.inr k) s = .inr (Z.faceIdx k s) :=
  (rfl)

/-- In the pushout, the face identification of an index `j` of `Y` at `s` is that of `Y`,
followed by the isomorphism of cells of `pushoutInlData` at its face index. -/
@[simp]
theorem pushoutFaceIso_inl (j : {j : Y.ι // j ∉ Set.range f.map}) (s : (Y.cell j.val).Idx) :
    pushoutFaceIso f g (.inl j) s =
      Y.faceIso j.val s ≫ (pushoutInlData f g (Y.faceIdx j.val s)).2 :=
  (rfl)

/-- In the pushout, the face identification of an index `k` of `Z` at `s` is that of `Z`. -/
@[simp]
theorem pushoutFaceIso_inr (k : Z.ι) (s : (Z.cell k).Idx) :
    pushoutFaceIso f g (.inr k) s = Z.faceIso k s :=
  (rfl)

/-- The indices given by `pushoutInlData` are compatible with the face indices: the face index in
the pushout of the index of `j`, at the image of `s`, is the index of the face index of `j` at
`s`. -/
theorem pushoutFaceIdx_inlData (hf : Function.Injective f.map) (j : Y.ι) (s : (Y.cell j).Idx) :
    pushoutFaceIdx f g (pushoutInlData f g j).1 ((pushoutInlData f g j).2.idxIso s) =
      (pushoutInlData f g (Y.faceIdx j s)).1 := by
  by_cases h : j ∈ Set.range f.map
  · obtain ⟨x, rfl⟩ := h
    obtain ⟨s, rfl⟩ := (f.iso x).idxIso.surjective s
    rw [pushoutInlData_map f g hf, ← f.map_faceIdx, pushoutInlData_map f g hf]
    simp [pushoutFaceIdx]
  · rw [pushoutInlData_of_notMem f g h]
    exact congrArg (fun u => (pushoutInlData f g (Y.faceIdx j u)).1)
      (pushoutCell_inl_idxIso_id f h s)

/-- The isomorphisms of cells given by `pushoutInlData` are compatible with the face
identifications, up to the cast along the equality of `pushoutFaceIdx_inlData`. -/
theorem pushoutFaceIso_inlData (hf : Function.Injective f.map) (j : Y.ι) (s : (Y.cell j).Idx)
    (h : pushoutFaceIdx f g (pushoutInlData f g j).1 ((pushoutInlData f g j).2.idxIso s) =
      (pushoutInlData f g (Y.faceIdx j s)).1) :
    Y.faceIso j s ≫ (pushoutInlData f g (Y.faceIdx j s)).2 =
      (pushoutInlData f g j).2.face s ≫
        pushoutFaceIso f g (pushoutInlData f g j).1 ((pushoutInlData f g j).2.idxIso s) ≫
          eqToHom (congrArg (pushoutCell f Z) h) := by
  by_cases hj : j ∈ Set.range f.map
  · obtain ⟨x, rfl⟩ := hj
    obtain ⟨s, rfl⟩ := (f.iso x).idxIso.surjective s
    revert h
    rw [pushoutInlData_map f g hf x]
    dsimp only [pushoutFaceIso, pushoutFaceIdx, pushoutCell]
    intro h
    -- Move `f.iso` across the face identifications of `Y`, cancel it with its inverse, and move
    -- `g.iso` across those of `Z`.
    rw [dcongr_arg (fun j => (pushoutInlData f g j).2) (f.map_faceIdx x s).symm,
      pushoutInlData_snd_eq f g (pushoutInlData_map f g hf _)]
    have key : Y.faceIso (f.map x) ((f.iso x).idxIso s) ≫
        eqToHom (congrArg Y.cell (f.map_faceIdx x s).symm) =
          inv ((f.iso x).face s) ≫ X.faceIso x s ≫ f.iso (X.faceIdx x s) := by
      rw [IsIso.eq_inv_comp, f.faceIso_comp_iso]
    rw [reassoc_of% key]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    rw [reassoc_of% g.faceIso_comp_iso, PLCell.Iso.face_comp, PLCell.Iso.face_inv]
    simp only [Category.assoc]
    rw [← eqToHom_naturality_assoc (C := PLCell.{u}) (fun s => PLCell.Iso.face (g.iso x) s)
      (by simp : s = PLCell.Iso.idxIso (inv (C := PLCell.{u}) (f.iso x)) ((f.iso x).idxIso s))]
    simp only [eqToHom_trans_assoc]
    rw [← eqToHom_naturality_assoc (C := PLCell.{u}) (Z.faceIso (g.map x))
      (by simp : (g.iso x).idxIso s =
        PLCell.Iso.idxIso (inv (C := PLCell.{u}) (f.iso x) ≫ g.iso x) ((f.iso x).idxIso s))]
    -- What is left differs only by `eqToHom`, whose types are written with `pushoutCell` on one
    -- side and with the cells of `Z` on the other, so they are compared by `exact`.
    congr 3
    exact (eqToHom_trans (C := PLCell.{u}) _ _).trans (eqToHom_trans (C := PLCell.{u}) _ _).symm
  · revert h
    rw [pushoutInlData_of_notMem f g hj]
    intro h
    simp only [PLCell.Iso.face_id]
    -- `pushoutFaceIso` at `.inl ⟨j, hj⟩` and `s` is `Y.faceIso j s ≫ (pushoutInlData f g _).2` by
    -- definition; the `eqToHom` are compared by `exact`, as their types are written differently.
    exact ((eqToHom_naturality_assoc (C := PLCell.{u}) (pushoutFaceIso f g (.inl ⟨j, hj⟩))
      (pushoutCell_inl_idxIso_id f hj s).symm _).symm.trans ((congrArg _
        ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _))).symm

/-- The **pushout** of morphisms of MF-sets `f : X ⟶ Y` and `g : X ⟶ Z` with `f.map` injective:
the MF-set obtained by gluing `Y` onto `Z` along `X`. Its indices are those of `Y` outside the
range of `f.map` and those of `Z`, each with its cell; the face identifications are those of `Y`
followed, at a face index `f.map x`, by the inverse of `f.iso x` and by `g.iso x`, and those of
`Z`.

It is reducible, so that its indices and cells unfold to `PushoutIdx` and `pushoutCell` when
implicit arguments are unified. -/
@[expose, reducible]
def pushout (hf : Function.Injective f.map) : MFSet.{u} where
  ι := PushoutIdx f Z
  cell := pushoutCell f Z
  faceIdx := pushoutFaceIdx f g
  faceIso := pushoutFaceIso f g
  faceIdx_top
    | .inl j => by
      dsimp only [pushoutFaceIdx, pushoutCell]
      rw [faceIdx_top, pushoutInlData_of_notMem f g j.property]
    | .inr k => congrArg Sum.inr (Z.faceIdx_top k)
  faceIso_top
    | .inl j => by
      have h : Y.faceIso j.val ⊤ ≫ (pushoutInlData f g (Y.faceIdx j.val ⊤)).2 =
          (Y.cell j.val).faceTopIso ≫
            eqToHom (congrArg (pushoutCell f Z)
              (show Sum.inl j = (pushoutInlData f g (Y.faceIdx j.val ⊤)).1 by
                rw [faceIdx_top, pushoutInlData_of_notMem f g j.property])) := by
        rw [dcongr_arg (fun j => (pushoutInlData f g j).2) (Y.faceIdx_top j.val),
          pushoutInlData_snd_eq f g (pushoutInlData_of_notMem f g j.property), Y.faceIso_top]
        simp only [Category.id_comp, Category.assoc, eqToHom_trans]
      exact h
    | .inr k => Z.faceIso_top k
  faceIdx_faceIdx
    | .inl j, s, t => by
      have h : pushoutFaceIdx f g (pushoutInlData f g (Y.faceIdx j.val s)).1
            ((Y.faceIso j.val s ≫ (pushoutInlData f g (Y.faceIdx j.val s)).2).idxIso t) =
          (pushoutInlData f g (Y.faceIdx j.val t.val)).1 := by
        rw [PLCell.comp_idxIso, OrderIso.trans_apply, pushoutFaceIdx_inlData f g hf,
          Y.faceIdx_faceIdx]
      exact h
    | .inr k, s, t => congrArg Sum.inr (Z.faceIdx_faceIdx k s t)
  faceIso_faceIso
    | .inl ⟨j, hj⟩, s, t => by
      -- Move the isomorphism of cells of `pushoutInlData` at the face index of `j` at `s` across
      -- the face identifications of the pushout, then use the strict transitivity in `Y`.
      have e : pushoutFaceIdx f g (pushoutInlData f g (Y.faceIdx j s)).1
            ((Y.faceIso j s ≫ (pushoutInlData f g (Y.faceIdx j s)).2).idxIso t) =
          (pushoutInlData f g (Y.faceIdx j t.val)).1 := by
        rw [PLCell.comp_idxIso, OrderIso.trans_apply, pushoutFaceIdx_inlData f g hf,
          Y.faceIdx_faceIdx]
      have h : (Y.faceIso j s ≫ (pushoutInlData f g (Y.faceIdx j s)).2).face t ≫
            pushoutFaceIso f g (pushoutInlData f g (Y.faceIdx j s)).1
              ((Y.faceIso j s ≫ (pushoutInlData f g (Y.faceIdx j s)).2).idxIso t) ≫
            eqToHom (congrArg (pushoutCell f Z) e) =
          (Y.cell j).faceFaceIso s t ≫ Y.faceIso j t.val ≫
            (pushoutInlData f g (Y.faceIdx j t.val)).2 := by
        set m := Y.faceIdx j s
        set t' := (Y.faceIso j s).idxIso t
        have key : (pushoutInlData f g m).2.face t' ≫
            pushoutFaceIso f g (pushoutInlData f g m).1 ((pushoutInlData f g m).2.idxIso t') =
              Y.faceIso m t' ≫ (pushoutInlData f g (Y.faceIdx m t')).2 ≫
                eqToHom (congrArg (pushoutCell f Z) (pushoutFaceIdx_inlData f g hf m t').symm) := by
          rw [reassoc_of% pushoutFaceIso_inlData f g hf m t' (pushoutFaceIdx_inlData f g hf m t')]
          simp
        rw [PLCell.Iso.face_comp]
        simp only [Category.assoc]
        rw [← eqToHom_naturality_assoc (C := PLCell.{u})
            (pushoutFaceIso f g (pushoutInlData f g m).1)
            (by rw [PLCell.comp_idxIso, OrderIso.trans_apply] :
              (pushoutInlData f g m).2.idxIso t' =
                (Y.faceIso j s ≫ (pushoutInlData f g m).2).idxIso t),
          reassoc_of% key, dcongr_arg (fun j => (pushoutInlData f g j).2) (Y.faceIdx_faceIdx j s t)]
        simp only [Category.assoc]
        rw [reassoc_of% (Y.faceIso_faceIso j s t)]
        simp
      exact h
    | .inr k, s, t => Z.faceIso_faceIso k s t

namespace pushout

/-- The morphism from `Y` to the pushout of `f : X ⟶ Y` and `g : X ⟶ Z`: an index of `Y` outside
the range of `f.map` goes to itself, and `f.map x` goes to the index of `g.map x`, through the
inverse of `f.iso x` followed by `g.iso x`. -/
@[expose, reducible]
def inl (hf : Function.Injective f.map) : Y ⟶ pushout f g hf where
  map j := (pushoutInlData f g j).1
  iso j := (pushoutInlData f g j).2
  map_faceIdx j s := (pushoutFaceIdx_inlData f g hf j s).symm
  faceIso_comp_iso j s := pushoutFaceIso_inlData f g hf j s (pushoutFaceIdx_inlData f g hf j s)

/-- The morphism from `Z` to the pushout of `f : X ⟶ Y` and `g : X ⟶ Z`: each index of `Z` goes to
itself, through the identity of its cell. -/
@[expose, reducible]
def inr (hf : Function.Injective f.map) : Z ⟶ pushout f g hf where
  map k := .inr k
  iso k := 𝟙 (Z.cell k)
  -- The face indices and identifications of the pushout at `.inr k` are those of `Z` at `k`, so
  -- the axioms are those of the identity of `Z`.
  map_faceIdx k s := congrArg Sum.inr ((Hom.id Z).map_faceIdx k s)
  faceIso_comp_iso k s := (Hom.id Z).faceIso_comp_iso k s

@[simp]
theorem inl_map (hf : Function.Injective f.map) (j : Y.ι) :
    (inl f g hf).map j = (pushoutInlData f g j).1 :=
  (rfl)

@[simp]
theorem inl_iso (hf : Function.Injective f.map) (j : Y.ι) :
    (inl f g hf).iso j = (pushoutInlData f g j).2 :=
  (rfl)

@[simp]
theorem inr_map (hf : Function.Injective f.map) (k : Z.ι) :
    (inr f g hf).map k = .inr k :=
  (rfl)

@[simp]
theorem inr_iso (hf : Function.Injective f.map) (k : Z.ι) :
    (inr f g hf).iso k = 𝟙 (Z.cell k) :=
  (rfl)

/-- The square of the pushout commutes: `f ≫ inl = g ≫ inr`. -/
theorem condition (hf : Function.Injective f.map) : f ≫ inl f g hf = g ≫ inr f g hf := by
  refine hom_ext (fun x => congrArg Sigma.fst (pushoutInlData_map f g hf x)) fun x => ?_
  rw [comp_iso, comp_iso, inl_iso, inr_iso, pushoutInlData_snd_eq f g (pushoutInlData_map f g hf x)]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, Category.comp_id]
  exact (Category.assoc _ _ _).trans ((congrArg _ (eqToHom_trans _ _)).trans (Category.comp_id _))

end pushout

variable {V : MFSet.{u}} (a : Y ⟶ V) (b : Z ⟶ V)

/-- The map of indices of the morphism out of the pushout given by `a : Y ⟶ V` and `b : Z ⟶ V`:
`a.map` on the indices of `Y`, and `b.map` on those of `Z`. -/
@[expose]
def pushoutDescMap : PushoutIdx f Z → V.ι
  | .inl j => a.map j.val
  | .inr k => b.map k

/-- The isomorphisms of cells of the morphism out of the pushout given by `a : Y ⟶ V` and
`b : Z ⟶ V`: `a.iso` on the indices of `Y`, and `b.iso` on those of `Z`. -/
@[expose]
def pushoutDescIso : (p : PushoutIdx f Z) → pushoutCell f Z p ⟶ V.cell (pushoutDescMap f a b p)
  | .inl j => a.iso j.val
  | .inr k => b.iso k

variable {f g}

/-- When `f ≫ a = g ≫ b`, the map `pushoutDescMap` sends the index in the pushout of an index `j`
of `Y` to `a.map j`. -/
theorem pushoutDescMap_inlData (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b) (j : Y.ι) :
    pushoutDescMap f a b (pushoutInlData f g j).1 = a.map j := by
  by_cases h : j ∈ Set.range f.map
  · obtain ⟨x, rfl⟩ := h
    rw [pushoutInlData_map f g hf]
    exact (congrArg (fun φ : X ⟶ V => φ.map x) w).symm
  · rw [pushoutInlData_of_notMem f g h]
    -- `pushoutDescMap` at `.inl ⟨j, h⟩` is `a.map j` by definition.
    rfl

/-- When `f ≫ a = g ≫ b`, the isomorphism of cells of `pushoutInlData` at `j`, followed by that of
`pushoutDescIso` at its index, is `a.iso j`, up to the cast along `pushoutDescMap_inlData`. -/
theorem pushoutDescIso_inlData (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b) (j : Y.ι)
    (h : pushoutDescMap f a b (pushoutInlData f g j).1 = a.map j) :
    (pushoutInlData f g j).2 ≫ pushoutDescIso f a b (pushoutInlData f g j).1 =
      a.iso j ≫ eqToHom (congrArg V.cell h.symm) := by
  by_cases hj : j ∈ Set.range f.map
  · obtain ⟨x, rfl⟩ := hj
    revert h
    rw [pushoutInlData_map f g hf]
    intro h
    dsimp only [pushoutDescIso, pushoutDescMap, pushoutCell]
    have := Hom.congr_iso w.symm x
    rw [comp_iso, comp_iso] at this
    rw [Category.assoc, this]
    exact (congrArg _ (Category.assoc _ _ _)).trans (IsIso.inv_hom_id_assoc _ _)
  · revert h
    rw [pushoutInlData_of_notMem f g hj]
    intro h
    dsimp only [pushoutDescIso, pushoutDescMap, pushoutCell]
    simp

variable (f g) in
/-- The morphism out of the pushout of `f` and `g` given by morphisms `a : Y ⟶ V` and `b : Z ⟶ V`
with `f ≫ a = g ≫ b`: it is `a` on the indices of `Y` outside the range of `f.map`, and `b` on
those of `Z`. -/
@[expose]
def pushout.desc (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b) : pushout f g hf ⟶ V where
  map := pushoutDescMap f a b
  iso := pushoutDescIso f a b
  map_faceIdx
    | .inl j, s => (pushoutDescMap_inlData a b hf w _).trans (a.map_faceIdx j.val s)
    | .inr k, s => b.map_faceIdx k s
  faceIso_comp_iso
    | .inl ⟨j, _⟩, s => by
      have h : (Y.faceIso j s ≫ (pushoutInlData f g (Y.faceIdx j s)).2) ≫
            pushoutDescIso f a b (pushoutInlData f g (Y.faceIdx j s)).1 =
          (a.iso j).face s ≫ V.faceIso (a.map j) ((a.iso j).idxIso s) ≫
            eqToHom (congrArg V.cell
              ((pushoutDescMap_inlData a b hf w _).trans (a.map_faceIdx j s)).symm) := by
        rw [Category.assoc, pushoutDescIso_inlData a b hf w _ (pushoutDescMap_inlData a b hf w _),
          reassoc_of% a.faceIso_comp_iso]
        simp
      exact h
    | .inr k, s => b.faceIso_comp_iso k s

namespace pushout

variable {a b}

@[simp]
theorem desc_map_inl (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b)
    (j : {j : Y.ι // j ∉ Set.range f.map}) :
    (desc f g a b hf w).map (.inl j) = a.map j.val :=
  (rfl)

@[simp]
theorem desc_map_inr (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b) (k : Z.ι) :
    (desc f g a b hf w).map (.inr k) = b.map k :=
  (rfl)

@[simp]
theorem desc_iso_inl (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b)
    (j : {j : Y.ι // j ∉ Set.range f.map}) :
    (desc f g a b hf w).iso (.inl j) = a.iso j.val :=
  (rfl)

@[simp]
theorem desc_iso_inr (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b) (k : Z.ι) :
    (desc f g a b hf w).iso (.inr k) = b.iso k :=
  (rfl)

@[reassoc (attr := simp)]
theorem inl_desc (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b) :
    inl f g hf ≫ desc f g a b hf w = a :=
  hom_ext (pushoutDescMap_inlData a b hf w) fun j =>
    -- The `eqToHom` are compared by `exact`, since their types are written with `pushoutCell` on
    -- one side and with the cells of `pushout` on the other.
    (congrArg (· ≫ _) (pushoutDescIso_inlData a b hf w j (pushoutDescMap_inlData a b hf w j))).trans
      ((Category.assoc _ _ _).trans
        ((congrArg _ ((eqToHom_trans _ _).trans (eqToHom_refl _ _))).trans (Category.comp_id _)))

@[reassoc (attr := simp)]
theorem inr_desc (hf : Function.Injective f.map) (w : f ≫ a = g ≫ b) :
    inr f g hf ≫ desc f g a b hf w = b :=
  -- On the indices of `Z`, `inr ≫ desc` is `b` by definition.
  hom_ext (fun _ => rfl) fun k => by
    rw [comp_iso, inr_iso, Category.id_comp]
    exact (congrArg _ (eqToHom_refl _ _)).trans (Category.comp_id _)

/-- Two morphisms out of the pushout are equal when their composites with `inl` and with `inr`
are. -/
@[ext 1100]
theorem hom_ext (hf : Function.Injective f.map) {φ ψ : pushout f g hf ⟶ V}
    (hl : inl f g hf ≫ φ = inl f g hf ≫ ψ) (hr : inr f g hf ≫ φ = inr f g hf ≫ ψ) : φ = ψ := by
  have hmap : ∀ p, φ.map p = ψ.map p
    | .inl j => by
      have := congrArg (fun χ : Y ⟶ V => χ.map j.val) hl
      simp only [comp_map, pushoutInlData_of_notMem f g j.property] at this
      exact this
    | .inr k => congrArg (fun χ : Z ⟶ V => χ.map k) hr
  refine MFSet.hom_ext hmap fun p => ?_
  rcases p with j | k
  · have key : ∀ h : φ.map (pushoutInlData f g j.val).1 = ψ.map (pushoutInlData f g j.val).1,
        (pushoutInlData f g j.val).2 ≫ φ.iso (pushoutInlData f g j.val).1 ≫
          eqToHom (congrArg V.cell h) =
        (pushoutInlData f g j.val).2 ≫ ψ.iso (pushoutInlData f g j.val).1 := fun h => by
      have := Hom.congr_iso hl.symm j.val
      simp only [comp_iso] at this
      exact (Category.assoc _ _ _).symm.trans this.symm
    rw [pushoutInlData_of_notMem f g j.property] at key
    exact (Category.id_comp _).symm.trans ((key (hmap _)).trans (Category.id_comp _))
  · have := Hom.congr_iso hr.symm k
    simp only [comp_iso, Category.id_comp] at this
    exact this.symm

variable (f g) in
/-- The pushout cocone of `f : X ⟶ Y` and `g : X ⟶ Z` with `f.map` injective, with the morphisms
`inl` and `inr`. -/
def cocone (hf : Function.Injective f.map) : Limits.PushoutCocone f g :=
  Limits.PushoutCocone.mk (inl f g hf) (inr f g hf) (condition f g hf)

variable (f g) in
/-- The pushout cocone of morphisms of MF-sets `f : X ⟶ Y` and `g : X ⟶ Z` with `f.map` injective
is a colimit: the gluing `pushout f g hf` is the pushout in the category of MF-sets. -/
def isColimit (hf : Function.Injective f.map) : Limits.IsColimit (cocone f g hf) :=
  Limits.PushoutCocone.IsColimit.mk _ (fun s => desc f g s.inl s.inr hf s.condition)
    (fun s => inl_desc hf s.condition) (fun s => inr_desc hf s.condition)
    (fun s _ hl hr => hom_ext hf (hl.trans (inl_desc hf s.condition).symm)
      (hr.trans (inr_desc hf s.condition).symm))

variable (f g) in
/-- The square of `f : X ⟶ Y`, `g : X ⟶ Z`, `inl` and `inr`, with `f.map` injective, is a pushout
square in the category of MF-sets. -/
theorem isPushout (hf : Function.Injective f.map) : IsPushout f g (inl f g hf) (inr f g hf) :=
  IsPushout.of_isColimit (isColimit f g hf)

end pushout

/-- A pushout of morphisms of MF-sets exists along a morphism that is injective on indices. -/
theorem hasPushout_of_injective (hf : Function.Injective f.map) : Limits.HasPushout f g :=
  ⟨⟨⟨pushout.cocone f g hf, pushout.isColimit f g hf⟩⟩⟩

end Pushout

/-! ### Products -/

section Prod

variable (Y Z)

/-- The face identification of the product of MF-sets: `PLCell.faceProdIso`, followed by the
product of the face identifications of the factors. -/
private def prodFaceIso (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    ((Y.cell p.1).prod (Z.cell p.2)).face s ⟶
      (Y.cell (Y.faceIdx p.1 (s : (Y.cell p.1).Idx × (Z.cell p.2).Idx).1)).prod
        (Z.cell (Z.faceIdx p.2 (s : (Y.cell p.1).Idx × (Z.cell p.2).Idx).2)) :=
  PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2 ≫
    (Y.faceIso p.1 s.1).prod (Z.faceIso p.2 s.2)

/-- The definition of `prodFaceIso`. -/
private theorem prodFaceIso_def (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    prodFaceIso Y Z p s = PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2 ≫
      (Y.faceIso p.1 s.1).prod (Z.faceIso p.2 s.2) :=
  (rfl)

/-- `prodFaceIso` at a stratum written as a pair. -/
private theorem prodFaceIso_mk (p : Y.ι × Z.ι) (s : (Y.cell p.1).Idx) (t : (Z.cell p.2).Idx) :
    prodFaceIso Y Z p (s, t) = PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s t ≫
      (Y.faceIso p.1 s).prod (Z.faceIso p.2 t) :=
  (rfl)

/-- The first axiom of an MF-set for the product: at the greatest stratum, the face
identification is `PLCell.faceTopIso`, followed by the cast along the equality of indices. -/
private theorem prodFaceIso_top (p : Y.ι × Z.ι) :
    prodFaceIso Y Z p ⊤ = ((Y.cell p.1).prod (Z.cell p.2)).faceTopIso ≫
      eqToHom (congrArg₂ PLCell.prod (congrArg Y.cell (Y.faceIdx_top p.1).symm)
        (congrArg Z.cell (Z.faceIdx_top p.2).symm)) := by
  refine (prodFaceIso_mk Y Z p ⊤ ⊤).trans ?_
  rw [Y.faceIso_top, Z.faceIso_top, PLCell.Iso.prod_comp, PLCell.Iso.prod_eqToHom,
      PLCell.faceProdIso_comp_prod_faceTopIso_assoc]
  simp
  -- The faces of the product cell at `⊤` and at `(⊤, ⊤)` are equal by definition
  -- (`PLCell.prod_top`), but not syntactically, so the two sides differ only by that.
  rfl

/-- The face index of a face of a face of the product is the face index of the face. -/
private theorem prodFaceIdx_faceIdx (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx)
    (t : (((Y.cell p.1).prod (Z.cell p.2)).face s).Idx) :
    (Y.faceIdx (Y.faceIdx p.1 s.1) ((prodFaceIso Y Z p s).idxIso t).1,
        Z.faceIdx (Z.faceIdx p.2 s.2) ((prodFaceIso Y Z p s).idxIso t).2) =
      (Y.faceIdx p.1 (t.val : (Y.cell p.1).Idx × (Z.cell p.2).Idx).1,
        Z.faceIdx p.2 (t.val : (Y.cell p.1).Idx × (Z.cell p.2).Idx).2) := by
  rw [prodFaceIso_def, PLCell.comp_idxIso, OrderIso.trans_apply]
  exact Prod.ext
    ((congrArg (Y.faceIdx _) (PLCell.Iso.fst_prod_idxIso_apply _ _ _)).trans
      ((Y.faceIdx_faceIdx p.1 s.1 _).trans
        (congrArg (Y.faceIdx p.1) (PLCell.faceProdIso_idxIso_apply_fst_coe t))))
    ((congrArg (Z.faceIdx _) (PLCell.Iso.snd_prod_idxIso_apply _ _ _)).trans
      ((Z.faceIdx_faceIdx p.2 s.2 _).trans
        (congrArg (Z.faceIdx p.2) (PLCell.faceProdIso_idxIso_apply_snd_coe t))))

/-- The face of the face identification of the product, through `PLCell.Iso.face_comp`. -/
private theorem face_prodFaceIso (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx)
    (t : (((Y.cell p.1).prod (Z.cell p.2)).face s).Idx) :
    PLCell.Iso.face (prodFaceIso Y Z p s) t =
      PLCell.Iso.face (PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2) t ≫
        PLCell.Iso.face ((Y.faceIso p.1 s.1).prod (Z.faceIso p.2 s.2))
          ((PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2).idxIso t) ≫
        eqToHom (congrArg _ (by rw [prodFaceIso_def, PLCell.comp_idxIso, OrderIso.trans_apply])) :=
  PLCell.Iso.face_comp _ _ t

/-- The second axiom of an MF-set for the product, the strict transitivity of its face
identifications: it follows from that of `Y` and of `Z`, through the identities of
`PLCell.faceProdIso` with faces of faces and with faces of products of isomorphisms. -/
private theorem prodFaceIso_faceIso (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx)
    (t : (((Y.cell p.1).prod (Z.cell p.2)).face s).Idx) :
    PLCell.Iso.face (prodFaceIso Y Z p s) t ≫
        prodFaceIso Y Z (Y.faceIdx p.1 s.1, Z.faceIdx p.2 s.2) ((prodFaceIso Y Z p s).idxIso t) ≫
        eqToHom (congrArg (fun q : Y.ι × Z.ι => (Y.cell q.1).prod (Z.cell q.2))
          (prodFaceIdx_faceIdx Y Z p s t)) =
      ((Y.cell p.1).prod (Z.cell p.2)).faceFaceIso s t ≫ prodFaceIso Y Z p t.val := by
  rw [face_prodFaceIso, Category.assoc, Category.assoc,
    ← eqToHom_naturality_assoc (prodFaceIso Y Z (Y.faceIdx p.1 s.1, Z.faceIdx p.2 s.2))
      (by rw [prodFaceIso_def, PLCell.comp_idxIso, OrderIso.trans_apply]),
    dcongr_arg (prodFaceIso Y Z (Y.faceIdx p.1 s.1, Z.faceIdx p.2 s.2))
      (Prod.ext (PLCell.Iso.fst_prod_idxIso_apply _ _ _) (PLCell.Iso.snd_prod_idxIso_apply _ _ _) :
        _ = (((Y.faceIso p.1 s.1).idxIso
          ((PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2).idxIso t).1,
          (Z.faceIso p.2 s.2).idxIso
            ((PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2).idxIso t).2) :
          ((Y.cell (Y.faceIdx p.1 s.1)).prod (Z.cell (Z.faceIdx p.2 s.2))).Idx)),
    prodFaceIso_mk]
  simp only [Category.assoc]
  -- `erw`: the lemma is stated at a stratum `(a, b)`, and the face of the product of the face
  -- identifications is taken here at `w = (faceProdIso _ _ s.1 s.2).idxIso t`, which is
  -- `(w.1, w.2)` only up to eta for pairs.
  erw [PLCell.Iso.prod_face_comp_faceProdIso_assoc (Y.faceIso p.1 s.1) (Z.faceIso p.2 s.2)
    ((PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2).idxIso t).1
    ((PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2).idxIso t).2]
  rw [PLCell.Iso.prod_comp_assoc, Y.faceIso_comp_faceIso, Z.faceIso_comp_faceIso,
    PLCell.Iso.prod_comp, PLCell.Iso.prod_comp, PLCell.Iso.prod_eqToHom]
  simp only [Category.assoc]
  rw [PLCell.faceProdIso_face_comp_faceProdIso_assoc]
  rw [dcongr_arg (prodFaceIso Y Z p)
    (Prod.ext (PLCell.faceProdIso_idxIso_apply_fst_coe t).symm
      (PLCell.faceProdIso_idxIso_apply_snd_coe t).symm :
      t.val = (((PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2).idxIso t).1.val,
        ((PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2).idxIso t).2.val)),
    prodFaceIso_mk]
  simp
  -- The two sides differ by the faces of the product cell at `s` and at `(s.1, s.2)`, equal by
  -- eta for pairs.
  rfl

/-- The **product of MF-sets** `Y` and `Z`: its indices are the pairs `(i, j)` of indices of `Y`
and of `Z`, the cell of `(i, j)` is the product cell `(Y.cell i).prod (Z.cell j)`, the face of
that cell at a stratum `(s, t)` has the index `(Y.faceIdx i s, Z.faceIdx j t)`, and it is
identified with the cell of that index by `PLCell.faceProdIso`, from the face of the product to
the product of the faces, followed by the product of the face identifications of `Y` and of
`Z`.

As for `SymplecticGeometry.MFSet.simplicial`, the body is exposed and `implicit_reducible`, so
that a pair of indices is accepted as an index of the product and its cell unfolds to the product
cell when implicit arguments are unified. -/
@[expose, implicit_reducible]
def prod : MFSet.{u} where
  ι := Y.ι × Z.ι
  cell p := (Y.cell p.1).prod (Z.cell p.2)
  faceIdx p s := (Y.faceIdx p.1 (s : (Y.cell p.1).Idx × (Z.cell p.2).Idx).1,
    Z.faceIdx p.2 (s : (Y.cell p.1).Idx × (Z.cell p.2).Idx).2)
  faceIso p s := (PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2 ≫
    (Y.faceIso p.1 s.1).prod (Z.faceIso p.2 s.2) :
      ((Y.cell p.1).prod (Z.cell p.2)).face s ⟶
        (Y.cell (Y.faceIdx p.1 s.1)).prod (Z.cell (Z.faceIdx p.2 s.2)))
  faceIdx_top p := Prod.ext (Y.faceIdx_top p.1) (Z.faceIdx_top p.2)
  faceIso_top := by exact prodFaceIso_top Y Z
  faceIdx_faceIdx := by exact prodFaceIdx_faceIdx Y Z
  faceIso_faceIso := by exact prodFaceIso_faceIso Y Z

/-- The indices of the product of MF-sets are the pairs of indices. -/
@[simp]
theorem prod_ι : (Y.prod Z).ι = (Y.ι × Z.ι) :=
  (rfl)

/-- The cell of `p` in the product of MF-sets is the product of the cells of `p.1` and `p.2`. -/
@[simp]
theorem prod_cell (p : Y.ι × Z.ι) : (Y.prod Z).cell p = (Y.cell p.1).prod (Z.cell p.2) :=
  (rfl)

/-- In the product of MF-sets, the face of the cell of `p` at the stratum `s` has the pair of the
face indices of `p.1` at `s.1` and of `p.2` at `s.2`. -/
@[simp]
theorem prod_faceIdx (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    (Y.prod Z).faceIdx p s = (Y.faceIdx p.1 (s : (Y.cell p.1).Idx × (Z.cell p.2).Idx).1,
      Z.faceIdx p.2 (s : (Y.cell p.1).Idx × (Z.cell p.2).Idx).2) :=
  (rfl)

/-- In the product of MF-sets, the face of the cell of `p` at the stratum `s` is identified with
the cell of its index by `PLCell.faceProdIso`, followed by the product of the face
identifications of `Y` at `s.1` and of `Z` at `s.2`. -/
@[simp]
theorem prod_faceIso (p : Y.ι × Z.ι) (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    (Y.prod Z).faceIso p s =
      (PLCell.faceProdIso (Y.cell p.1) (Z.cell p.2) s.1 s.2 ≫
        (Y.faceIso p.1 s.1).prod (Z.faceIso p.2 s.2) :
        ((Y.cell p.1).prod (Z.cell p.2)).face s ⟶
          (Y.cell (Y.faceIdx p.1 s.1)).prod (Z.cell (Z.faceIdx p.2 s.2))) :=
  (rfl)

/-! #### The product of morphisms -/

variable {Y Z} {Y' Z' Y'' Z'' : MFSet.{u}}

/-- The product of morphisms of MF-sets sends face indices to face indices. -/
private theorem prodMap_map_faceIdx (f : Y ⟶ Y') (g : Z ⟶ Z') (p : Y.ι × Z.ι)
    (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    Prod.map f.map g.map ((Y.prod Z).faceIdx p s) =
      (Y'.prod Z').faceIdx (Prod.map f.map g.map p) (((f.iso p.1).prod (g.iso p.2)).idxIso s) :=
  Prod.ext ((f.map_faceIdx _ _).trans (congrArg _ (PLCell.Iso.fst_prod_idxIso_apply _ _ _).symm))
    ((g.map_faceIdx _ _).trans (congrArg _ (PLCell.Iso.snd_prod_idxIso_apply _ _ _).symm))

/-- The product of morphisms of MF-sets is compatible with the face identifications, by the
naturality of `PLCell.faceProdIso` (`PLCell.Iso.prod_face_comp_faceProdIso`). -/
private theorem prodMap_faceIso_comp_iso (f : Y ⟶ Y') (g : Z ⟶ Z') (p : Y.ι × Z.ι)
    (s : ((Y.cell p.1).prod (Z.cell p.2)).Idx) :
    prodFaceIso Y Z p s ≫ (f.iso (Y.faceIdx p.1 s.1)).prod (g.iso (Z.faceIdx p.2 s.2)) =
      PLCell.Iso.face ((f.iso p.1).prod (g.iso p.2)) s ≫
        prodFaceIso Y' Z' (Prod.map f.map g.map p) (((f.iso p.1).prod (g.iso p.2)).idxIso s) ≫
        eqToHom (congrArg (fun q : Y'.ι × Z'.ι => (Y'.cell q.1).prod (Z'.cell q.2))
          (prodMap_map_faceIdx f g p s).symm) := by
  obtain ⟨s₁, s₂⟩ := s
  rw [prodFaceIso_def, Category.assoc, ← PLCell.Iso.prod_comp, f.faceIso_comp_iso,
    g.faceIso_comp_iso, PLCell.Iso.prod_comp, PLCell.Iso.prod_comp, PLCell.Iso.prod_eqToHom]
  rw [← PLCell.Iso.prod_face_comp_faceProdIso_assoc]
  rw [dcongr_arg (prodFaceIso Y' Z' (Prod.map f.map g.map p))
    (Prod.ext (PLCell.Iso.fst_prod_idxIso_apply _ _ _) (PLCell.Iso.snd_prod_idxIso_apply _ _ _) :
      _ = (((f.iso p.1).idxIso s₁, (g.iso p.2).idxIso s₂) :
        ((Y'.cell (f.map p.1)).prod (Z'.cell (g.map p.2))).Idx)), prodFaceIso_mk]
  simp only [Prod.map_fst, Prod.map_snd, Category.assoc]
  rw [eqToHom_trans]

/-- The **product of morphisms of MF-sets** `f : Y ⟶ Y'` and `g : Z ⟶ Z'`: the product
`Prod.map f.map g.map` of the maps of indices, with the products `(f.iso p.1).prod (g.iso p.2)`
of the isomorphisms of cells. -/
@[expose]
def prodMap (f : Y ⟶ Y') (g : Z ⟶ Z') : Y.prod Z ⟶ Y'.prod Z' where
  map := Prod.map f.map g.map
  iso p := (f.iso p.1).prod (g.iso p.2)
  map_faceIdx := by exact prodMap_map_faceIdx f g
  faceIso_comp_iso := by exact prodMap_faceIso_comp_iso f g

/-- The product of morphisms of MF-sets acts on indices by `f.map` and `g.map`. -/
@[simp]
theorem prodMap_map (f : Y ⟶ Y') (g : Z ⟶ Z') (p : Y.ι × Z.ι) :
    (prodMap f g).map p = (f.map p.1, g.map p.2) :=
  (rfl)

/-- The isomorphism of cells of the product of morphisms of MF-sets at `p` is the product of
those of `f` at `p.1` and of `g` at `p.2`. -/
@[simp]
theorem prodMap_iso (f : Y ⟶ Y') (g : Z ⟶ Z') (p : Y.ι × Z.ι) :
    (prodMap f g).iso p = (f.iso p.1).prod (g.iso p.2) :=
  (rfl)

/-- The product of the identities of two MF-sets is the identity of their product. -/
@[simp]
theorem prodMap_id (Y Z : MFSet.{u}) : prodMap (𝟙 Y) (𝟙 Z) = 𝟙 (Y.prod Z) :=
  hom_ext (fun _ => rfl) fun (p : Y.ι × Z.ι) => by
    rw [prodMap_iso _ _ p, id_iso, id_iso]
    -- `erw`, and `eqToHom` closed as an identity: the cells of `(𝟙 Y).map p.1` and of `p.1`
    -- agree by definition, and so do those of `p` in `Y.prod Z` and of the pair.
    erw [PLCell.Iso.prod_id]
    exact Category.comp_id _

/-- The product of morphisms of MF-sets preserves composition. -/
@[simp]
theorem prodMap_comp (f : Y ⟶ Y') (f' : Y' ⟶ Y'') (g : Z ⟶ Z') (g' : Z' ⟶ Z'') :
    prodMap (f ≫ f') (g ≫ g') = prodMap f g ≫ prodMap f' g' :=
  hom_ext (fun _ => rfl) fun (p : Y.ι × Z.ι) => by
    rw [prodMap_iso _ _ p, comp_iso, comp_iso]
    -- `erw`, and `eqToHom` closed as an identity, as in `prodMap_id`: the maps of indices of
    -- `prodMap (f ≫ f') (g ≫ g')` and of the composite agree by definition.
    erw [PLCell.Iso.prod_comp]
    exact Category.comp_id _

end Prod

end MFSet

end SymplecticGeometry

end
