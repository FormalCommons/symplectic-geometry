/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.CategoryTheory.Filtered.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Basic

/-!
# Comparison of cells in a filtered diagram of MF-sets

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

## Main definitions

* `SymplecticGeometry.MFSet.cellMap`: in a diagram of MF-sets, the isomorphism of cells along a
  morphism of the index category.
* `SymplecticGeometry.MFSet.cellComparison`: in a filtered diagram of MF-sets, the comparison
  isomorphism of the cells of two indices with the same image in the colimit.

## Main results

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

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

universe u

namespace MFSet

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

/-- For indices `i` of `F.obj j` and `i'` of `F.obj j'` with a common image under `f : j ⟶ k` and
`g : j' ⟶ k`, the isomorphism of cells along `f` followed by the inverse of that along `g` does
not change when both `f` and `g` are composed with a morphism `a : k ⟶ l`. -/
theorem cellMap_comp_inv_cellMap_comp {j j' k l : J} {i : (F.obj j).ι} {i' : (F.obj j').ι}
    (f : j ⟶ k) (g : j' ⟶ k) (a : k ⟶ l) {x : (F.obj k).ι} {y : (F.obj l).ι}
    (hf : (F.map f).map i = x) (hg : (F.map g).map i' = x) (hfa : (F.map (f ≫ a)).map i = y)
    (hga : (F.map (g ≫ a)).map i' = y) :
    cellMap F f hf ≫ inv (cellMap F g hg) =
      cellMap F (f ≫ a) hfa ≫ inv (cellMap F (g ≫ a) hga) := by
  have ha : (F.map a).map x = y := by rw [← hfa, F.map_comp, comp_map, hf]
  rw [← cellMap_comp F f a hf ha, ← cellMap_comp F g a hg ha]
  simp only [IsIso.inv_comp, Category.assoc, IsIso.hom_inv_id_assoc]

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
  rw [cellMap_comp_inv_cellMap_comp F f g α hf hg rfl (by rw [F.map_comp, comp_map, hg, ha]),
    cellMap_comp_inv_cellMap_comp F f' g' β hf' hg' (by rw [F.map_comp, comp_map, hf', hb])
      (by rw [F.map_comp, comp_map, hg', hb])]
  rw [cellMap_congr F hα _ (by rw [F.map_comp, comp_map, hf', hb])]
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

end MFSet

end SymplecticGeometry

end
