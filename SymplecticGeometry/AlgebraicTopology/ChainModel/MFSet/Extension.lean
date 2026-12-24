/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated

/-!
# Extending morphisms into a saturated MF-set over cells whose proper faces are known

Let `Z` be an MF-set, `T` a set of its indices closed under taking faces, and `K` a set of indices
whose faces at the strata other than the greatest all lie in `T`. Then `T ∪ K` is closed under
taking faces too (`SymplecticGeometry.MFSet.faceIdx_mem_union`). If `Y` is saturated, every
morphism to `Y` from the sub-MF-set of `Z` on `T` extends to the sub-MF-set on `T ∪ K`
(`SymplecticGeometry.MFSet.IsSaturated.exists_restrict_union_extension`). This is the step of the
induction in Pardon's proof of his Lemma 8.7.7 [Pardon2016, §8.7], for an arbitrary `Z`; the case
of the standard simplicial MF-set is
`SymplecticGeometry.MFSet.IsSaturated.exists_simplicial_restrict_lt_succ`, whose proof this
follows.

For `k ∈ K` outside `T`, the morphism `boundaryι (Z.cell k) ≫ Z.facesHom k` from the boundary of
the cell of `k` has its indices in `T`, so composing its lift with the given morphism gives a
morphism from that boundary to `Y`. Saturation extends it over the faces of the cell, and the
image of the greatest stratum, with its isomorphism of cells, is the value of the extension at
`k`. Its compatibility with the faces at the other strata comes from
`SymplecticGeometry.MFSet.facesMap_comp_facesHom`.

To assemble these values into a morphism, this file has a constructor of morphisms of MF-sets
from a map of indices and isomorphisms of cells that are compatible with the faces at the strata
other than the greatest (`SymplecticGeometry.MFSet.homMk`): at the greatest stratum the
compatibility holds by the axioms of an MF-set
(`SymplecticGeometry.MFSet.exists_eq_faceIdx_idxIso_top`, whose proof adapts that of
`SymplecticGeometry.MFSet.SimplexData.faceRel_top`). It is the general form of
`SymplecticGeometry.MFSet.simplicialRestrictHomMk`, and its proof follows that of
`SymplecticGeometry.MFSet.faceRel_simplicialRestrict_of_ne_top`.

## Main definitions

* `SymplecticGeometry.MFSet.homMk`: the morphism of MF-sets given by an index and an isomorphism
  of cells for each index, compatible with the faces at the strata other than the greatest.

## Main results

* `SymplecticGeometry.MFSet.faceRel_of_ne_top`: compatibility with the faces at the strata
  other than the greatest gives it at every stratum.
* `SymplecticGeometry.MFSet.faceIdx_mem_union`: adding to a set of indices closed under faces
  indices whose proper faces lie in it gives a set closed under faces.
* `SymplecticGeometry.MFSet.IsSaturated.exists_restrict_union_extension`: into a saturated
  MF-set, a morphism from the sub-MF-set on `T` extends to the sub-MF-set on `T ∪ K`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7, proof of
  Lemma 8.7.7 (numbered as in arXiv:1309.2370v6)
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

namespace MFSet

universe u

/-! ### Morphisms given by their compatibility with the proper faces -/

section HomMk

variable {X Y : MFSet.{u}}

/-- At the greatest stratum, an isomorphism `φ` from a cell `C` to the cell of an index `y` is
compatible with the faces: the face index of `y` at the image of `⊤` is `y`, and the face of `φ`
at `⊤`, followed by the face identification of `Y`, is `φ` read through `PLCell.faceTopIso`, up
to the cast along this equality of indices. -/
theorem exists_eq_faceIdx_idxIso_top {C : PLCell.{u}} (y : Y.ι) (φ : C ⟶ Y.cell y) :
    ∃ h : y = Y.faceIdx y (φ.idxIso ⊤),
      C.faceTopIso ≫ φ =
        φ.face ⊤ ≫ Y.faceIso y (φ.idxIso ⊤) ≫ eqToHom (congrArg Y.cell h.symm) := by
  have hm : φ.idxIso ⊤ = ⊤ := (PLCell.Iso.idxIso φ).map_top
  refine ⟨by rw [hm, Y.faceIdx_top], ?_⟩
  have h3 := eqToHom_naturality (Y.faceIso y) hm
  have h4 : Y.faceIso y (φ.idxIso ⊤) = eqToHom (congrArg (Y.cell y).face hm) ≫
      (Y.cell y).faceTopIso ≫ eqToHom (by rw [hm, Y.faceIdx_top]) := by
    rw [← cancel_mono (eqToHom (congrArg (Y.cell ∘ Y.faceIdx y) hm)), h3, Y.faceIso_top]
    simp
  rw [← PLCell.Iso.face_top φ, h4]
  simp

/-- An index `(d x).1` of `Y` and an isomorphism of cells `(d x).2` for each index `x` of `X`
that are compatible with the faces at the strata other than the greatest are compatible with the
faces at every stratum. -/
theorem faceRel_of_ne_top (d : ∀ x : X.ι, Σ y : Y.ι, X.cell x ⟶ Y.cell y)
    (rel : ∀ x s, s ≠ ⊤ → ∃ h : (d (X.faceIdx x s)).1 = Y.faceIdx (d x).1 ((d x).2.idxIso s),
      X.faceIso x s ≫ (d (X.faceIdx x s)).2 =
        (d x).2.face s ≫ Y.faceIso (d x).1 ((d x).2.idxIso s) ≫ eqToHom (congrArg Y.cell h.symm))
    (x : X.ι) (s : (X.cell x).Idx) :
    ∃ h : (d (X.faceIdx x s)).1 = Y.faceIdx (d x).1 ((d x).2.idxIso s),
      X.faceIso x s ≫ (d (X.faceIdx x s)).2 =
        (d x).2.face s ≫ Y.faceIso (d x).1 ((d x).2.idxIso s) ≫
          eqToHom (congrArg Y.cell h.symm) := by
  by_cases hs : s = ⊤
  · subst hs
    rw [X.faceIso_top, Category.assoc]
    -- The face index at `⊤` is `x` itself, but only propositionally.
    have key : ∀ (j : X.ι) (hj : x = j), ∃ h : (d j).1 = Y.faceIdx (d x).1 ((d x).2.idxIso ⊤),
        (X.cell x).faceTopIso ≫ eqToHom (congrArg X.cell hj) ≫ (d j).2 =
          (d x).2.face ⊤ ≫ Y.faceIso (d x).1 ((d x).2.idxIso ⊤) ≫
            eqToHom (congrArg Y.cell h.symm) := by
      rintro _ rfl
      obtain ⟨h, h'⟩ := exists_eq_faceIdx_idxIso_top (d x).1 (d x).2
      exact ⟨h, by rw [eqToHom_refl, Category.id_comp, h']⟩
    exact key _ (X.faceIdx_top x).symm
  · exact rel x s hs

/-- The morphism of MF-sets given by an index `(d x).1` of `Y` and an isomorphism of cells
`(d x).2` for each index `x` of `X`, compatible with the faces at the strata other than the
greatest: the face index of `(d x).1` at the image of `s` is the index of the face of `x` at
`s`, and the face identifications correspond, up to the cast along this equality of indices. At
the greatest stratum the compatibility holds by the axioms of an MF-set. -/
@[expose]
def homMk (d : ∀ x : X.ι, Σ y : Y.ι, X.cell x ⟶ Y.cell y)
    (rel : ∀ x s, s ≠ ⊤ → ∃ h : (d (X.faceIdx x s)).1 = Y.faceIdx (d x).1 ((d x).2.idxIso s),
      X.faceIso x s ≫ (d (X.faceIdx x s)).2 =
        (d x).2.face s ≫ Y.faceIso (d x).1 ((d x).2.idxIso s) ≫
          eqToHom (congrArg Y.cell h.symm)) :
    X ⟶ Y where
  map x := (d x).1
  iso x := (d x).2
  map_faceIdx x s := (faceRel_of_ne_top d rel x s).1
  faceIso_comp_iso x s := (faceRel_of_ne_top d rel x s).2

variable (d : ∀ x : X.ι, Σ y : Y.ι, X.cell x ⟶ Y.cell y)
    (rel : ∀ x s, s ≠ ⊤ → ∃ h : (d (X.faceIdx x s)).1 = Y.faceIdx (d x).1 ((d x).2.idxIso s),
      X.faceIso x s ≫ (d (X.faceIdx x s)).2 =
        (d x).2.face s ≫ Y.faceIso (d x).1 ((d x).2.idxIso s) ≫
          eqToHom (congrArg Y.cell h.symm))

@[simp]
theorem homMk_map (x : X.ι) : (homMk d rel).map x = (d x).1 :=
  (rfl)

@[simp]
theorem homMk_iso (x : X.ι) : (homMk d rel).iso x = (d x).2 :=
  (rfl)

/-- The index and the isomorphism of cells of `homMk d rel` at `x` are `d x`. -/
theorem homMk_sigma (x : X.ι) :
    (⟨(homMk d rel).map x, (homMk d rel).iso x⟩ : Σ y : Y.ι, X.cell x ⟶ Y.cell y) = d x :=
  (rfl)

end HomMk

/-! ### Extension over indices whose proper faces are known -/

section Extension

variable {Y Z : MFSet.{u}} {T K : Set Z.ι}

/-- If `T` is closed under taking faces, and the faces of the members of `K` at the strata other
than the greatest lie in `T`, then `T ∪ K` is closed under taking faces. -/
theorem faceIdx_mem_union (hT : ∀ i ∈ T, ∀ s, Z.faceIdx i s ∈ T)
    (hK : ∀ k ∈ K, ∀ s, s ≠ ⊤ → Z.faceIdx k s ∈ T) :
    ∀ i ∈ T ∪ K, ∀ s, Z.faceIdx i s ∈ T ∪ K := by
  rintro i (hi | hi) s
  · exact Or.inl (hT i hi s)
  · by_cases hs : s = ⊤
    · subst hs
      exact Or.inr ((Z.faceIdx_top i).symm ▸ hi)
    · exact Or.inl (hK i hi s hs)

variable (hT : ∀ i ∈ T, ∀ s, Z.faceIdx i s ∈ T) (hK : ∀ k ∈ K, ∀ s, s ≠ ⊤ → Z.faceIdx k s ∈ T)

/-- The morphism to `Y` from the boundary of the cell of `k ∈ K` given by a morphism from the
sub-MF-set on `T`. -/
private def boundaryHom (f : Z.restrict T hT ⟶ Y) {k : Z.ι} (hk : k ∈ K) :
    boundary (Z.cell k) ⟶ Y :=
  restrictLift (boundaryι _ ≫ Z.facesHom k) (fun s => hK k hk s.val s.property) ≫ f

open Classical in
/-- The data of the extension: those of `f` on `T`, and on `K` outside `T` the image of the
greatest stratum under an extension `e` over the faces, with its isomorphism of cells. -/
private def extData (f : Z.restrict T hT ⟶ Y) (e : ∀ k ∈ K, faces (Z.cell k) ⟶ Y)
    (i : (Z.restrict (T ∪ K) (faceIdx_mem_union hT hK)).ι) :
    Σ y : Y.ι, Z.cell i.val ⟶ Y.cell y :=
  if h : i.val ∈ T then ⟨f.map ⟨i.val, h⟩, f.iso ⟨i.val, h⟩⟩ else
    ⟨(e i.val (i.property.resolve_left h)).map ⊤,
      inv (Z.cell i.val).faceTopIso ≫ (e i.val (i.property.resolve_left h)).iso ⊤⟩

private theorem extData_of_mem (f : Z.restrict T hT ⟶ Y) (e : ∀ k ∈ K, faces (Z.cell k) ⟶ Y)
    (i : (Z.restrict (T ∪ K) (faceIdx_mem_union hT hK)).ι) (h : i.val ∈ T) :
    extData hT hK f e i = ⟨f.map ⟨i.val, h⟩, f.iso ⟨i.val, h⟩⟩ :=
  dite_eq_left h

private theorem extData_of_notMem (f : Z.restrict T hT ⟶ Y) (e : ∀ k ∈ K, faces (Z.cell k) ⟶ Y)
    (i : (Z.restrict (T ∪ K) (faceIdx_mem_union hT hK)).ι) (h : i.val ∉ T) :
    extData hT hK f e i = ⟨(e i.val (i.property.resolve_left h)).map ⊤,
      inv (Z.cell i.val).faceTopIso ≫ (e i.val (i.property.resolve_left h)).iso ⊤⟩ :=
  dite_eq_right h

/-- The data `extData` are compatible with the faces at the strata other than the greatest. -/
private theorem extData_rel (f : Z.restrict T hT ⟶ Y) (e : ∀ k ∈ K, faces (Z.cell k) ⟶ Y)
    (he : ∀ k (hk : k ∈ K), boundaryι _ ≫ e k hk = boundaryHom hT hK f hk)
    (i : (Z.restrict (T ∪ K) (faceIdx_mem_union hT hK)).ι) (s : (Z.cell i.val).Idx)
    (hs : s ≠ ⊤) :
    ∃ h : (extData hT hK f e ⟨Z.faceIdx i.val s, faceIdx_mem_union hT hK _ i.property s⟩).1 =
        Y.faceIdx (extData hT hK f e i).1 ((extData hT hK f e i).2.idxIso s),
      Z.faceIso i.val s ≫
          (extData hT hK f e ⟨Z.faceIdx i.val s, faceIdx_mem_union hT hK _ i.property s⟩).2 =
        (extData hT hK f e i).2.face s ≫
          Y.faceIso (extData hT hK f e i).1 ((extData hT hK f e i).2.idxIso s) ≫
            eqToHom (congrArg Y.cell h.symm) := by
  by_cases hi : i.val ∈ T
  · rw [extData_of_mem hT hK f e i hi, extData_of_mem hT hK f e _ (hT _ hi s)]
    -- The face indices and identifications of a sub-MF-set are those of `Z` by definition.
    exact ⟨f.map_faceIdx ⟨i.val, hi⟩ s, f.faceIso_comp_iso ⟨i.val, hi⟩ s⟩
  · have hk : i.val ∈ K := i.property.resolve_left hi
    rw [extData_of_notMem hT hK f e i hi, extData_of_mem hT hK f e _ (hK _ hk s hs)]
    have H := (boundaryι _ ≫= facesMap_comp_facesHom (e i.val hk)).trans (he i.val hk)
    -- The index and the isomorphism of cells of both sides of `H` at `s`, with the composites
    -- unfolded by the definitions of `boundaryHom`, `facesMap` and `facesHom`.
    have hmap : f.map ⟨Z.faceIdx i.val s, hK _ hk s hs⟩ = Y.faceIdx ((e i.val hk).map ⊤)
        ((inv (Z.cell i.val).faceTopIso ≫ (e i.val hk).iso ⊤).idxIso s) :=
      (Hom.congr_map H ⟨s, hs⟩).symm
    have hiso : 𝟙 _ ≫ PLCell.Iso.face (inv (Z.cell i.val).faceTopIso ≫ (e i.val hk).iso ⊤) s ≫
        Y.faceIso ((e i.val hk).map ⊤)
          ((inv (Z.cell i.val).faceTopIso ≫ (e i.val hk).iso ⊤).idxIso s) =
        ((𝟙 _ ≫ Z.faceIso i.val s) ≫ f.iso ⟨Z.faceIdx i.val s, hK _ hk s hs⟩) ≫
          eqToHom (congrArg Y.cell hmap) :=
      Hom.congr_iso H ⟨s, hs⟩
    rw [Category.id_comp, Category.id_comp] at hiso
    refine ⟨hmap, ?_⟩
    rw [← Category.assoc, hiso]
    simp

/-- **Into a saturated MF-set, a morphism extends over indices whose proper faces are in its
domain.** Let `T` be a set of indices of `Z` closed under taking faces, and `K` a set of indices
whose faces at the strata other than the greatest lie in `T`. Every morphism `f` to a saturated
MF-set `Y` from the sub-MF-set of `Z` on `T` is the restriction of a morphism from the sub-MF-set
on `T ∪ K`. This is the step of the induction in Pardon's proof of his Lemma 8.7.7
[Pardon2016, §8.7], for the saturation `SymplecticGeometry.MFSet.IsSaturated` of this library,
which is not Pardon's. -/
theorem IsSaturated.exists_restrict_union_extension (hY : Y.IsSaturated)
    (f : Z.restrict T hT ⟶ Y) :
    ∃ g : Z.restrict (T ∪ K) (faceIdx_mem_union hT hK) ⟶ Y,
      restrictLift (restrictι Z T hT) (fun i => Or.inl i.property) ≫ g = f := by
  choose e he using fun k (hk : k ∈ K) => hY.exists_extension (boundaryHom hT hK f hk)
  refine ⟨homMk (extData hT hK f e) fun i s hs => extData_rel hT hK f e he i s hs, ?_⟩
  refine hom_ext_sigma fun i => ?_
  rw [comp_iso, restrictLift_iso, restrictι_iso, Category.id_comp]
  -- The index of `i` under the inclusion is `⟨i.val, _⟩` by definition.
  exact (homMk_sigma _ _ _).trans (extData_of_mem hT hK f e _ i.property)

end Extension

end MFSet

end SymplecticGeometry

end
