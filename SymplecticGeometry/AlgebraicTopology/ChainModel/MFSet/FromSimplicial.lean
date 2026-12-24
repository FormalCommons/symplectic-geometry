/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.SimplicialHom

/-!
# A morphism from the standard simplicial MF-set into a saturated MF-set

A saturated MF-set `Y` receives a morphism from the standard simplicial MF-set
`SymplecticGeometry.MFSet.simplicial`
(`SymplecticGeometry.MFSet.IsSaturated.nonempty_simplicial_hom`), as in Pardon's proof of his
Lemma 8.7.7 [Pardon2016, §8.7]. Such a morphism is an index of `Y` for each `n`, with an
isomorphism from the standard `n`-simplex to its cell, compatible with the face identifications
(`SymplecticGeometry.MFSet.simplicialHomMk`).

These are chosen by induction on `n`. Those of dimension below `n` form a morphism `f` to `Y`
from the sub-MF-set of `SymplecticGeometry.MFSet.simplicial` below `n`
(`SymplecticGeometry.MFSet.restrict`). Through `SymplecticGeometry.MFSet.facesHom`, the faces of
the standard `n`-simplex other than the greatest map to that sub-MF-set, which gives a morphism
from the boundary of the standard `n`-simplex to `Y`. Since `Y` is saturated, it extends over the
faces of the simplex, and the image of the greatest stratum is the index of dimension `n`. The
extension is determined by that index and its isomorphism of cells
(`SymplecticGeometry.MFSet.facesMap_comp_facesHom`), which gives the compatibility of the new
index with the faces at the strata other than the greatest. So `f` extends to the sub-MF-set
below `n + 1` (`SymplecticGeometry.MFSet.IsSaturated.exists_simplicial_restrict_lt_succ`), and the
choices for all `n` agree, so they form one morphism.

## Main results

* `SymplecticGeometry.MFSet.IsSaturated.exists_simplicial_restrict_lt_succ`: into a saturated
  MF-set, a morphism from the sub-MF-set of the standard simplicial MF-set below `n` extends to
  one from the sub-MF-set below `n + 1`.
* `SymplecticGeometry.MFSet.IsSaturated.nonempty_simplicial_hom`: a saturated MF-set receives a
  morphism from the standard simplicial MF-set.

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

section Simplicial

variable {Y : MFSet.{u}} {n : ℕ}

/-- The morphism from the boundary of the standard `n`-simplex given by a morphism from the
sub-MF-set below `n`. -/
private def boundaryHom
    (f : simplicial.restrict {m | m.down < n} (simplicial_faceIdx_mem_setOf_lt n) ⟶ Y) :
    boundary (PLCell.simplex.{u} n) ⟶ Y :=
  restrictLift (boundaryι _ ≫ simplicial.facesHom ⟨n⟩)
    (fun V => PLCell.simplex_card_sub_one_lt V.property) ≫ f

/-- The data at `n` given by an extension of `boundaryHom f` over the faces of the standard
`n`-simplex. -/
private def nextData (e : faces (PLCell.simplex.{u} n) ⟶ Y) : SimplexData Y n :=
  ⟨e.map ⊤, inv (PLCell.simplex.{u} n).faceTopIso ≫ e.iso ⊤⟩

/-- The faces of the data at `n` given by an extension of `boundaryHom f`, at the strata other
than the greatest, are the data of `f`. -/
private theorem faceRel_nextData
    (f : simplicial.restrict {m | m.down < n} (simplicial_faceIdx_mem_setOf_lt n) ⟶ Y)
    (e : faces (PLCell.simplex.{u} n) ⟶ Y) (he : boundaryι _ ≫ e = boundaryHom f)
    {V : (PLCell.simplex.{u} n).Idx} (hV : V ≠ ⊤) :
    (nextData e).FaceRel V rfl
      ⟨f.map ⟨⟨V.val.card - 1⟩, PLCell.simplex_card_sub_one_lt hV⟩,
        f.iso ⟨⟨V.val.card - 1⟩, PLCell.simplex_card_sub_one_lt hV⟩⟩ := by
  have H := (boundaryι _ ≫= facesMap_comp_facesHom e).trans he
  have hmap : f.map ⟨⟨V.val.card - 1⟩, PLCell.simplex_card_sub_one_lt hV⟩ =
      Y.faceIdx (nextData e).1 ((nextData e).2.idxIso V) :=
    (Hom.congr_map H ⟨V, hV⟩).symm
  refine ⟨hmap, ?_⟩
  have h : 𝟙 _ ≫ PLCell.Iso.face (nextData e).2 V ≫
      Y.faceIso (nextData e).1 ((nextData e).2.idxIso V) =
      ((𝟙 _ ≫ PLCell.simplexFaceIso n V) ≫
        f.iso ⟨⟨V.val.card - 1⟩, PLCell.simplex_card_sub_one_lt hV⟩) ≫
        eqToHom (congrArg Y.cell hmap) :=
    Hom.congr_iso H ⟨V, hV⟩
  rw [Category.id_comp, Category.id_comp] at h
  refine Eq.symm ((Category.assoc _ _ _).symm.trans ((h =≫ _).trans ?_))
  rw [eqToHom_refl, Category.id_comp]
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  rw [eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The data of the extension of `f` one dimension up: those of `f` below `n`, and `nextData e`
at `n`. -/
private def succData
    (f : simplicial.restrict {m | m.down < n} (simplicial_faceIdx_mem_setOf_lt n) ⟶ Y)
    (e : faces (PLCell.simplex.{u} n) ⟶ Y) (i : {m : simplicial.{u}.ι | m.down < n + 1}) :
    SimplexData Y i.val.down :=
  if h : i.val.down < n then ⟨f.map ⟨i.val, h⟩, f.iso ⟨i.val, h⟩⟩ else
    (Nat.eq_of_lt_succ_of_not_lt i.property h).symm ▸ nextData e

/-- Below `n`, the data `succData f e` are those of `f`. -/
private theorem succData_of_lt
    (f : simplicial.restrict {m | m.down < n} (simplicial_faceIdx_mem_setOf_lt n) ⟶ Y)
    (e : faces (PLCell.simplex.{u} n) ⟶ Y) (i : {m : simplicial.{u}.ι | m.down < n + 1})
    (h : i.val.down < n) : succData f e i = ⟨f.map ⟨i.val, h⟩, f.iso ⟨i.val, h⟩⟩ :=
  dite_eq_left h

/-- The data `succData f e` are compatible with the faces. -/
private theorem faceRel_succData
    (f : simplicial.restrict {m | m.down < n} (simplicial_faceIdx_mem_setOf_lt n) ⟶ Y)
    (e : faces (PLCell.simplex.{u} n) ⟶ Y) (he : boundaryι _ ≫ e = boundaryHom f)
    (i : {m : simplicial.{u}.ι | m.down < n + 1}) (V : (PLCell.simplex.{u} i.val.down).Idx)
    (hV : V ≠ ⊤) :
    (succData f e i).FaceRel V rfl
      (succData f e ⟨simplicial.faceIdx i.val V,
        simplicial_faceIdx_mem_setOf_lt (n + 1) _ i.property V⟩) := by
  obtain ⟨⟨m⟩, hm⟩ := i
  by_cases h : m < n
  · rw [succData_of_lt f e ⟨⟨m⟩, hm⟩ h, succData_of_lt f e
      ⟨simplicial.faceIdx ⟨m⟩ V, simplicial_faceIdx_mem_setOf_lt (n + 1) _ hm V⟩
      (lt_of_le_of_lt (PLCell.simplex_card_sub_one_le V) h)]
    exact faceRel_simplicialRestrict_hom f ⟨⟨m⟩, h⟩ V
  · obtain rfl : m = n := Nat.eq_of_lt_succ_of_not_lt hm h
    rw [succData_of_lt f e
      ⟨simplicial.faceIdx ⟨m⟩ V, simplicial_faceIdx_mem_setOf_lt (m + 1) _ hm V⟩
      (PLCell.simplex_card_sub_one_lt hV)]
    unfold succData
    rw [dite_eq_right h]
    exact faceRel_nextData f e he hV

/-- Into a saturated MF-set, a morphism from the sub-MF-set of the
standard simplicial MF-set below `n` extends to one from the sub-MF-set below `n + 1`. -/
theorem IsSaturated.exists_simplicial_restrict_lt_succ (hY : Y.IsSaturated)
    (f : simplicial.restrict {m | m.down < n} (simplicial_faceIdx_mem_setOf_lt n) ⟶ Y) :
    ∃ g : simplicial.restrict {m | m.down < n + 1} (simplicial_faceIdx_mem_setOf_lt (n + 1)) ⟶ Y,
      restrictLift (restrictι _ _ _) (fun i => Nat.lt_succ_of_lt i.property) ≫ g = f := by
  obtain ⟨e, he⟩ := hY.exists_extension (boundaryHom f)
  refine ⟨simplicialRestrictHomMk (succData f e) (faceRel_succData f e he), ?_⟩
  refine simplicialRestrict_hom_ext fun i => ?_
  rw [comp_iso, restrictLift_iso (restrictι _ _ _), restrictι_iso, Category.id_comp,
    simplicialRestrictHomMk_iso]
  -- The index of the composite is `(succData f e _).1` by `comp_map`, which `rw` cannot rewrite
  -- here since the isomorphism of cells depends on it.
  exact succData_of_lt f e ⟨i.val, Nat.lt_succ_of_lt i.property⟩ i.property

variable (Y) in
/-- The morphisms from the sub-MF-sets below `n`, chosen by induction on `n`. -/
private def stages (hY : Y.IsSaturated) :
    (n : ℕ) → simplicial.restrict {m | m.down < n} (simplicial_faceIdx_mem_setOf_lt n) ⟶ Y
  | 0 => simplicialRestrictHomMk (fun i => absurd i.property (Nat.not_lt_zero _))
      fun i => absurd i.property (Nat.not_lt_zero _)
  | n + 1 => (hY.exists_simplicial_restrict_lt_succ (stages hY n)).choose

/-- The stage `n + 1` extends the stage `n`. -/
private theorem stages_succ (hY : Y.IsSaturated) (n : ℕ) :
    restrictLift (restrictι _ _ _) (fun i => Nat.lt_succ_of_lt i.property) ≫
      stages Y hY (n + 1) = stages Y hY n :=
  (hY.exists_simplicial_restrict_lt_succ (stages Y hY n)).choose_spec

/-- The stages agree: the data of a stage at `m` are those of the stage `m + 1`. -/
private theorem stages_data (hY : Y.IsSaturated) {m n : ℕ} (h : m < n) :
    (⟨(stages Y hY n).map ⟨⟨m⟩, h⟩, (stages Y hY n).iso ⟨⟨m⟩, h⟩⟩ : SimplexData Y m) =
      ⟨(stages Y hY (m + 1)).map ⟨⟨m⟩, Nat.lt_succ_self m⟩,
        (stages Y hY (m + 1)).iso ⟨⟨m⟩, Nat.lt_succ_self m⟩⟩ := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
    · exact (simplicialRestrict_data_eq_of_comp (fun _ hi => Nat.lt_succ_of_lt hi)
        (stages_succ hY n) ⟨⟨m⟩, h'⟩).trans (ih h')
    · rfl

/-- **A saturated MF-set receives a morphism from the standard simplicial MF-set**: there are
indices of `Y`, one for each `n`, with isomorphisms from the standard `n`-simplices to their
cells, compatible with the face identifications. This is the morphism of Pardon's proof of his
Lemma 8.7.7 [Pardon2016, §8.7], here for the saturation `SymplecticGeometry.MFSet.IsSaturated`
of this library, which is not Pardon's. -/
theorem IsSaturated.nonempty_simplicial_hom (hY : Y.IsSaturated) :
    Nonempty (simplicial.{u} ⟶ Y) := by
  let D (n : ℕ) : SimplexData Y n :=
    ⟨(stages Y hY (n + 1)).map ⟨⟨n⟩, Nat.lt_succ_self n⟩,
      (stages Y hY (n + 1)).iso ⟨⟨n⟩, Nat.lt_succ_self n⟩⟩
  refine ⟨simplicialHomMk D fun n V _ => ?_⟩
  rw [show D (V.val.card - 1) = _ from
    (stages_data hY (Nat.lt_succ_of_le (PLCell.simplex_card_sub_one_le V))).symm]
  -- The face index `simplicial.faceIdx ⟨n⟩ V` is `⟨V.card - 1⟩` by definition.
  exact faceRel_simplicialRestrict_hom (stages Y hY (n + 1)) ⟨⟨n⟩, Nat.lt_succ_self n⟩ V

end Simplicial

end MFSet

end SymplecticGeometry

end
