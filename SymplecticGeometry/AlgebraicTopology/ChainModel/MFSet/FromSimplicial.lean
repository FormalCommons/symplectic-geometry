/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated

/-!
# A morphism from the standard simplicial MF-set into a saturated MF-set

A saturated MF-set `Y` receives a morphism from the standard simplicial MF-set
`SymplecticGeometry.MFSet.simplicial`
(`SymplecticGeometry.MFSet.IsSaturated.nonempty_simplicial_hom`), as in Pardon's proof of his
Lemma 8.7.7 [Pardon2016, §8.7]. Such a morphism is an index of `Y` for each `n`, with an
isomorphism from the standard `n`-simplex to its cell, compatible with the face identifications.

These are chosen by induction on `n`. Those of dimension below `n` form a morphism to `Y` from
the sub-MF-set of `SymplecticGeometry.MFSet.simplicial` below `n`
(`SymplecticGeometry.MFSet.restrict`). Through `SymplecticGeometry.MFSet.facesHom`, the faces of
the standard `n`-simplex other than the greatest map to that sub-MF-set, which gives a morphism
from the boundary of the standard `n`-simplex to `Y`. Since `Y` is saturated, it extends over the
faces of the simplex, and the image of the greatest stratum is the index of dimension `n`. The
extension is determined by that index and its isomorphism of cells
(`SymplecticGeometry.MFSet.facesMap_comp_facesHom`), which gives the compatibility of the new
index with the faces. At the greatest stratum this compatibility holds for any index, by
`PLCell.simplexFaceIso_top_comp_eqToHom` and `PLCell.Iso.face_top`.

## Main results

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

variable {Y : MFSet.{u}}

variable (Y) in
/-- An index of `Y` with an isomorphism from the standard `n`-simplex to its cell. -/
private abbrev SimplexData (n : ℕ) : Type u :=
  Σ y : Y.ι, PLCell.simplex.{u} n ⟶ Y.cell y

/-- The face of `a` at the stratum `V` of the standard simplex is `b`, read through
`PLCell.simplexFaceIso` and the equality `V.card - 1 = k` of dimensions. -/
private def FaceRel {n k : ℕ} (a : SimplexData Y n) (V : (PLCell.simplex.{u} n).Idx)
    (hk : V.val.card - 1 = k) (b : SimplexData Y k) : Prop :=
  ∃ h : b.1 = Y.faceIdx a.1 (a.2.idxIso V),
    PLCell.simplexFaceIso n V ≫ eqToHom (congrArg PLCell.simplex hk) ≫ b.2 =
      a.2.face V ≫ Y.faceIso a.1 (a.2.idxIso V) ≫ eqToHom (congrArg Y.cell h.symm)

/-- At the greatest stratum, the face of `a` is `a` itself. -/
private theorem faceRel_top {n : ℕ} (a : SimplexData Y n)
    (hk : (⊤ : (PLCell.simplex.{u} n).Idx).val.card - 1 = n) : FaceRel a ⊤ hk a := by
  have hm : a.2.idxIso ⊤ = ⊤ := (PLCell.Iso.idxIso a.2).map_top
  refine ⟨by rw [hm, Y.faceIdx_top], ?_⟩
  have h1 := PLCell.simplexFaceIso_top_comp_eqToHom.{u} n
  have h2 := PLCell.Iso.face_top a.2
  have h3 := eqToHom_naturality (Y.faceIso a.1) hm
  have h4 : Y.faceIso a.1 (a.2.idxIso ⊤) = eqToHom (congrArg (Y.cell a.1).face hm) ≫
      (Y.cell a.1).faceTopIso ≫ eqToHom (by rw [hm, Y.faceIdx_top]) := by
    rw [← cancel_mono (eqToHom (congrArg (Y.cell ∘ Y.faceIdx a.1) hm)), h3, Y.faceIso_top]
    simp
  rw [← Category.assoc, h1, ← h2, h4]
  simp

/-- The indices of the standard simplicial MF-set below `n` are closed under taking faces. -/
private theorem simplicial_faceIdx_mem_lt {n : ℕ} :
    ∀ i ∈ {m : simplicial.{u}.ι | m.down < n}, ∀ s,
      simplicial.faceIdx i s ∈ {m : simplicial.{u}.ι | m.down < n} :=
  fun _ hi s => lt_of_le_of_lt (PLCell.simplex_card_sub_one_le s) hi

variable (Y) in
/-- Indices of `Y` with isomorphisms from the standard simplices of dimension below `n`,
compatible with the faces. -/
private structure Stage (n : ℕ) where
  data : ∀ m, m < n → SimplexData Y m
  rel : ∀ m (hm : m < n) (V : (PLCell.simplex.{u} m).Idx) k (hk : V.val.card - 1 = k)
    (hk' : k < n), FaceRel (data m hm) V hk (data k hk')

variable {n : ℕ}

/-- A stage, as a morphism from the sub-MF-set of the standard simplicial MF-set below `n`. -/
private def Stage.toHom (d : Stage Y n) :
    simplicial.restrict {m | m.down < n} simplicial_faceIdx_mem_lt ⟶ Y where
  map i := (d.data i.val.down i.property).1
  iso i := (d.data i.val.down i.property).2
  map_faceIdx i s := (d.rel _ i.property s _ rfl _).1
  -- The face indices and identifications of `simplicial` are those of `FaceRel` by definition.
  faceIso_comp_iso i s := by
    obtain ⟨_, h⟩ := d.rel _ i.property s _ rfl
      (lt_of_le_of_lt (PLCell.simplex_card_sub_one_le s) i.property)
    rw [eqToHom_refl, Category.id_comp] at h
    exact h

/-- The morphism from the boundary of the standard `n`-simplex given by a stage. -/
private def Stage.boundaryHom (d : Stage Y n) : boundary (PLCell.simplex.{u} n) ⟶ Y :=
  restrictLift (boundaryι _ ≫ simplicial.facesHom ⟨n⟩)
    (fun V => PLCell.simplex_card_sub_one_lt V.property) ≫ d.toHom

/-- An extension over the faces of the standard `n`-simplex of the morphism from its boundary. -/
private def Stage.extension (hY : Y.IsSaturated) (d : Stage Y n) :
    faces (PLCell.simplex.{u} n) ⟶ Y :=
  (hY.exists_extension d.boundaryHom).choose

/-- The extension restricts to the morphism from the boundary. -/
private theorem Stage.boundaryι_extension (hY : Y.IsSaturated) (d : Stage Y n) :
    boundaryι _ ≫ d.extension hY = d.boundaryHom :=
  (hY.exists_extension d.boundaryHom).choose_spec

/-- The data at `n` given by the extension. -/
private def Stage.next (hY : Y.IsSaturated) (d : Stage Y n) : SimplexData Y n :=
  ⟨(d.extension hY).map ⊤, inv (PLCell.simplex.{u} n).faceTopIso ≫ (d.extension hY).iso ⊤⟩

/-- The faces of the data at `n` given by the extension, at the strata other than the greatest,
are the data of the stage. -/
private theorem Stage.faceRel_next (hY : Y.IsSaturated) (d : Stage Y n)
    {V : (PLCell.simplex.{u} n).Idx} (hV : V ≠ ⊤) :
    FaceRel (d.next hY) V rfl (d.data _ (PLCell.simplex_card_sub_one_lt hV)) := by
  have H := (boundaryι _ ≫= facesMap_comp_facesHom (d.extension hY)).trans
    (d.boundaryι_extension hY)
  have hmap : (d.data _ (PLCell.simplex_card_sub_one_lt hV)).1 =
      Y.faceIdx (d.next hY).1 ((d.next hY).2.idxIso V) :=
    (Hom.congr_map H ⟨V, hV⟩).symm
  refine ⟨hmap, ?_⟩
  have h : 𝟙 _ ≫ PLCell.Iso.face (d.next hY).2 V ≫
      Y.faceIso (d.next hY).1 ((d.next hY).2.idxIso V) =
      ((𝟙 _ ≫ PLCell.simplexFaceIso n V) ≫ (d.data _ (PLCell.simplex_card_sub_one_lt hV)).2) ≫
        eqToHom (congrArg Y.cell hmap) :=
    Hom.congr_iso H ⟨V, hV⟩
  rw [Category.id_comp, Category.id_comp] at h
  refine Eq.symm ((Category.assoc _ _ _).symm.trans ((h =≫ _).trans ?_))
  rw [eqToHom_refl, Category.id_comp]
  refine (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  rw [eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The next stage: the data of `d` below `n`, and `Stage.next` at `n`. -/
private def Stage.succ (hY : Y.IsSaturated) (d : Stage Y n) : Stage Y (n + 1) where
  data m hm := if h : m < n then d.data m h else
    (Nat.eq_of_lt_succ_of_not_lt hm h).symm ▸ d.next hY
  rel m hm V k hk hk' := by
    by_cases h : m < n
    · have hkn : k < n := hk ▸ lt_of_le_of_lt (PLCell.simplex_card_sub_one_le V) h
      rw [dite_eq_left h, dite_eq_left hkn]
      exact d.rel m h V k hk hkn
    · obtain rfl : m = n := Nat.eq_of_lt_succ_of_not_lt hm h
      rw [dite_eq_right h]
      by_cases hV : V = ⊤
      · subst hV
        obtain rfl : k = m := hk.symm.trans PLCell.simplex_dim_top
        rw [dite_eq_right h]
        exact faceRel_top _ hk
      · subst hk
        rw [dite_eq_left (PLCell.simplex_card_sub_one_lt hV)]
        exact d.faceRel_next hY hV

/-- The next stage keeps the data below `n`. -/
private theorem Stage.succ_data_of_lt (hY : Y.IsSaturated) (d : Stage Y n) {m : ℕ}
    (hm : m < n + 1) (h : m < n) : (d.succ hY).data m hm = d.data m h :=
  dite_eq_left h

variable (Y) in
/-- The stages of the construction, by induction on the dimension. -/
private def stages (hY : Y.IsSaturated) : (n : ℕ) → Stage Y n
  | 0 => ⟨fun m h => absurd h (Nat.not_lt_zero m), fun m h => absurd h (Nat.not_lt_zero m)⟩
  | n + 1 => (stages hY n).succ hY

/-- The stages agree: the data of a stage at `m` is that of the stage `m + 1`. -/
private theorem stages_data (hY : Y.IsSaturated) {m n : ℕ} (h : m < n) :
    (stages Y hY n).data m h = (stages Y hY (m + 1)).data m (Nat.lt_succ_self m) := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ n ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | rfl
    · exact ((stages Y hY n).succ_data_of_lt hY h h').trans (ih h')
    · rfl

/-- **A saturated MF-set receives a morphism from the standard simplicial MF-set**: there are
indices `y n` of `Y` with isomorphisms from the standard `n`-simplices to their cells, compatible
with the face identifications. They are built by induction on `n`: the indices of dimension below
`n` give a morphism from the boundary of the standard `n`-simplex to `Y`, which extends over its
faces since `Y` is saturated, and the extension gives the index of dimension `n`. This is the
morphism that Pardon chooses in his proof of Lemma 8.7.7 [Pardon2016, §8.7], here for the
saturation `SymplecticGeometry.MFSet.IsSaturated` of this library, which is not Pardon's. -/
theorem IsSaturated.nonempty_simplicial_hom (hY : Y.IsSaturated) :
    Nonempty (simplicial.{u} ⟶ Y) := by
  let D (n : ℕ) : SimplexData Y n := (stages Y hY (n + 1)).data n (Nat.lt_succ_self n)
  have hD (n : ℕ) (V : (PLCell.simplex.{u} n).Idx) : FaceRel (D n) V rfl (D _) := by
    have := (stages Y hY (n + 1)).rel n (Nat.lt_succ_self n) V _ rfl
      (Nat.lt_succ_of_le (PLCell.simplex_card_sub_one_le V))
    rwa [stages_data hY (m := V.val.card - 1)] at this
  exact ⟨{
    map n := (D n.down).1
    iso n := (D n.down).2
    -- The face indices and identifications of `simplicial` are those of `FaceRel` by definition.
    map_faceIdx n V := (hD n.down V).1
    faceIso_comp_iso n V := by
      obtain ⟨_, h⟩ := hD n.down V
      rw [eqToHom_refl, Category.id_comp] at h
      exact h }⟩

end Simplicial

end MFSet

end SymplecticGeometry

end
