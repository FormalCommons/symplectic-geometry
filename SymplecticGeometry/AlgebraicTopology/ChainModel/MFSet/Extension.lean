/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Restrict
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Saturated
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Sigma
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.StratumDim
import SymplecticGeometry.AlgebraicTopology.ChainModel.StratumDim

/-!
# Extending morphisms into a saturated MF-set

Let `Z` be an MF-set, `T` a set of its indices closed under taking faces, and `K` a set of indices
whose faces at the strata other than the greatest all lie in `T`. Then `T ∪ K` is closed under
taking faces too (`SymplecticGeometry.MFSet.faceIdx_mem_union`). If `Y` is saturated and the
cells of the members of `K` are collared (`SymplecticGeometry.PLCell.IsCollared`), every
morphism to `Y` from the sub-MF-set of `Z` on `T` extends to the sub-MF-set on `T ∪ K`
(`SymplecticGeometry.MFSet.IsSaturated.exists_restrict_union_extension`). This is the step of the
induction in Pardon's proof of his Lemma 8.7.7 [Pardon2016, §8.7], for an arbitrary `Z`; the
cells must be collared, since saturation provides fillers only for collared cells.

For `k ∈ K` outside `T`, the morphism `boundaryι (Z.cell k) ≫ Z.facesHom k` from the boundary of
the cell of `k` has its indices in `T`, so composing its lift with the given morphism gives a
morphism from that boundary to `Y`. Saturation extends it over the faces of the cell, and the
image of the greatest stratum, with its isomorphism of cells, is the value of the extension at
`k`. Its compatibility with the faces at the other strata comes from
`SymplecticGeometry.MFSet.facesMap_comp_facesHom`.

These values are assembled into a morphism by `SymplecticGeometry.MFSet.homMk`, which needs the
compatibility with the faces only at the strata other than the greatest.

Iterating this step gives the extension along a morphism `ψ : A ⟶ Z` that is injective on
indices, for a `Z` whose cells are collared
(`SymplecticGeometry.MFSet.IsSaturated.exists_comp_eq_of_injective`). Through
`SymplecticGeometry.MFSet.isoRestrictRange`, a morphism `g : A ⟶ Y` is a morphism from the
sub-MF-set of `Z` on the range of `ψ`. Adding at step `n` the indices of dimension `n`, whose
proper faces have smaller dimension, extends it stage by stage, and the stages agree, so they
form one morphism from `Z`. For an `A` without indices, this gives a morphism from every
MF-set `Z` with collared cells to `Y`
(`SymplecticGeometry.MFSet.IsSaturated.nonempty_hom`); with `Z` the standard simplicial MF-set,
whose cells are standard simplices, that is
`SymplecticGeometry.MFSet.IsSaturated.nonempty_simplicial_hom`. For `g = 𝟙 Y`, this gives a
retraction of `ψ` (`SymplecticGeometry.MFSet.IsSaturated.isSplitMono_of_injective`).
Pardon uses this retraction to fold an MF-set of cylinders back into `Y` in his proof of
Lemma 8.7.7 [Pardon2016, §8.7].

## Main results

* `SymplecticGeometry.MFSet.faceIdx_mem_union`: adding to a set of indices closed under faces
  indices whose proper faces lie in it gives a set closed under faces.
* `SymplecticGeometry.MFSet.IsSaturated.exists_restrict_union_extension`: into a saturated
  MF-set, a morphism from the sub-MF-set on `T` extends to the sub-MF-set on `T ∪ K`, when the
  cells of the members of `K` are collared.
* `SymplecticGeometry.MFSet.IsSaturated.exists_comp_eq_of_injective`: into a saturated MF-set,
  morphisms extend along morphisms injective on indices into an MF-set with collared cells.
* `SymplecticGeometry.MFSet.IsSaturated.isSplitMono_of_injective`: a morphism out of a saturated
  MF-set into an MF-set with collared cells that is injective on indices has a retraction.
* `SymplecticGeometry.MFSet.IsSaturated.nonempty_hom`: every MF-set with collared cells has a
  morphism to a saturated MF-set.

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
whose faces at the strata other than the greatest lie in `T`, and whose cells are collared. Every
morphism `f` to a saturated MF-set `Y` from the sub-MF-set of `Z` on `T` is the restriction of a
morphism from the sub-MF-set on `T ∪ K`. This is the step of the induction in Pardon's proof of
his Lemma 8.7.7 [Pardon2016, §8.7], for the saturation `SymplecticGeometry.MFSet.IsSaturated` of
this library, which is not Pardon's, and which provides fillers only for collared cells. -/
theorem IsSaturated.exists_restrict_union_extension (hY : Y.IsSaturated)
    (hKc : ∀ k ∈ K, (Z.cell k).IsCollared) (f : Z.restrict T hT ⟶ Y) :
    ∃ g : Z.restrict (T ∪ K) (faceIdx_mem_union hT hK) ⟶ Y,
      restrictLift (restrictι Z T hT) (fun i => Or.inl i.property) ≫ g = f := by
  choose e he using fun k (hk : k ∈ K) => hY.exists_extension (hKc k hk) (boundaryHom hT hK f hk)
  refine ⟨homMk (extData hT hK f e) fun i s hs => extData_rel hT hK f e he i s hs, ?_⟩
  refine hom_ext_sigma fun i => ?_
  rw [comp_iso, restrictLift_iso, restrictι_iso, Category.id_comp]
  -- The index of `i` under the inclusion is `⟨i.val, _⟩` by definition.
  exact (homMk_sigma _ _ _).trans (extData_of_mem hT hK f e _ i.property)

end Extension

/-! ### Extension along morphisms injective on indices -/

section Injective

variable {A Y Z : MFSet.{u}} (ψ : A ⟶ Z)

/-- The indices of `Z` in the range of `ψ` or of dimension below `n`. -/
private def stageSet : ℕ → Set Z.ι
  | 0 => Set.range ψ.map
  | n + 1 => stageSet n ∪ {k | (Z.cell k).dim ⊤ = n}

private theorem mem_stageSet_of_dim_lt {k : Z.ι} :
    ∀ {n : ℕ}, (Z.cell k).dim ⊤ < n → k ∈ stageSet ψ n
  | 0, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, h => (Nat.lt_succ_iff_lt_or_eq.mp h).elim
      (fun h' => Or.inl (mem_stageSet_of_dim_lt h')) Or.inr

private theorem stageSet_mono : Monotone (stageSet ψ) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

/-- The faces of an index of dimension `n` at the strata other than the greatest have smaller
dimension, so they lie in `stageSet ψ n`. -/
private theorem faceIdx_mem_stageSet_of_ne_top (n : ℕ) :
    ∀ k ∈ {k : Z.ι | (Z.cell k).dim ⊤ = n}, ∀ s, s ≠ ⊤ → Z.faceIdx k s ∈ stageSet ψ n := by
  intro k (hk : _ = n) s hs
  refine mem_stageSet_of_dim_lt ψ ?_
  rw [dim_top_faceIdx, ← hk]
  exact (Z.cell k).dim_strictMono (lt_top_iff_ne_top.mpr hs)

private theorem faceIdx_mem_stageSet : ∀ n, ∀ i ∈ stageSet ψ n, ∀ s, Z.faceIdx i s ∈ stageSet ψ n
  | 0 => faceIdx_mem_range_map ψ
  | n + 1 => faceIdx_mem_union (faceIdx_mem_stageSet n) (faceIdx_mem_stageSet_of_ne_top ψ n)

variable {ψ} (hψ : Function.Injective ψ.map) (hY : Y.IsSaturated)
  (hZ : Z.HasCollaredCells) (g : A ⟶ Y)

/-- The morphisms from the sub-MF-sets on `stageSet ψ n`, chosen by induction on `n`, starting
from `g`. -/
private def stages : (n : ℕ) → Z.restrict (stageSet ψ n) (faceIdx_mem_stageSet ψ n) ⟶ Y
  | 0 => (isoRestrictRange ψ hψ).inv ≫ g
  | n + 1 => (hY.exists_restrict_union_extension (faceIdx_mem_stageSet ψ n)
      (faceIdx_mem_stageSet_of_ne_top ψ n) (fun k _ => hZ.isCollared_cell k) (stages n)).choose

/-- The stage `n + 1` extends the stage `n`. -/
private theorem stages_succ (n : ℕ) :
    restrictLift (restrictι _ _ _) (fun i => Set.subset_union_left i.property) ≫
      stages hψ hY hZ g (n + 1) = stages hψ hY hZ g n :=
  (hY.exists_restrict_union_extension (faceIdx_mem_stageSet ψ n)
    (faceIdx_mem_stageSet_of_ne_top ψ n) (fun k _ => hZ.isCollared_cell k)
    (stages hψ hY hZ g n)).choose_spec

/-- The stages agree: on the indices of a stage, a later stage has its data. -/
private theorem stages_data {m n : ℕ} (hmn : m ≤ n) {i : Z.ι} (hi : i ∈ stageSet ψ m) :
    (⟨(stages hψ hY hZ g n).map ⟨i, stageSet_mono ψ hmn hi⟩,
        (stages hψ hY hZ g n).iso ⟨i, stageSet_mono ψ hmn hi⟩⟩ :
      Σ y : Y.ι, Z.cell i ⟶ Y.cell y) =
      ⟨(stages hψ hY hZ g m).map ⟨i, hi⟩, (stages hψ hY hZ g m).iso ⟨i, hi⟩⟩ := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hmn ih =>
    exact (restrict_data_eq_of_comp _ (stages_succ hψ hY hZ g n)
      ⟨i, stageSet_mono ψ hmn hi⟩).trans ih

/-- Every index `k` lies in the stage `dim k + 1`. -/
private theorem mem_stageSet_succ_dim (k : Z.ι) : k ∈ stageSet ψ ((Z.cell k).dim ⊤ + 1) :=
  mem_stageSet_of_dim_lt ψ (Nat.lt_succ_self _)

/-- The data of the extension at `k`: those of the stage `dim k + 1`. -/
private def extensionData (k : Z.ι) : Σ y : Y.ι, Z.cell k ⟶ Y.cell y :=
  ⟨(stages hψ hY hZ g _).map ⟨k, mem_stageSet_succ_dim k⟩,
    (stages hψ hY hZ g _).iso ⟨k, mem_stageSet_succ_dim k⟩⟩

/-- The data of the extension at an index of any stage are those of that stage. -/
private theorem extensionData_eq {n : ℕ} {i : Z.ι} (hi : i ∈ stageSet ψ n) :
    extensionData hψ hY hZ g i =
      ⟨(stages hψ hY hZ g n).map ⟨i, hi⟩, (stages hψ hY hZ g n).iso ⟨i, hi⟩⟩ :=
  (stages_data hψ hY hZ g (le_max_left _ n) (mem_stageSet_succ_dim i)).symm.trans
    (stages_data hψ hY hZ g (le_max_right _ n) hi)

/-- The extension, assembled from the stages. -/
private def extension : Z ⟶ Y :=
  homMk (extensionData hψ hY hZ g) fun x s _ => by
    have hx := mem_stageSet_succ_dim (ψ := ψ) x
    rw [extensionData_eq hψ hY hZ g (faceIdx_mem_stageSet ψ _ x hx s),
      extensionData_eq hψ hY hZ g hx]
    -- The face indices and identifications of a sub-MF-set are those of `Z` by definition.
    exact ⟨(stages hψ hY hZ g _).map_faceIdx ⟨x, hx⟩ s,
      (stages hψ hY hZ g _).faceIso_comp_iso ⟨x, hx⟩ s⟩

/-- The extension restricts to each stage. -/
private theorem restrictι_extension (n : ℕ) :
    Z.restrictι (stageSet ψ n) (faceIdx_mem_stageSet ψ n) ≫ extension hψ hY hZ g =
      stages hψ hY hZ g n := by
  refine hom_ext_sigma fun i => ?_
  rw [comp_iso, restrictι_iso, Category.id_comp]
  -- The index of `i` under the inclusion is `i.val` by definition.
  exact (homMk_sigma _ _ _).trans (extensionData_eq hψ hY hZ g i.property)

/-- **Into a saturated MF-set, morphisms extend along morphisms injective on indices.** If `Y` is
saturated, the cells of `Z` are collared and `ψ : A ⟶ Z` is injective on indices, every
morphism `g : A ⟶ Y` is `ψ ≫ h` for some `h : Z ⟶ Y`. Unlike
`SymplecticGeometry.MFSet.exists_comp_eq_of_injective`, which factors a morphism into `Z` through
`ψ`, this extends a morphism out of `A` along `ψ`. Pardon uses this
extension property, for his notion of saturation, in his proof of Lemma 8.7.7 [Pardon2016, §8.7];
here it is stated for the saturation `SymplecticGeometry.MFSet.IsSaturated` of this library,
which is not Pardon's, and so for a `Z` whose cells are collared. -/
theorem IsSaturated.exists_comp_eq_of_injective (hY : Y.IsSaturated)
    (hZ : Z.HasCollaredCells) (ψ : A ⟶ Z) (hψ : Function.Injective ψ.map) (g : A ⟶ Y) :
    ∃ h : Z ⟶ Y, ψ ≫ h = g := by
  refine ⟨extension hψ hY hZ g, ?_⟩
  have h0 := restrictι_extension hψ hY hZ g 0
  -- The stage `0` lives on the range of `ψ`, by the definitions of `stageSet` and `stages`.
  change Z.restrictι (Set.range ψ.map) (faceIdx_mem_range_map ψ) ≫ extension hψ hY hZ g =
    (isoRestrictRange ψ hψ).inv ≫ g at h0
  calc ψ ≫ extension hψ hY hZ g
      = (isoRestrictRange ψ hψ).hom ≫ Z.restrictι _ _ ≫ extension hψ hY hZ g := by
        rw [isoRestrictRange_hom, restrictLift_restrictι_assoc]
    _ = g := by rw [h0, Iso.hom_inv_id_assoc]

end Injective

/-- **A morphism out of a saturated MF-set that is injective on indices has a retraction.** If
`Y` is saturated, the cells of `Z` are collared and `ψ : Y ⟶ Z` is injective on indices, there
is `r : Z ⟶ Y` with `ψ ≫ r = 𝟙 Y`. This is the retraction of Pardon's proof of his
Lemma 8.7.7 [Pardon2016, §8.7], for the saturation of this library. -/
theorem IsSaturated.isSplitMono_of_injective {Y Z : MFSet.{u}} (hY : Y.IsSaturated)
    (hZ : Z.HasCollaredCells) (ψ : Y ⟶ Z) (hψ : Function.Injective ψ.map) :
    IsSplitMono ψ :=
  let ⟨h, e⟩ := hY.exists_comp_eq_of_injective hZ ψ hψ (𝟙 Y)
  IsSplitMono.mk' ⟨h, e⟩

/-- **Every MF-set with collared cells has a morphism to a saturated MF-set.** If `Y` is
saturated, there is a morphism `Z ⟶ Y` for every MF-set `Z` whose cells are collared: the
inclusion of the sub-MF-set of `Z` on no index is injective on indices, and the morphism from
that sub-MF-set to `Y` (`SymplecticGeometry.MFSet.homOfIsEmpty`) extends along it. -/
theorem IsSaturated.nonempty_hom {Y : MFSet.{u}} (hY : Y.IsSaturated) {Z : MFSet.{u}}
    (hZ : Z.HasCollaredCells) : Nonempty (Z ⟶ Y) :=
  ⟨(hY.exists_comp_eq_of_injective hZ (Z.restrictι ∅ fun _ hi => hi.elim)
    (restrictι_injective _ _ _) (homOfIsEmpty _ Y)).choose⟩

end MFSet

end SymplecticGeometry

end
