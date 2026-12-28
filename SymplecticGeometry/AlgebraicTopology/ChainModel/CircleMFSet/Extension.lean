/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.ChangeSpace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Saturated
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Restrict
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Extension
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.StratumDim

/-!
# Extending morphisms into a saturated circle MF-set

The saturation of a circle MF-set `Y` (`SymplecticGeometry.CircleMFSet.IsSaturated`) extends a
morphism `boundary _ X ⟶ Y` over `faces _ X` for a circle cell `X` into `Y.space` and a morphism
whose map of spaces is the identity. This file removes that restriction: for a circle cell
`X : CircleCell E` with collared base into any space `E` with a principal orbit bundle, every
morphism `b : boundary hE X ⟶ Y` extends over `faces hE X`
(`SymplecticGeometry.CircleMFSet.IsSaturated.exists_extension_of_spaceMap`).

The proof changes the space of the faces and of the boundary of `X` along the map of spaces `φ`
of `b` (`SymplecticGeometry.CircleMFSet.changeSpace`): this gives the faces and the boundary of the
circle cell `X.postcomp φ` into `Y.space`
(`SymplecticGeometry.CircleMFSet.changeSpace_faces`,
`SymplecticGeometry.CircleMFSet.changeSpace_boundary`), compatibly with the inclusions of the
boundaries (`SymplecticGeometry.CircleMFSet.boundaryι_comp_toChangeSpace`). The morphism `b`
factors through the change of space by a morphism with the identity as map of spaces
(`SymplecticGeometry.CircleMFSet.toChangeSpace_comp_fromChangeSpace`), to which the saturation of
`Y` applies.

Iterating this over the indices of a circle MF-set `Z` extends morphisms along a morphism
`ψ : A ⟶ Z` that is injective on indices, when the bases of `Z` are collared
(`SymplecticGeometry.CircleMFSet.IsSaturated.exists_comp_eq_of_injective`), with any continuous
equivariant map of spaces `φ` from `Z.space` that is compatible with `ψ` and the given morphism
`g : A ⟶ Y`. A morphism of circle MF-sets is its map of spaces, its morphism of bases and its
shifts, and the shifts are subject to no condition along faces. So the proof adapts that of
`SymplecticGeometry.MFSet.IsSaturated.exists_comp_eq_of_injective` on the bases, through
`SymplecticGeometry.MFSet.restrictUnionExtension` and `SymplecticGeometry.MFSet.glueRestrict`,
and chooses the shifts index by index (`SymplecticGeometry.CircleMFSet.Hom.ofExistsShift`):

* one step (`SymplecticGeometry.CircleMFSet.IsSaturated.exists_restrict_union_extension`) extends
  a morphism from the sub-circle-MF-set (`SymplecticGeometry.CircleMFSet.restrict`) of `Z` on a
  set `T` of indices closed under faces to the sub-circle-MF-set on `T ∪ K`, when the proper faces
  of the members of `K` lie in `T`: at `k ∈ K`, the morphism from the boundary of the circle cell
  of `k` extends over its faces by `exists_extension_of_spaceMap`, and its greatest stratum gives
  the index, the isomorphism of cells and the shift at `k`;
* the steps start from `g` on the range of `ψ`, through
  `SymplecticGeometry.CircleMFSet.isoRestrictRange`, add at step `n` the indices of dimension `n`,
  and are glued into one morphism from `Z`.

This is the form of the extension property of saturated $S^1$-MF-sets in which Pardon uses it to
build morphisms into them [Pardon2016, §8.7].

## Main results

* `SymplecticGeometry.CircleMFSet.changeSpace_faces`,
  `SymplecticGeometry.CircleMFSet.changeSpace_boundary`,
  `SymplecticGeometry.CircleMFSet.boundaryι_comp_toChangeSpace`: faces and boundaries of circle
  cells under a change of space.
* `SymplecticGeometry.CircleMFSet.IsSaturated.exists_extension_of_spaceMap`: in a saturated
  circle MF-set, morphisms from the boundary of a circle cell with collared base, with any map of
  spaces, extend over its faces.
* `SymplecticGeometry.CircleMFSet.IsSaturated.exists_restrict_union_extension`: into a saturated
  circle MF-set, a morphism from the sub-circle-MF-set on `T` extends to the sub-circle-MF-set on
  `T ∪ K`, when the cells of the members of `K` are collared.
* `SymplecticGeometry.CircleMFSet.IsSaturated.exists_comp_eq_of_injective`: into a saturated
  circle MF-set, morphisms extend along morphisms injective on indices into a circle MF-set with
  collared bases, with a given map of spaces.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7
-/

public section

noncomputable section

open CategoryTheory

namespace SymplecticGeometry

open OrderedTriangulation

namespace CircleMFSet

universe v

variable {E F : Type v} [TopologicalSpace E] [MulAction Circle E] [ContinuousSMul Circle E]
  [TopologicalSpace F] [MulAction Circle F] [ContinuousSMul Circle F]
  (hE : HasPrincipalOrbitBundle Circle E) (X : CircleCell E) (φ : C(E, F))
  (hφ : ∀ (g : Circle) (x : E), φ (g • x) = g • φ x) (hF : HasPrincipalOrbitBundle Circle F)

/-- Changing the space of the circle MF-set of faces of a circle cell `X` along `φ` gives the
circle MF-set of faces of `X.postcomp φ`. -/
theorem changeSpace_faces : (faces hE X).changeSpace φ hφ hF = faces hF (X.postcomp φ) :=
  (rfl)

/-- Changing the space of the circle MF-set of the boundary of a circle cell `X` along `φ` gives
the circle MF-set of the boundary of `X.postcomp φ`. -/
theorem changeSpace_boundary : (boundary hE X).changeSpace φ hφ hF = boundary hF (X.postcomp φ) :=
  (rfl)

/-- The inclusion of the boundary of a circle cell `X` into its faces, followed by the change of
space along `φ`, is the change of space of the boundary followed by the inclusion of the boundary
of `X.postcomp φ` into its faces. Both sides are morphisms from `boundary hE X` to `faces hF
(X.postcomp φ)`, which are the changes of space of `boundary hE X` and `faces hE X` by
definition (`changeSpace_boundary`, `changeSpace_faces`). -/
@[reassoc]
theorem boundaryι_comp_toChangeSpace :
    boundaryι hE X ≫ (faces hE X).toChangeSpace φ hφ hF =
      (boundary hE X).toChangeSpace φ hφ hF ≫ boundaryι hF (X.postcomp φ) := by
  refine hom_ext ?_ ?_
  · simp only [comp_spaceMap, toChangeSpace_spaceMap, boundaryι_spaceMap]
    ext x
    rfl
  · simp only [comp_base, toChangeSpace_base, boundaryι_base, Category.id_comp,
      Category.comp_id]
    -- The base of `X.postcomp φ` is `X.base` by definition (`CircleCell.postcomp_base`); `rw`
    -- cannot use that lemma here, since the type of `MFSet.boundaryι` depends on the cell.
    rfl

variable {Y : CircleMFSet.{v}}

/-- In a saturated circle MF-set `Y`, every morphism `b` to `Y` from the boundary of a circle cell
`X` with collared base, into any space `E` with a principal orbit bundle and with any map of
spaces, extends over the faces of `X`: there is `f : faces hE X ⟶ Y` with
`boundaryι hE X ≫ f = b`. The map of spaces of `f` is then that of `b`, since that of
`boundaryι hE X` is the identity. -/
theorem IsSaturated.exists_extension_of_spaceMap {hE : HasPrincipalOrbitBundle Circle E}
    (hY : Y.IsSaturated) {X : CircleCell E} (hX : X.base.IsCollared) (b : boundary hE X ⟶ Y) :
    ∃ f : faces hE X ⟶ Y, boundaryι hE X ≫ f = b := by
  obtain ⟨g, hg⟩ := hY.exists_extension (X := X.postcomp (Hom.spaceMap b)) hX
    (fromChangeSpace b) (fromChangeSpace_spaceMap b)
  refine ⟨(faces hE X).toChangeSpace _ (Hom.spaceMap_smul b) Y.hasPrincipalOrbitBundle ≫ g, ?_⟩
  rw [boundaryι_comp_toChangeSpace_assoc, hg, toChangeSpace_comp_fromChangeSpace]

/-- An index `d.1` of `Y` with an isomorphism `d.2` from a cell `C` to its cell admits a
piecewise-linear shift that makes it commute with the maps `m` and `Y.map d.1` to `Y.space`. -/
private def HasShift {C : PLCell.{0}} (m : C → Y.space)
    (d : Σ y : Y.base.ι, C ⟶ Y.base.cell y) : Prop :=
  ∃ c : C → AddCircle (1 : ℝ), C.triangulation.IsPLMap addCircle c ∧
    ∀ n, (c n).toCircle • Y.map d.1 (d.2 n) = m n

/-- A morphism of circle MF-sets has shifts at each index. -/
private theorem hasShift_hom {W : CircleMFSet.{v}} (g : W ⟶ Y) (i : W.base.ι) :
    HasShift (C := W.base.cell i) (fun n => Hom.spaceMap g (W.map i n))
      ⟨(Hom.base g).map i, (Hom.base g).iso i⟩ :=
  ⟨Hom.shift g i, Hom.isPLMap_shift g i, Hom.smul_map g i⟩

/-- Shifts persist when an isomorphism of cells is composed before. -/
private theorem HasShift.comp {C C' : PLCell.{0}} {m : C → Y.space}
    {d : Σ y : Y.base.ι, C ⟶ Y.base.cell y} (h : HasShift m d) (u : C' ⟶ C) :
    HasShift (m ∘ u) ⟨d.1, u ≫ d.2⟩ := by
  obtain ⟨c, hc, hcm⟩ := h
  refine ⟨c ∘ u, hc.comp (PLCell.Iso.isPLMap u), fun n => ?_⟩
  rw [CategoryTheory.comp_apply]
  exact hcm (u n)

/-! ### Extension over indices whose proper faces are known -/

section Step

variable {Z : CircleMFSet.{v}} {T K : Set Z.base.ι} (hT : ∀ i ∈ T, ∀ s, Z.base.faceIdx i s ∈ T)
  (hK : ∀ k ∈ K, ∀ s, s ≠ ⊤ → Z.base.faceIdx k s ∈ T)

/-- **Into a saturated circle MF-set, a morphism extends over indices whose proper faces are in
its domain.** Let `T` be a set of indices of the bases of `Z` closed under taking faces, and `K`
a set of indices whose faces at the strata other than the greatest lie in `T`, and whose cells
are collared. Every morphism `f` to a saturated circle MF-set `Y` from the sub-circle-MF-set of
`Z` on `T` is the restriction of a morphism from the sub-circle-MF-set on `T ∪ K`. This is the
form for circle MF-sets of
`SymplecticGeometry.MFSet.IsSaturated.exists_restrict_union_extension`. -/
theorem IsSaturated.exists_restrict_union_extension (hY : Y.IsSaturated)
    (hKc : ∀ k ∈ K, (Z.base.cell k).IsCollared) (f : Z.restrict T hT ⟶ Y) :
    ∃ g : Z.restrict (T ∪ K) (MFSet.faceIdx_mem_union hT hK) ⟶ Y,
      restrictLift (restrictι Z T hT) (fun i => Or.inl i.property) ≫ g = f := by
  let b : ∀ k ∈ K, boundary Z.hasPrincipalOrbitBundle (Z.circleCell k) ⟶ Y := fun k hk =>
    restrictLift (boundaryι _ _ ≫ Z.facesHom k) (fun s => by
      rw [comp_base, boundaryι_base, facesHom_base]
      exact hK k hk s.val s.property) ≫ f
  choose e he using fun k (hk : k ∈ K) =>
    hY.exists_extension_of_spaceMap (X := Z.circleCell k) (hKc k hk) (b k hk)
  have he' : ∀ k (hk : k ∈ K), MFSet.boundaryι _ ≫ Hom.base (e k hk) =
      MFSet.restrictBoundaryHom hT hK (Hom.base f) hk := fun k hk => by
    have h := congrArg Hom.base (he k hk)
    simp only [b, comp_base, restrictLift_base, boundaryι_base, facesHom_base] at h
    rw [MFSet.restrictBoundaryHom_def]
    exact h
  have hsp : ∀ k (hk : k ∈ K), Hom.spaceMap (e k hk) = Hom.spaceMap f := fun k hk => by
    have h := congrArg Hom.spaceMap (he k hk)
    simp only [b, comp_spaceMap, boundaryι_spaceMap, restrictLift_spaceMap,
      facesHom_spaceMap] at h
    exact h
  let B := MFSet.restrictUnionExtension hT hK (Hom.base f) (fun k hk => Hom.base (e k hk)) he'
  have hB : MFSet.restrictLift (MFSet.restrictι Z.base T hT) (fun i => Or.inl i.property) ≫ B =
      Hom.base f :=
    MFSet.restrictLift_restrictι_comp_restrictUnionExtension hT hK _ _ he'
  refine ⟨Hom.ofExistsShift (Y := Z.restrict (T ∪ K) (MFSet.faceIdx_mem_union hT hK))
    (Hom.spaceMap (Y := Z.restrict T hT) f) (Hom.spaceMap_smul (Y := Z.restrict T hT) f) B
    fun i => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := i
    -- The cell and the map of the index `⟨j, hj⟩` of a sub-circle-MF-set are those of `j`.
    change HasShift (C := Z.base.cell j) (fun n => Hom.spaceMap f (Z.map j n))
      ⟨B.map ⟨j, hj⟩, B.iso ⟨j, hj⟩⟩
    by_cases hjT : j ∈ T
    · rw [MFSet.restrict_data_eq_of_comp (hS := hT) Set.subset_union_left hB ⟨j, hjT⟩]
      exact hasShift_hom f ⟨j, hjT⟩
    · have hjK : j ∈ K := hj.resolve_left hjT
      rw [MFSet.restrictUnionExtension_sigma_of_notMem hT hK _ _ he' ⟨j, hj⟩ hjT]
      convert (hasShift_hom (e j hjK) ⊤).comp (inv (Z.base.cell j).faceTopIso) using 1
      funext n
      rw [Function.comp_apply, hsp, faces_map_apply, PLCell.inv_faceTopIso_apply_coe,
        circleCell_map]
  · refine hom_ext ?_ ?_
    · simp only [comp_spaceMap, Hom.ofExistsShift_spaceMap]
      exact ContinuousMap.comp_id _
    · simp only [comp_base, Hom.ofExistsShift_base]
      exact hB

end Step

/-! ### Extension along morphisms injective on indices -/

section Injective

variable {A Z : CircleMFSet.{v}} {ψ : A ⟶ Z} (hψ : Function.Injective (Hom.base ψ).map)
  (hY : Y.IsSaturated) (hZ : Z.base.HasCollaredCells) (g : A ⟶ Y) {φ : C(Z.space, Y.space)}
  (hφ : ∀ (c : Circle) x, φ (c • x) = c • φ x) (hφψ : φ.comp (Hom.spaceMap ψ) = Hom.spaceMap g)

include hφψ in
/-- The morphism `g`, from `A` with its space changed along the map of spaces of `ψ`, with map
of spaces `φ`. -/
private def stageZero :
    A.changeSpace (Hom.spaceMap ψ) (Hom.spaceMap_smul ψ) Z.hasPrincipalOrbitBundle ⟶ Y where
  spaceMap := φ
  spaceMap_smul := hφ
  base := Hom.base (Y := A) (Y' := Y) g
  shift := Hom.shift (Y := A) (Y' := Y) g
  isPLMap_shift := Hom.isPLMap_shift (Y := A) (Y' := Y) g
  smul_map i n := by
    rw [changeSpace_map]
    exact (Hom.smul_map g i n).trans (DFunLike.congr_fun hφψ.symm (A.map i n))

/-- The morphisms from the sub-circle-MF-sets on `MFSet.rangeUnionDimLt (Hom.base ψ) n`, chosen
by induction on `n`, starting from `g`. -/
private def stages : (n : ℕ) →
    Z.restrict (MFSet.rangeUnionDimLt (Hom.base ψ) n) (MFSet.faceIdx_mem_rangeUnionDimLt _ n) ⟶ Y
  | 0 => (isoRestrictRange ψ hψ).inv ≫ stageZero g hφ hφψ
  | n + 1 => (hY.exists_restrict_union_extension (MFSet.faceIdx_mem_rangeUnionDimLt _ n)
      (MFSet.faceIdx_mem_rangeUnionDimLt_of_ne_top _ n) (fun k _ => hZ.isCollared_cell k)
      (stages n)).choose

/-- The stage `n + 1` extends the stage `n`. -/
private theorem stages_succ (n : ℕ) :
    restrictLift (restrictι _ _ _)
        (fun i => MFSet.rangeUnionDimLt_mono (Hom.base ψ) n.le_succ i.property) ≫
      stages hψ hY hZ g hφ hφψ (n + 1) = stages hψ hY hZ g hφ hφψ n :=
  (hY.exists_restrict_union_extension (MFSet.faceIdx_mem_rangeUnionDimLt _ n)
    (MFSet.faceIdx_mem_rangeUnionDimLt_of_ne_top _ n) (fun k _ => hZ.isCollared_cell k)
    (stages hψ hY hZ g hφ hφψ n)).choose_spec

/-- Every stage has the map of spaces `φ`. -/
private theorem stages_spaceMap : ∀ n, Hom.spaceMap (stages hψ hY hZ g hφ hφψ n) = φ
  | 0 => by
    -- The stage `0` is `(isoRestrictRange ψ hψ).inv ≫ stageZero g hφ hφψ` by definition.
    exact (comp_spaceMap (isoRestrictRange ψ hψ).inv (stageZero g hφ hφψ)).trans
      ((congrArg (ContinuousMap.comp _) (isoRestrictRange_inv_spaceMap ψ hψ)).trans
        (ContinuousMap.comp_id φ))
  | n + 1 => by
    have h := congrArg Hom.spaceMap (stages_succ hψ hY hZ g hφ hφψ n)
    rw [comp_spaceMap, restrictLift_spaceMap, restrictι_spaceMap, stages_spaceMap n] at h
    exact (ContinuousMap.comp_id _).symm.trans h

/-- The morphism of bases of the stage `n`. -/
private def stageBase (n : ℕ) : Z.base.restrict (MFSet.rangeUnionDimLt (Hom.base ψ) n)
    (MFSet.faceIdx_mem_rangeUnionDimLt _ n) ⟶ Y.base :=
  Hom.base (stages hψ hY hZ g hφ hφψ n)

/-- The morphism of bases of the stage `n + 1` restricts to that of the stage `n`. -/
private theorem stageBase_succ (n : ℕ) :
    MFSet.restrictLift (MFSet.restrictι Z.base _ _)
        (fun i => MFSet.rangeUnionDimLt_mono (Hom.base ψ) n.le_succ i.property) ≫
      stageBase hψ hY hZ g hφ hφψ (n + 1) = stageBase hψ hY hZ g hφ hφψ n := by
  have h := congrArg Hom.base (stages_succ hψ hY hZ g hφ hφψ n)
  simp only [comp_base, restrictLift_base, restrictι_base] at h
  exact h

/-- The morphism of bases of the stage `0` is the inverse of `MFSet.isoRestrictRange` followed
by the morphism of bases of `g`. -/
private theorem stageBase_zero :
    stageBase hψ hY hZ g hφ hφψ 0 = (MFSet.isoRestrictRange (Hom.base ψ) hψ).inv ≫ Hom.base g :=
  -- The stage `0` is `(isoRestrictRange ψ hψ).inv ≫ stageZero g hφ hφψ`, and the morphism of
  -- bases of `stageZero g hφ hφψ` is that of `g`, by definition.
  (comp_base (isoRestrictRange ψ hψ).inv (stageZero g hφ hφψ)).trans
    (congrArg (· ≫ Hom.base g) (isoRestrictRange_inv_base ψ hψ))

/-- **Into a saturated circle MF-set, morphisms extend along morphisms injective on indices,
with a given map of spaces.** If `Y` is saturated, the cells of the bases of `Z` are collared,
`ψ : A ⟶ Z` is injective on indices, `g : A ⟶ Y` is a morphism and `φ : Z.space → Y.space` is
a continuous equivariant map with `φ ∘ Hom.spaceMap ψ = Hom.spaceMap g`, then there is
`h : Z ⟶ Y` with `ψ ≫ h = g` whose map of spaces is `φ`. This is the form for circle MF-sets of
`SymplecticGeometry.MFSet.IsSaturated.exists_comp_eq_of_injective`, and the extension property
of saturated $S^1$-MF-sets that Pardon uses in [Pardon2016, §8.7], here for the saturation
`SymplecticGeometry.CircleMFSet.IsSaturated` of this library, which is not Pardon's, and so for
a `Z` whose bases are collared. -/
theorem IsSaturated.exists_comp_eq_of_injective (hY : Y.IsSaturated)
    (hZ : Z.base.HasCollaredCells) (ψ : A ⟶ Z) (hψ : Function.Injective (Hom.base ψ).map)
    (g : A ⟶ Y) (φ : C(Z.space, Y.space)) (hφ : ∀ (c : Circle) x, φ (c • x) = c • φ x)
    (hφψ : φ.comp (Hom.spaceMap ψ) = Hom.spaceMap g) :
    ∃ h : Z ⟶ Y, ψ ≫ h = g ∧ Hom.spaceMap h = φ := by
  let B := MFSet.glueRestrict (MFSet.rangeUnionDimLt_mono (Hom.base ψ))
    (fun k => ⟨_, MFSet.mem_rangeUnionDimLt_dim_add_one _ k⟩)
    (stageBase hψ hY hZ g hφ hφψ) (stageBase_succ hψ hY hZ g hφ hφψ)
  refine ⟨Hom.ofExistsShift φ hφ B fun k => ?_, ?_, Hom.ofExistsShift_spaceMap _ _ _ _⟩
  · have hk := MFSet.mem_rangeUnionDimLt_dim_add_one (Hom.base ψ) k
    -- The goal of `Hom.ofExistsShift`, as a statement about the data of `B` at `k`.
    change HasShift (C := Z.base.cell k) (fun n => φ (Z.map k n)) ⟨B.map k, B.iso k⟩
    rw [MFSet.glueRestrict_sigma _ _ _ _ hk]
    have h := hasShift_hom (stages hψ hY hZ g hφ hφψ _) ⟨k, hk⟩
    rwa [stages_spaceMap] at h
  · refine hom_ext ?_ ?_
    · rw [comp_spaceMap, Hom.ofExistsShift_spaceMap, hφψ]
    · rw [comp_base, Hom.ofExistsShift_base]
      have h0 := MFSet.restrictι_comp_glueRestrict (MFSet.rangeUnionDimLt_mono (Hom.base ψ))
        (fun k => ⟨_, MFSet.mem_rangeUnionDimLt_dim_add_one _ k⟩)
        (stageBase hψ hY hZ g hφ hφψ) (stageBase_succ hψ hY hZ g hφ hφψ) 0
      rw [stageBase_zero] at h0
      -- The stage `0` lives on the range of `ψ`, by the definition of `MFSet.rangeUnionDimLt`.
      change Z.base.restrictι (Set.range (Hom.base ψ).map) (MFSet.faceIdx_mem_range_map _) ≫ B =
        _ at h0
      calc Hom.base ψ ≫ B
          = (MFSet.isoRestrictRange _ hψ).hom ≫ Z.base.restrictι _ _ ≫ B := by
            rw [MFSet.isoRestrictRange_hom, MFSet.restrictLift_restrictι_assoc]
        _ = Hom.base g := by rw [h0, Iso.hom_inv_id_assoc]

end Injective

end CircleMFSet

end SymplecticGeometry

end
