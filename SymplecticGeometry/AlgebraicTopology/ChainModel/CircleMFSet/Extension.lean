/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.ChangeSpace
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Saturated
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Restrict
public import SymplecticGeometry.AlgebraicTopology.ChainModel.CircleMFSet.Simplicial.PL
public import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Extension
import SymplecticGeometry.AlgebraicTopology.ChainModel.MFSet.Sigma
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
* the steps start from `g`, read with map of spaces `φ` on `A` with its space changed along the
  map of spaces of `ψ` (`SymplecticGeometry.CircleMFSet.fromChangeSpace`), on the range of `ψ`
  through `SymplecticGeometry.CircleMFSet.isoRestrictRange`; they add at step `n` the indices of
  dimension `n`, and are glued into one morphism from `Z`.

This is the form of the extension property of saturated $S^1$-MF-sets in which Pardon uses it to
build morphisms into them [Pardon2016, §8.7].

Two consequences follow. Extending from the sub-circle-MF-set on no index, as for
`SymplecticGeometry.MFSet.IsSaturated.nonempty_hom`, gives a morphism to `Y` from every circle
MF-set with collared bases, with any continuous equivariant map of spaces
(`SymplecticGeometry.CircleMFSet.IsSaturated.exists_hom_spaceMap_eq`). For the circle MF-set
`SymplecticGeometry.CircleMFSet.simplicialPL` of `Y.space`, this is a morphism to `Y` whose map of
spaces is the identity (`SymplecticGeometry.CircleMFSet.IsSaturated.exists_simplicialPL_hom`),
and precomposed with `SymplecticGeometry.CircleMFSet.simplicialToSimplicialPL`, one from the
standard simplicial circle MF-set
(`SymplecticGeometry.CircleMFSet.IsSaturated.exists_simplicial_hom_spaceMap_eq_id`). And since
`SymplecticGeometry.CircleMFSet.simplicialToSimplicialPL` is injective on indices and has the
identity as map of spaces, every morphism to `Y` from the standard simplicial circle
MF-set extends along it with the same map of spaces
(`SymplecticGeometry.CircleMFSet.IsSaturated.exists_simplicialToSimplicialPL_comp_eq`).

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
* `SymplecticGeometry.CircleMFSet.IsSaturated.exists_hom_spaceMap_eq`,
  `SymplecticGeometry.CircleMFSet.IsSaturated.exists_simplicialPL_hom`: morphisms into a saturated
  circle MF-set from one with collared bases, with a given map of spaces.
* `SymplecticGeometry.CircleMFSet.IsSaturated.exists_simplicial_hom_spaceMap_eq_id`: a morphism
  into a saturated circle MF-set from the standard simplicial one, with the identity as map of
  spaces.
* `SymplecticGeometry.CircleMFSet.IsSaturated.exists_simplicialToSimplicialPL_comp_eq`: into a
  saturated circle MF-set, morphisms from the standard simplicial circle MF-set extend along
  `SymplecticGeometry.CircleMFSet.simplicialToSimplicialPL`.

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
    (fromChangeSpace _ (Hom.spaceMap_smul b) Y.hasPrincipalOrbitBundle b (ContinuousMap.id _)
      (fun _ _ => rfl) (ContinuousMap.id_comp _))
    (fromChangeSpace_spaceMap ..)
  refine ⟨(faces hE X).toChangeSpace _ (Hom.spaceMap_smul b) Y.hasPrincipalOrbitBundle ≫ g, ?_⟩
  rw [boundaryι_comp_toChangeSpace_assoc, hg]
  -- The middle object is `boundary _ (X.postcomp _)` here and a change of space in the lemma,
  -- equal by definition (`changeSpace_boundary`), so `rw` does not find the lemma's left side.
  exact toChangeSpace_comp_fromChangeSpace ..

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
    -- The circle cell of the index `⟨j, hj⟩` of a sub-circle-MF-set is that of `j`
    -- (`restrict_base`, `restrict_map`), so the goal is this statement at the index and the
    -- isomorphism of cells of `B` at `⟨j, hj⟩`, which are computed as a pair.
    suffices H : ∀ d : Σ y : Y.base.ι, Z.base.cell j ⟶ Y.base.cell y,
        d = ⟨B.map ⟨j, hj⟩, B.iso ⟨j, hj⟩⟩ →
          ∃ u : (Z.circleCell j).postcomp (Hom.spaceMap (Y := Z.restrict T hT) f) ⟶
              Y.circleCell d.1,
            CircleCell.Hom.baseIso u = d.2 from H _ rfl
    intro d hd
    by_cases hjT : j ∈ T
    · rw [MFSet.restrict_data_eq_of_comp (hS := hT) Set.subset_union_left hB ⟨j, hjT⟩] at hd
      subst hd
      exact ⟨Hom.cellHom f ⟨j, hjT⟩, rfl⟩
    · have hjK : j ∈ K := hj.resolve_left hjT
      rw [MFSet.restrictUnionExtension_sigma_of_notMem hT hK _ _ he' ⟨j, hj⟩ hjT] at hd
      subst hd
      refine ⟨CircleCell.Hom.ofBaseIso (inv (Z.base.cell j).faceTopIso) (fun n => ?_) ≫
        Hom.cellHom (e j hjK) (⊤ : (Z.base.cell j).Idx), ?_⟩
      · rw [CircleCell.postcomp_map_apply, CircleCell.postcomp_map_apply, circleCell_map,
          circleCell_map, hsp, faces_map_apply, circleCell_map]
        -- The point `inv (Z.base.cell j).faceTopIso n` is a point of the face at `⊤` of the base
        -- of `Z.circleCell j`, which is `Z.base.cell j` by definition (`circleCell_base`); `rw`
        -- cannot use that lemma, since the coercion of the point depends on it.
        exact congrArg (fun x => Hom.spaceMap f (Z.map j x)) (PLCell.inv_faceTopIso_apply_coe _ n)
      · rw [CircleCell.comp_baseIso, CircleCell.Hom.ofBaseIso_baseIso, Hom.cellHom_baseIso]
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

/-- The morphisms from the sub-circle-MF-sets on `MFSet.rangeUnionDimLt (Hom.base ψ) n`, chosen
by induction on `n`, starting from `g` read on the change of space of `A` along the map of spaces
of `ψ`, with map of spaces `φ`. -/
private def stages : (n : ℕ) →
    Z.restrict (MFSet.rangeUnionDimLt (Hom.base ψ) n) (MFSet.faceIdx_mem_rangeUnionDimLt _ n) ⟶ Y
  | 0 => (isoRestrictRange ψ hψ).inv ≫
      fromChangeSpace _ (Hom.spaceMap_smul ψ) Z.hasPrincipalOrbitBundle g φ hφ hφψ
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
  | 0 =>
    -- The stage `0` is defined on `MFSet.rangeUnionDimLt _ 0`, which is the range of `ψ` on
    -- which `isoRestrictRange` lives by definition, so `comp_spaceMap` applies only up to it.
    (comp_spaceMap _ _).trans (by
      rw [isoRestrictRange_inv_spaceMap, fromChangeSpace_spaceMap]
      exact ContinuousMap.comp_id φ)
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
  -- As for `stages_spaceMap`, `comp_base` applies to the stage `0` only up to the definition of
  -- `MFSet.rangeUnionDimLt _ 0`.
  (comp_base _ _).trans (by
    rw [isoRestrictRange_inv_base, fromChangeSpace_base]
    -- The two sides differ only in the source of the composite, which is the range of `ψ` on
    -- one side and `MFSet.rangeUnionDimLt _ 0` on the other, equal by definition.
    rfl)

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
    -- The goal at the index and the isomorphism of cells of `B` at `k`, computed as a pair.
    suffices H : ∀ d : Σ y : Y.base.ι, Z.base.cell k ⟶ Y.base.cell y,
        d = ⟨B.map k, B.iso k⟩ →
          ∃ u : (Z.circleCell k).postcomp φ ⟶ Y.circleCell d.1,
            CircleCell.Hom.baseIso u = d.2 from H _ rfl
    intro d hd
    rw [MFSet.glueRestrict_sigma _ _ _ _ hk, stageBase] at hd
    subst hd
    have h := (⟨Hom.cellHom (stages hψ hY hZ g hφ hφψ _) ⟨k, hk⟩, Hom.cellHom_baseIso _ _⟩ :
      ∃ u : _ ⟶ _, CircleCell.Hom.baseIso u = _)
    -- The circle cell of the index `⟨k, hk⟩` of a sub-circle-MF-set is that of `k`
    -- (`restrict_base`, `restrict_map`).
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

/-! ### Morphisms from circle MF-sets with collared bases and from `simplicialPL` -/

/-- **Into a saturated circle MF-set, every circle MF-set with collared bases has a morphism with
a given map of spaces.** If `Y` is saturated and the cells of the bases of `Z` are collared, then
for every continuous equivariant map `φ : Z.space → Y.space` there is a morphism `h : Z ⟶ Y`
whose map of spaces is `φ`. This is the form for circle MF-sets of
`SymplecticGeometry.MFSet.IsSaturated.nonempty_hom`. -/
theorem IsSaturated.exists_hom_spaceMap_eq {Z : CircleMFSet.{v}} (hY : Y.IsSaturated)
    (hZ : Z.base.HasCollaredCells) (φ : C(Z.space, Y.space))
    (hφ : ∀ (c : Circle) x, φ (c • x) = c • φ x) :
    ∃ h : Z ⟶ Y, Hom.spaceMap h = φ :=
  have : IsEmpty (Z.restrict ∅ fun _ hi => hi.elim).base.ι := Set.isEmpty_coe_sort.2 rfl
  let ⟨h, _, hh⟩ := hY.exists_comp_eq_of_injective hZ (Z.restrictι ∅ fun _ hi => hi.elim)
    (restrictι_injective _ _ _) (Hom.ofBase φ hφ (MFSet.homOfIsEmpty _ _) isEmptyElim) φ hφ
    (by rw [restrictι_spaceMap, Hom.ofBase_spaceMap]; exact ContinuousMap.comp_id φ)
  ⟨h, hh⟩

/-- **A saturated circle MF-set `Y` receives a morphism from the circle MF-set of lifted simplices
of `Y.space` up to piecewise-linear shifts, with the identity as map of spaces.** The cells of
`CircleMFSet.simplicialPL` are collared (`CircleMFSet.hasCollaredCells_simplicialPL_base`). -/
theorem IsSaturated.exists_simplicialPL_hom {Y : CircleMFSet.{0}} (hY : Y.IsSaturated) :
    ∃ G : simplicialPL Y.hasPrincipalOrbitBundle ⟶ Y,
      Hom.spaceMap G = ContinuousMap.id Y.space :=
  hY.exists_hom_spaceMap_eq (hasCollaredCells_simplicialPL_base _) (ContinuousMap.id _)
    fun _ _ => rfl

/-- **A saturated circle MF-set `Y` receives a morphism from the standard simplicial circle MF-set
of `Y.space`, with the identity as map of spaces:** the morphism of
`SymplecticGeometry.CircleMFSet.IsSaturated.exists_simplicialPL_hom` precomposed with
`CircleMFSet.simplicialToSimplicialPL`. This is the form for circle MF-sets of
`SymplecticGeometry.MFSet.IsSaturated.nonempty_simplicial_hom`. -/
theorem IsSaturated.exists_simplicial_hom_spaceMap_eq_id {Y : CircleMFSet.{0}}
    (hY : Y.IsSaturated) :
    ∃ F : simplicial Y.hasPrincipalOrbitBundle ⟶ Y, Hom.spaceMap F = ContinuousMap.id Y.space := by
  obtain ⟨G, hG⟩ := hY.exists_simplicialPL_hom
  exact ⟨simplicialToSimplicialPL _ ≫ G, by
    rw [comp_spaceMap, hG, simplicialToSimplicialPL_spaceMap]; exact ContinuousMap.comp_id _⟩

/-- **Into a saturated circle MF-set, morphisms from the standard simplicial circle MF-set extend
along `CircleMFSet.simplicialToSimplicialPL`, with the same map of spaces.** For a space `E` with
a principal orbit bundle and a morphism `F : simplicial hE ⟶ Y` to a saturated circle MF-set `Y`,
there is `G : simplicialPL hE ⟶ Y` with `simplicialToSimplicialPL hE ≫ G = F` whose map of
spaces is that of `F`. -/
theorem IsSaturated.exists_simplicialToSimplicialPL_comp_eq {Y : CircleMFSet.{0}}
    (hY : Y.IsSaturated) {E : Type} [TopologicalSpace E] [MulAction Circle E]
    [ContinuousSMul Circle E] {hE : HasPrincipalOrbitBundle Circle E} (F : simplicial hE ⟶ Y) :
    ∃ G : simplicialPL hE ⟶ Y,
      simplicialToSimplicialPL hE ≫ G = F ∧ Hom.spaceMap G = Hom.spaceMap F :=
  hY.exists_comp_eq_of_injective (hasCollaredCells_simplicialPL_base hE)
    (simplicialToSimplicialPL hE) (injective_simplicialToSimplicialPL_base_map hE) F
    -- Without the source named, the expected type `C((simplicialPL hE).space, Y.space)` makes
    -- Lean take `simplicialPL hE` as the source of `F`.
    (Hom.spaceMap (Y := simplicial hE) F) (Hom.spaceMap_smul F)
    (by rw [simplicialToSimplicialPL_spaceMap]; exact ContinuousMap.comp_id _)

end CircleMFSet

end SymplecticGeometry

end
