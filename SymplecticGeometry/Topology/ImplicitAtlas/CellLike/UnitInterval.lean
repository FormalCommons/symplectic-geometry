/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation
public import TauCeti.Topology.ImplicitAtlas.Examples
import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites

/-!
# Orientation data of the interval atlas

Tau Ceti's interval atlas `TauCeti.ImplicitAtlasWithBoundary.unitIntervalAtlas` has an empty
index type and the regular locus `[0, 1]`, stratified by the subsets of `Bool` with dimension
`ncard - 1` (`TauCeti.ImplicitAtlasWithBoundary.unitIntervalCellLikeStratification`): the closed
stratum of `univ` is the whole interval, those of `{false}` and `{true}` are its endpoints, and
that of `∅` is empty. This file gives it orientation data in the sense of
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation`, as an example of that
structure.

## Main definitions

* `TauCeti.ImplicitAtlasWithBoundary.unitIntervalOrientation`: the orientation data of the
  interval atlas over a commutative ring `k`, with every line `ℤ` and every coboundary the
  identity.

## Implementation notes

On the top stratum, condition 3 is the identification of `Hom(k ⊗ ℤ, -)` with the identity
followed by the identification of the orientation sheaf of `[0, 1]` with that of the closed
stratum `univ`. On an endpoint it is read off the top stratum through the boundary map
`regStratumBoundaryMap`, which is an isomorphism there since a point has empty boundary
(`isIso_regStratumBoundaryMap`); so the compatibility with the coboundaries holds by
construction. On `∅` it is the unique isomorphism of sheaves on the empty space. As the index
type is empty, the only index set is `∅`, the group `Γ_∅` is trivial, and the compatibility with
the footprint maps is the one at `∅ ⊆ ∅`, which holds for any morphism
(`regStratumSliceNormalOrientationIso_self_comm`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6, the orientation data).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology TopCat SymplecticGeometry
  TensorProduct

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type} [IsEmpty A] [DecidableEq A] (Γ : A → Type) [∀ α, Group (Γ α)]
  [∀ α, Finite (Γ α)] (E : A → Type) [∀ α, NormedAddCommGroup (E α)]
  [∀ α, NormedSpace ℝ (E α)] [∀ α, FiniteDimensional ℝ (E α)]
  (ρ : ∀ α, Representation ℝ (Γ α) (E α)) (k : Type) [CommRing k]

local notation "σI" => unitIntervalCellLikeStratification Γ E ρ

/-- Condition 3 of the interval atlas on its top stratum `univ`, with the line `ℤ`: the closed
stratum is the whole regular locus `[0, 1]`, so `Hom(k ⊗ ℤ, j^* o_[0,1])` is identified with
`j^* o_[0,1]` (`AlgebraTensorModule.rid`), and with the orientation sheaf of the closed stratum
along the open embedding `j`. -/
private noncomputable def unitIntervalTopNormalIso (I : Finset A) (s : Set Bool)
    (hs : s = univ) :
    letI := (unitIntervalAtlas Γ E ρ).regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] ModuleCat.of ℤ ℤ)))).obj
        ((Sheaf.pullback (ModuleCat.{0} k)
          (ofHom (ContinuousMap.subtypeVal ((σI).regStratumIic I s)))).obj
          (orientationSheaf k ((unitIntervalAtlas Γ E ρ).regLocus I)
            (modelWithCornersHalfSpaceOrSelf ((unitIntervalAtlas Γ E ρ).regLocusDim I)))) ≅
      ((σI).isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k :=
  letI := (unitIntervalAtlas Γ E ρ).regLocusChartedSpace I
  letI := ((σI).isManifoldBoundaryPair_regStratumIic I s).chartedSpace
  Sheaf.sheafComposeIhomIsoOfIsoUnit (AlgebraTensorModule.rid ℤ k k).toModuleIso _ ≪≫
    orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k (by
      subst hs
      rw [regLocusDim_def]
      simp [Finset.eq_empty_of_isEmpty I]) _ (by
      subst hs
      have : (σI).regStratumIic I univ = univ := eq_univ_of_forall fun _ ↦
        CellLikeStratification.mem_regStratumIic_iff.2 (subset_univ _)
      exact (this ▸ isOpen_univ : IsOpen _).isOpenEmbedding_subtypeVal.isLocalHomeomorph) ≪≫
    eqToIso (((σI).isManifoldBoundaryPair_regStratumIic I s).orientationSheaf_def k).symm

/-- Condition 3 of the interval atlas on an endpoint stratum `s < univ` of dimension `0`, read
off the top stratum: the precomposition with the identity coboundary of `ℤ`, the pullback of
`unitIntervalTopNormalIso` to the closed stratum of `s`, and the boundary map
`regStratumBoundaryMap`, as in `normalIso_coboundary`. -/
private noncomputable def unitIntervalBoundaryNormalMap (I : Finset A) {s : Set Bool}
    (hst : s < univ) (hdim : ((univ : Set Bool).ncard : ℤ) - 1 = (s.ncard : ℤ) - 1 + 1) :
    letI := (unitIntervalAtlas Γ E ρ).regLocusChartedSpace I
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] ModuleCat.of ℤ ℤ)))).obj
        ((Sheaf.pullback (ModuleCat.{0} k)
          (ofHom (ContinuousMap.subtypeVal ((σI).regStratumIic I s)))).obj
          (orientationSheaf k ((unitIntervalAtlas Γ E ρ).regLocus I)
            (modelWithCornersHalfSpaceOrSelf ((unitIntervalAtlas Γ E ρ).regLocusDim I)))) ⟶
      ((σI).isManifoldBoundaryPair_regStratumIic I s).orientationSheaf k :=
  letI := (unitIntervalAtlas Γ E ρ).regLocusChartedSpace I
  (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] ModuleCat.of ℤ ℤ)))).map
      ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{0} k)
        (f := ofHom (ContinuousMap.inclusion
          (CellLikeStratification.regStratumIic_subset_regStratumIic (σ := σI) (I := I) hst.le)))
        (g := ofHom (ContinuousMap.subtypeVal ((σI).regStratumIic I univ)))
        (by ext; simp)).app _).inv ≫
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] ModuleCat.of ℤ ℤ)))
        (ofHom (ContinuousMap.inclusion
          (CellLikeStratification.regStratumIic_subset_regStratumIic (σ := σI) (I := I)
            hst.le)))).inv.app _ ≫
    (Sheaf.pullback (ModuleCat.{0} k) (ofHom (ContinuousMap.inclusion
        (CellLikeStratification.regStratumIic_subset_regStratumIic (σ := σI) (I := I)
          hst.le)))).map
      (unitIntervalTopNormalIso Γ E ρ k I univ rfl).hom ≫
    (σI).regStratumBoundaryMap I k hst hdim

/-- The map `unitIntervalBoundaryNormalMap` is an isomorphism: the closed stratum of an endpoint
has empty boundary, so its boundary map is one (`isIso_regStratumBoundaryMap`). -/
private theorem isIso_unitIntervalBoundaryNormalMap (I : Finset A) {s : Set Bool}
    (hst : s < univ) (hdim : ((univ : Set Bool).ncard : ℤ) - 1 = (s.ncard : ℤ) - 1 + 1) :
    IsIso (unitIntervalBoundaryNormalMap Γ E ρ k I hst hdim) := by
  have : IsIso ((σI).regStratumBoundaryMap I k hst hdim) := by
    apply CellLikeStratification.isIso_regStratumBoundaryMap
    have hs : s.ncard = 1 := by simp at hdim; omega
    obtain ⟨b, rfl⟩ := Set.ncard_eq_one.1 hs
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    rw [CellLikeStratification.mem_regStratumIio_iff, stratum_unitIntervalCellLikeStratification]
      at hx
    exact (Set.ext_iff.1 (show unitIntervalStratum ⁻¹' Iio {b} = ∅ by
      cases b
      exacts [preimage_unitIntervalStratum_Iio_false, preimage_unitIntervalStratum_Iio_true])
      x.val).1 hx
  rw [unitIntervalBoundaryNormalMap]
  infer_instance

/-- A stratum of the interval atlas that is neither `univ` nor of dimension `0` is `∅`, whose
closed stratum is empty. -/
private theorem isEmpty_unitInterval_regStratumIic (I : Finset A) {s : Set Bool} (hs : s ≠ univ)
    (hdim : ¬ ((univ : Set Bool).ncard : ℤ) - 1 = (s.ncard : ℤ) - 1 + 1) :
    IsEmpty ((σI).regStratumIic I s) := by
  have h2 : s.ncard ≤ 2 := by
    simpa using Set.ncard_le_ncard (subset_univ s)
  have h1 : s.ncard ≠ 1 := by simp at hdim; omega
  have h0 : s.ncard ≠ 2 := fun h ↦ hs (Set.eq_of_subset_of_ncard_le (subset_univ s) (by simp [h]))
  obtain rfl : s = ∅ := (Set.ncard_eq_zero (s := s)).1 (by omega)
  refine ⟨fun x ↦ ?_⟩
  have := x.property
  rw [CellLikeStratification.mem_regStratumIic_iff, stratum_unitIntervalCellLikeStratification]
    at this
  exact (Set.ext_iff.1 preimage_unitIntervalStratum_Iic_empty x.val.val).1 this

/-- **The orientation data of the interval atlas** `unitIntervalCellLikeStratification`, over a
commutative ring `k`: every line is `ℤ` and every coboundary the identity. Condition 3 on the top
stratum identifies `Hom(k ⊗ ℤ, j^* o_[0,1])` with the orientation sheaf of `[0, 1]`; on the two
endpoints it is read off the top stratum through the boundary maps, so that `normalIso_coboundary`
holds by construction (the sign is `1`, as the index set is empty); on the empty stratum it is the
unique isomorphism of sheaves on the empty space. -/
noncomputable def unitIntervalOrientation : (σI).Orientation k where
  line _ := ModuleCat.of ℤ ℤ
  coboundary _ _ := Iso.refl _
  normalIso I s :=
    if hs : s = univ then unitIntervalTopNormalIso Γ E ρ k I s hs
    else if hdim : ((univ : Set Bool).ncard : ℤ) - 1 = (s.ncard : ℤ) - 1 + 1 then
      haveI := isIso_unitIntervalBoundaryNormalMap Γ E ρ k I (ssubset_univ_iff.2 hs) hdim
      asIso (unitIntervalBoundaryNormalMap Γ E ρ k I (ssubset_univ_iff.2 hs) hdim)
    else
      haveI := isEmpty_unitInterval_regStratumIic Γ E ρ I hs hdim
      (TopCat.Sheaf.isTerminalOfIsEmpty _).uniqueUpToIso (TopCat.Sheaf.isTerminalOfIsEmpty _)
  normalIso_isHom I s := by
    have : IsEmpty I := ⟨fun α ↦ isEmptyElim α.val⟩
    exact EquivariantStructure.isHom_of_subsingleton _ _ _
  normalIso_footprintMap {I J} h s := by
    obtain rfl := Finset.eq_empty_of_isEmpty I
    obtain rfl := Finset.eq_empty_of_isEmpty J
    obtain rfl : h = subset_refl _ := rfl
    exact (σI).regStratumSliceNormalOrientationIso_self_comm k ∅ s _ _
  normalIso_coboundary I s t hst hdim := by
    by_cases hY : IsEmpty ((σI).regStratumIic I s)
    · exact TopCat.Sheaf.hom_ext_of_isEmpty _ _
    have hs : s ≠ univ := (hst.trans_le (subset_univ t)).ne
    have hsd : ((univ : Set Bool).ncard : ℤ) - 1 = (s.ncard : ℤ) - 1 + 1 := by
      by_contra hsd
      exact hY (isEmpty_unitInterval_regStratumIic Γ E ρ I hs hsd)
    obtain rfl : t = univ := by
      refine Set.eq_of_subset_of_ncard_le (subset_univ t) ?_
      omega
    simp only [hs, hsd, ↓reduceDIte, asIso_hom]
    have : IsEmpty I := ⟨fun α ↦ isEmptyElim α.val⟩
    rw [Module.finrank_zero_of_subsingleton, pow_zero, one_smul, unitIntervalBoundaryNormalMap]
    simp only [Iso.refl_inv, ModuleCat.hom_id, LinearMap.baseChange_id, ModuleCat.ofHom_id,
      pre_id]
    simp

end TauCeti.ImplicitAtlasWithBoundary

end
