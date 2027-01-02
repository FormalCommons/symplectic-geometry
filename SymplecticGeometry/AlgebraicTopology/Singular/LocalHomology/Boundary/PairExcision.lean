/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.Topology.Stratification.CellLike
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.CollarNeighbourhood
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CornerBoundaryClass
import SymplecticGeometry.Geometry.Manifold.Instances.ManifoldBoundaryPair

/-!
# Compact neighbourhoods of a boundary point on which the boundary pair excises

Let `(F, bF)` be a manifold with boundary inside a space `X` (Tau Ceti's
`TauCeti.IsManifoldBoundaryPair`), with `F` Hausdorff, and let `y ∈ bF`. This file shows that
every neighbourhood `N` of `y` in `X` contains a compact set `K ⊆ F`, a neighbourhood of `y` in
`F`, for which the inclusion of pairs of subsets of `X`

`(bF, bF ∖ K) ⟶ ((F ∖ K) ∪ bF, F ∖ K)`

induces isomorphisms on singular homology in every degree, with coefficients in any abelian
category with coproducts
(`TauCeti.IsManifoldBoundaryPair.exists_isCompact_isIso_singularHomologyMap_ofInclusionMap`).
The map is written through `TauCeti.TopPair.ofInclusionMap`, as in the hypothesis `hiso` of
`TauCeti.TopTriple.exists_singularHomologyMap_ofSubsetInnerPairMap_eq_singularHomologyδOfSubset`
(`LocalHomology/CornerBoundaryClass.lean`), so that it can be passed there directly.

This is `SymplecticGeometry.exists_isCompact_isIso_singularHomologyMap_boundary`
(`LocalHomology/Boundary/CollarNeighbourhood.lean`), for the charts `h.chartedSpace` of `F` and
the half-space model of `halfSpaceFunctionalOrZero`, carried to `bF` by
`TauCeti.IsManifoldBoundaryPair.boundaryHomeomorph`, and to pairs of subsets of `X` by
`TauCeti.TopTriple.isIso_singularHomologyMap_ofSubsetInnerPairMap_inclusion_iff`.

## Main results

* `TauCeti.IsManifoldBoundaryPair.exists_isCompact_isIso_singularHomologyMap_ofInclusionMap`:
  a compact neighbourhood `K ⊆ N` of `y` in `F` for which
  `(bF, bF ∖ K) ⟶ ((F ∖ K) ∪ bF, F ∖ K)` is an isomorphism on singular homology.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1: excision.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Limits Set Topology SymplecticGeometry

universe u v w

namespace TauCeti.IsManifoldBoundaryPair

variable {X : Type w} [TopologicalSpace X] {F bF : Set X} {n : ℤ}

/-- **A compact neighbourhood of a boundary point on which the boundary pair excises.** Let
`(F, bF)` be a manifold with boundary inside a space `X`, with `F` Hausdorff, and `y ∈ bF`. Every
neighbourhood `N` of `y` in `X` contains a compact set `K ⊆ F` that is a neighbourhood of `y` in
`F`, such that the inclusion of pairs `(bF, bF ∖ K) ⟶ ((F ∖ K) ∪ bF, F ∖ K)` of subsets of `X`
induces isomorphisms on singular homology in every degree, with coefficients in any abelian
category with coproducts. -/
theorem exists_isCompact_isIso_singularHomologyMap_ofInclusionMap
    (hF : IsManifoldBoundaryPair F bF n) [T2Space F] {y : X} (hy : y ∈ bF) {N : Set X}
    (hN : N ∈ 𝓝 y) :
    ∃ K : Set X, IsCompact K ∧ K ⊆ F ∧ K ∈ 𝓝[F] y ∧ K ⊆ N ∧
      ∀ (A : Type u) [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A) (m : ℕ),
        IsIso (TopPair.singularHomologyMap (TopPair.ofInclusionMap (X := TopCat.of X)
          (Y := TopCat.of X) (s := bF \ K) (t := bF) (s' := F \ K) (t' := (F \ K) ∪ bF)
          sdiff_subset subset_union_left (ContinuousMap.inclusion subset_union_right)
          fun _ hx ↦ ⟨hF.subset hx.1, hx.2⟩) R m) := by
  let := hF.chartedSpace
  have hn : 1 ≤ n := hF.one_le_of_mem hy
  have hf : halfSpaceFunctionalOrZero.{w} n.toNat ≠ 0 := by
    rw [show n.toNat = n.toNat - 1 + 1 by omega]
    exact halfSpaceFunctionalOrZero_succ_ne_zero _
  have hE : Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) = n.toNat - 1 + 1 := by
    rw [Module.finrank_ulift_euclideanSpace_fin]; omega
  set e := hF.boundaryHomeomorph hf
  set z := e.symm ⟨y, hy⟩
  have hz : (z : F) = ⟨y, hF.subset hy⟩ := Subtype.ext (hF.coe_boundaryHomeomorph_symm_apply hf _)
  obtain ⟨K', hK', hK'z, hK'N, hiso⟩ := exists_isCompact_isIso_singularHomologyMap_boundary F hf hE
    z (W := Subtype.val ⁻¹' N) (hz ▸ continuous_subtypeVal.continuousAt.preimage_mem_nhds hN)
  set K : Set X := Subtype.val '' K'
  have hmemK (x : F) : (x : X) ∈ K ↔ x ∈ K' := Subtype.val_injective.mem_set_image
  have hmemB (x : F) :
      x ∈ ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary F ↔
        (x : X) ∈ bF := by
    rw [halfSpaceModelWithCorners_halfSpaceFunctionalOrZero, hF.boundary_chartedSpace,
      mem_ofPred_eq]
  refine ⟨K, hK'.image continuous_subtypeVal, Subtype.coe_image_subset _ _, ?_,
    image_subset_iff.2 hK'N, fun A _ _ _ R m ↦ ?_⟩
  · rw [nhdsWithin_eq_map_subtypeVal (hF.subset hy), Filter.mem_map, ← hz]
    exact Filter.mem_of_superset hK'z (subset_preimage_image _ _)
  -- the pairs of subsets of `F` and of `bF` that correspond to those of the statement
  have hP (x : F) : x ∈ K'ᶜ ∪
      ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary F ↔
        (x : X) ∉ K ∨ (x : X) ∈ bF := by
    rw [mem_union, mem_compl_iff, hmemK, hmemB]
  have he (b : bF) : b ∈ {b : bF | (b : X) ∉ K} ↔
      e.symm b ∈ ((↑) ⁻¹' K' : Set (((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners
        hf).boundary F))ᶜ ∪ ∅ := by
    rw [union_empty, mem_ofPred_eq, mem_compl_iff, mem_preimage, ← hmemK,
      hF.coe_boundaryHomeomorph_symm_apply]
  refine (TopTriple.isIso_singularHomologyMap_ofSubsetInnerPairMap_inclusion_iff R hF.subset
    subset_union_left hP (fun x ↦ (mem_compl_iff _ _).trans (hmemK x).not.symm)
    (B' := {b : bF | (b : X) ∉ K}) (fun _ ↦ Iff.rfl)).1 ?_
  -- the inclusion of `(bF, bF ∖ K)` factors through `e.symm` and the inclusion of the manifold
  -- boundary of the charts
  have hfac : TopTriple.ofSubsetInnerPairMap subset_union_left
      (TopCat.ofHom (ContinuousMap.inclusion hF.subset))
      (fun b ↦ (hP _).2 (Or.inr b.property))
      (fun b hb ↦ (mem_compl_iff _ _).2 ((hmemK _).not.1 hb)) =
      (TopPair.ofSubsetIso e.symm he).hom ≫ TopTriple.ofSubsetInnerPairMap (X := TopCat.of F)
        (subset_union_left (s := K'ᶜ)
          (t := ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary F))
        (TopCat.ofHom (ContinuousMap.subtypeVal _)) (fun y ↦ mem_union_right _ y.property)
        (S := (((↑) : ((halfSpaceFunctionalOrZero n.toNat).halfSpaceModelWithCorners hf).boundary F
          → F) ⁻¹' K')ᶜ ∪ ∅) (fun _ hy ↦ hy.elim id False.elim) := by
    rw [TopPair.ofSubsetIso_hom]
    refine Eq.trans ?_ (TopTriple.ofSubsetMap_comp_ofSubsetInnerPairMap _ _ _ _ _ _).symm
    congr 1
    ext x
    exact (hF.coe_boundaryHomeomorph_symm_apply hf x).symm
  rw [hfac, TopPair.singularHomologyMap_comp]
  refine IsIso.comp_isIso' ?_ (hiso A R m)
  rw [← TopPair.singularHomologyMapIso_hom]
  infer_instance

end TauCeti.IsManifoldBoundaryPair

end
