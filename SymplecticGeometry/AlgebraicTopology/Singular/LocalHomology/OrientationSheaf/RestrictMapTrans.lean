/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapIso
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.RestrictMapStalk
import SymplecticGeometry.Topology.Sheaves.Pullback.Comp
import TauCeti.Topology.Stratification.Dimension

/-!
# Transitivity of the restriction map of orientation sheaves

Let `N` be a Hausdorff space charted with corners on a model `I` whose vector space `E` has
dimension `n.toNat`, let `(V, C)` be a Hausdorff manifold with boundary of dimension `n` with
`V ⊆ N` and `V ∖ C` open in `N`, and let `(Y, B)` be another one with `Y ⊆ V`. Then `Y ∖ B` is open
in `V` (`isOpen_preimage_diff`) and in `N` (`isOpen_preimage_diff_trans`). This file shows that
restricting orientation sheaves from `N` to `Y` is the same as restricting them from `N` to
`V`, and then from `V`, charted by `hV.chartedSpace`, to `Y`.

## Main results

In the namespace `TauCeti.IsManifoldBoundaryPair`:

* `orientationSheafRestrictMap_trans`: the restriction map from `N` to `Y` is the identification
  `TopCat.Sheaf.pullbackCompIsoOfEq` of the inverse images along `Y → N` and `Y → V → N`, followed
  by the inverse image along `Y → V` of the restriction map from `N` to `V`, and by the
  restriction map from `V` to `Y`. Both sides are compared after the inverse image along the
  inclusion of `Y°`, where each is a comparison along a local homeomorphism by
  `pullback_map_orientationSheafRestrictMap_comp_pullbackIsoOfIsLocalHomeomorph_of_notMem`, as in
  the proof of `pullback_map_pullbackOrientationSheafIso_hom_comp_pullbackIsoOfIsLocalHomeomorph`.
* `pullbackOrientationSheafIso_hom_trans`: for `Y ⊆ V` inside a Hausdorff space `X` charted with
  corners on `I`, with `V ∖ C` open in `X`, the isomorphism `pullbackOrientationSheafIso` of
  `(Y, B)` is the identification of the inverse images along `Y → X` and `Y → V → X`, followed by
  the inverse image along `Y → V` of `pullbackOrientationSheafIso` of `(V, C)`, and by the
  restriction map from `V` to `Y`. Both isomorphisms are restriction maps from the open subset
  `⊤` of `X` (`pullbackOrientationSheafIso_hom`), so this is `orientationSheafRestrictMap_trans`
  for `N = ⊤`, followed by a coherence of `TopCat.Sheaf.pullbackCompIsoOfEq`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Manifold Module SymplecticGeometry Topology TopologicalSpace

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {n : ℤ} {N : Set X} [T2Space N] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [ChartedSpace H N]

/-- **Transitivity of the restriction map of orientation sheaves.** Let `(V, C)` and `(Y, B)` be
Hausdorff manifolds with boundary of dimension `n` with `Y ⊆ V ⊆ N` and `V ∖ C` open in `N`, so
that `Y ∖ B` is open in `V` (`isOpen_preimage_diff`) and in `N` (`isOpen_preimage_diff_trans`).
Then the restriction map from `N` to `Y` is the identification
`(Y → N)^* ≅ (Y → V)^* (V → N)^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`, followed by the inverse
image along `Y → V` of the restriction map from `N` to `V`, read in the library's orientation
sheaf of `V` through `orientationSheaf_def`, and by the restriction map from `V`, charted by
`hV.chartedSpace`, to `Y`. -/
@[reassoc]
theorem orientationSheafRestrictMap_trans {V C : Set X} [T2Space V]
    (hV : IsManifoldBoundaryPair V C n) (h : IsManifoldBoundaryPair Y B n) (hYV : Y ⊆ V)
    (hVN : V ⊆ N) (hopenV : IsOpen ((↑) ⁻¹' (V \ C) : Set N)) (hE : finrank ℝ E = n.toNat) :
    h.orientationSheafRestrictMap k I (hYV.trans hVN)
        (h.isOpen_preimage_diff_trans hV hYV hopenV) hE =
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := TopCat.ofHom (ContinuousMap.inclusion hYV))
          (g := TopCat.ofHom (ContinuousMap.inclusion hVN))
          (h := TopCat.ofHom (ContinuousMap.inclusion (hYV.trans hVN))) rfl).inv.app
          (SymplecticGeometry.orientationSheaf k N I) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hYV))).map
          (hV.orientationSheafRestrictMap k I hVN hopenV hE ≫ eqToHom (hV.orientationSheaf_def k)) ≫
        letI := hV.chartedSpace
        h.orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) hYV
          (h.isOpen_preimage_diff hV hYV) Module.finrank_ulift_euclideanSpace_fin := by
  let := h.chartedSpace
  let := hV.chartedSpace
  have hYN := hYV.trans hVN
  have hopenYV := h.isOpen_preimage_diff hV hYV
  have hopenYN := h.isOpen_preimage_diff_trans hV hYV hopenV
  have hj := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y
  have hjB (y : (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) : (y.val : X) ∉ B :=
    (Set.ext_iff.1 h.interior_chartedSpace y).1 y.property
  -- both sides are compared after the inverse image along the inclusion `j : Y° → Y`
  rw [← cancel_mono (eqToHom (h.orientationSheaf_def k))]
  refine orientationSheaf_hom_ext_of_pullback_map k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
    (TopCat.ofHom (ContinuousMap.subtypeVal _)) (fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩) ?_
  rw [← cancel_mono (orientationSheafPullbackIsoOfIsLocalHomeomorph k
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
    (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (ContinuousMap.subtypeVal _)
    hj.isLocalHomeomorph).hom]
  -- the restriction map from `V` to `Y` on `Y°`
  have hYV' :=
    pullback_map_orientationSheafRestrictMap_comp_pullbackIsoOfIsLocalHomeomorph_of_notMem
    k (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) h hYV hopenYV
    Module.finrank_ulift_euclideanSpace_fin (ContinuousMap.subtypeVal _) hj.isLocalHomeomorph hjB
    _ (isOpenEmbedding_inclusion_comp_subtypeVal h hYV hopenYV).isLocalHomeomorph rfl
  -- `Y°` charted on `E`
  let := h.interiorChartedSpace hE
  have hf := (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopenYN).isLocalHomeomorph
  -- the restriction map from `N` to `Y` on `Y°`
  have hYN' :=
    pullback_map_orientationSheafRestrictMap_comp_pullbackIsoOfIsLocalHomeomorph_of_notMem
    k I h hYN hopenYN hE (ContinuousMap.subtypeVal _) hj.isLocalHomeomorph hjB _ hf rfl
  -- the restriction map from `N` to `V` on `Y°`, through `Y° → V`
  have hVN' :=
    pullback_map_orientationSheafRestrictMap_comp_pullbackIsoOfIsLocalHomeomorph_of_notMem
    k I hV hVN hopenV hE _
    (isOpenEmbedding_inclusion_comp_subtypeVal h hYV hopenYV).isLocalHomeomorph
    (fun y ↦ ?_) _ hf rfl
  · simp only [Functor.map_comp, Category.assoc] at hYN' hYV' hVN' ⊢
    rw [hYN', hYV', TopCat.Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc,
      TopCat.Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc, reassoc_of% hVN', eqToHom_trans,
      TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp_hom_app_assoc]
    -- `erw`: the objects of the triple pullback in the goal are written differently from those
    -- of the lemma, and agree only by unfolding
    open TopCat.Sheaf in
    erw [pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app_assoc]
  · exact (h.notMem_and_diff_mem_nhdsWithin hV y.val.property (hjB y)
      (Filter.mem_of_superset self_mem_nhdsWithin hYV)).1

/-- **`pullbackOrientationSheafIso` of a face through that of the ambient manifold.** In a
Hausdorff space `X` charted with corners on a model `I` whose vector space has dimension
`n.toNat`, let `(V, C)` and `(Y, B)` be Hausdorff manifolds with boundary of dimension `n` with
`Y ⊆ V` and `V ∖ C` open in `X`, so that `Y ∖ B` is open in `X` too (`isOpen_diff_trans`). Then
the isomorphism `pullbackOrientationSheafIso` of `(Y, B)` is the identification
`(Y → X)^* ≅ (Y → V)^* (V → X)^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`, followed by the inverse
image along `Y → V` of `pullbackOrientationSheafIso` of `(V, C)`, read in the library's
orientation sheaf of `V` through `orientationSheaf_def`, and by the restriction map from `V`,
charted by `hV.chartedSpace`, to `Y`. This is `orientationSheafRestrictMap_trans` for the open
subset `⊤` of `X`. -/
@[reassoc]
theorem pullbackOrientationSheafIso_hom_trans [T2Space X] [ChartedSpace H X] {V C : Set X}
    [T2Space V] (hV : IsManifoldBoundaryPair V C n) (h : IsManifoldBoundaryPair Y B n)
    (hYV : Y ⊆ V) (hopenV : IsOpen (V \ C)) (hE : finrank ℝ E = n.toNat) :
    (h.pullbackOrientationSheafIso k I (h.isOpen_diff_trans hV hYV hopenV) hE).hom =
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := TopCat.ofHom (ContinuousMap.inclusion hYV))
          (g := TopCat.ofHom (ContinuousMap.subtypeVal V))
          (h := TopCat.ofHom (ContinuousMap.subtypeVal Y)) rfl).inv.app
          (SymplecticGeometry.orientationSheaf k X I) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hYV))).map
          ((hV.pullbackOrientationSheafIso k I hopenV hE).hom ≫
            eqToHom (hV.orientationSheaf_def k)) ≫
        letI := hV.chartedSpace
        h.orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) hYV
          (h.isOpen_preimage_diff hV hYV) Module.finrank_ulift_euclideanSpace_fin := by
  let : ChartedSpace H ((⊤ : Opens X) : Set X) := Opens.instChartedSpace ⊤
  have hT : IsLocalHomeomorph (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X)) :=
    (Opens.isOpenEmbedding' (⊤ : Opens X)).isLocalHomeomorph
  -- `pullbackOrientationSheafIso_hom`, with a proof of `IsLocalHomeomorph` for the map
  -- `ContinuousMap.subtypeVal ⊤` as written, so that `rw` can rewrite inside the result
  have key {Z D : Set X} [T2Space Z] (hZ : IsManifoldBoundaryPair Z D n) (hopen : IsOpen (Z \ D)) :
      (hZ.pullbackOrientationSheafIso k I hopen hE).hom =
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ Z)))
            (g := TopCat.ofHom (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X)))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal Z)) rfl).app _).inv ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ Z)))).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I _ hT).hom ≫
          hZ.orientationSheafRestrictMap k I (N := ((⊤ : Opens X) : Set X)) (Set.subset_univ Z)
            (hopen.preimage continuous_subtypeVal) hE :=
    pullbackOrientationSheafIso_hom k I hZ hopen hE
  rw [key, key, orientationSheafRestrictMap_trans k I (N := ((⊤ : Opens X) : Set X)) hV h hYV
    (Set.subset_univ V) (hopenV.preimage continuous_subtypeVal)]
  simp only [Functor.map_comp, Category.assoc, Iso.app_inv]
  -- move the comparison along `⊤ → X` past the identification for `Y → V → ⊤`; `erw`: the
  -- `rfl` proofs of the factorizations in the goal have the types of their factorizations only
  -- up to unfolding, so `rw` does not find the pattern
  erw [TopCat.Sheaf.pullbackCompIsoOfEq_inv_naturality_assoc]
  -- what is left is a coherence of identifications of iterated inverse images
  exact (TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_assoc _ _ rfl rfl _ _).symm

end TauCeti.IsManifoldBoundaryPair

end
