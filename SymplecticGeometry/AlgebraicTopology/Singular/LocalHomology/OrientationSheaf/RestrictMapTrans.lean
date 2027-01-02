/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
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

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Manifold Module SymplecticGeometry Topology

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

end TauCeti.IsManifoldBoundaryPair

end
