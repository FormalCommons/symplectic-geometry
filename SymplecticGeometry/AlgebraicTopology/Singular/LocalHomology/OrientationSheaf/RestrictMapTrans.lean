/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.RestrictMapStalk
import SymplecticGeometry.Topology.Sheaves.Pullback.Comp

/-!
# Transitivity of the restriction map of orientation sheaves

Let `N` be a Hausdorff space charted with corners on a model `I` whose vector space `E` has
dimension `n.toNat`, let `(V, C)` be a Hausdorff manifold with boundary of dimension `n` with
`V ⊆ N` and `V ∖ C` open in `N`, and let `(Y, B)` be another one with `Y ⊆ V` and `Y ∖ B` open in
`V` and in `N`. This file shows that restricting orientation sheaves from `N` to `Y` is the same
as restricting them from `N` to `V`, and then from `V`, charted by `hV.chartedSpace`, to `Y`.

## Main results

In the namespace `TauCeti.IsManifoldBoundaryPair`:

* `pullback_map_orientationSheafRestrictMap_comp_pullbackIsoOfIsLocalHomeomorph_of_notMem`: for
  a local homeomorphism `g : Z → Y` from a boundaryless manifold `Z` of dimension `n` whose image
  misses `B`, the inverse image along `g` of `orientationSheafRestrictMap`, followed by the
  comparison `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` along `g`, is the
  comparison along the local homeomorphism `Z → Y → N`. For the inclusion of the manifold
  interior `Y°` this is
  `pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph`;
  the general case factors `g` through `Y°` and uses the composition law
  `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq`.
* `orientationSheafRestrictMap_trans`: the restriction map from `N` to `Y` is the identification
  `TopCat.Sheaf.pullbackCompIsoOfEq` of the inverse images along `Y → N` and `Y → V → N`, followed
  by the inverse image along `Y → V` of the restriction map from `N` to `V`, and by the
  restriction map from `V` to `Y`. Both sides are compared after the inverse image along the
  inclusion of `Y°`, where each is a comparison along a local homeomorphism, as in the proof of
  `pullback_map_pullbackOrientationSheafIso_hom_comp_pullbackIsoOfIsLocalHomeomorph`.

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

/-- **The restriction map of orientation sheaves pulled back along a local homeomorphism into the
manifold interior.** Let `Z` be a Hausdorff space charted on `E` and on `ULift ℝⁿ`, both without
boundary, and let `g : Z → Y` be a local homeomorphism whose image misses `B`. Then the inverse
image along `g` of `orientationSheafRestrictMap`, read in the library's orientation sheaf of `Y`
through `orientationSheaf_def`, followed by the comparison
`orientationSheafPullbackIsoOfIsLocalHomeomorph` along `g`, is the identification
`g^* incl^* ≅ f^*` of `TopCat.Sheaf.pullbackCompIsoOfEq` for a map `f : Z → N` equal to
`incl ∘ g`, followed by the comparison along `f` and by the equality of the orientation sheaves of
`Z` for its two charted structures. -/
theorem pullback_map_orientationSheafRestrictMap_comp_pullbackIsoOfIsLocalHomeomorph_of_notMem
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat) {Z : Type w} [TopologicalSpace Z] [T2Space Z]
    [ChartedSpace E Z] [ChartedSpace (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) Z]
    (g : C(Z, Y)) (hg : IsLocalHomeomorph g) (hgB : ∀ z, (g z : X) ∉ B) (f : C(Z, N))
    (hf : IsLocalHomeomorph f) (e : (ContinuousMap.inclusion hYN).comp g = f) :
    letI := h.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g)).map
        (h.orientationSheafRestrictMap k I hYN hopen hE ≫ eqToHom (h.orientationSheaf_def k)) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) g hg).hom =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g)
        (g := TopCat.ofHom (ContinuousMap.inclusion hYN)) (h := TopCat.ofHom f)
        (by rw [← e]; rfl)).hom.app (SymplecticGeometry.orientationSheaf k N I) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I f hf).hom ≫
      eqToHom (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
        ModelWithCorners.interior_eq_interior_of_boundaryless) := by
  let := h.chartedSpace
  have hfr : finrank ℝ E = finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) :=
    (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
  have hj := (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior Y
  have hij := (isOpenEmbedding_inclusion_comp_subtypeVal h hYN hopen).isLocalHomeomorph
  -- `g` factors through the manifold interior `Y°`
  have hgY (z : Z) : g z ∈ (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y := by
    rw [h.interior_chartedSpace]
    exact hgB z
  let g' : C(Z, (modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y) :=
    ⟨fun z ↦ ⟨g z, hgY z⟩, g.continuous.subtype_mk hgY⟩
  have hg' : IsLocalHomeomorph g' :=
    IsLocalHomeomorph.of_comp (g := Subtype.val) hg hj.isLocalHomeomorph g'.continuous
  have e₁ : TopCat.ofHom g' ≫ TopCat.ofHom (ContinuousMap.subtypeVal _) = TopCat.ofHom g :=
    rfl
  -- the comparison along `g` through the one along `Y° → Y`
  have hc₁ := orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
    (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) g' (ContinuousMap.subtypeVal _) g hg'
    hj.isLocalHomeomorph hg rfl
  -- the comparison along `f` through the one along `Y° → N`, with `Y°` charted on `E`
  let := h.interiorChartedSpace hE
  have hc₂ := orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k 𝓘(ℝ, E) 𝓘(ℝ, E) I g'
    ((ContinuousMap.inclusion hYN).comp (ContinuousMap.subtypeVal _)) f hg' hij hf e
  -- the change of charts on `Y°` and on `Z`
  have hch :=
    pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq
    k 𝓘(ℝ, E) 𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) 𝓘(ℝ, E)
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) hfr
    ModelWithCorners.interior_eq_interior_of_boundaryless
    ModelWithCorners.interior_eq_interior_of_boundaryless g' hg'
  have hY :=
    pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
    k I h hYN hopen hE
  have hcomp₁ := congrArg (fun t ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g')).map
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k
      𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
      (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (ContinuousMap.subtypeVal _)
      hj.isLocalHomeomorph).hom ≫ t ≫
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) g hg).hom) hc₁
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_map_assoc] at hcomp₁
  have hcomp₂ := congrArg (fun t ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g')).map
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I _ hij).hom ≫ t ≫
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I f hf).hom) hc₂
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_map_assoc] at hcomp₂
  rw [TopCat.Sheaf.pullback_map_eq_inv_app_comp_pullback_map_pullback_map e₁, Category.assoc,
    Category.assoc, ← hcomp₁, ← Functor.map_comp_assoc, hY, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc]
  -- `refine` rather than `rw`: the charts of `Y°` in `hch` and in the goal agree only by
  -- unfolding
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ hch))).trans ?_
  rw [reassoc_of% hcomp₂]
  rw [TopCat.Sheaf.pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app_assoc,
    TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app_assoc]

/-- **Transitivity of the restriction map of orientation sheaves.** Let `(V, C)` and `(Y, B)` be
Hausdorff manifolds with boundary of dimension `n` with `Y ⊆ V ⊆ N`, `V ∖ C` open in `N`, and
`Y ∖ B` open in `V` and in `N`. Then the restriction map from `N` to `Y` is the identification
`(Y → N)^* ≅ (Y → V)^* (V → N)^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`, followed by the inverse
image along `Y → V` of the restriction map from `N` to `V`, read in the library's orientation
sheaf of `V` through `orientationSheaf_def`, and by the restriction map from `V`, charted by
`hV.chartedSpace`, to `Y`. -/
theorem orientationSheafRestrictMap_trans {V C : Set X} [T2Space V]
    (hV : IsManifoldBoundaryPair V C n) (h : IsManifoldBoundaryPair Y B n) (hYV : Y ⊆ V)
    (hVN : V ⊆ N) (hopenV : IsOpen ((↑) ⁻¹' (V \ C) : Set N))
    (hopenYV : IsOpen ((↑) ⁻¹' (Y \ B) : Set V)) (hopenYN : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat) :
    h.orientationSheafRestrictMap k I (hYV.trans hVN) hopenYN hE =
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := TopCat.ofHom (ContinuousMap.inclusion hYV))
          (g := TopCat.ofHom (ContinuousMap.inclusion hVN))
          (h := TopCat.ofHom (ContinuousMap.inclusion (hYV.trans hVN))) rfl).inv.app
          (SymplecticGeometry.orientationSheaf k N I) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.inclusion hYV))).map
          (hV.orientationSheafRestrictMap k I hVN hopenV hE ≫ eqToHom (hV.orientationSheaf_def k)) ≫
        letI := hV.chartedSpace
        h.orientationSheafRestrictMap k (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) hYV hopenYV
          Module.finrank_ulift_euclideanSpace_fin := by
  let := h.chartedSpace
  let := hV.chartedSpace
  have hYN := hYV.trans hVN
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
  · exact (Set.ext_iff.1 hV.interior_chartedSpace _).1
      (inclusion_mem_interior (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) h hYV hopenYV
        Module.finrank_ulift_euclideanSpace_fin y)

end TauCeti.IsManifoldBoundaryPair

end
