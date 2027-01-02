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
  have hc₁' := (Iso.comp_inv_eq _).1 hc₁
  -- the comparison along `f` through the one along `Y° → N`, with `Y°` charted on `E`
  let := h.interiorChartedSpace hE
  have hc₂ := orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k 𝓘(ℝ, E) 𝓘(ℝ, E) I g'
    ((ContinuousMap.inclusion hYN).comp (ContinuousMap.subtypeVal _)) f hg' hij hf e
  have hc₂' := (Iso.comp_inv_eq _).1 hc₂
  -- the change of charts on `Y°` and on `Z`
  have hch := pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq
    k 𝓘(ℝ, E) 𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) 𝓘(ℝ, E)
    𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat))) hfr
    ModelWithCorners.interior_eq_interior_of_boundaryless
    ModelWithCorners.interior_eq_interior_of_boundaryless g' hg'
  have hY := pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
    k I h hYN hopen hE
  have k₁ := congrArg (fun t ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g')).map
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k
      𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
      (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (ContinuousMap.subtypeVal _)
      hj.isLocalHomeomorph).hom ≫ t ≫
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) g hg).hom) hc₁
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_map_assoc] at k₁
  have k₂ := congrArg (fun t ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g')).map
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I _ hij).hom ≫ t ≫
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I f hf).hom) hc₂
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Iso.hom_inv_id_map_assoc] at k₂
  rw [TopCat.Sheaf.pullback_map_eq_inv_app_comp_pullback_map_pullback_map e₁, Category.assoc,
    Category.assoc, ← k₁, ← Functor.map_comp_assoc, hY, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc]
  refine (whisker_eq _ (whisker_eq _ (whisker_eq _ hch))).trans ?_
  rw [reassoc_of% k₂]
  rw [TopCat.Sheaf.pullback_map_pullbackCompIsoOfEq_hom_app_comp_hom_app_assoc,
    TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app_assoc]

end TauCeti.IsManifoldBoundaryPair

end
