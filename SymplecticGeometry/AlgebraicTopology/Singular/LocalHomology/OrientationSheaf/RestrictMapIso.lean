/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.StalkMap
import TauCeti.Algebra.Category.FGModuleCat.Basic
import SymplecticGeometry.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

/-!
# The restriction map of orientation sheaves is an isomorphism

Let `(Y, B)` be a Hausdorff manifold with boundary of dimension `n` inside a Hausdorff space `N`
charted with corners on a model `I` whose vector space has dimension `n.toNat`, with `Y ⊆ N` and
`Y ∖ B` open in `N`. The restriction map
`TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` from the inverse image along
`Y → N` of the orientation sheaf of `N` to the orientation sheaf of `(Y, B)` is then an
isomorphism, not only on the stalks at the points of `Y` outside `B`.

## Main results

* `TauCeti.IsManifoldBoundaryPair.isIso_orientationSheafRestrictMap`: the restriction map is an
  isomorphism. It is one on the stalks outside `B`
  (`TauCeti.IsManifoldBoundaryPair.isIso_stalkFunctor_map_orientationSheafRestrictMap`), both of
  its sheaves are locally constant with value `k`
  (`SymplecticGeometry.orientationSheaf_isLocallyConstant`), and the manifold interior `Y ∖ B` is
  dense in `Y`, so `CategoryTheory.Sheaf.IsLocallyConstantIn.isIso_of_dense` applies, as in
  `SymplecticGeometry.IsNormalCoordinate.isIso_pullbackPushforwardBaseChange_app_orientationSheaf`.
* `TauCeti.IsManifoldBoundaryPair.pullbackOrientationSheafIso k I h hopen hE`: for `Y` inside a
  Hausdorff space `X` charted with corners on `I`, with `Y ∖ B` open in `X`, the isomorphism from
  the inverse image along `Y → X` of the orientation sheaf of `X` to `h.orientationSheaf k`. It
  goes through the open subset `⊤` of `X` with the charts it inherits: the comparison
  `TopCat.Sheaf.pullbackCompIsoOfEq` of the inverse images along `Y → X` and `Y → ⊤ → X`, the
  inverse image along `Y → ⊤` of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`
  for the open embedding `⊤ → X`, and the restriction map from `⊤`
  (`pullbackOrientationSheafIso_hom`).
* `pullback_map_pullbackOrientationSheafIso_hom_comp_pullbackIsoOfIsLocalHomeomorph`:
  on the manifold interior `Y°`, the isomorphism `pullbackOrientationSheafIso` is the comparison
  `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` along the open embedding
  `Y° → X` (`isOpenEmbedding_subtypeVal_comp_subtypeVal_interior`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Module SymplecticGeometry TopologicalSpace Manifold

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {n : ℤ} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **The restriction map of orientation sheaves is an isomorphism.** For a Hausdorff manifold
with boundary `(Y, B)` of dimension `n` inside a Hausdorff space `N` charted with corners on a
model `I` whose vector space has dimension `n.toNat`, with `Y ⊆ N` and `Y ∖ B` open in `N`, the
restriction map `orientationSheafRestrictMap` is an isomorphism of sheaves of `k`-modules. -/
theorem isIso_orientationSheafRestrictMap {N : Set X} [T2Space N] [ChartedSpace H N]
    (h : IsManifoldBoundaryPair Y B n) (hYN : Y ⊆ N) (hopen : IsOpen ((↑) ⁻¹' (Y \ B) : Set N))
    (hE : finrank ℝ E = n.toNat) :
    IsIso (h.orientationSheafRestrictMap k I hYN hopen hE) := by
  let := h.chartedSpace
  have hfin : (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure ≤ ModuleCat.isFG k :=
    ObjectProperty.isoClosure_singleton_le_iff.2 ((ModuleCat.isFG_iff _).2 (.self k))
  have hF := (orientationSheaf_isLocallyConstant k N I).pullback
    (TopCat.ofHom (ContinuousMap.inclusion hYN))
  have hG := orientationSheaf_isLocallyConstant k Y (modelWithCornersHalfSpaceOrSelf.{w} n.toNat)
  rw [← h.orientationSheaf_def k] at hG
  refine Sheaf.IsLocallyConstantIn.isIso_of_dense (hF.mono hfin) (hG.mono hfin) _
    ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).dense_interior_of_finiteDimensional (M := Y))
    fun y hy ↦ ?_
  rw [h.interior_chartedSpace] at hy
  exact h.isIso_stalkFunctor_map_orientationSheafRestrictMap k I hYN hopen hE hy

variable [T2Space X] [ChartedSpace H X]

/-- **The orientation sheaf of a manifold with boundary of full dimension.** For a Hausdorff
manifold with boundary `(Y, B)` of dimension `n` inside a Hausdorff space `X` charted with
corners on a model `I` whose vector space has dimension `n.toNat`, with `Y ∖ B` open in `X`, the
inverse image along the inclusion `Y → X` of the orientation sheaf of `X` is isomorphic to
`h.orientationSheaf k`. Its `hom` is the restriction map `orientationSheafRestrictMap` from the
open subset `⊤` of `X` (`pullbackOrientationSheafIso_hom`). -/
noncomputable def pullbackOrientationSheafIso (h : IsManifoldBoundaryPair Y B n)
    (hopen : IsOpen (Y \ B)) (hE : finrank ℝ E = n.toNat) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal Y))).obj
        (SymplecticGeometry.orientationSheaf k X I) ≅ h.orientationSheaf k :=
  letI : ChartedSpace H ((⊤ : Opens X) : Set X) := Opens.instChartedSpace ⊤
  ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
      (f := TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ Y)))
      (g := TopCat.ofHom (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X))) rfl).app _).symm ≪≫
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ Y)))).mapIso
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _ _
        (Opens.isOpenEmbedding' (⊤ : Opens X)).isLocalHomeomorph) ≪≫
    @asIso _ _ _ _ _ (h.isIso_orientationSheafRestrictMap k I (N := ((⊤ : Opens X) : Set X))
      (Set.subset_univ Y) (hopen.preimage continuous_subtypeVal) hE)

/-- The isomorphism `pullbackOrientationSheafIso` is the comparison of the inverse image along
`Y → X` with the inverse image along `Y → ⊤ → X`, then the inverse image along `Y → ⊤` of the
identification of the orientation sheaf of the open subset `⊤` with the inverse image of that of
`X`, then the restriction map `orientationSheafRestrictMap` from `⊤`. -/
theorem pullbackOrientationSheafIso_hom (h : IsManifoldBoundaryPair Y B n)
    (hopen : IsOpen (Y \ B)) (hE : finrank ℝ E = n.toNat) :
    (h.pullbackOrientationSheafIso k I hopen hE).hom =
      letI : ChartedSpace H ((⊤ : Opens X) : Set X) := Opens.instChartedSpace ⊤
      ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ Y)))
          (g := TopCat.ofHom (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X))) rfl).app _).inv ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ Y)))).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _ _
            (Opens.isOpenEmbedding' (⊤ : Opens X)).isLocalHomeomorph).hom ≫
        h.orientationSheafRestrictMap k I (N := ((⊤ : Opens X) : Set X)) (Set.subset_univ Y)
          (hopen.preimage continuous_subtypeVal) hE :=
  (rfl)

omit [T2Space Y] [T2Space X] [ChartedSpace H X] in
/-- For a manifold with boundary `(Y, B)` in `X` with `Y ∖ B` open in `X`, the inclusion
`Y° → Y → X` of the manifold interior `Y°` of `Y`, for the charts `h.chartedSpace`, is an open
embedding. -/
theorem isOpenEmbedding_subtypeVal_comp_subtypeVal_interior (h : IsManifoldBoundaryPair Y B n)
    (hopen : IsOpen (Y \ B)) :
    letI := h.chartedSpace
    Topology.IsOpenEmbedding ((ContinuousMap.subtypeVal Y).comp
      (ContinuousMap.subtypeVal ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y))) := by
  let := h.chartedSpace
  exact (Opens.isOpenEmbedding' (⊤ : Opens X)).comp
    (isOpenEmbedding_inclusion_comp_subtypeVal h (Set.subset_univ Y)
      (hopen.preimage continuous_subtypeVal))

/-- **On the manifold interior, `pullbackOrientationSheafIso` is the comparison along an open
embedding.** Let `j : Y° → Y` be the inclusion of the manifold interior of `(Y, B)`, charted on
`ULift ℝⁿ` as the interior of `Y` and on `E` by `h.interiorChartedSpace hE`. Then the inverse
image along `j` of `pullbackOrientationSheafIso`, read in the library's orientation sheaf of `Y`
through `orientationSheaf_def`, followed by the comparison
`orientationSheafPullbackIsoOfIsLocalHomeomorph` along `j`, is the identification
`j^* incl^* ≅ (incl ∘ j)^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`, followed by the comparison
along the open embedding `incl ∘ j : Y° → X` and by the equality of the orientation sheaves of
`Y°` for its two charted structures. This is
`pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph` for
the open subset `⊤` of `X`, composed with the comparison along `⊤ → X`. -/
@[reassoc]
theorem pullback_map_pullbackOrientationSheafIso_hom_comp_pullbackIsoOfIsLocalHomeomorph
    (h : IsManifoldBoundaryPair Y B n) (hopen : IsOpen (Y \ B)) (hE : finrank ℝ E = n.toNat) :
    letI := h.chartedSpace
    letI := h.interiorChartedSpace hE
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).interior Y)))).map
        ((h.pullbackOrientationSheafIso k I hopen hE).hom ≫ eqToHom (h.orientationSheaf_def k)) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (modelWithCornersHalfSpaceOrSelf.{w} n.toNat) (ContinuousMap.subtypeVal _)
        ((modelWithCornersHalfSpaceOrSelf.{w} n.toNat).isOpenEmbedding_subtypeVal_interior
          Y).isLocalHomeomorph).hom =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
        (f := TopCat.ofHom (ContinuousMap.subtypeVal _))
        (g := TopCat.ofHom (ContinuousMap.subtypeVal Y))
        (h := TopCat.ofHom ((ContinuousMap.subtypeVal Y).comp (ContinuousMap.subtypeVal _)))
        rfl).hom.app (SymplecticGeometry.orientationSheaf k X I) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k 𝓘(ℝ, E) I _
        (isOpenEmbedding_subtypeVal_comp_subtypeVal_interior h hopen).isLocalHomeomorph).hom ≫
      eqToHom (SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq k 𝓘(ℝ, E)
        𝓘(ℝ, ULift.{w} (EuclideanSpace ℝ (Fin n.toNat)))
        (Module.finrank_ulift_euclideanSpace_fin_eq hE).symm
        ((ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, E))).trans
          (ModelWithCorners.interior_eq_univ (I := 𝓘(ℝ, _))).symm)) := by
  let := h.chartedSpace
  let := h.interiorChartedSpace hE
  let : ChartedSpace H ((⊤ : Opens X) : Set X) := Opens.instChartedSpace ⊤
  have hT : IsLocalHomeomorph (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X)) :=
    (Opens.isOpenEmbedding' (⊤ : Opens X)).isLocalHomeomorph
  -- `pullbackOrientationSheafIso_hom`, with a proof of `IsLocalHomeomorph` for the map
  -- `ContinuousMap.subtypeVal ⊤` as written, so that `rw` can rewrite inside the result
  have key : (h.pullbackOrientationSheafIso k I hopen hE).hom =
      ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ Y)))
          (g := TopCat.ofHom (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X)))
          (h := TopCat.ofHom (ContinuousMap.subtypeVal Y)) rfl).app _).inv ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.inclusion (Set.subset_univ Y)))).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I _ hT).hom ≫
        h.orientationSheafRestrictMap k I (N := ((⊤ : Opens X) : Set X)) (Set.subset_univ Y)
          (hopen.preimage continuous_subtypeVal) hE :=
    pullbackOrientationSheafIso_hom k I h hopen hE
  -- on `Y°`, the restriction map from `⊤` is the comparison along `Y° → ⊤`
  rw [key, Category.assoc, Category.assoc, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc,
    pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph,
    TopCat.Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc]
  -- the comparisons along `Y° → ⊤` and `⊤ → X` compose to the one along `Y° → X`
  have hf := (isOpenEmbedding_inclusion_comp_subtypeVal h (Set.subset_univ Y)
      (hopen.preimage continuous_subtypeVal)).isLocalHomeomorph
  have hc := orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k 𝓘(ℝ, E) I I _
    (ContinuousMap.subtypeVal ((⊤ : Opens X) : Set X))
    ((ContinuousMap.subtypeVal Y).comp (ContinuousMap.subtypeVal _)) hf hT
    (isOpenEmbedding_subtypeVal_comp_subtypeVal_interior h hopen).isLocalHomeomorph rfl
  rw [Iso.comp_inv_eq, Category.assoc] at hc
  rw [hc]
  simp only [Category.assoc, Iso.hom_inv_id_map_assoc]
  -- what is left is a coherence of identifications of iterated inverse images
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_hom_app_comp_hom_app_assoc, Iso.app_inv]
  simp only [← Category.assoc]
  refine eq_whisker (eq_whisker ?_ _) _
  exact TopCat.Sheaf.pullback_map_pullbackCompIsoOfEq_inv_app_comp_pullbackCompCompIsoOfEq_hom_app
    _ _ _

end TauCeti.IsManifoldBoundaryPair

end
