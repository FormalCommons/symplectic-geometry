/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.StalkMap
import TauCeti.Algebra.Category.FGModuleCat.Basic

/-!
# The restriction map of orientation sheaves is an isomorphism

Let `(Y, B)` be a Hausdorff manifold with boundary of dimension `n` inside a Hausdorff space `N`
charted with corners on a model `I` whose vector space has dimension `n.toNat`, with `Y ⊆ N` and
`Y ∖ B` open in `N`. The restriction map
`TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` from the inverse image along
`Y → N` of the orientation sheaf of `N` to the orientation sheaf of `(Y, B)` is then an
isomorphism, not only on the stalks at the points of `Y` outside `B`.

## Main results

* `TauCeti.IsManifoldBoundaryPair.orientationSheaf_isLocallyConstant`: the orientation sheaf of a
  manifold with boundary is locally constant with value `k`.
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

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Appendix A.6.
-/

public section

open CategoryTheory Module SymplecticGeometry TopologicalSpace

universe w

namespace TauCeti.IsManifoldBoundaryPair

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] {Y B : Set X} [T2Space Y]
  {n : ℤ} {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- **The orientation sheaf of a manifold with boundary is locally constant.** For a Hausdorff
manifold with boundary `(Y, B)` of dimension `n`, the orientation sheaf `h.orientationSheaf k` is
locally constant with value `k`: this is `SymplecticGeometry.orientationSheaf_isLocallyConstant`
for the charts `h.chartedSpace`. -/
theorem orientationSheaf_isLocallyConstant (h : IsManifoldBoundaryPair Y B n) :
    (h.orientationSheaf k).IsLocallyConstantIn (Opens.grothendieckTopology (TopCat.of Y))
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure := by
  let := h.chartedSpace
  rw [h.orientationSheaf_def k]
  exact SymplecticGeometry.orientationSheaf_isLocallyConstant k Y _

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
    (ObjectProperty.isoClosure_le_iff _ _).2
      (ObjectProperty.singleton_le_iff.2 ((ModuleCat.isFG_iff _).2 (.self k)))
  have hF := (SymplecticGeometry.orientationSheaf_isLocallyConstant k N I).pullback
    (TopCat.ofHom (ContinuousMap.inclusion hYN))
  have hG := h.orientationSheaf_isLocallyConstant k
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

end TauCeti.IsManifoldBoundaryPair

end
