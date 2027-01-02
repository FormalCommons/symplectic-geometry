/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.ClosedStratum
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.TopStratum
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.TopStratum
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapHomeomorph
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.RestrictMapStalk

/-!
# The restriction to a boundary face of codimension one and the boundary stratification

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` of virtual dimension
`d` by `(S, ∂S)` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), `σ'` its boundary
stratification (`boundaryStratification`) of the boundary atlas, with regular loci `X'_I^reg`, and
`m_I = ∑ α ∈ I, dim E_α`. Write `∂X_I^reg` for the set of points of `X_I^reg` in `∂X_I`. Read in
the subspace `X_I^reg`, the manifold with boundary `isManifoldBoundaryPair_regLocus` of dimension
`d + m_I` has boundary `∂X_I^reg` (Tau Ceti's `TauCeti.IsManifoldBoundaryPair.preimage_subtypeVal`),
which is then a manifold of dimension `d + m_I - 1` without boundary
(`TauCeti.IsManifoldBoundaryPair.boundary`); we chart it with
`TauCeti.IsManifoldBoundaryPair.chartedSpace`.

For a boundary face `s ∈ ∂S` with `dim s = d - 1`, the closed stratum `Y = Y_I^s` of `X_I^reg` lies
in `∂X_I^reg` and its part outside `∂Y_I^s` is open there (`CellLike/Boundary/TopStratum.lean`), so
there is a restriction map `ι^* 𝔬_(∂X_I^reg) ⟶ 𝔬_Y` along the inclusion `ι : Y → ∂X_I^reg`
(`TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap`). On the other side, the closed
stratum `Y'` of `s` for `σ'` has full dimension in `X'_I^reg`, so it carries the isomorphism
`regStratumIicOrientationIso : ι'^* 𝔬_(X'_I^reg) ≅ 𝔬_(Y')` (`CellLike/TopStratum.lean`). This file
shows that the two agree through the homeomorphisms `φ : Y' ≃ₜ Y`
(`boundaryRegStratumIicHomeomorph`) and `θ : X'_I^reg ≃ₜ ∂X_I^reg`, both of which send a point to
itself in `T I`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryAtlasHomeomorphPreimage I`: the homeomorphism
  `θ`, the embedding `regLocusBoundaryAtlasInclusion I` onto its range.
* `ofHom_subtypeVal_comp_regLocusBoundaryAtlasHomeomorphPreimage`: the square `ι' ≫ θ = φ ≫ ι`.
* `pullback_map_orientationSheafRestrictMap_regStratumIic_comp`: the inverse image along `φ` of the
  restriction map, followed by the transport
  `TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`
  along `φ`, is the identification `φ^* ι^* ≅ ι'^* θ^*` of the square, then `ι'^*` of the transport
  `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` along `θ`, then
  `regStratumIicOrientationIso` of `σ'`. No sign appears: both sides are restrictions of
  orientation sheaves to an open part of the same dimension.

The theorem is `TauCeti.IsManifoldBoundaryPair.hom_naturality_of_pullback_map_interior` applied to
the restriction map on one side and to `pullbackOrientationSheafIso`, which is
`regStratumIicOrientationIso` (`regStratumIicOrientationIso_def`), on the other, as
`TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap_naturality` and
`TauCeti.IsManifoldBoundaryPair.pullbackOrientationSheafIso_hom_naturality` apply it to two maps
of the same kind.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6) and Appendix A.6 (orientation sheaves).
-/

public section

noncomputable section

open Set Topology CategoryTheory SymplecticGeometry

universe u

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (I : Finset A)

/-- **The regular locus of the boundary atlas as the boundary of `X_I^reg`.** The homeomorphism
from the regular locus `X'_I^reg` of the boundary atlas onto the set of points of `X_I^reg` in
`∂X_I`, as a subset of `X_I^reg`, sending each point to itself: the embedding
`regLocusBoundaryAtlasInclusion I` onto its range. -/
def regLocusBoundaryAtlasHomeomorphPreimage :
    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I ≃ₜ
      (Subtype.val ⁻¹' (𝒜.regLocus I ∩ 𝒜.boundary I) : Set (𝒜.regLocus I)) :=
  (𝒜.isEmbedding_regLocusBoundaryAtlasInclusion I).toHomeomorph.trans
    (Homeomorph.setCongr (by rw [range_regLocusBoundaryAtlasInclusion]; ext x; simp))

/-- `regLocusBoundaryAtlasHomeomorphPreimage` is `regLocusBoundaryAtlasInclusion` followed by the
inclusion into `X_I^reg`. -/
theorem coe_regLocusBoundaryAtlasHomeomorphPreimage_apply
    (y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I) :
    (𝒜.regLocusBoundaryAtlasHomeomorphPreimage I y : 𝒜.regLocus I) =
      𝒜.regLocusBoundaryAtlasInclusion I y :=
  (rfl)

namespace CellLikeStratification

variable {𝒜} {S : Type*} [Preorder S] {dim : S → ℤ} {bdS : LowerSet S}
  {σ : 𝒜.CellLikeStratification S dim bdS}

/-- The square of `boundaryRegStratumIicHomeomorph I s` and
`regLocusBoundaryAtlasHomeomorphPreimage I` with the inclusions: the inclusion of the closed
stratum `Y'` of `s` of the boundary stratification into the regular locus of the boundary atlas,
followed by `regLocusBoundaryAtlasHomeomorphPreimage I`, is `boundaryRegStratumIicHomeomorph I s`
followed by the inclusion of `Y_I^s` into the points of `X_I^reg` in `∂X_I`. -/
theorem ofHom_subtypeVal_comp_regLocusBoundaryAtlasHomeomorphPreimage (s : bdS) :
    TopCat.ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I s)) ≫
        TopCat.ofHom (𝒜.regLocusBoundaryAtlasHomeomorphPreimage I).toContinuousMap =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.boundaryRegStratumIicHomeomorph I s)).hom ≫
        TopCat.ofHom (ContinuousMap.inclusion (regStratumIic_subset_boundary I s.property)) := by
  ext y
  simp only [TopCat.hom_comp, TopCat.hom_ofHom, ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap, ContinuousMap.subtypeVal_apply,
    coe_regLocusBoundaryAtlasHomeomorphPreimage_apply, TopCat.isoOfHomeo_hom,
    ContinuousMap.inclusion_apply, coe_boundaryRegStratumIicHomeomorph_apply]

variable (k : Type u) [Ring k]

open IsManifoldBoundaryPair in
/-- **The restriction to a boundary face of codimension one is the top-stratum isomorphism of the
boundary stratification.** Let `s ∈ ∂S` with `dim s = d - 1`. Write `∂X_I^reg` for the points of
`X_I^reg` in `∂X_I`, charted as the boundary of `isManifoldBoundaryPair_regLocus` read in `X_I^reg`,
`ι : Y_I^s → ∂X_I^reg` and `ι' : Y' → X'_I^reg` for the inclusions of the closed strata of `s` of
`σ` and of the boundary stratification `σ'`, `φ : Y' ≃ₜ Y_I^s` for
`boundaryRegStratumIicHomeomorph I s` and `θ : X'_I^reg ≃ₜ ∂X_I^reg` for
`regLocusBoundaryAtlasHomeomorphPreimage I`. Then two morphisms `φ^* ι^* 𝔬_(∂X_I^reg) ⟶ 𝔬_(Y')`
agree:

* the inverse image along `φ` of the restriction map
  `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` of `Y_I^s` from `∂X_I^reg`,
  followed by the transport `orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`
  along `φ`;
* the identification `φ^* ι^* ≅ ι'^* θ^*` of the square
  `ofHom_subtypeVal_comp_regLocusBoundaryAtlasHomeomorphPreimage`, then `ι'^*` of the transport
  `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` along `θ`, then
  `regStratumIicOrientationIso` of `σ'` at `s`. -/
@[reassoc]
theorem pullback_map_orientationSheafRestrictMap_regStratumIic_comp (s : bdS)
    (hdim : dim s = d - 1) :
    letI :=
      ((𝒜.isManifoldBoundaryPair_regLocus I).preimage_subtypeVal subset_rfl).boundary.chartedSpace
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (TopCat.Sheaf.pullback (ModuleCat.{u} k)
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (σ.boundaryRegStratumIicHomeomorph I s)).hom).map
        ((σ.isManifoldBoundaryPair_regStratumIic I s).orientationSheafRestrictMap k
          (modelWithCornersHalfSpaceOrSelf.{u}
            (d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
          (regStratumIic_subset_boundary I s.property)
          (isOpen_regStratumIic_diff_regStratumIio_of_mem_bdS I s.property hdim)
          (by rw [Module.finrank_ulift_euclideanSpace_fin, hdim]; congr 1; ring)) ≫
      (IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
        (σ.isManifoldBoundaryPair_regStratumIic I s)
        (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s) rfl
        (σ.boundaryRegStratumIicHomeomorph I s)).hom =
    (TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasHomeomorphPreimage I s).symm).hom.app
        (orientationSheaf k _ (modelWithCornersHalfSpaceOrSelf.{u}
          (d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{u} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal
            (σ.boundaryStratification.regStratumIic I s)))).map
        (orientationSheafPullbackIsoOfFinrankEq k
          (modelWithCornersHalfSpaceOrSelf.{u}
            (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf.{u}
            (d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) - 1).toNat)
          (by
            rw [Module.finrank_ulift_euclideanSpace_fin, Module.finrank_ulift_euclideanSpace_fin,
              regLocusDim_def]
            congr 1
            ring)
          (𝒜.regLocusBoundaryAtlasHomeomorphPreimage I)).hom ≫
      (σ.boundaryStratification.regStratumIicOrientationIso I k hdim).hom := by
  let :=
    ((𝒜.isManifoldBoundaryPair_regLocus I).preimage_subtypeVal subset_rfl).boundary.chartedSpace
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  have h' := σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s
  have hopen' := isOpen_regStratumIic_diff_regStratumIio_of_dim_eq (σ := σ.boundaryStratification)
    I hdim
  rw [regStratumIicOrientationIso_def]
  exact hom_naturality_of_pullback_map_interior k _ _
    (σ.isManifoldBoundaryPair_regStratumIic I s) _ h' rfl _ _ _ _ _
    (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasHomeomorphPreimage I s) _
    (isOpenEmbedding_inclusion_comp_subtypeVal _ _
      (isOpen_regStratumIic_diff_regStratumIio_of_mem_bdS I s.property hdim)).isLocalHomeomorph
    (pullback_map_orientationSheafRestrictMap_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph
      k _ _ _ _ _) _
    (isOpenEmbedding_subtypeVal_comp_subtypeVal_interior h'
      hopen').isLocalHomeomorph
    (pullback_map_pullbackOrientationSheafIso_hom_comp_pullbackIsoOfIsLocalHomeomorph
      k _ h' hopen' _)

end CellLikeStratification

end TauCeti.ImplicitAtlasWithBoundary
