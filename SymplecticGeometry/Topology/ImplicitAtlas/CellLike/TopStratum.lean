/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart
import SymplecticGeometry.Topology.Sheaves.LocallyConstant.StalkMap
import TauCeti.Algebra.Category.FGModuleCat.Basic

/-!
# The orientation sheaf of a closed stratum of full dimension

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` of virtual dimension
`d` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`), and `t` a stratum with
`dim t = d`. Then the closed stratum `Y_I^t = σ.regStratumIic I t` of the regular locus `X_I^reg`,
a manifold with boundary `∂Y_I^t = σ.regStratumIio I t` of dimension `dim t + m_I`
(`isManifoldBoundaryPair_regStratumIic`), has the dimension `d + m_I` of `X_I^reg`. This file
identifies the orientation sheaf of `Y_I^t` with the inverse image along the inclusion
`j : Y_I^t → X_I^reg` of the orientation sheaf of `X_I^reg`, for the charts
`regLocusChartedSpace`.

* `isOpen_regStratumIic_diff_regStratumIio_of_dim_eq`: the points of `Y_I^t` outside `∂Y_I^t` form
  an open subset of `X_I^reg`. This is the invariance of domain statement
  `TauCeti.IsManifoldBoundaryPair.isOpen_preimage_diff` for `Y_I^t` inside the manifold with
  boundary `X_I^reg` (`TauCeti.ImplicitAtlasWithBoundary.isManifoldBoundaryPair_regLocus`) of the
  same dimension; it is the analogue of `isOpen_regStratumIic_diff_regStratumIio` with `X_I^reg`
  in place of the boundary of a closed stratum one dimension up.
* `regStratumIicOrientationIso I k hdim : j^* o_(X_I^reg) ≅ o_(Y_I^t)`. Its `hom`
  (`regStratumIicOrientationIso_hom`) is the restriction map
  `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` of `Y_I^t` from the open subset
  `⊤` of `X_I^reg`, with the charts that it inherits, after the identification of the orientation
  sheaf of `⊤` with the inverse image of `o_(X_I^reg)`
  (`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` for the open embedding
  `⊤ → X_I^reg`). The restriction map is an isomorphism
  (`isIso_orientationSheafRestrictMap_regStratumIic`): it is one on the stalks outside `∂Y_I^t`
  (`TauCeti.IsManifoldBoundaryPair.isIso_stalkFunctor_map_orientationSheafRestrictMap`), both of
  its sheaves are locally constant with value `k`
  (`SymplecticGeometry.orientationSheaf_isLocallyConstant`), and the interior of `Y_I^t` is dense
  in it, so
  `CategoryTheory.Sheaf.IsLocallyConstantIn.isIso_of_dense` applies, as in
  `SymplecticGeometry.IsNormalCoordinate.isIso_pullbackPushforwardBaseChange_app_orientationSheaf`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1 (the top
  strata of Definition 6.1.6) and Appendix A.6 (orientation sheaves).
-/

public section

open CategoryTheory Set Topology TopologicalSpace SymplecticGeometry

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS} {t : S}

variable (I : Finset A)

/-- **The interior of a closed stratum of full dimension is open in the regular locus.** For a
stratum `t` with `dim t = d`, the points of the closed stratum `Y_I^t` outside its boundary
`∂Y_I^t` form an open subset of the regular locus `X_I^reg`. -/
theorem isOpen_regStratumIic_diff_regStratumIio_of_dim_eq (hdim : dim t = d) :
    IsOpen (σ.regStratumIic I t \ σ.regStratumIio I t) := by
  have hR : IsManifoldBoundaryPair (univ : Set (𝒜.regLocus I))
      (Subtype.val ⁻¹' (𝒜.regLocus I ∩ 𝒜.boundary I))
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) := by
    rw [hdim]
    convert (𝒜.isManifoldBoundaryPair_regLocus I).preimage_subtypeVal subset_rfl using 1
    ext x
    simp
  exact (Homeomorph.Set.univ _).isOpen_preimage.1
    ((σ.isManifoldBoundaryPair_regStratumIic I t).isOpen_preimage_diff hR (subset_univ _))

variable (k : Type u) [Ring k]

/-- **The restriction map to a closed stratum of full dimension is an isomorphism.** For a
stratum `t` with `dim t = d`, the restriction map `orientationSheafRestrictMap` of orientation
sheaves from the open subset `⊤` of the regular locus `X_I^reg`, with the charts that it inherits
from `regLocusChartedSpace`, to the closed stratum `Y_I^t` is an isomorphism of sheaves of
`k`-modules. -/
theorem isIso_orientationSheafRestrictMap_regStratumIic (hdim : dim t = d) :
    letI := 𝒜.regLocusChartedSpace I
    letI : ChartedSpace (HalfSpaceOrSelf.{u} (𝒜.regLocusDim I))
        ((⊤ : Opens (𝒜.regLocus I)) : Set (𝒜.regLocus I)) := Opens.instChartedSpace ⊤
    IsIso ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheafRestrictMap k
      (modelWithCornersHalfSpaceOrSelf.{u} (𝒜.regLocusDim I))
      (N := ((⊤ : Opens (𝒜.regLocus I)) : Set (𝒜.regLocus I))) (subset_univ _)
      ((isOpen_regStratumIic_diff_regStratumIio_of_dim_eq I hdim).preimage continuous_subtypeVal)
      (by rw [Module.finrank_ulift_euclideanSpace_fin, regLocusDim_def, hdim])) := by
  let := 𝒜.regLocusChartedSpace I
  let : ChartedSpace (HalfSpaceOrSelf.{u} (𝒜.regLocusDim I))
      ((⊤ : Opens (𝒜.regLocus I)) : Set (𝒜.regLocus I)) := Opens.instChartedSpace ⊤
  have h := σ.isManifoldBoundaryPair_regStratumIic I t
  let := h.chartedSpace
  have hfin : (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure ≤ ModuleCat.isFG k :=
    (ObjectProperty.isoClosure_le_iff _ _).2
      (ObjectProperty.singleton_le_iff.2 ((ModuleCat.isFG_iff _).2 (.self k)))
  have hF := (orientationSheaf_isLocallyConstant k
    ((⊤ : Opens (𝒜.regLocus I)) : Set (𝒜.regLocus I))
    (modelWithCornersHalfSpaceOrSelf.{u} (𝒜.regLocusDim I))).pullback
      (TopCat.ofHom (ContinuousMap.inclusion (subset_univ (σ.regStratumIic I t))))
  have hG := orientationSheaf_isLocallyConstant k (σ.regStratumIic I t)
    (modelWithCornersHalfSpaceOrSelf.{u} (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat)
  rw [← h.orientationSheaf_def k] at hG
  refine Sheaf.IsLocallyConstantIn.isIso_of_dense (hF.mono hfin) (hG.mono hfin) _
    ((modelWithCornersHalfSpaceOrSelf.{u}
      (dim t + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat).dense_interior_of_finiteDimensional
      (M := σ.regStratumIic I t)) fun y hy ↦ ?_
  rw [h.interior_chartedSpace] at hy
  exact IsManifoldBoundaryPair.isIso_stalkFunctor_map_orientationSheafRestrictMap k _ h _ _ _ hy

/-- **The orientation sheaf of a closed stratum of full dimension.** For a stratum `t` with
`dim t = d`, the inverse image along the inclusion `Y_I^t → X_I^reg` of the orientation sheaf of
the regular locus, for the charts `regLocusChartedSpace`, is isomorphic to the orientation sheaf
of the closed stratum `Y_I^t`. Its `hom` is the restriction map `orientationSheafRestrictMap`
from the open subset `⊤` of `X_I^reg` (`regStratumIicOrientationIso_hom`). -/
noncomputable def regStratumIicOrientationIso (hdim : dim t = d) :
    letI := 𝒜.regLocusChartedSpace I
    letI : ChartedSpace (HalfSpaceOrSelf.{u} (𝒜.regLocusDim I))
        ((⊤ : Opens (𝒜.regLocus I)) : Set (𝒜.regLocus I)) := Opens.instChartedSpace ⊤
    (TopCat.Sheaf.pullback (ModuleCat.{u} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))).obj
        (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf.{u} (𝒜.regLocusDim I))) ≅
      (σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k :=
  letI := 𝒜.regLocusChartedSpace I
  letI : ChartedSpace (HalfSpaceOrSelf.{u} (𝒜.regLocusDim I))
      ((⊤ : Opens (𝒜.regLocus I)) : Set (𝒜.regLocus I)) := Opens.instChartedSpace ⊤
  ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
      (f := TopCat.ofHom (ContinuousMap.inclusion (subset_univ (σ.regStratumIic I t))))
      (g := TopCat.ofHom (ContinuousMap.subtypeVal
        ((⊤ : Opens (𝒜.regLocus I)) : Set (𝒜.regLocus I)))) rfl).app _).symm ≪≫
    (TopCat.Sheaf.pullback (ModuleCat.{u} k) (TopCat.ofHom (ContinuousMap.inclusion
        (subset_univ (σ.regStratumIic I t))))).mapIso
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _ _
        (Opens.isOpenEmbedding' (⊤ : Opens (𝒜.regLocus I))).isLocalHomeomorph) ≪≫
    @asIso _ _ _ _ _ (isIso_orientationSheafRestrictMap_regStratumIic (σ := σ) I k hdim)

/-- The isomorphism `regStratumIicOrientationIso` is the comparison of the inverse image along
`Y_I^t → X_I^reg` with the inverse image along `Y_I^t → ⊤ → X_I^reg`, then the inverse image along
`Y_I^t → ⊤` of the identification of the orientation sheaf of the open subset `⊤` with the inverse
image of that of `X_I^reg`, then the restriction map `orientationSheafRestrictMap` from `⊤`. -/
theorem regStratumIicOrientationIso_hom (hdim : dim t = d) :
    (regStratumIicOrientationIso (σ := σ) I k hdim).hom =
      letI := 𝒜.regLocusChartedSpace I
      letI : ChartedSpace (HalfSpaceOrSelf.{u} (𝒜.regLocusDim I))
          ((⊤ : Opens (𝒜.regLocus I)) : Set (𝒜.regLocus I)) := Opens.instChartedSpace ⊤
      ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{u} k)
          (f := TopCat.ofHom (ContinuousMap.inclusion (subset_univ (σ.regStratumIic I t))))
          (g := TopCat.ofHom (ContinuousMap.subtypeVal
            ((⊤ : Opens (𝒜.regLocus I)) : Set (𝒜.regLocus I)))) rfl).app _).inv ≫
        (TopCat.Sheaf.pullback (ModuleCat.{u} k) (TopCat.ofHom (ContinuousMap.inclusion
            (subset_univ (σ.regStratumIic I t))))).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _ _
            (Opens.isOpenEmbedding' (⊤ : Opens (𝒜.regLocus I))).isLocalHomeomorph).hom ≫
        (σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheafRestrictMap k
          (modelWithCornersHalfSpaceOrSelf.{u} (𝒜.regLocusDim I))
          (N := ((⊤ : Opens (𝒜.regLocus I)) : Set (𝒜.regLocus I))) (subset_univ _)
          ((isOpen_regStratumIic_diff_regStratumIio_of_dim_eq I hdim).preimage
            continuous_subtypeVal)
          (by rw [Module.finrank_ulift_euclideanSpace_fin, regLocusDim_def, hdim]) :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
