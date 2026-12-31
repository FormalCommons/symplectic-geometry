/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.ClosedStratum
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapIso
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.RestrictMapEquivariant
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.Equivariant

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
* `regStratumIicOrientationIso I k hdim : j^* o_(X_I^reg) ≅ o_(Y_I^t)`: the isomorphism
  `TauCeti.IsManifoldBoundaryPair.pullbackOrientationSheafIso` of a manifold with boundary of full
  dimension inside a charted space, for `Y_I^t` inside `X_I^reg` with the charts
  `regLocusChartedSpace` (`regStratumIicOrientationIso_def`). Its `hom` is the restriction map
  `TauCeti.IsManifoldBoundaryPair.orientationSheafRestrictMap` from the open subset `⊤` of
  `X_I^reg`, after the identification of the orientation sheaf of `⊤` with the inverse image of
  `o_(X_I^reg)` (`TauCeti.IsManifoldBoundaryPair.pullbackOrientationSheafIso_hom`).
* `isHom_regStratumIicOrientationIso_hom`: the isomorphism `regStratumIicOrientationIso` is
  `Γ_I`-equivariant, from the restriction to `Y_I^t` of the equivariant structure
  `regLocusOrientationSheafEquivariantStructure` of `o_(X_I^reg)` to the equivariant structure of
  `o_(Y_I^t)` for the restricted action
  (`TauCeti.IsManifoldBoundaryPair.orientationSheafEquivariantStructure`). Through
  `orientationSheaf_def`, the target is that of the field `normalIso_isHom` of
  `CellLikeStratification.Orientation`; the source is that field's source before its twist by
  `k ⊗ o_t` with the trivial action. It is the case of `Y_I^t`
  inside `X_I^reg` of `TauCeti.IsManifoldBoundaryPair.isHom_pullbackOrientationSheafIso_hom`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1 (the top
  strata of Definition 6.1.6) and Appendix A.6 (orientation sheaves).
-/

public section

open Set SymplecticGeometry CategoryTheory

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

/-- **The orientation sheaf of a closed stratum of full dimension.** For a stratum `t` with
`dim t = d`, the inverse image along the inclusion `Y_I^t → X_I^reg` of the orientation sheaf of
the regular locus, for the charts `regLocusChartedSpace`, is isomorphic to the orientation sheaf
of the closed stratum `Y_I^t`: the isomorphism `pullbackOrientationSheafIso` of a manifold with
boundary of full dimension (`regStratumIicOrientationIso_def`). -/
noncomputable def regStratumIicOrientationIso (hdim : dim t = d) :
    letI := 𝒜.regLocusChartedSpace I
    (TopCat.Sheaf.pullback (ModuleCat.{u} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I t)))).obj
        (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf.{u} (𝒜.regLocusDim I))) ≅
      (σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheaf k :=
  letI := 𝒜.regLocusChartedSpace I
  (σ.isManifoldBoundaryPair_regStratumIic I t).pullbackOrientationSheafIso k
    (modelWithCornersHalfSpaceOrSelf.{u} (𝒜.regLocusDim I))
    (isOpen_regStratumIic_diff_regStratumIio_of_dim_eq I hdim)
    (by rw [Module.finrank_ulift_euclideanSpace_fin, regLocusDim_def, hdim])

/-- The isomorphism `regStratumIicOrientationIso` is `pullbackOrientationSheafIso` for the closed
stratum `Y_I^t` inside the regular locus `X_I^reg`, with the charts `regLocusChartedSpace`. -/
theorem regStratumIicOrientationIso_def (hdim : dim t = d) :
    regStratumIicOrientationIso (σ := σ) I k hdim =
      letI := 𝒜.regLocusChartedSpace I
      (σ.isManifoldBoundaryPair_regStratumIic I t).pullbackOrientationSheafIso k
        (modelWithCornersHalfSpaceOrSelf.{u} (𝒜.regLocusDim I))
        (isOpen_regStratumIic_diff_regStratumIio_of_dim_eq I hdim)
        (by rw [Module.finrank_ulift_euclideanSpace_fin, regLocusDim_def, hdim]) :=
  (rfl)

/-- **The orientation sheaf of a closed stratum of full dimension, equivariantly.** For a stratum
`t` with `dim t = d`, the isomorphism `regStratumIicOrientationIso` is `Γ_I`-equivariant: from the
restriction to `Y_I^t` of the equivariant structure of the orientation sheaf of `X_I^reg` to the
equivariant structure of the orientation sheaf of `Y_I^t` for the restricted action of `Γ_I`. -/
theorem isHom_regStratumIicOrientationIso_hom (hdim : dim t = d) :
    EquivariantStructure.IsHom
      ((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (σ.regStratumIic I t)
        (σ.mapsTo_regLocusAct_regStratumIic I t))
      ((σ.isManifoldBoundaryPair_regStratumIic I t).orientationSheafEquivariantStructure k
        (TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
          (σ.regStratumIic I t) (σ.mapsTo_regLocusAct_regStratumIic I t)))
      (regStratumIicOrientationIso I k hdim).hom := by
  rw [← IsManifoldBoundaryPair.isHom_comp_eqToHom_orientationSheaf_def_iff]
  let := 𝒜.regLocusChartedSpace I
  rw [regLocusOrientationSheafEquivariantStructure_def, EquivariantStructure.restrict_def,
    regStratumIicOrientationIso_def]
  exact (σ.isManifoldBoundaryPair_regStratumIic I t).isHom_pullbackOrientationSheafIso_hom k _ _
    _ (𝒜.regLocusAct I) _ (TopCat.ofHom_subtypeVal_restrictAction (Y := TopCat.of (𝒜.regLocus I))
      (𝒜.regLocusAct I) (σ.regStratumIic I t) (σ.mapsTo_regLocusAct_regStratumIic I t))

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
