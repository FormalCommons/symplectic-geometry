/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.RegLocusOrientation.BoundaryIsoPair
public import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.BoundaryIsoNaturality
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.ManifoldBoundaryPair.PullbackTrans

/-!
# The boundary isomorphism of the regular locus as a space of its own

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`, Pardon,
Definition 3.2.1) and `I` a finite set of indices, and write `m_I = ∑ α ∈ I, dim E_α`. The
regular locus `X_I^reg`, taken as a space of its own, is a manifold with boundary
`(univ, X_I^reg ∩ ∂X_I)` of dimension `d + m_I`: this is
`TauCeti.IsManifoldBoundaryPair.univ_preimage_subtypeVal` applied to
`isManifoldBoundaryPair_regLocus I`. This file shows that the boundary isomorphism
`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso`
of this pair (Pardon, Definition A.6.2) is `regLocusOrientationSheafBoundaryIso`, carried to the
boundary of the pair along the homeomorphism onto the regular locus `X'_I^reg` of the boundary atlas
(Pardon, Definition 3.2.3) that sends each point to itself, with no sign.

## Main definitions and results

All are in the namespace `TauCeti.ImplicitAtlasWithBoundary`.

* `regLocusPreimageValBoundaryAtlasHomeomorph I`: the homeomorphism from the boundary of this pair
  onto `X'_I^reg`, sending each point to itself in `T I`.
* `orientationSheaf_isManifoldBoundaryPair_regLocus I`: the orientation sheaf of the pair
  `isManifoldBoundaryPair_regLocus` is that of `X_I^reg` for the charts `regLocusChartedSpace`,
  written with the dimension `regLocusDim I` in which `regLocusOrientationSheafBoundaryIso` is
  stated.
* `eqToHom_comp_regLocusOrientationSheafBoundaryIso_hom_comp_eqToHom I`:
  `regLocusOrientationSheafBoundaryIso`, read between the orientation sheaves of the pairs, through
  the boundary isomorphism of `isManifoldBoundaryPair_regLocus I`.
* `orientationSheafBoundaryIso_univ_regLocus_hom_eq`: the boundary isomorphism of the pair
  `(univ, X_I^reg ∩ ∂X_I)` is the transport of orientation sheaves along
  `Homeomorph.Set.univ`, followed by the inverse image of `regLocusOrientationSheafBoundaryIso`
  along the homeomorphism above and the transport along it.

## Implementation notes

The boundary isomorphism of `(univ, X_I^reg ∩ ∂X_I)` is that of the pair
`isManifoldBoundaryPair_regLocus` in `T I`, carried along `Homeomorph.Set.univ` and its restriction
to the boundaries (`TauCeti.IsManifoldBoundaryPair.orientationSheafBoundaryIso_hom_naturality`).
The latter is `regLocusOrientationSheafBoundaryIso` read through the homeomorphism
`regLocusBoundaryAtlasHomeomorph` (`regLocusOrientationSheafBoundaryIso_hom_eq`). The two
transports along the boundaries are joined by
`orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom_trans` (in the namespace
`TauCeti.IsManifoldBoundaryPair`),
and what is left is a coherence of the identifications of iterated inverse images.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1,
  3.2.3 and A.6.2.
-/

public section

noncomputable section

open Set Topology CategoryTheory

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The homeomorphism from the boundary of the manifold with boundary
`(univ, X_I^reg ∩ ∂X_I)`, the points of `X_I^reg ∩ ∂X_I` in the subspace
`X_I^reg`, onto the regular locus `X'_I^reg` of the boundary atlas, sending each point to itself
in `T I`. -/
def regLocusPreimageValBoundaryAtlasHomeomorph (I : Finset A) :
    (Subtype.val ⁻¹' (𝒜.regLocus I ∩ 𝒜.boundary I) : Set (𝒜.regLocus I)) ≃ₜ
      𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I :=
  (Homeomorph.Set.preimageVal inter_subset_left).trans (𝒜.regLocusBoundaryAtlasHomeomorph I).symm

/-- `regLocusPreimageValBoundaryAtlasHomeomorph` sends a point to itself. -/
theorem coe_regLocusPreimageValBoundaryAtlasHomeomorph_apply (I : Finset A)
    (z : (Subtype.val ⁻¹' (𝒜.regLocus I ∩ 𝒜.boundary I) : Set (𝒜.regLocus I))) :
    ((𝒜.regLocusPreimageValBoundaryAtlasHomeomorph I z : 𝒜.boundary I) : T I) = z := by
  rw [regLocusPreimageValBoundaryAtlasHomeomorph, Homeomorph.trans_apply,
    coe_regLocusBoundaryAtlasHomeomorph_symm_apply, Homeomorph.Set.preimageVal_apply]

/-- The inclusion of the boundary of the manifold with boundary `(univ, X_I^reg ∩ ∂X_I)` into
`univ`, followed by `Homeomorph.Set.univ`, is `regLocusPreimageValBoundaryAtlasHomeomorph`
followed by the inclusion `j_I = regLocusBoundaryAtlasInclusion I`. -/
theorem inclusion_comp_isoOfHomeo_univ_hom_regLocus (I : Finset A) :
    TopCat.ofHom (ContinuousMap.inclusion
        (𝒜.isManifoldBoundaryPair_regLocus I).univ_preimage_subtypeVal.subset) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (Homeomorph.Set.univ (𝒜.regLocus I))).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (𝒜.regLocusPreimageValBoundaryAtlasHomeomorph I)).hom ≫
        TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I) := by
  ext z
  simp only [TopCat.hom_comp, TopCat.hom_ofHom, ContinuousMap.comp_apply, TopCat.isoOfHomeo_hom,
    Homeomorph.coe_toContinuousMap, coe_regLocusBoundaryAtlasInclusion_apply,
    Homeomorph.Set.univ_apply, ContinuousMap.coe_inclusion,
    coe_regLocusPreimageValBoundaryAtlasHomeomorph_apply]

variable (k : Type w) [Ring k]

/-- The orientation sheaf of the manifold with boundary `isManifoldBoundaryPair_regLocus` is the
orientation sheaf of `X_I^reg` for the charts `regLocusChartedSpace`, on the model of dimension
`regLocusDim I`. -/
theorem orientationSheaf_isManifoldBoundaryPair_regLocus (I : Finset A) :
    (𝒜.isManifoldBoundaryPair_regLocus I).orientationSheaf k =
      letI := 𝒜.regLocusChartedSpace I
      orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) :=
  -- `orientationSheaf_def`, with `regLocusChartedSpace` and `regLocusDim` unfolded: the first is
  -- the pair's charts and the second is `(d + m_I).toNat` by definition (`regLocusDim_def`)
  (𝒜.isManifoldBoundaryPair_regLocus I).orientationSheaf_def k

/-- **`regLocusOrientationSheafBoundaryIso` through the boundary isomorphism of the pair of
`X_I^reg`, with the orientation sheaves of the pairs.** This is
`regLocusOrientationSheafBoundaryIso_hom_eq`, with the orientation sheaves of `X_I^reg` and
`X'_I^reg` for their charts identified with those of their pairs by
`orientationSheaf_isManifoldBoundaryPair_regLocus`, in the dimension `regLocusDim I`, and these
identifications moved to the left side. Write `h` for the manifold with boundary
`(X_I^reg, X_I^reg ∩ ∂X_I)`, `ι` for the inclusion of its boundary, `θ` for
`regLocusBoundaryAtlasHomeomorph I` and `j_I = θ ≫ ι` for
`regLocusBoundaryAtlasInclusion I`. Then `regLocusOrientationSheafBoundaryIso`, read between
the orientation sheaves of the pairs, is the identification `j_I^* ≅ θ^* ι^*`, then `θ^*` of
`h.orientationSheafBoundaryIso`, then the transport along `θ`. -/
theorem eqToHom_comp_regLocusOrientationSheafBoundaryIso_hom_comp_eqToHom (I : Finset A) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).map
        (eqToHom (𝒜.orientationSheaf_isManifoldBoundaryPair_regLocus k I)) ≫
      (𝒜.regLocusOrientationSheafBoundaryIso k I).hom ≫
      eqToHom (orientationSheaf_isManifoldBoundaryPair_regLocus
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary k I).symm =
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (𝒜.isoOfHomeo_regLocusBoundaryAtlasHomeomorph_hom_comp I)).inv.app
          ((𝒜.isManifoldBoundaryPair_regLocus I).orientationSheaf k) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (𝒜.regLocusBoundaryAtlasHomeomorph I)).hom).map
          ((𝒜.isManifoldBoundaryPair_regLocus I).orientationSheafBoundaryIso k).hom ≫
        (IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (𝒜.isManifoldBoundaryPair_regLocus I).boundary
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isManifoldBoundaryPair_regLocus I)
          (by ring) (𝒜.regLocusBoundaryAtlasHomeomorph I)).hom := by
  -- `regLocusOrientationSheafBoundaryIso_hom_eq`, with the orientation sheaf of `X'_I^reg` for
  -- its charts written with `regLocusDim I`, as in `regLocusOrientationSheafBoundaryIso`
  have e₀ : (𝒜.regLocusOrientationSheafBoundaryIso k I).hom =
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).map
          (eqToHom (𝒜.orientationSheaf_isManifoldBoundaryPair_regLocus k I).symm) ≫
        (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (𝒜.isoOfHomeo_regLocusBoundaryAtlasHomeomorph_hom_comp I)).inv.app
            ((𝒜.isManifoldBoundaryPair_regLocus I).orientationSheaf k) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (𝒜.regLocusBoundaryAtlasHomeomorph I)).hom).map
          ((𝒜.isManifoldBoundaryPair_regLocus I).orientationSheafBoundaryIso k).hom ≫
        (IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (𝒜.isManifoldBoundaryPair_regLocus I).boundary
          (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isManifoldBoundaryPair_regLocus I)
          (by ring) (𝒜.regLocusBoundaryAtlasHomeomorph I)).hom ≫
        eqToHom (orientationSheaf_isManifoldBoundaryPair_regLocus
          𝒜.boundaryAtlas.toImplicitAtlasWithBoundary k I) :=
    𝒜.regLocusOrientationSheafBoundaryIso_hom_eq k I
  rw [e₀]
  simp only [Category.assoc, ← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- **The boundary isomorphism of the regular locus as a space of its own.**
Write `hR` for the manifold with boundary `(univ, X_I^reg ∩ ∂X_I)` in the subspace `X_I^reg`
(`IsManifoldBoundaryPair.univ_preimage_subtypeVal`), `ι` for the inclusion of its boundary `∂R`
into `univ`, `h` for the manifold with boundary `(X_I^reg, X_I^reg ∩ ∂X_I)` in `T I`, `φ` for
`Homeomorph.Set.univ : univ ≃ₜ X_I^reg` and `κ : ∂R ≃ₜ X'_I^reg` for
`regLocusPreimageValBoundaryAtlasHomeomorph I`. Then the boundary isomorphism
`hR.orientationSheafBoundaryIso : ι^* o_univ ≅ o_∂R` is the inverse image along `ι` of the inverse
of the transport `φ^* o_(X_I^reg) ≅ o_univ`, then the identification `ι^* φ^* ≅ κ^* j_I^*`, then
the inverse image along `κ` of `regLocusOrientationSheafBoundaryIso : j_I^* o_(X_I^reg) ≅
o_(X'_I^reg)` and the transport `κ^* o_(X'_I^reg) ≅ o_∂R`. The transports are
`orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`, and the orientation sheaves of
`X_I^reg` and `X'_I^reg` for their charts are identified with those of their pairs by
`orientationSheaf_isManifoldBoundaryPair_regLocus`. No sign appears. -/
theorem orientationSheafBoundaryIso_univ_regLocus_hom_eq (I : Finset A) :
    haveI := (𝒜.isManifoldBoundaryPair_regLocus I).univ_preimage_subtypeVal.t2Space_boundary
    ((𝒜.isManifoldBoundaryPair_regLocus I).univ_preimage_subtypeVal.orientationSheafBoundaryIso
        k).hom =
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.inclusion
            (𝒜.isManifoldBoundaryPair_regLocus I).univ_preimage_subtypeVal.subset))).map
          (IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
            (𝒜.isManifoldBoundaryPair_regLocus I)
            (𝒜.isManifoldBoundaryPair_regLocus I).univ_preimage_subtypeVal rfl
            (Homeomorph.Set.univ (𝒜.regLocus I))).inv ≫
        (TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k)
          (𝒜.inclusion_comp_isoOfHomeo_univ_hom_regLocus I)).hom.app
          ((𝒜.isManifoldBoundaryPair_regLocus I).orientationSheaf k) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
            (𝒜.regLocusPreimageValBoundaryAtlasHomeomorph I)).hom).map
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (𝒜.regLocusBoundaryAtlasInclusion I))).map
              (eqToHom (𝒜.orientationSheaf_isManifoldBoundaryPair_regLocus k I)) ≫
            (𝒜.regLocusOrientationSheafBoundaryIso k I).hom ≫
            eqToHom (orientationSheaf_isManifoldBoundaryPair_regLocus
              𝒜.boundaryAtlas.toImplicitAtlasWithBoundary k I).symm) ≫
        ((𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.isManifoldBoundaryPair_regLocus
            I).orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
          (𝒜.isManifoldBoundaryPair_regLocus I).univ_preimage_subtypeVal.boundary (by ring)
          (𝒜.regLocusPreimageValBoundaryAtlasHomeomorph I)).hom := by
  let hR := (𝒜.isManifoldBoundaryPair_regLocus I).univ_preimage_subtypeVal
  let h := 𝒜.isManifoldBoundaryPair_regLocus I
  have := hR.t2Space_boundary
  have := h.t2Space_boundary
  let ψ := Homeomorph.Set.preimageVal (inter_subset_left : 𝒜.regLocus I ∩ 𝒜.boundary I ⊆ _)
  have hsq : TopCat.ofHom (ContinuousMap.inclusion hR.subset) ≫
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        (Homeomorph.Set.univ (𝒜.regLocus I))).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) ψ).hom ≫
        TopCat.ofHom (ContinuousMap.inclusion h.subset) := by
    ext z
    simp only [TopCat.hom_comp, TopCat.hom_ofHom, ContinuousMap.comp_apply, TopCat.isoOfHomeo_hom,
      Homeomorph.coe_toContinuousMap, Homeomorph.Set.univ_apply, ContinuousMap.coe_inclusion,
      Set.coe_inclusion, ψ, Homeomorph.Set.preimageVal_apply]
  have nat := hR.orientationSheafBoundaryIso_hom_naturality k h rfl _ ψ hsq
  rw [← cancel_epi ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.inclusion hR.subset))).map
      (h.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k hR rfl
        (Homeomorph.Set.univ (𝒜.regLocus I))).hom), nat, ← Functor.map_comp_assoc,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  -- `regLocusOrientationSheafBoundaryIso` through the boundary isomorphism of `h`
  rw [eqToHom_comp_regLocusOrientationSheafBoundaryIso_hom_comp_eqToHom]
  simp only [Functor.map_comp, Category.assoc]
  -- `κ ≫ θ = ψ`, for `κ = regLocusPreimageValBoundaryAtlasHomeomorph I` and
  -- `θ = regLocusBoundaryAtlasHomeomorph I`
  have e : (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        (𝒜.regLocusPreimageValBoundaryAtlasHomeomorph I)).hom ≫
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
        (𝒜.regLocusBoundaryAtlasHomeomorph I)).hom =
      (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) ψ).hom := by
    ext z
    simp only [TopCat.hom_comp, TopCat.hom_ofHom, ContinuousMap.comp_apply, TopCat.isoOfHomeo_hom,
      Homeomorph.coe_toContinuousMap, ψ, Homeomorph.Set.preimageVal_apply,
      coe_regLocusBoundaryAtlasHomeomorph_apply,
      coe_regLocusPreimageValBoundaryAtlasHomeomorph_apply]
  rw [h.boundary.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair_hom_trans
      k _ hR.boundary _ _ _ _ _ e,
    TopCat.Sheaf.pullbackCompIsoOfEq_hom_naturality_assoc]
  -- what is left is a coherence of the identifications of iterated inverse images
  have aux {l₁ l₂ : TopCat.of (Subtype.val ⁻¹' (𝒜.regLocus I ∩ 𝒜.boundary I) :
        Set (𝒜.regLocus I)) ⟶ TopCat.of (𝒜.regLocus I)} (hl : l₁ = l₂)
      {F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of (𝒜.regLocus I))}
      (a₁ : TopCat.ofHom (ContinuousMap.inclusion hR.subset) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (Homeomorph.Set.univ (𝒜.regLocus I))).hom = l₁)
      (a₂ : TopCat.ofHom (ContinuousMap.inclusion hR.subset) ≫
        (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _)
          (Homeomorph.Set.univ (𝒜.regLocus I))).hom = l₂)
      (b₁ : (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) ψ).hom ≫
        TopCat.ofHom (ContinuousMap.inclusion h.subset) = l₁)
      (b₂ : (TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) ψ).hom ≫
        TopCat.ofHom (ContinuousMap.inclusion h.subset) = l₂) :
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) a₁).hom.app F ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) b₁).inv.app F =
        (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) a₂).hom.app F ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) b₂).inv.app F := by
    subst hl
    rfl
  simp only [TopCat.Sheaf.pullbackCompIsoOfComm_hom_app, Category.assoc]
  rw [TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_assoc
      (𝒜.isoOfHomeo_regLocusBoundaryAtlasHomeomorph_hom_comp I) rfl e
      (hsq.symm.trans (𝒜.inclusion_comp_isoOfHomeo_univ_hom_regLocus I)),
    Iso.inv_hom_id_app_assoc, reassoc_of% aux (hsq.symm.trans
      (𝒜.inclusion_comp_isoOfHomeo_univ_hom_regLocus I)).symm]

end TauCeti.ImplicitAtlasWithBoundary

end
