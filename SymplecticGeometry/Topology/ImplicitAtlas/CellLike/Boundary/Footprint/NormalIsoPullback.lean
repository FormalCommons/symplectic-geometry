/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.NormalIso
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Slice.Basic
import SymplecticGeometry.CategoryTheory.Sites.Whiskering.ModuleCat
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic
import SymplecticGeometry.Topology.Sheaves.Pullback.Transport

/-!
# The normal isomorphisms of the boundary orientation data, pulled back along a footprint map

Let `o` be orientation data of a cell-like stratification `σ` of an implicit atlas with boundary
`𝒜` by `(S, ∂S)`, `𝒜' = 𝒜.boundaryAtlas` its boundary atlas, `σ' = σ.boundaryStratification`,
`I ⊆ J` and `s` a boundary face. Write `D' = Y'_J ↓∩ C'` and `D = Y_J^s ↓∩ C` for the slices of
the closed strata of `s` of `σ'` and of `σ`, `ψ' : D' → Y'_I` and `ψ : D → Y_I^s` for their
footprint maps, `φ = boundaryRegStratumSliceHomeomorph h s : D' ≃ₜ D` and
`φ_I = boundaryRegStratumIicHomeomorph I s : Y'_I ≃ₜ Y_I^s`, so that `ψ' ≫ φ_I = φ ≫ ψ`
(`ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph`), and
`L = k ⊗ o_s`.

This file proves `pullbackSheafComposeIso_inv_app_comp_pullback_map_boundaryNormalIso_hom`: the
move of the twist by `L` past `ψ'^*`, followed by `ψ'^*` of `(o.boundaryNormalIso I s).hom`, is
`(-1)^(m_I)` times the steps of `boundaryNormalIso` carried through the footprint square, so
that `φ^* ψ^*` of `o.normalIso I s` appears in it. This is a step of the right side of the
condition `normalIso_footprintMap` of the boundary orientation data (Pardon, Definition 6.1.6).

The twist is moved past the composite pullbacks of the square by
`TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app`, and the sign
`boundarySignIso` is read as a scalar (`sheafComposeMapIso_boundarySignIso_hom_app`) by
`CategoryTheory.Sheaf.sheafCompose_map_pre_zsmul_app`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology TopCat SymplecticGeometry
  TensorProduct Set.Notation

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS}
  {k : Type u} [CommRing k]

namespace Orientation

variable (o : σ.Orientation k)

/-- The sign `boundarySignIso`, as the twist of a sheaf by `k ⊗ o_s`, is the scalar
`(-1)^(m_I)`, for `m_I = ∑ α ∈ I, dim E_α`. -/
theorem sheafComposeMapIso_boundarySignIso_hom_app (I : Finset A) (s : bdS) {Y : TopCat.{u}}
    (F : Y.Sheaf (ModuleCat.{u} k)) :
    (sheafComposeMapIso _ (G := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (G' := ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (internalHom.mapIso (o.boundarySignIso I s).op)).hom.app F =
      (-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) • 𝟙 _ := by
  rw [Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom, boundarySignIso_hom,
    Sheaf.sheafCompose_map_pre_zsmul_app, pre_id, sheafCompose_id, NatTrans.id_app]

/-- **The normal isomorphisms of the boundary orientation data, pulled back along the footprint
map.** For `I ⊆ J` and a boundary face `s`, in the notation of the module docstring, the move of
the twist by `L = k ⊗ o_s` past the pullback along the footprint map `ψ' : D' → Y'_I` of the
boundary atlas, followed by `ψ'^*` of `(o.boundaryNormalIso I s).hom`, is `(-1)^(m_I)`, for
`m_I = ∑ α ∈ I, dim E_α`, times the composite of

* inside the twist by `L`: `ψ'^*` of the inverse of the pullback of
  `regLocusOrientationSheafBoundaryIso k I` and of the identification of the square
  `ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion`, then the identification
  `ψ'^* φ_I^* ≅ φ^* ψ^*` of the footprint square;
* the moves of the twist past `φ^*` and, under `φ^*`, past `ψ^*`;
* `φ^* ψ^*` of `(o.normalIso I s).hom`;
* the identification `φ^* ψ^* ≅ ψ'^* φ_I^*` of the footprint square;
* `ψ'^*` of the transport
  `TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`
  of the orientation sheaves of the closed strata along `φ_I`. -/
theorem pullbackSheafComposeIso_inv_app_comp_pullback_map_boundaryNormalIso_hom {I J : Finset A}
    (h : I ⊆ J) (s : bdS) :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
          (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).inv.app
        ((Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic I s)))).obj
          (orientationSheaf k (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus I)
            (modelWithCornersHalfSpaceOrSelf
              (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusDim I)))) ≫
      (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
          (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        (o.boundaryNormalIso I s).hom =
    (-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) •
      ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
          ((Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
              (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
            ((Sheaf.pullback (ModuleCat.{u} k)
                (ofHom (ContinuousMap.subtypeVal
                  (σ.boundaryStratification.regStratumIic I s)))).map
                (𝒜.regLocusOrientationSheafBoundaryIso k I).inv ≫
              (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
                (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion I s)).hom.app _) ≫
          (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
            (σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h s)).hom.app
            ((Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (ContinuousMap.subtypeVal (σ.regStratumIic I s)))).obj
              (orientationSheaf k (𝒜.regLocus I)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))))) ≫
        (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (isoOfHomeo (X := of _) (Y := of _)
            (σ.boundaryRegStratumSliceHomeomorph h s)).hom).inv.app
          _ ≫
        (Sheaf.pullback (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumSliceHomeomorph h s)).hom).map
          ((Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom (𝒜.regLocusSliceInterFootprint h
              (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).inv.app _ ≫
            (Sheaf.pullback (ModuleCat.{u} k)
              (ofHom (𝒜.regLocusSliceInterFootprint h
                (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
              (o.normalIso I s).hom) ≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h s)).inv.app
          _ ≫
        (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
            (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
          (IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
            (σ.isManifoldBoundaryPair_regStratumIic I s)
            (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s)
            (σ.boundaryRegStratumIicHomeomorph I s)).hom) := by
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace I
  rw [boundaryNormalIso_hom, sheafComposeMapIso_boundarySignIso_hom_app]
  simp only [Functor.map_comp, Functor.map_zsmul, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Category.id_comp, Category.assoc]
  congr 1
  rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [← Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app
    (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
    (σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h s)]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  have hn := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
    (σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h s)).hom.naturality
    (o.normalIso I s).hom
  simp only [Functor.comp_map] at hn
  conv_rhs => rw [← Functor.map_comp_assoc]
  simp only [Iso.hom_inv_id_app, Functor.comp_obj, CategoryTheory.Functor.map_id,
    Category.id_comp]
  rw [← reassoc_of% hn, Iso.hom_inv_id_app_assoc]

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification
