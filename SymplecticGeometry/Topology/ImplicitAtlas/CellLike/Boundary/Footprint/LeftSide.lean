/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.NormalIso.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Slice.NormalOrientation
import SymplecticGeometry.Topology.Sheaves.Pullback.Transport
import SymplecticGeometry.CategoryTheory.Monoidal.Closed.Preadditive
import SymplecticGeometry.CategoryTheory.Sites.Whiskering.Preadditive
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic
import TauCeti.CategoryTheory.Sites.Preadditive

/-!
# The left side of the footprint compatibility of the boundary normal isomorphisms

Let `o` be orientation data of a cell-like stratification `σ` of an implicit atlas with boundary
`𝒜` by `(S, ∂S)`, and `σ' = σ.boundaryStratification`. The field `normalIso_footprintMap` of
`CellLikeStratification.Orientation`, asked of `σ'` with the lines `o_s` and the isomorphisms
`o.boundaryNormalIso`, compares two morphisms of sheaves on the part `D'` of the slice of the
boundary atlas in the closed stratum `Y'_J` of a boundary face `s`. This file rewrites the first
of them, its left side, in terms of the left side of `o.normalIso_footprintMap h s`, the field of
`σ`, pulled back along the homeomorphism `φ = boundaryRegStratumSliceHomeomorph h s : D' ≃ₜ D`
of the slice parts.

* `Orientation.pullback_map_boundaryNormalIso_hom_comp_regStratumSliceNormalOrientationIso_hom`:
  the left side of the field for `σ'` is `(-1)^(m_J)`, `m_J = ∑ α ∈ J, dim E_α`, times the
  composite of the comparisons of the regular loci and of the squares of `φ`, the moves of the
  twists past `φ^*`, `φ^*` of the left side of the field of `σ`, the identification of the
  square of the footprint maps and the transport of the orientation sheaves of the closed strata
  at `I`.

The proof unfolds `Orientation.boundaryNormalIso_hom`, takes the sign `boundarySignIso` out as a
scalar, replaces the transport at `J` followed by the slice comparison of `σ'` by
`regStratumSliceNormalOrientationIso_boundaryStratification`, and moves the twist by `k ⊗ o_s`
past the pullbacks around the square of `φ` with
`TopCat.Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app`. It plays the
part for the boundary data that
`pullback_map_restrictNormalPushforwardIso_hom_comp_regStratumSliceNormalOrientationIso_hom`
(`CellLike/Restrict/Orientation.lean`) plays for the data of a restriction.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Set Set.Notation Topology TopCat
  SymplecticGeometry TensorProduct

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

variable (o : σ.Orientation k) {I J : Finset A} (h : I ⊆ J) (s : bdS)

/-- The twist by `k ⊗ o(E_(J∖I))`. -/
local notation3:max "𝕆 " I:max J:max =>
  ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))

open IsManifoldBoundaryPair in
/-- **The left side of the footprint compatibility of the boundary normal isomorphisms.** For
`I ⊆ J` and a boundary face `s`, write `σ' = σ.boundaryStratification`, `D'` and
`D = Y_J^s ↓∩ C_IJ` for the parts of the slices of the boundary atlas and of `𝒜` in the closed
strata `Y'_J` and `Y_J^s` of `s`, `i' : D' → Y'_J`, `i : D → Y_J^s` for the inclusions,
`ι'_J : Y'_J → X'_J^reg` for the inclusion, `ψ' : D' → Y'_I` for the footprint map,
`φ = boundaryRegStratumSliceHomeomorph h s : D' ≃ₜ D`, `L = k ⊗ o_s` and `Λ = k ⊗ o(E_(J∖I))`.

The left side of the field `normalIso_footprintMap` for `σ'` with the lines `o_s` and the
isomorphisms `o.boundaryNormalIso`, that is the twist by `Λ` of the move of the twist by `L` past
`i'^*` and of `i'^*` of `(o.boundaryNormalIso J s).hom`, followed by the slice comparison
`regStratumSliceNormalOrientationIso` of `σ'`, is `(-1)^(m_J)`, for
`m_J = ∑ α ∈ J, dim E_α`, times the composite of

* inside the twists by `Λ` and by `L`: `i'^*` of the inverse of `ι'_J^*` of
  `regLocusOrientationSheafBoundaryIso k J` and of the identification of the square
  `ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion`, followed by the identification
  `i'^* φ_J^* ≅ φ^* i^*` of the square `ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph`;
* inside the twist by `Λ`, the twist by `L` moved past `φ^*`, then the twist by `Λ` moved past
  `φ^*` (`TopCat.Sheaf.pullbackSheafComposeIso`);
* `φ^*` of the left side of `o.normalIso_footprintMap h s`;
* the identification `φ^* ψ^* ≅ ψ'^* φ_I^*` of the square
  `ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph`, and `ψ'^*` of the
  transport `φ_I^* o_(Y_I^s) ≅ o_(Y'_I)`,
  `TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`.
-/
theorem pullback_map_boundaryNormalIso_hom_comp_regStratumSliceNormalOrientationIso_hom :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (sheafCompose _ (𝕆 I J)).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic J s ↓∩
              𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic J s ↓∩
              𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).map
            (o.boundaryNormalIso J s).hom) ≫
      (σ.boundaryStratification.regStratumSliceNormalOrientationIso k h s).hom =
    (-1 : ℤ) ^ Module.finrank ℝ ((α : J) → E α) •
      ((sheafCompose _ (𝕆 I J)).map
          ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
              ((Sheaf.pullback (ModuleCat.{u} k)
                  (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic J s ↓∩
                    𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).map
                  ((Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                      (σ.boundaryStratification.regStratumIic J s)))).map
                      (𝒜.regLocusOrientationSheafBoundaryIso k J).inv ≫
                    (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
                      (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion J s)).hom.app _) ≫
                (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
                  (σ.ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph h s)).hom.app _) ≫
            (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
              (isoOfHomeo (X := of _) (Y := of _)
                (σ.boundaryRegStratumSliceHomeomorph h s)).hom).inv.app _) ≫
        (Sheaf.pullbackSheafComposeIso (𝕆 I J) (isoOfHomeo (X := of _) (Y := of _)
          (σ.boundaryRegStratumSliceHomeomorph h s)).hom).inv.app _ ≫
        (Sheaf.pullback (ModuleCat.{u} k) (isoOfHomeo (X := of _) (Y := of _)
            (σ.boundaryRegStratumSliceHomeomorph h s)).hom).map
          ((sheafCompose _ (𝕆 I J)).map
              ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
                  (ofHom (ContinuousMap.subtypeVal
                    (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).inv.app _ ≫
                (Sheaf.pullback (ModuleCat.{u} k) (ofHom (ContinuousMap.subtypeVal
                    (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)))).map
                  (o.normalIso J s).hom) ≫
            (σ.regStratumSliceNormalOrientationIso k h s).hom) ≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h
            s)).inv.app _ ≫
        (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
            (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
          (orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
            (σ.isManifoldBoundaryPair_regStratumIic I s)
            (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s)
            (σ.boundaryRegStratumIicHomeomorph I s)).hom) := by
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  -- the sign is the scalar `(-1)^(m_J)`
  rw [boundaryNormalIso_hom, Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom,
    boundarySignIso_hom, pre_zsmul, pre_id, sheafCompose_map_zsmul, sheafCompose_id,
    NatTrans.app_zsmul, NatTrans.id_app, Preadditive.zsmul_comp, Category.id_comp,
    Functor.map_zsmul, Preadditive.comp_zsmul, Functor.map_zsmul, Preadditive.zsmul_comp]
  congr 1
  -- the transport at `J` followed by the slice comparison of `σ'`
  simp only [Functor.map_comp, Category.assoc]
  rw [regStratumSliceNormalOrientationIso_boundaryStratification]
  -- move the twist by `Λ` back past `φ^*` on the right side
  rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc]
  simp only [← Functor.map_comp_assoc]
  congr 2
  -- what is left is a coherence of the twist by `L` on `D'`
  have e1 := (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
    (σ.ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph h s)).hom.naturality
      (o.normalIso J s).hom
  simp only [Functor.comp_map] at e1
  simp only [Functor.map_comp, Category.assoc]
  rw [Sheaf.pullbackSheafComposeIso_inv_naturality_assoc,
    Sheaf.pullbackSheafComposeIso_inv_naturality_assoc, e1,
    ← Sheaf.pullbackSheafComposeIso_inv_app_comp_pullbackCompIsoOfComm_hom_app
      (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
      (σ.ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph h s)]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp, Functor.comp_obj]

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification
