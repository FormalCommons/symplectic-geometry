/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.NormalIso.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Slice.Sign
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Footprint.SliceSign
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Footprint.NormalIsoPullback

/-!
# The right side of the footprint compatibility of the boundary normal isomorphisms

Let `o` be orientation data of a cell-like stratification `σ` of an implicit atlas with boundary
`𝒜` by `(S, ∂S)`, `𝒜' = 𝒜.boundaryAtlas` and `σ' = σ.boundaryStratification`. The field
`normalIso_footprintMap` of `CellLikeStratification.Orientation`, asked of `σ'` with the lines
`o_s` and the isomorphisms `o.boundaryNormalIso`, compares two morphisms of sheaves on the part
`D'` of the slice of `𝒜'` in the closed stratum `Y'_J` of a boundary face `s`. This file rewrites
the second of them, its right side, in terms of the right side of `o.normalIso_footprintMap h s`,
the field of `σ`, pulled back along `φ = boundaryRegStratumSliceHomeomorph h s : D' ≃ₜ D`.

* `map_regLocusSliceInterNormalOrientationIso_hom_comp_pullback_map_boundaryNormalIso_hom`:
  the right side of the field for `σ'` is `(-1)^(m_I) · (-1)^r`, for `m_I = ∑ α ∈ I, dim E_α`
  and `r = dim E_(J∖I)`, times the composite of the comparisons of the regular loci at `J` and
  of the squares of `φ`, the moves of the twists past `φ^*`, `φ^*` of the right side of the
  field of `σ`, the identification of the square of the footprint maps and the transport of the
  orientation sheaves of the closed strata at `I`. These outer steps are those of
  `Orientation.pullback_map_boundaryNormalIso_hom_comp_regStratumSliceNormalOrientationIso_hom`
  (`CellLike/Boundary/Footprint/LeftSide.lean`), which rewrites the left side.

The proof composes the two steps of the right side:
`sheafComposeIhomCompIhomIso_hom_app_comp_map_boundaryAtlas_regLocusSliceInterNormalOrientationIso`
(`CellLike/Boundary/Footprint/SliceSign.lean`) for the swap and the slice comparison of `𝒜'`, and
`pullbackSheafComposeIso_inv_app_comp_pullback_map_boundaryNormalIso_hom`
(`CellLike/Boundary/Footprint/NormalIsoPullback.lean`) for the footprint pullback of
`o.boundaryNormalIso I s`. The comparisons at `I` that end the first and start the second
cancel, as do the moves of the twist by `k ⊗ o_s` past `φ^*`.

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

/-- The twist by `k ⊗ o(E_(J∖I))`. -/
local notation3:max "𝕆 " I:max J:max =>
  ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))

open IsManifoldBoundaryPair in
/-- **The right side of the footprint compatibility of the boundary normal isomorphisms.** For
`I ⊆ J` and a boundary face `s`, write `σ' = σ.boundaryStratification`, `D'` and
`D = Y_J^s ↓∩ C_IJ` for the parts of the slices of the boundary atlas and of `𝒜` in the closed
strata `Y'_J` and `Y_J^s` of `s`, `i' : D' → Y'_J`, `i : D → Y_J^s` and
`ι'_J : Y'_J → X'_J^reg` for the inclusions, `ψ' : D' → Y'_I` for the footprint map,
`φ = boundaryRegStratumSliceHomeomorph h s : D' ≃ₜ D`,
`φ_K = boundaryRegStratumIicHomeomorph K s : Y'_K ≃ₜ Y_K^s` for `K = I, J`, `L = k ⊗ o_s` and
`Λ = k ⊗ o(E_(J∖I))`.

The right side of the field `normalIso_footprintMap` for `σ'` with the lines `o_s` and the
isomorphisms `o.boundaryNormalIso`, that is the swap of the twists by `Λ` and `L`, the twist by
`L` of the slice comparison `regLocusSliceInterNormalOrientationIso` of the boundary atlas, the
move of the twist by `L` past `ψ'^*` and `ψ'^*` of `(o.boundaryNormalIso I s).hom`, is
`(-1)^(m_I) · (-1)^r`, for `m_I = ∑ α ∈ I, dim E_α` and `r = dim E_(J∖I)`, times the composite of

* inside the twists by `Λ` and by `L`: `i'^*` of the inverse of `ι'_J^*` of
  `regLocusOrientationSheafBoundaryIso k J` and of the identification of the square
  `ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion`, followed by the identification
  `i'^* φ_J^* ≅ φ^* i^*` of the square `ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph`;
* inside the twist by `Λ`, the twist by `L` moved past `φ^*`, then the twist by `Λ` moved past
  `φ^*` (`TopCat.Sheaf.pullbackSheafComposeIso`);
* `φ^*` of the right side of `o.normalIso_footprintMap h s`;
* the identification `φ^* ψ^* ≅ ψ'^* φ_I^*` of the square
  `ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph`, and `ψ'^*` of the
  transport `φ_I^* o_(Y_I^s) ≅ o_(Y'_I)`,
  `TauCeti.IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair`.
-/
theorem map_regLocusSliceInterNormalOrientationIso_hom_comp_pullback_map_boundaryNormalIso_hom
    {I J : Finset A} (h : I ⊆ J) (s : bdS) :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
        (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
        (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterNormalOrientationIso k h
          (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)).hom ≫
      (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
            (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).inv.app
        _ ≫
      (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
          (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
        (o.boundaryNormalIso I s).hom =
    ((-1 : ℤ) ^ Module.finrank ℝ ((α : I) → E α) *
        (-1 : ℤ) ^ Module.finrank ℝ ((α : (J \ I : Finset A)) → E α)) •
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
          ((Sheaf.sheafComposeIhomCompIhomIso (ModuleCat.of k (k ⊗[ℤ] o.line s)) (ModuleCat.of k
              (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α)))).hom.app _ ≫
            (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map
              (𝒜.regLocusSliceInterNormalOrientationIso k h
                (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)).hom ≫
            (TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
                (ofHom (𝒜.regLocusSliceInterFootprint h
                  (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).inv.app _ ≫
            (Sheaf.pullback (ModuleCat.{u} k) (ofHom (𝒜.regLocusSliceInterFootprint h
                (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
              (o.normalIso I s).hom) ≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
          (σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h
            s)).inv.app _ ≫
        (Sheaf.pullback (ModuleCat.{u} k)
          (ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
            (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)))).map
          (orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
            (σ.isManifoldBoundaryPair_regStratumIic I s)
            (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic I s)
            rfl (σ.boundaryRegStratumIicHomeomorph I s)).hom) := by
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  rw [pullbackSheafComposeIso_inv_app_comp_pullback_map_boundaryNormalIso_hom, ← Category.assoc,
  sheafComposeIhomCompIhomIso_hom_app_comp_map_boundaryAtlas_regLocusSliceInterNormalOrientationIso]
  rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, mul_comm]
  congr 1
  -- the comparisons at `I` and the moves of the twist by `L` past `φ^*` cancel
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  -- `erw`: the identities left by the cancellations are stated on the slice as a subtype,
  -- while `ψ'^*` and the twist by `L` see it as `TopCat.of`, which `rw` does not match
  erw [CategoryTheory.Functor.map_id]
  simp only [Category.id_comp, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id]
  simp only [Category.id_comp, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Category.assoc]

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end

end
