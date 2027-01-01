/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.NormalIso.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Orientation.Footprint
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Slice.Sign
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.SliceOrientation.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Boundary.Slice.Basic
import SymplecticGeometry.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.Ring.NegOnePow
import SymplecticGeometry.CategoryTheory.Monoidal.Closed.Preadditive
import SymplecticGeometry.Topology.Sheaves.Pullback.Basic
import TauCeti.CategoryTheory.Sites.Preadditive
import TauCeti.LinearAlgebra.TensorProduct.Tower

/-!
# The boundary normal isomorphisms are compatible with the footprint maps

Let `o` be orientation data of a cell-like stratification `σ` of an implicit atlas with boundary
`𝒜` by `(S, ∂S)`, and `σ' = σ.boundaryStratification` the stratification of the boundary atlas
by the boundary faces. This file proves `Orientation.boundaryNormalIso_footprintMap`: the
isomorphisms `o.boundaryNormalIso I s`, with the lines `o_s`, satisfy the equation of the field
`normalIso_footprintMap` of `CellLikeStratification.Orientation` for `σ'` (Pardon,
Definition 6.1.6).

The theorem is the case of `Orientation.normalIso_footprintMap_of_homeomorph`
(`CellLike/Orientation/Footprint.lean`) for the homeomorphisms `boundaryRegStratumIicHomeomorph`
of the closed strata at `J` and `I` and `boundaryRegStratumSliceHomeomorph h s` of the slice
parts. The comparison `α_K` of the regular loci that it takes is the sign `(-1)^(m_K)` of
`Orientation.boundarySignIso`, for `m_K = ∑ α ∈ K, dim E_α`, times the pullback of the inverse of
`regLocusOrientationSheafBoundaryIso k K` and the identification of the square of the inclusions;
the twist by `k ⊗ o_s` is additive, so the sign moves from the line into `α_K`
(`Orientation.sheafComposeMapIso_boundarySignIso_hom_app`). The comparison `β_K` of the closed
strata is the transport of orientation sheaves along the homeomorphism, and the morphism of the
normal factors is the identity, since the boundary atlas has the same obstruction spaces.

The slice comparison of the closed strata is
`pullback_map_regStratumSliceNormalOrientationIso_hom_of_homeomorph`
(`CellLike/SliceOrientation/Basic.lean`), with no sign. That of the regular loci is
`pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryIso`
(`CellLike/Boundary/Slice/Sign.lean`), with the sign `(-1)^(dim E_(J∖I))`. With the signs of
`α_J` and `α_I`, it holds since `m_J = m_I + dim E_(J∖I)`
(`Module.finrank_pi_finset_eq_add_sdiff`). So the sign that `Orientation.boundarySignIso` chose
is the one the field asks for.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.1
  (Definition 6.1.6).
-/

public section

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

/-- **The boundary normal isomorphisms are compatible with the footprint maps.** For `I ⊆ J` and
a boundary face `s`, the isomorphisms `o.boundaryNormalIso I s` and `o.boundaryNormalIso J s`
satisfy the equation of the field `normalIso_footprintMap` of orientation data, for the
stratification `σ.boundaryStratification` of the boundary atlas and the line `o.line s` of `s`:
on the part of the slice `C'_IJ` in the closed stratum `Y'_J` of `s`, the pullback of
`o.boundaryNormalIso J s` followed by the slice comparison of the closed strata agrees with the
swap of the twists, the slice comparison of the regular loci of the boundary atlas and the
pullback along the footprint map of `o.boundaryNormalIso I s`. -/
theorem boundaryNormalIso_footprintMap {I J : Finset A} (h : I ⊆ J) (s : bdS) :
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
    (sheafCompose _ 𝕆[k, E](I, J)).map
        ((TopCat.Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
            (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic J s ↓∩
              𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).inv.app _ ≫
          (Sheaf.pullback (ModuleCat.{u} k)
            (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic J s ↓∩
              𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)))).map
            (o.boundaryNormalIso J s).hom) ≫
      (σ.boundaryStratification.regStratumSliceNormalOrientationIso k h s).hom =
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
        (o.boundaryNormalIso I s).hom := by
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace J
  let := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace I
  -- the comparisons `α_K` of the regular loci: the sign `(-1)^(m_K)` of `boundaryNormalIso` times
  -- `c K`, the pullback of the inverse of `regLocusOrientationSheafBoundaryIso k K` followed by
  -- the identification of the square of the inclusions
  let c : ∀ K : Finset A, _ := fun K ↦
    letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace K
    letI := 𝒜.regLocusChartedSpace K
    (Sheaf.pullback (ModuleCat.{u} k)
        (ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic K s)))).mapIso
        (𝒜.regLocusOrientationSheafBoundaryIso k K).symm ≪≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{u} k)
        (σ.ofHom_subtypeVal_comp_regLocusBoundaryAtlasInclusion K s)).app
        (orientationSheaf k (𝒜.regLocus K) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim K)))
  let α : ∀ K : Finset A, _ := fun K ↦
    ({ hom := (-1 : ℤ) ^ Module.finrank ℝ ((i : K) → E i) • (c K).hom
       inv := (-1 : ℤ) ^ Module.finrank ℝ ((i : K) → E i) • (c K).inv
       hom_inv_id := by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
          TauCeti.neg_one_pow_smul_neg_one_pow_smul, Iso.hom_inv_id]
       inv_hom_id := by
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
          TauCeti.neg_one_pow_smul_neg_one_pow_smul, Iso.inv_hom_id] } : _ ≅ _)
  -- the transports `β_K` of the orientation sheaves of the closed strata
  let β : ∀ K : Finset A, _ := fun K ↦
    IsManifoldBoundaryPair.orientationSheafPullbackIsoOfHomeomorphOfIsManifoldBoundaryPair k
      (σ.isManifoldBoundaryPair_regStratumIic K s)
      (σ.boundaryStratification.isManifoldBoundaryPair_regStratumIic K s) rfl
      (σ.boundaryRegStratumIicHomeomorph K s)
  have hN : ∀ K : Finset A,
      letI := 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusChartedSpace K
      letI := 𝒜.regLocusChartedSpace K
      (o.boundaryNormalIso K s).hom =
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))).map (α K).hom ≫
        (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k (k ⊗[ℤ] o.line s)))
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph K s)).hom).inv.app
          _ ≫
        (Sheaf.pullback (ModuleCat.{u} k)
          (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph K s)).hom).map
          (o.normalIso K s).hom ≫
        (β K).hom := fun K ↦ by
    rw [boundaryNormalIso_hom, sheafComposeMapIso_boundarySignIso_hom_app]
    simp only [α, c, β, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom,
      Functor.map_zsmul, Preadditive.zsmul_comp, Category.id_comp]
  have sqi : ofHom (σ.boundaryRegStratumSliceHomeomorph h s).toContinuousMap ≫
      ofHom (ContinuousMap.subtypeVal (σ.regStratumIic J s ↓∩ 𝒜.regLocusSlice h)) =
    ofHom (ContinuousMap.subtypeVal (σ.boundaryStratification.regStratumIic J s ↓∩
        𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSlice h)) ≫
      (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph J s)).hom := by
    ext x : 1
    exact σ.coe_boundaryRegStratumSliceHomeomorph_apply h s x
  have sqψ : ofHom (σ.boundaryRegStratumSliceHomeomorph h s).toContinuousMap ≫
      ofHom (𝒜.regLocusSliceInterFootprint h
        (σ.regLocusSliceFootprint_mem_regStratumIic_iff h s)) =
    ofHom (𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocusSliceInterFootprint h
        (σ.boundaryStratification.regLocusSliceFootprint_mem_regStratumIic_iff h s)) ≫
      (isoOfHomeo (X := of _) (Y := of _) (σ.boundaryRegStratumIicHomeomorph I s)).hom := by
    ext x : 1
    exact σ.regLocusSliceInterFootprint_boundaryRegStratumSliceHomeomorph h s x
  -- the slice comparison of the closed strata, with the identity of the normal factors
  have hSR := σ.pullback_map_regStratumSliceNormalOrientationIso_hom_of_homeomorph k
    σ.boundaryStratification h s h s rfl rfl (σ.boundaryRegStratumIicHomeomorph J s)
    (σ.boundaryRegStratumSliceHomeomorph h s) (σ.boundaryRegStratumIicHomeomorph I s)
    (σ.coe_boundaryRegStratumSliceHomeomorph_apply h s) (LinearEquiv.refl ℝ _)
    (fun y ↦ congrFun (σ.kuranishiSdiff_boundaryAtlas_regStratumIic_eq_comp s) y)
    (σ.regLocusSliceInterFootprint_boundaryRegStratumSliceHomeomorph h s)
  simp only [LinearEquiv.orientationModuleEquiv_refl, LinearEquiv.baseChange_refl,
    LinearEquiv.refl_toLinearMap, ModuleCat.ofHom_id] at hSR
  -- the slice comparison of the regular loci: its sign `(-1)^(dim E_(J∖I))` and the signs of
  -- `α_J` and `α_I` cancel, since `m_J = m_I + dim E_(J∖I)`
  have hIR :=
    pullback_map_regLocusSliceInterNormalOrientationIso_hom_comp_regLocusOrientationSheafBoundaryIso
      σ k h s
  refine normalIso_footprintMap_of_homeomorph σ.boundaryStratification o h s h s
    (σ.boundaryRegStratumIicHomeomorph J s) (σ.boundaryRegStratumIicHomeomorph I s)
    (σ.boundaryRegStratumSliceHomeomorph h s) sqi sqψ (α J) (α I) (β J) (β I)
    (o.boundaryNormalIso J s) (o.boundaryNormalIso I s) (hN J) (hN I) (𝟙 _) hSR ?_
  simp only [MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp, α, c,
    Iso.trans_inv, Functor.mapIso_inv, Iso.symm_inv, Iso.app_inv, Functor.map_zsmul,
    Preadditive.zsmul_comp, Preadditive.comp_zsmul, Functor.map_comp]
  rw [Module.finrank_pi_finset_eq_add_sdiff h, pow_add, mul_smul]
  congr 1
  rw [← Sheaf.pullbackCompIsoOfComm_symm_hom_app
      (σ.ofHom_regLocusSliceInterFootprint_comp_boundaryRegStratumIicHomeomorph h s),
    ← Sheaf.pullbackCompIsoOfComm_symm_hom_app
      (σ.ofHom_subtypeVal_comp_boundaryRegStratumIicHomeomorph h s)] at hIR
  simp only [Functor.map_comp, Category.assoc] at hIR
  -- `hIR` pulls back along `(isoOfHomeo φ).hom`, which is `ofHom φ.toContinuousMap` by definition
  exact hIR

end Orientation

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
