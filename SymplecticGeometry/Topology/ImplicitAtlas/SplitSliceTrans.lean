/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Trans
public import SymplecticGeometry.Topology.ImplicitAtlas.SplitSliceIso

/-!
# The slice isomorphism of `s_(K ∖ I)` on `C_IK` in two steps through `C_JK`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J ⊆ K`. The slice `C_IK` of `X_K^reg` over
`X_I^reg` has the normal coordinate `s_(K ∖ I)` (`isNormalCoordinate_regLocusSlice`), and so a
slice isomorphism `Hom(k ⊗ o(E_(K ∖ I)), i^* o_(X_K^reg)) ≅ o_(C_IK)`. This file writes that
isomorphism in two steps, the first through the slice `C_JK` of `X_K^reg` over `X_J^reg` and the
second through `ψ_JK⁻¹(C_IJ) ⊆ C_JK`, where `ψ_JK` is the footprint map:
`TauCeti.ImplicitAtlasWithBoundary.sliceOrientationSheafIso_regLocusSlice_trans_hom_eq`.

The proof chains lemmas proved before:

* `SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso_hom_eq_pre_comp_twoStepSliceOrientationSheafIso_hom`
  for the linear isomorphism `L = LinearEquiv.piFinsetSdiffSdiff` of
  `E_(K ∖ I)` with `E_(K ∖ J) × E_(J ∖ I)`, whose composite with `s_(K ∖ I)` is the split normal
  coordinate `isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff`;
* `SymplecticGeometry.IsNormalCoordinate.twoStepSliceOrientationSheafIso_hom_eq` and
  `SymplecticGeometry.IsNormalCoordinate.twoStepSliceFstIso_hom`, which unfold the two-step slice
  isomorphism of the split coordinate;
* `pullback_map_sliceOrientationSheafIso_sndSlice_comp`, which replaces its second step by that of
  `s_(J ∖ I) ∘ ψ_JK` on `ψ_JK⁻¹(C_IJ)`, and `pullback_map_sliceOrientationSheafIso_fstSlice_comp`,
  which replaces its first step, read on `C_IK`, by that of `s_(K ∖ J)` on `C_JK`, both from
  `SplitSliceIso.lean`.

As in `SplitSliceIso.lean`, the two models of the common trace `W` of the first slice and `C_JK`
must have the same dimension; this is the hypothesis `hE`, which holds as soon as `C_IK` is not
empty (`finrank_fstSliceModel_eq_of_mem_regLocusSplitOverlap` and
`regLocusSlice_subset_regLocusSplitOverlap`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034,
  Definitions 4.1.1–4.1.3 (the implicit atlas and its slices) and Definition A.6.2 (the
  orientation sheaf).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Set Topology Manifold TopologicalSpace Module
  SymplecticGeometry
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K)

variable (k : Type w) [CommRing k]

/-- **The slice isomorphism of `s_(K ∖ I)` on `C_IK`, in two steps through `C_JK`.** Let
`I ⊆ J ⊆ K`, `C = C_IK` with its charts of `isNormalCoordinate_regLocusSlice`, `h` the split normal
coordinate `L ∘ s_(K ∖ I)` of `C` (`isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff`), for
`L = LinearEquiv.piFinsetSdiffSdiff : E_(K ∖ I) ≃ E_(K ∖ J) × E_(J ∖ I)`, `C₁ ⊇ C₂ ⊇ C` its first
and second slices, `ψ₁ : C → C₂` the inverse of `h.sndSliceHomeomorph`, `i₁, i₂` the inclusions of
`C₁` in `X_K^reg` and of `C₂` in `C₁`, `W` the common trace of `C₁` and `C_JK`, `g₁ : W → C₁`,
`g₂ : W → C_JK` and `j : C → W` as in `SplitSliceIso.lean`, `ψ₂ : C ≃ ψ_JK⁻¹(C_IJ)` the
homeomorphism `regLocusSlicePreimageHomeomorph` and `Λ₁ = k ⊗ o(E_(K ∖ J))`,
`Λ₂ = k ⊗ o(E_(J ∖ I))`. Given that the two models of `W` have the same dimension (`hE`), the
slice isomorphism of `s_(K ∖ I)` on `C` is the composite of

* the precomposition with the inverse of the identification `k ⊗ o(E_(K ∖ I)) ≅ k ⊗ o(E_(K ∖ J) ×
  E_(J ∖ I))` along `L`, then the twist by `baseChangeOrientationModuleCrossEquiv` and the currying
  `sheafComposeIhomTensorIso`, as in `IsNormalCoordinate.twoStepSliceFstIso`;
* inside the twist by `Λ₂`: the compositions of pullbacks `i^* ≅ ψ₁^* i₂^* i₁^*`, the twist by `Λ₁`
  moved past `ψ₁^*` and `i₂^*`, the identification `ψ₁^* i₂^* ≅ j^* g₁^*`, then `j^*` of the twist
  moved past `g₁^*`, of the identifications `g₁^* i₁^* ≅ g₂^* (C_JK → X_K^reg)^*`, of the twist moved
  back before `g₂^*` and of `g₂^*` of the slice isomorphism of `s_(K ∖ J)` on `C_JK`; then the
  identification `j^* g₂^* ≅ ψ₂^* (ψ_JK⁻¹(C_IJ) → C_JK)^*`;
* the twist by `Λ₂` moved back before `ψ₂^*`, `ψ₂^*` of the slice isomorphism of `s_(J ∖ I) ∘ ψ_JK`
  on `ψ_JK⁻¹(C_IJ)` (`isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint`), and the
  comparison of orientation sheaves along `ψ₂`, for the charts of `h` on `C`;
* the equality of the orientation sheaves of `C` for the charts of `h` and of `s_(K ∖ I)`. -/
theorem sliceOrientationSheafIso_regLocusSlice_trans_hom_eq
    (hE : finrank ℝ
        (((α : ↥(J \ I)) → E α) × ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) =
      finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))))) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace K
    let hμ := 𝒜.isNormalCoordinate_regLocusSlice (hIJ.trans hJK)
    let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
    let n₂ := 𝒜.isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint hIJ hJK
    let C₂ := 𝒜.regLocusSlice hJK
    let W := 𝒜.regLocusSplitTrace hIJ hJK
    let f := ContinuousMap.subtypeVal (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K))
    let g₁ := 𝒜.regLocusSplitTraceToFstSlice hIJ hJK
    let g₂ := 𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK
    let j := 𝒜.regLocusSliceToRegLocusSplitTrace hIJ hJK
    let ψ₁ := h.sndSliceHomeomorph.symm.toContinuousMap
    let ψ₂ := (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap
    let i₂ := ContinuousMap.subtypeVal h.sndSlice
    let Λ₁ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))
    let Λ₂ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α))
    let oK := orientationSheaf k (𝒜.regLocus K)
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
    let oC := (TopCat.Sheaf.pullback (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (hIJ.trans hJK))))).obj oK
    let oK₁ := (TopCat.Sheaf.pullback (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj oK
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    letI := n₂.chartedSpace
    have hψ₁ : TopCat.ofHom ψ₁ ≫ TopCat.ofHom i₂ = TopCat.ofHom j ≫ TopCat.ofHom g₁ := by
      dsimp only [ψ₁, i₂, g₁, j]
      rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
        𝒜.regLocusSplitTraceToFstSlice_comp_regLocusSliceToRegLocusSplitTrace hIJ hJK]
    (letI := hμ.chartedSpace; (hμ.sliceOrientationSheafIso k).hom) =
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          ((LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK).orientationModuleEquiv.baseChange ℤ k _
            _).symm.toLinearMap))).app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (hIJ.trans hJK))))).obj oK) ≫
        (sheafComposeMapIso _ (internalHom.mapIso
          (baseChangeOrientationModuleCrossEquiv k ((α : ↥(K \ J)) → E α)
            ((α : ↥(J \ I)) → E α)).toModuleIso.op)).hom.app oC ≫
        (Sheaf.sheafComposeIhomTensorIso Λ₁ Λ₂).hom.app oC ≫
        (sheafCompose _ (ihom Λ₂)).map
          ((sheafCompose _ (ihom Λ₁)).map
              ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                  h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app oK ≫
                (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ₁)).map
                  ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app oK)) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom ψ₁)).inv.app
              ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom i₂)).obj oK₁) ≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ₁)).map
              ((TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom i₂)).inv.app oK₁) ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) hψ₁).hom.app
              ((sheafCompose _ (ihom Λ₁)).obj
                ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                  (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj oK)) ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom j)
              (g := TopCat.ofHom g₁) rfl).inv.app ((sheafCompose _ (ihom Λ₁)).obj oK₁) ≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom j)).map
              ((TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom g₁)).hom.app
                  ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                    (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj oK) ≫
                (sheafCompose _ (ihom Λ₁)).map
                  ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g₁)
                      (g := TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))
                      (h := TopCat.ofHom (ContinuousMap.subtypeVal W) ≫ TopCat.ofHom f)
                      (by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
                        𝒜.subtypeVal_comp_regLocusSplitTraceToFstSlice hIJ hJK])).hom.app oK ≫
                    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g₂)
                      (g := TopCat.ofHom (ContinuousMap.subtypeVal C₂))
                      (h := TopCat.ofHom (ContinuousMap.subtypeVal W) ≫ TopCat.ofHom f)
                      (by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
                        𝒜.subtypeVal_comp_regLocusSplitTraceToRegLocusSlice hIJ hJK])).inv.app
                      oK) ≫
                (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom g₂)).inv.app
                  ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                    (TopCat.ofHom (ContinuousMap.subtypeVal C₂))).obj oK) ≫
                (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g₂)).map
                  ((𝒜.isNormalCoordinate_regLocusSlice hJK).sliceOrientationSheafIso k).hom) ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom j)
              (g := TopCat.ofHom g₂) rfl).hom.app
              (orientationSheaf k (𝒜.regLocusSlice hJK)
                (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))) ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom ψ₂)
              (g := TopCat.ofHom (ContinuousMap.subtypeVal
                (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)))
              (h := TopCat.ofHom j ≫ TopCat.ofHom g₂)
              (by
                rw [𝒜.ofHom_regLocusSlicePreimageHomeomorph_comp_subtypeVal, ← TopCat.ofHom_comp,
                  𝒜.regLocusSplitTraceToRegLocusSlice_comp_regLocusSliceToRegLocusSplitTrace])).inv.app
              (orientationSheaf k (𝒜.regLocusSlice hJK)
                (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)))) ≫
        (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₂) (TopCat.ofHom ψ₂)).inv.app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
            (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)))).obj
            (orientationSheaf k (𝒜.regLocusSlice hJK)
              (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)))) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ₂)).map
          (n₂.sliceOrientationSheafIso k).hom ≫
        (letI := h.chartedSpace;
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)) _ ψ₂
            (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).isLocalHomeomorph).hom) ≫
        eqToHom (orientationSheaf_eq_of_interior_eq k
          (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)) h.chartedSpace hμ.chartedSpace
          (h.interior_eq.trans hμ.interior_eq.symm)) := by
  -- unfold the abbreviations of the statement, so that the lemmas below rewrite it
  dsimp only
  -- the split coordinate is `L ∘ s_(K ∖ I)`, up to unfolding `L`
  have e₀ : letI := 𝒜.regLocusChartedSpace K
      let hμ := 𝒜.isNormalCoordinate_regLocusSlice (hIJ.trans hJK)
      let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
      (letI := hμ.chartedSpace; (hμ.sliceOrientationSheafIso k).hom) =
        (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
            ((LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK).orientationModuleEquiv.baseChange ℤ k _
              _).symm.toLinearMap))).app
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (hIJ.trans hJK))))).obj
              (orientationSheaf k (𝒜.regLocus K)
                (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K)))) ≫
          (h.twoStepSliceOrientationSheafIso k).hom ≫
          eqToHom (orientationSheaf_eq_of_interior_eq k
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)) h.chartedSpace hμ.chartedSpace
            (h.interior_eq.trans hμ.interior_eq.symm)) :=
    letI := 𝒜.regLocusChartedSpace K
    (𝒜.isNormalCoordinate_regLocusSlice (hIJ.trans hJK)
      ).sliceOrientationSheafIso_hom_eq_pre_comp_twoStepSliceOrientationSheafIso_hom k
      (LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK).toContinuousLinearEquiv
  dsimp only at e₀
  have e₁ := 𝒜.pullback_map_sliceOrientationSheafIso_fstSlice_comp hIJ hJK k hE
  have e₂ := letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).chartedSpace
    𝒜.pullback_map_sliceOrientationSheafIso_sndSlice_comp hIJ hJK k hE
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
  dsimp only at e₂
  have e₃ := letI := 𝒜.regLocusChartedSpace K
    (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
      ).twoStepSliceOrientationSheafIso_hom_eq k
  have e₄ := letI := 𝒜.regLocusChartedSpace K
    (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).twoStepSliceFstIso_hom k
  dsimp only at e₁ e₃ e₄
  -- the first step followed by the twist by `Λ₂` moved back past `ψ₁^*`, with the objects of
  -- `twoStepSliceFstIso_hom` written without composites of functors
  have e₅ : letI := 𝒜.regLocusChartedSpace K
      let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
      let ψ₁ := h.sndSliceHomeomorph.symm.toContinuousMap
      let i₂ := ContinuousMap.subtypeVal h.sndSlice
      let Λ₁ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))
      let Λ₂ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α))
      let oK := orientationSheaf k (𝒜.regLocus K)
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
      letI := h.chartedSpace
      letI := h.isNormalCoordinate_fstSlice.chartedSpace
      (h.twoStepSliceFstIso k).hom ≫
        (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₂) (TopCat.ofHom ψ₁)).hom.app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom i₂)).obj
            (orientationSheaf k h.fstSlice
              (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
                (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))))) =
      (sheafComposeMapIso _ (internalHom.mapIso
          (baseChangeOrientationModuleCrossEquiv k ((α : ↥(K \ J)) → E α)
            ((α : ↥(J \ I)) → E α)).toModuleIso.op)).hom.app _ ≫
        (Sheaf.sheafComposeIhomTensorIso Λ₁ Λ₂).hom.app _ ≫
        (sheafCompose _ (ihom Λ₂)).map
          ((sheafCompose _ (ihom Λ₁)).map
              ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                  h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app oK ≫
                (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ₁)).map
                  ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app oK)) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom ψ₁)).inv.app _ ≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ₁)).map
              ((TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom i₂)).inv.app _ ≫
                (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom i₂)).map
                  (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k).hom)) := by
    dsimp only
    rw [e₄]
    erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    rfl
  dsimp only at e₅
  -- the comparison inside the twist by `Λ₂`: the first step read on `C_IK`, then the second
  have e₆ :
      letI := 𝒜.regLocusChartedSpace J
      letI := 𝒜.regLocusChartedSpace K
      let hμ := 𝒜.isNormalCoordinate_regLocusSlice (hIJ.trans hJK)
      let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
      let n₂ := 𝒜.isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint hIJ hJK
      let C₂ := 𝒜.regLocusSlice hJK
      let W := 𝒜.regLocusSplitTrace hIJ hJK
      let f := ContinuousMap.subtypeVal (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K))
      let g₁ := 𝒜.regLocusSplitTraceToFstSlice hIJ hJK
      let g₂ := 𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK
      let j := 𝒜.regLocusSliceToRegLocusSplitTrace hIJ hJK
      let ψ₁ := h.sndSliceHomeomorph.symm.toContinuousMap
      let ψ₂ := (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap
      let i₂ := ContinuousMap.subtypeVal h.sndSlice
      let Λ₁ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))
      let Λ₂ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α))
      let oK := orientationSheaf k (𝒜.regLocus K)
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
      let oC := (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (hIJ.trans hJK))))).obj oK
      let oK₁ := (TopCat.Sheaf.pullback (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj oK
      letI := h.isNormalCoordinate_fstSlice.chartedSpace
      letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
      letI := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
      letI := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
      letI := n₂.chartedSpace
      have hψ₁ : TopCat.ofHom ψ₁ ≫ TopCat.ofHom i₂ = TopCat.ofHom j ≫ TopCat.ofHom g₁ := by
        dsimp only [ψ₁, i₂, g₁, j]
        rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
          𝒜.regLocusSplitTraceToFstSlice_comp_regLocusSliceToRegLocusSplitTrace hIJ hJK]
            ((sheafCompose _ (ihom Λ₁)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                    h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app oK ≫
                  (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ₁)).map
                    ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app oK)) ≫
              (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom ψ₁)).inv.app _ ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ₁)).map
                ((TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom i₂)).inv.app _ ≫
                  (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom i₂)).map
                    (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k).hom)) ≫
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom ψ₁)
                (g := TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))
                (h := TopCat.ofHom j ≫ TopCat.ofHom g₁)
                (by
                  dsimp only [ψ₁, g₁, j]
                  rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
                    𝒜.regLocusSplitTraceToFstSlice_comp_regLocusSliceToRegLocusSplitTrace hIJ hJK]
                )).hom.app
                (orientationSheaf k h.fstSlice
                  (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
                    (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))) ≫
              (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom j)
                (g := TopCat.ofHom g₁) rfl).inv.app
                (orientationSheaf k h.fstSlice
                  (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
                    (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom j)).map
                ((orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _ g₁
                    (𝒜.isLocalHomeomorph_regLocusSplitTraceToFstSlice hIJ hJK)).hom ≫
                  eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k
                    (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
                      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))
                    (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
                    (c₁ := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace)
                    (c₂ := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace)
                    hE (𝒜.interior_regLocusSplitTrace_fstSlice_eq_regLocusSlice hIJ hJK)) ≫
                  (orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _ g₂
                    (𝒜.isLocalHomeomorph_regLocusSplitTraceToRegLocusSlice hIJ hJK)).inv) ≫
              (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom j)
                (g := TopCat.ofHom g₂) rfl).hom.app
                (orientationSheaf k (𝒜.regLocusSlice hJK)
                  (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))) ≫
              (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom ψ₂)
                (g := TopCat.ofHom (ContinuousMap.subtypeVal
                  (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)))
                (h := TopCat.ofHom j ≫ TopCat.ofHom g₂)
                (by
                  dsimp only [ψ₁, ψ₂, g₁, g₂, j]
                  rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
                    ← 𝒜.restrictPreimage_comp_regLocusSliceFootprintSplitTraceHomeomorph hIJ hJK,
                    ← 𝒜.subtypeVal_comp_regLocusSliceFootprintSplitTraceHomeomorph hIJ hJK]
                  rfl)).inv.app
                (orientationSheaf k (𝒜.regLocusSlice hJK)
                  (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))))
        =
            ((sheafCompose _ (ihom Λ₁)).map
                ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
                    h.ofHom_sndSliceHomeomorph_symm_comp_subtypeVal).inv.app oK ≫
                  (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ₁)).map
                    ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) rfl).inv.app oK)) ≫
              (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom ψ₁)).inv.app
                ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom i₂)).obj oK₁) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ₁)).map
                ((TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom i₂)).inv.app oK₁) ≫
              (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) hψ₁).hom.app
                ((sheafCompose _ (ihom Λ₁)).obj
                  ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                    (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj oK)) ≫
              (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom j)
                (g := TopCat.ofHom g₁) rfl).inv.app ((sheafCompose _ (ihom Λ₁)).obj oK₁) ≫
              (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom j)).map
                ((TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom g₁)).hom.app
                    ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                      (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj oK) ≫
                  (sheafCompose _ (ihom Λ₁)).map
                    ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g₁)
                        (g := TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))
                        (h := TopCat.ofHom (ContinuousMap.subtypeVal W) ≫ TopCat.ofHom f)
                        (by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
                          𝒜.subtypeVal_comp_regLocusSplitTraceToFstSlice hIJ hJK])).hom.app oK ≫
                      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g₂)
                        (g := TopCat.ofHom (ContinuousMap.subtypeVal C₂))
                        (h := TopCat.ofHom (ContinuousMap.subtypeVal W) ≫ TopCat.ofHom f)
                        (by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
                          𝒜.subtypeVal_comp_regLocusSplitTraceToRegLocusSlice hIJ hJK])).inv.app
                        oK) ≫
                  (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom g₂)).inv.app
                    ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                      (TopCat.ofHom (ContinuousMap.subtypeVal C₂))).obj oK) ≫
                  (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g₂)).map
                    ((𝒜.isNormalCoordinate_regLocusSlice hJK).sliceOrientationSheafIso k).hom) ≫
              (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom j)
                (g := TopCat.ofHom g₂) rfl).hom.app
                (orientationSheaf k (𝒜.regLocusSlice hJK)
                  (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))) ≫
              (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom ψ₂)
                (g := TopCat.ofHom (ContinuousMap.subtypeVal
                  (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)))
                (h := TopCat.ofHom j ≫ TopCat.ofHom g₂)
                (by
                  rw [𝒜.ofHom_regLocusSlicePreimageHomeomorph_comp_subtypeVal, ← TopCat.ofHom_comp,
                    𝒜.regLocusSplitTraceToRegLocusSlice_comp_regLocusSliceToRegLocusSplitTrace])).inv.app
                (orientationSheaf k (𝒜.regLocusSlice hJK)
                  (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))))
        := by
    dsimp only
    simp only [Functor.map_comp, Category.assoc]
    have e₁' := e₁
    simp only [Functor.map_comp, Category.assoc] at e₁'
    rw [reassoc_of% e₁']
  dsimp only at e₆
  rw [e₀, e₃]
  simp only [Category.assoc]
  rw [reassoc_of% e₂, ← e₆, Functor.map_comp_assoc, reassoc_of% e₅]
  erw [Category.assoc, Category.assoc]

end TauCeti.ImplicitAtlasWithBoundary

end
