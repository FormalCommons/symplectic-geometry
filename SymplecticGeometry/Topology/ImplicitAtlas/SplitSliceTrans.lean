/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.Trans
public import SymplecticGeometry.Topology.ImplicitAtlas.SliceFootprint
public import SymplecticGeometry.Topology.ImplicitAtlas.SplitSliceIso

/-!
# The slice isomorphism of `s_(K ∖ I)` on `C_IK` in two steps through `C_JK`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J ⊆ K`. The slice `C_IK` of `X_K^reg` over
`X_I^reg` has the normal coordinate `s_(K ∖ I)` (`isNormalCoordinate_regLocusSlice`), and so a
slice isomorphism `Hom(k ⊗ o(E_(K ∖ I)), i^* o_(X_K^reg)) ≅ o_(C_IK)`. This file writes that
isomorphism in two steps, the first through the slice `C_JK` of `X_K^reg` over `X_J^reg` and the
second through the slice `C_IJ` of `X_J^reg` over `X_I^reg`, along the restriction
`g : C_IK → C_IJ` of the footprint map `ψ_JK`:
`TauCeti.ImplicitAtlasWithBoundary.sliceOrientationSheafIso_regLocusSlice_trans_hom_eq`.

The proof chains lemmas proved before:

* `IsNormalCoordinate.sliceOrientationSheafIso_hom_eq_pre_comp_twoStepSliceOrientationSheafIso_hom`
  for the linear isomorphism `L = LinearEquiv.piFinsetSdiffSdiff` of
  `E_(K ∖ I)` with `E_(K ∖ J) × E_(J ∖ I)`, whose composite with `s_(K ∖ I)` is the split normal
  coordinate `isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff`;
* `SymplecticGeometry.IsNormalCoordinate.twoStepSliceOrientationSheafIso_hom` and
  `SymplecticGeometry.IsNormalCoordinate.twoStepSliceFstIso_hom_comp_pullbackSheafComposeIso_hom`,
  which unfold the two-step slice isomorphism of the split coordinate;
* `pullback_map_sliceOrientationSheafIso_sndSlice_comp`, which replaces its second step by that of
  `s_(J ∖ I) ∘ ψ_JK` on `ψ_JK⁻¹(C_IJ)`, and `pullback_map_sliceOrientationSheafIso_fstSlice_comp`,
  which replaces its first step, read on `C_IK`, by that of `s_(K ∖ J)` on `C_JK`, both from
  `SplitSliceIso.lean`;
* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_comp_eqToHom`, which
  moves the comparison along `C_IK ≃ ψ_JK⁻¹(C_IJ)` from the charts of the split coordinate to those
  of `s_(K ∖ I)`, and
  `pullback_regLocusSliceFootprintRestrict_map_sliceOrientationSheafIso_comp`
  (`SliceFootprint.lean`),
  which replaces the slice isomorphism of `s_(J ∖ I) ∘ ψ_JK` by that of `s_(J ∖ I)` on `C_IJ`.

As in `SplitSliceIso.lean`, the two models of the common trace `W` of the first slice and `C_JK`
must have the same dimension; this is the hypothesis `hE`, which holds as soon as `C_IK` is not
empty (`finrank_fstSliceModel_eq_of_mem_regLocusSplitOverlap` and
`regLocusSlice_subset_regLocusSplitOverlap`).

The first step, read on `C_IK` and moved to `C_JK`, is named
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceSplitFstHom`, which keeps the statement of the
main theorem small enough to check; `regLocusSliceSplitFstHom_def` unfolds it, and
`sheafCompose_map_comp_pullbackCompIsoOfEq_eq_regLocusSliceSplitFstHom` says how it arises from the
first step of the split coordinate.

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

/-- **The first step of the slice isomorphism of `C_IK`, moved to `C_JK`.** Let `I ⊆ J ⊆ K`, `h`
the split normal coordinate `L ∘ s_(K ∖ I)` of `C = C_IK`, with first and second slices `C₁ ⊇ C₂`,
`ψ₁ : C → C₂` the inverse of `h.sndSliceHomeomorph`, `i₁, i₂` the inclusions of `C₁` in
`X_K^reg` and of `C₂` in `C₁`, `W` the common trace of `C₁` and `C_JK`, with `g₁ : W → C₁`,
`g₂ : W → C_JK` and `j : C → W` as in `SplitSliceIso.lean`, `ψ₂ : C ≃ ψ_JK⁻¹(C_IJ)` the
homeomorphism `regLocusSlicePreimageHomeomorph` and `Λ₁ = k ⊗ o(E_(K ∖ J))`. This is the
morphism of sheaves on `C`

`Hom(Λ₁, i^* o_(X_K^reg)) ⟶ ψ₂^* (ψ_JK⁻¹(C_IJ) → C_JK)^* o_(C_JK)`

made of the compositions of pullbacks `i^* ≅ ψ₁^* i₂^* i₁^*`, the twist by `Λ₁` moved past `ψ₁^*`
and `i₂^*`, the identification `ψ₁^* i₂^* ≅ j^* g₁^*`, then `j^*` of the twist moved past `g₁^*`, of
the identifications `g₁^* i₁^* ≅ g₂^* (C_JK → X_K^reg)^*`, of the twist moved back before `g₂^*` and
of `g₂^*` of the slice isomorphism of `s_(K ∖ J)` on `C_JK`, and last the identification
`j^* g₂^* ≅ ψ₂^* (ψ_JK⁻¹(C_IJ) → C_JK)^*`. By
`sheafCompose_map_comp_pullbackCompIsoOfEq_eq_regLocusSliceSplitFstHom`, it takes the place of the
first step of the two-step slice isomorphism of `h` in
`sliceOrientationSheafIso_regLocusSlice_trans_hom_eq`. -/
noncomputable def regLocusSliceSplitFstHom :
    letI := 𝒜.regLocusChartedSpace K
    let Λ₁ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))
    let oK := orientationSheaf k (𝒜.regLocus K)
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    (sheafCompose _ (ihom Λ₁)).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (hIJ.trans hJK))))).obj oK) ⟶
      (TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap)).obj
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)))).obj
          (orientationSheaf k (𝒜.regLocusSlice hJK)
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)))) :=
  letI := 𝒜.regLocusChartedSpace K
  let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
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
  let oK := orientationSheaf k (𝒜.regLocus K)
    (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
  let oK₁ := (TopCat.Sheaf.pullback (ModuleCat.{w} k)
    (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj oK
  letI := h.isNormalCoordinate_fstSlice.chartedSpace
  letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
  letI := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
  letI := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
  have hψ₁ : TopCat.ofHom ψ₁ ≫ TopCat.ofHom i₂ = TopCat.ofHom j ≫ TopCat.ofHom g₁ := by
    dsimp only [ψ₁, i₂, g₁, j]
    rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
      𝒜.regLocusSplitTraceToFstSlice_comp_regLocusSliceToRegLocusSplitTrace hIJ hJK]
  (sheafCompose _ (ihom Λ₁)).map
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
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)))

theorem regLocusSliceSplitFstHom_def :
    letI := 𝒜.regLocusChartedSpace K
    let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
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
    let oK := orientationSheaf k (𝒜.regLocus K)
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
    let oK₁ := (TopCat.Sheaf.pullback (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj oK
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    have hψ₁ : TopCat.ofHom ψ₁ ≫ TopCat.ofHom i₂ = TopCat.ofHom j ≫ TopCat.ofHom g₁ := by
      dsimp only [ψ₁, i₂, g₁, j]
      rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
        𝒜.regLocusSplitTraceToFstSlice_comp_regLocusSliceToRegLocusSplitTrace hIJ hJK]
    𝒜.regLocusSliceSplitFstHom hIJ hJK k =
      (sheafCompose _ (ihom Λ₁)).map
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
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))) :=
  (rfl)

/-- **The first step of the split coordinate, compared along `C_JK`, is
`regLocusSliceSplitFstHom`.** With the notation of `regLocusSliceSplitFstHom`, and given that the
two models of `W` have the same dimension (`hE`), the following composite equals
`regLocusSliceSplitFstHom`: the first step of the two-step slice isomorphism of `h` with its
twist by `k ⊗ o(E_(J ∖ I))` taken off (the compositions of pullbacks, the twist by `Λ₁` moved past
`ψ₁^*` and `i₂^*`, and `ψ₁^* i₂^*` of the slice isomorphism of the first slice), then the
identification `ψ₁^* i₂^* ≅ j^* g₁^*`, `j^*` of the comparison of orientation sheaves along `g₁`,
of the equality of the two orientation sheaves of `W` and of the inverse of the comparison along
`g₂`, and last the identification `j^* g₂^* ≅ ψ₂^* (ψ_JK⁻¹(C_IJ) → C_JK)^*`. This is
`pullback_map_sliceOrientationSheafIso_fstSlice_comp` in the form that the proof of
`sliceOrientationSheafIso_regLocusSlice_trans_hom_eq` uses. -/
theorem sheafCompose_map_comp_pullbackCompIsoOfEq_eq_regLocusSliceSplitFstHom
    (hE : finrank ℝ
        (((α : ↥(J \ I)) → E α) × ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) =
      finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))))) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace K
    let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
    let n₂ := 𝒜.isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint hIJ hJK
    let g₁ := 𝒜.regLocusSplitTraceToFstSlice hIJ hJK
    let g₂ := 𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK
    let j := 𝒜.regLocusSliceToRegLocusSplitTrace hIJ hJK
    let ψ₁ := h.sndSliceHomeomorph.symm.toContinuousMap
    let ψ₂ := (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap
    let i₂ := ContinuousMap.subtypeVal h.sndSlice
    let Λ₁ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))
    let oK := orientationSheaf k (𝒜.regLocus K)
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    letI := n₂.chartedSpace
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
          rw [𝒜.ofHom_regLocusSlicePreimageHomeomorph_comp_subtypeVal, ← TopCat.ofHom_comp,
            𝒜.regLocusSplitTraceToRegLocusSlice_comp_regLocusSliceToRegLocusSplitTrace])).inv.app
        (orientationSheaf k (𝒜.regLocusSlice hJK)
          (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)))) =
      𝒜.regLocusSliceSplitFstHom hIJ hJK k := by
  have e₁ := 𝒜.pullback_map_sliceOrientationSheafIso_fstSlice_comp hIJ hJK k hE
  dsimp only at e₁
  dsimp only
  unfold regLocusSliceSplitFstHom
  dsimp only
  simp only [Functor.map_comp, Category.assoc]
  simp only [Functor.map_comp, Category.assoc] at e₁
  rw [reassoc_of% e₁]
  -- `rfl`: the two sides differ only in objects `(F ⋙ G).obj X` against `G.obj (F.obj X)`
  rfl

/-- The slice isomorphism of `s_(K ∖ I)` on `C_IK`, up to the second step on `ψ_JK⁻¹(C_IJ)`:
`sliceOrientationSheafIso_regLocusSlice_trans_hom_eq` with its last steps the slice isomorphism of
`s_(J ∖ I) ∘ ψ_JK` pulled back along `ψ₂`, the comparison along `ψ₂` for the charts of the split
coordinate on `C_IK`, and the change to the charts of `s_(K ∖ I)`. -/
private theorem sliceOrientationSheafIso_regLocusSlice_trans_hom_eq_aux
    (hE : finrank ℝ
        (((α : ↥(J \ I)) → E α) × ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) =
      finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))))) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace K
    let hμ := 𝒜.isNormalCoordinate_regLocusSlice (hIJ.trans hJK)
    let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
    let n₂ := 𝒜.isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint hIJ hJK
    let ψ₂ := (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap
    let Λ₁ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))
    let Λ₂ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α))
    let oK := orientationSheaf k (𝒜.regLocus K)
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
    let oC := (TopCat.Sheaf.pullback (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (hIJ.trans hJK))))).obj oK
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    letI := n₂.chartedSpace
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
        (sheafCompose _ (ihom Λ₂)).map (𝒜.regLocusSliceSplitFstHom hIJ hJK k) ≫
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
  -- the charted-space instances are given as terms, as in the statement, so that the rewrites
  -- below match
  have e₂ := letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).chartedSpace
    𝒜.pullback_map_sliceOrientationSheafIso_sndSlice_comp hIJ hJK k hE
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
  dsimp only at e₂
  have e₃ := letI := 𝒜.regLocusChartedSpace K
    (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
      ).twoStepSliceOrientationSheafIso_hom k
  have e₅ := letI := 𝒜.regLocusChartedSpace K
    (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
      ).twoStepSliceFstIso_hom_comp_pullbackSheafComposeIso_hom k
  have e₆ := 𝒜.sheafCompose_map_comp_pullbackCompIsoOfEq_eq_regLocusSliceSplitFstHom hIJ hJK k hE
  dsimp only at e₃ e₅ e₆
  rw [e₀, e₃]
  simp only [Category.assoc]
  rw [reassoc_of% e₂, ← e₆, Functor.map_comp_assoc, reassoc_of% e₅]
  -- `erw`: the target of the twist by `baseChangeOrientationModuleCrossEquiv` is the twist by
  -- `ModuleCat.of` of a tensor product, the source of `sheafComposeIhomTensorIso` the twist by the
  -- monoidal tensor product; they agree only by unfolding
  erw [Category.assoc, Category.assoc]

/-- **The slice isomorphism of `s_(K ∖ I)` on `C_IK`, in two steps through `C_JK`.** Let
`I ⊆ J ⊆ K`, `C = C_IK` with its charts of `isNormalCoordinate_regLocusSlice`, `h` the split normal
coordinate `L ∘ s_(K ∖ I)` of `C` (`isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff`), for
`L = LinearEquiv.piFinsetSdiffSdiff : E_(K ∖ I) ≃ E_(K ∖ J) × E_(J ∖ I)`, `ψ₂ : C ≃ ψ_JK⁻¹(C_IJ)`
the homeomorphism `regLocusSlicePreimageHomeomorph`, `ι : C → C_JK` the inclusion,
`g : C → C_IJ` the restriction `regLocusSliceFootprintRestrict` of the footprint map `ψ_JK`, and
`Λ₁ = k ⊗ o(E_(K ∖ J))`, `Λ₂ = k ⊗ o(E_(J ∖ I))`. Given that the two models of the common trace of
the first slice of `h` and `C_JK` have the same dimension (`hE`), the slice isomorphism of
`s_(K ∖ I)` on `C` is the composite of

* the precomposition with the inverse of the identification `k ⊗ o(E_(K ∖ I)) ≅ k ⊗ o(E_(K ∖ J) ×
  E_(J ∖ I))` along `L`, then the twist by `baseChangeOrientationModuleCrossEquiv` and the currying
  `sheafComposeIhomTensorIso`, as in `IsNormalCoordinate.twoStepSliceFstIso`;
* inside the twist by `Λ₂`, the first step through `C_JK`, `regLocusSliceSplitFstHom`, followed by
  the identification `ψ₂^* (ψ_JK⁻¹(C_IJ) → C_JK)^* ≅ ι^*`, `ι^*` of the inverse of the comparison of
  orientation sheaves along `ψ_JK`, and the identification `ι^* ψ_JK^* ≅ g^* (C_IJ → X_J^reg)^*`;
* the twist by `Λ₂` moved back before `g^*`, `g^*` of the slice isomorphism of `s_(J ∖ I)` on
  `C_IJ`, and the comparison of orientation sheaves along `g`. -/
theorem sliceOrientationSheafIso_regLocusSlice_trans_hom_eq
    (hE : finrank ℝ
        (((α : ↥(J \ I)) → E α) × ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) =
      finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))))) :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace K
    let hμ := 𝒜.isNormalCoordinate_regLocusSlice (hIJ.trans hJK)
    let ψ₂ := (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap
    let ι := ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)
    let g := 𝒜.regLocusSliceFootprintRestrict hIJ hJK
    let Λ₁ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))
    let Λ₂ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α))
    let oK := orientationSheaf k (𝒜.regLocus K)
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
    let oJ := orientationSheaf k (𝒜.regLocus J)
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
    let oC := (TopCat.Sheaf.pullback (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (hIJ.trans hJK))))).obj oK
    letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    letI := hμ.chartedSpace
    (hμ.sliceOrientationSheafIso k).hom =
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          ((LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK).orientationModuleEquiv.baseChange ℤ k _
            _).symm.toLinearMap))).app oC ≫
        (sheafComposeMapIso _ (internalHom.mapIso
          (baseChangeOrientationModuleCrossEquiv k ((α : ↥(K \ J)) → E α)
            ((α : ↥(J \ I)) → E α)).toModuleIso.op)).hom.app oC ≫
        (Sheaf.sheafComposeIhomTensorIso Λ₁ Λ₂).hom.app oC ≫
        (sheafCompose _ (ihom Λ₂)).map
          (𝒜.regLocusSliceSplitFstHom hIJ hJK k ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom ψ₂)
              (g := TopCat.ofHom (ContinuousMap.subtypeVal
                (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)))
              (h := TopCat.ofHom ι)
              (𝒜.ofHom_regLocusSlicePreimageHomeomorph_comp_subtypeVal hIJ hJK)).hom.app
              (orientationSheaf k (𝒜.regLocusSlice hJK)
                (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))) ≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ι)).map
              (orientationSheafPullbackIsoOfIsLocalHomeomorph k
                (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
                (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
                (𝒜.regLocusSliceFootprint hJK)
                (𝒜.isLocalHomeomorph_regLocusSliceFootprint hJK)).inv ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom ι)
              (g := TopCat.ofHom (𝒜.regLocusSliceFootprint hJK)) rfl).hom.app oJ ≫
            (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g)
              (g := TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ)))
              (h := TopCat.ofHom ι ≫ TopCat.ofHom (𝒜.regLocusSliceFootprint hJK))
              (𝒜.ofHom_regLocusSliceFootprintRestrict_comp_subtypeVal hIJ hJK)).inv.app oJ) ≫
        (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₂) (TopCat.ofHom g)).inv.app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hIJ)))).obj oJ) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g)).map
          ((𝒜.isNormalCoordinate_regLocusSlice hIJ).sliceOrientationSheafIso k).hom ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
          (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)) g
          (𝒜.isLocalHomeomorph_regLocusSliceFootprintRestrict hIJ hJK)).hom := by
  dsimp only
  have aux := 𝒜.sliceOrientationSheafIso_regLocusSlice_trans_hom_eq_aux hIJ hJK k hE
  -- the comparison along `ψ₂` for the charts of the split coordinate on `C_IK`, followed by the
  -- change of charts, is the comparison for the charts of `s_(K ∖ I)`
  have eO := letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace K
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint hIJ hJK).chartedSpace
    orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_comp_eqToHom k
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (c₁ := (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).chartedSpace)
      (c₂ := (𝒜.isNormalCoordinate_regLocusSlice (hIJ.trans hJK)).chartedSpace)
      ((𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).interior_eq.trans
        (𝒜.isNormalCoordinate_regLocusSlice (hIJ.trans hJK)).interior_eq.symm)
      (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap
      (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).isLocalHomeomorph
  have eF := 𝒜.pullback_regLocusSliceFootprintRestrict_map_sliceOrientationSheafIso_comp k hIJ hJK
  dsimp only at aux eO eF
  rw [aux, eO, eF]
  simp only [Iso.inv_hom_id_app_assoc]
  -- `congr 1` three times: the target of the twist by `baseChangeOrientationModuleCrossEquiv` and
  -- the source of `sheafComposeIhomTensorIso` agree only by unfolding (see the end of the proof of
  -- `sliceOrientationSheafIso_regLocusSlice_trans_hom_eq_aux`), so no rewrite applies before
  -- these first three morphisms are taken off
  congr 1; congr 1; congr 1
  -- what is left is `X⁻¹ ≫ X = 𝟙` inside the twist by `Λ₂`, for the identification `X` of the
  -- pullbacks in `pullback_regLocusSliceFootprintRestrict_map_sliceOrientationSheafIso_comp`
  rw [← Functor.map_comp_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app_assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id]
  -- `erw`: the identity is that of a pullback of sheaves, taken in the category of sheaves that
  -- `ι^*` acts on
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app, Category.comp_id]

end TauCeti.ImplicitAtlasWithBoundary

end
