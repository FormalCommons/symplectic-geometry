/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.SliceNormalOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.SplitSliceTrans
import SymplecticGeometry.Topology.Sheaves.SheafCondition.Sites

/-!
# The composition law of the slice comparison on `C_IK`, for `I ⊆ J ⊆ K`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J ⊆ K`. For `I ⊆ J`, the slice comparison
`Φ^C_IJ = regLocusSliceNormalOrientationIso`, of type
`Hom(k ⊗ o(E_(J∖I)), i^* o_(X_J^reg)) ≅ ψ_IJ^* o_(X_I^reg)`,
is a sheaf isomorphism on the slice `C_IJ` of `X_J^reg` over `X_I^reg`
(`SliceNormalOrientation.lean`). This file proves that the comparisons compose: on `C_IK`,
`Φ^C_IK` is the comparison `Φ^C_JK` restricted along the inclusion `ι : C_IK → C_JK`, inside the
twist by `k ⊗ o(E_(J∖I))`, followed by the pullback of `Φ^C_IJ` along the restriction
`g : C_IK → C_IJ` of the footprint map `ψ_JK`, after the splitting
`k ⊗ o(E_(K∖I)) ≅ (k ⊗ o(E_(K∖J))) ⊗ (k ⊗ o(E_(J∖I)))` and the currying of the internal hom:
`TauCeti.ImplicitAtlasWithBoundary.regLocusSliceNormalOrientationIso_trans_hom_eq`.

The proof combines the slice isomorphism of `s_(K∖I)` in two steps through `C_JK`,
`sliceOrientationSheafIso_regLocusSlice_trans_hom_eq` (`SplitSliceTrans.lean`), with the reading
of its first step as the restriction of the slice isomorphism of `C_JK`,
`regLocusSliceSplitFstHom_comp_pullbackCompIsoOfEq_hom_app`, and with
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp` for the cocycle
`ψ_IJ ∘ g = ψ_IK` of the footprint maps
(`regLocusSliceFootprint_comp_regLocusSliceFootprintRestrict`).

The two-step theorem of `SplitSliceTrans.lean` assumes that the two models of the common trace of
the first slice of the split coordinate and `C_JK` have the same dimension. This holds as soon as
`C_IK` has a point (`finrank_fstSliceModel_eq_of_mem_regLocusSplitOverlap`), and on an empty
`C_IK` any two morphisms of sheaves agree (`TopCat.Sheaf.hom_ext_of_isEmpty`), so the composition
law needs no such hypothesis.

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
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
  {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K)

variable (k : Type w) [CommRing k]

/-- **The composition law of the slice comparison on `C_IK`.** Let `I ⊆ J ⊆ K`, `C = C_IK`,
`ι : C → C_JK` the inclusion, `g : C → C_IJ` the restriction `regLocusSliceFootprintRestrict` of
the footprint map `ψ_JK`, `Λ₁ = k ⊗ o(E_(K ∖ J))` and `Λ₂ = k ⊗ o(E_(J ∖ I))`. The forward map of
the slice comparison `Φ^C_IK` on `C` is the composite of

* the precomposition with the inverse of the identification `k ⊗ o(E_(K ∖ I)) ≅ k ⊗ o(E_(K ∖ J) ×
  E_(J ∖ I))` along `LinearEquiv.piFinsetSdiffSdiff`, then the twist by
  `baseChangeOrientationModuleCrossEquiv` and the currying `sheafComposeIhomTensorIso`;
* inside the twist by `Λ₂`: the identification `i^* ≅ ι^* (C_JK → X_K^reg)^*` of pullbacks of
  `o_(X_K^reg)` inside the twist by `Λ₁`, the twist by `Λ₁` moved past `ι^*`, `ι^*` of the slice
  comparison `Φ^C_JK`, and the identification `ι^* ψ_JK^* ≅ g^* (C_IJ → X_J^reg)^*`;
* the twist by `Λ₂` moved past `g^*`, `g^*` of the slice comparison `Φ^C_IJ`, and the
  identification `g^* ψ_IJ^* ≅ ψ_IK^*` of pullbacks of `o_(X_I^reg)` given by the cocycle
  `ψ_IJ ∘ g = ψ_IK`. -/
theorem regLocusSliceNormalOrientationIso_trans_hom_eq :
    letI := 𝒜.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace K
    let ι := ContinuousMap.inclusion (𝒜.regLocusSlice_subset_regLocusSlice hIJ hJK)
    let g := 𝒜.regLocusSliceFootprintRestrict hIJ hJK
    let Λ₁ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))
    let Λ₂ := ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α))
    let oK := orientationSheaf k (𝒜.regLocus K)
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
    let oJ := orientationSheaf k (𝒜.regLocus J)
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
    let oI := orientationSheaf k (𝒜.regLocus I)
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
    let oC := (TopCat.Sheaf.pullback (ModuleCat.{w} k)
      (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (hIJ.trans hJK))))).obj oK
    (𝒜.regLocusSliceNormalOrientationIso k (hIJ.trans hJK)).hom =
      (sheafCompose_map _ (MonoidalClosed.pre (ModuleCat.ofHom
          ((LinearEquiv.piFinsetSdiffSdiff ℝ E hIJ hJK).orientationModuleEquiv.baseChange ℤ k _
            _).symm.toLinearMap))).app oC ≫
        (sheafComposeMapIso _ (internalHom.mapIso
          (baseChangeOrientationModuleCrossEquiv k ((α : ↥(K \ J)) → E α)
            ((α : ↥(J \ I)) → E α)).toModuleIso.op)).hom.app oC ≫
        (Sheaf.sheafComposeIhomTensorIso Λ₁ Λ₂).hom.app oC ≫
        (sheafCompose _ (ihom Λ₂)).map
          ((sheafCompose _ (ihom Λ₁)).map
              ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom ι)
                (g := TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hJK)))
                (h := TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice (hIJ.trans hJK))))
                rfl).inv.app oK) ≫
            (TopCat.Sheaf.pullbackSheafComposeIso (ihom Λ₁) (TopCat.ofHom ι)).inv.app
              ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
                (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regLocusSlice hJK)))).obj oK) ≫
            (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ι)).map
              (𝒜.regLocusSliceNormalOrientationIso k hJK).hom ≫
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
          (𝒜.regLocusSliceNormalOrientationIso k hIJ).hom ≫
        (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g)
          (g := TopCat.ofHom (𝒜.regLocusSliceFootprint hIJ))
          (h := TopCat.ofHom (𝒜.regLocusSliceFootprint (hIJ.trans hJK)))
          (𝒜.ofHom_regLocusSliceFootprintRestrict_comp hIJ hJK)).hom.app oI := by
  -- on an empty `C_IK` there is nothing to prove; at a point of `C_IK`, the two models of the
  -- common trace of the first slice and `C_JK` have the same dimension
  rcases (𝒜.regLocusSlice (hIJ.trans hJK)).eq_empty_or_nonempty with hC | ⟨x, hx⟩
  · have : IsEmpty (𝒜.regLocusSlice (hIJ.trans hJK)) := Set.isEmpty_coe_sort.2 hC
    exact TopCat.Sheaf.hom_ext_of_isEmpty _ _
  have hE := 𝒜.finrank_fstSliceModel_eq_of_mem_regLocusSplitOverlap hIJ hJK
    (𝒜.regLocusSlice_subset_regLocusSplitOverlap hIJ hJK hx)
  dsimp only
  have eS := 𝒜.sliceOrientationSheafIso_regLocusSlice_trans_hom_eq hIJ hJK k hE
  have eF := 𝒜.regLocusSliceSplitFstHom_comp_pullbackCompIsoOfEq_hom_app hIJ hJK k
  dsimp only at eS eF
  -- the comparisons along `g` and `ψ_IK`, against the pullback along `g` of that along `ψ_IJ`:
  -- `orientationSheafPullbackIsoOfIsLocalHomeomorph_comp`, once `ψ_IK` is written as `ψ_IJ ∘ g`
  have eT : letI := 𝒜.regLocusChartedSpace I
      letI := 𝒜.regLocusChartedSpace J
      letI := 𝒜.regLocusChartedSpace K
      letI := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
      letI := (𝒜.isNormalCoordinate_regLocusSlice (hIJ.trans hJK)).chartedSpace
      ∀ (ψ : C(𝒜.regLocusSlice (hIJ.trans hJK), 𝒜.regLocus I)) (hψ : IsLocalHomeomorph ψ)
        (e : (𝒜.regLocusSliceFootprint hIJ).comp (𝒜.regLocusSliceFootprintRestrict hIJ hJK) = ψ),
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
            (𝒜.regLocusSliceFootprintRestrict hIJ hJK)
            (𝒜.isLocalHomeomorph_regLocusSliceFootprintRestrict hIJ hJK)).hom ≫
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)) ψ hψ).inv =
        (TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK))).map
            (orientationSheafPullbackIsoOfIsLocalHomeomorph k
              (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
              (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
              (𝒜.regLocusSliceFootprint hIJ)
              (𝒜.isLocalHomeomorph_regLocusSliceFootprint hIJ)).inv ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (𝒜.regLocusSliceFootprintRestrict hIJ hJK))
            (g := TopCat.ofHom (𝒜.regLocusSliceFootprint hIJ)) (h := TopCat.ofHom ψ)
            (by rw [← e]; rfl)).hom.app
            (orientationSheaf k (𝒜.regLocus I)
              (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))) := by
    rintro _ _ rfl
    let := 𝒜.regLocusChartedSpace I
    let := 𝒜.regLocusChartedSpace J
    let := 𝒜.regLocusChartedSpace K
    let := (𝒜.isNormalCoordinate_regLocusSlice hIJ).chartedSpace
    let := (𝒜.isNormalCoordinate_regLocusSlice (hIJ.trans hJK)).chartedSpace
    rw [orientationSheafPullbackIsoOfIsLocalHomeomorph_comp k
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)) _ _
      (𝒜.isLocalHomeomorph_regLocusSliceFootprintRestrict hIJ hJK)
      (𝒜.isLocalHomeomorph_regLocusSliceFootprint hIJ)]
    simp
  rw [regLocusSliceNormalOrientationIso_hom, eS, regLocusSliceNormalOrientationIso_hom,
    regLocusSliceNormalOrientationIso_hom]
  -- `refine` with `Category.assoc`, not `simp`: the target of the twist by
  -- `baseChangeOrientationModuleCrossEquiv` and the source of `sheafComposeIhomTensorIso` agree
  -- only by unfolding (see the end of the proof of
  -- `sliceOrientationSheafIso_regLocusSlice_trans_hom_eq_aux`), so the first three morphisms are
  -- taken off one at a time
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  refine (Category.assoc _ _ _).trans (whisker_eq _ ?_)
  simp only [Category.assoc]
  congr 1
  · -- inside the twist by `Λ₂`, the first step is the restriction of the slice isomorphism of
    -- `C_JK`
    congr 1
    rw [reassoc_of% eF, Functor.map_comp_assoc]
  · rw [Functor.map_comp_assoc,
      eT _ _ (𝒜.regLocusSliceFootprint_comp_regLocusSliceFootprintRestrict hIJ hJK)]

end TauCeti.ImplicitAtlasWithBoundary

end
