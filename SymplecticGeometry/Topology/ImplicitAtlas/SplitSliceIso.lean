/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.LocalHomeomorph
public import SymplecticGeometry.Topology.ImplicitAtlas.SplitCoordinate

/-!
# The slice isomorphisms of `s_(K ∖ J)` on the first slice and on `C_JK`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J ⊆ K`. The map `s_(K ∖ J)` on `X_K^reg` is a
normal coordinate of two slices: of the first slice of the split normal coordinate of `C_IK`
(`SymplecticGeometry.IsNormalCoordinate.fstSlice`), for the model `𝓘(ℝ, E_(J ∖ I)).prod` of that
of `X_I^reg` (`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_kuranishiSdiff_fstSlice`),
and of the slice `C_JK` of `X_K^reg` over `X_J^reg`, for the model of `X_J^reg`
(`TauCeti.ImplicitAtlasWithBoundary.isNormalCoordinate_regLocusSlice`). Each has its slice
isomorphism (`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`).

On the common chart domain `U` of the two (`TauCeti.ImplicitAtlasWithBoundary.regLocusSplitDomain`,
in `SplitCoordinate.lean`), the two slices have the same trace `W`. This file compares the two
slice isomorphisms there:
`TauCeti.ImplicitAtlasWithBoundary.pullback_map_sliceOrientationSheafIso_fstSlice_comp_eqToHom`
applies the general comparison of `Slice/LocalHomeomorph.lean`,
`IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_eqToHom_of_preimage_eq_preimage`,
to the inclusion `U → X_K^reg`, the two normal coordinates of `s_(K ∖ J)` restricted to `U`
(`isNormalCoordinate_fstSlice_regLocusSplitDomain` and
`isNormalCoordinate_regLocusSlice_regLocusSplitDomain`) and the equality of traces
`preimage_fstSlice_eq_preimage_regLocusSlice`.

The comparison identifies the two orientation sheaves of `W`, which needs the two slice model
spaces `E_(J ∖ I) × ℝ^(dim X_I^reg)` and `ℝ^(dim X_J^reg)` to have the same dimension. Since
`TauCeti.ImplicitAtlasWithBoundary.regLocusDim` truncates `d + dim E_I` at zero, this is taken as
a hypothesis; it holds as soon as the first slice and `C_JK` meet
(`TauCeti.ImplicitAtlasWithBoundary.finrank_fstSliceModel_eq_of_mem_regLocusSplitOverlap`), by
counting dimensions in a normal slice chart
(`SymplecticGeometry.IsNormalCoordinate.finrank_eq_add`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034,
  Definition 4.1.3 (the slices) and Definition A.6.2 (the orientation sheaf).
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

/-- **The slice isomorphisms of `s_(K ∖ J)` on the first slice and on `C_JK`.** Let
`I ⊆ J ⊆ K`, let `U` be the common chart domain `regLocusSplitDomain hIJ hJK`, charted as an open
subset of `X_K^reg`, with inclusion `f : U → X_K^reg`, and let `C₁` be the first slice of the split
normal coordinate of `C_IK` and `C₂ = C_JK`. Their traces `W = f⁻¹(C₂) = f⁻¹(C₁)` on `U` agree
(`preimage_fstSlice_eq_preimage_regLocusSlice`), and `s_(K ∖ J) ∘ f` is a normal coordinate of
`W` for the models of both slices; given that these models have the same dimension (`hE`, which
holds where the two slices meet, by `finrank_fstSliceModel_eq_of_mem_regLocusSplitOverlap`),
these two charted structures give the same orientation sheaf of `W`. Write `i₁, i₂` for the
inclusions of `C₁, C₂`, `g₁ : W → C₁` and `g₂ : W → C₂` for the restrictions of `f`, and
`Hom(Λ, -)` for the twist by `Λ = k ⊗ o(E_(K ∖ J))`. Two morphisms
`g₁^* Hom(Λ, i₁^* (orientationSheaf k X_K^reg)) ⟶ orientationSheaf k W` agree:

* `g₁^*` of the slice isomorphism of `s_(K ∖ J)` on `C₁`
  (`isNormalCoordinate_kuranishiSdiff_fstSlice`), then the comparison of orientation sheaves
  along `g₁`, then the equality of the two orientation sheaves of `W`;
* the twist moved past `g₁^*`, the twist of the identifications
  `g₁^* i₁^* ≅ (f ∘ i_W)^* ≅ g₂^* i₂^*`, the twist moved back before `g₂^*`, then `g₂^*` of the
  slice isomorphism of `s_(K ∖ J)` on `C₂` (`isNormalCoordinate_regLocusSlice hJK`) and the
  comparison along `g₂`. -/
theorem pullback_map_sliceOrientationSheafIso_fstSlice_comp_eqToHom
    (hE : finrank ℝ
        (((α : ↥(J \ I)) → E α) × ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) =
      finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))))) :
    letI := 𝒜.regLocusChartedSpace K
    let C₁ := (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK).fstSlice
    let C₂ := 𝒜.regLocusSlice hJK
    let f : C(𝒜.regLocusSplitDomain hIJ hJK, 𝒜.regLocus K) :=
      ⟨Subtype.val, continuous_subtypeVal⟩
    let hf : IsLocalHomeomorph f :=
      (𝒜.regLocusSplitDomain hIJ hJK).isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    let hC : f ⁻¹' C₂ = f ⁻¹' C₁ := (𝒜.preimage_fstSlice_eq_preimage_regLocusSlice hIJ hJK).symm
    let g₁ : C(f ⁻¹' C₂, C₁) := (f.restrictPreimage C₁).comp
      (Homeomorph.setCongr hC).toContinuousMap
    let hg₁ : IsLocalHomeomorph g₁ :=
      (hf.restrictPreimage C₁).comp (Homeomorph.setCongr hC).isLocalHomeomorph
    let hg₁f : (ContinuousMap.subtypeVal C₁).comp g₁ = f.comp (ContinuousMap.subtypeVal _) :=
      ContinuousMap.ext fun _ ↦ rfl
    let h₁ := 𝒜.isNormalCoordinate_kuranishiSdiff_fstSlice hIJ hJK
    let h₂ := 𝒜.isNormalCoordinate_regLocusSlice hJK
    let h₁' : IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
        (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
          (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))
        ((fun y : 𝒜.regLocus K ↦ kuranishiSdiff 𝒜.kuranishi J K y) ∘ f) (f ⁻¹' C₂) :=
      hC ▸ 𝒜.isNormalCoordinate_fstSlice_regLocusSplitDomain hIJ hJK
    let h₂' : IsNormalCoordinate (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
        ((fun y : 𝒜.regLocus K ↦ kuranishiSdiff 𝒜.kuranishi J K y) ∘ f) (f ⁻¹' C₂) :=
      𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitDomain hIJ hJK
    letI := h₁.chartedSpace
    letI := h₂.chartedSpace
    letI := h₁'.chartedSpace
    letI := h₂'.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g₁)).map
        (h₁.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _ g₁ hg₁).hom ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k
        (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
          (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
        (c₁ := h₁'.chartedSpace) (c₂ := h₂'.chartedSpace) hE
        (h₁'.interior_eq.trans h₂'.interior_eq.symm)) =
    (TopCat.Sheaf.pullbackSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))))
        (TopCat.ofHom g₁)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C₁))).obj
          (orientationSheaf k (𝒜.regLocus K)
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K)))) ≫
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))))).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g₁)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal C₁))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C₂)) ≫ TopCat.ofHom f)
            (by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp, hg₁f])).hom.app
            (orientationSheaf k (𝒜.regLocus K)
              (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
            (f := TopCat.ofHom (f.restrictPreimage C₂))
            (g := TopCat.ofHom (ContinuousMap.subtypeVal C₂))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal (f ⁻¹' C₂)) ≫ TopCat.ofHom f)
            rfl).inv.app
            (orientationSheaf k (𝒜.regLocus K)
              (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K)))) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))))
        (TopCat.ofHom (f.restrictPreimage C₂))).inv.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C₂))).obj
          (orientationSheaf k (𝒜.regLocus K)
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K)))) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (f.restrictPreimage C₂))).map
        (h₂.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _ (f.restrictPreimage C₂)
        (hf.restrictPreimage C₂)).hom := by
  let := 𝒜.regLocusChartedSpace K
  intro C₁ C₂ f hf hC g₁ hg₁ hg₁f h₁ h₂ h₁' h₂'
  exact h₁.pullback_map_sliceOrientationSheafIso_comp_eqToHom_of_preimage_eq_preimage k h₂ hE hf
    hC h₁' h₂' hg₁ hg₁f

end TauCeti.ImplicitAtlasWithBoundary

end
