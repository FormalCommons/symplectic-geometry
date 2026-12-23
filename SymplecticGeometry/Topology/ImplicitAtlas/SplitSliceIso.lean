/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.LocalHomeomorph
public import SymplecticGeometry.Topology.ImplicitAtlas.SplitTrace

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
in `SplitCoordinate.lean`), the two slices have the same trace `W`
(`TauCeti.ImplicitAtlasWithBoundary.regLocusSplitTrace`, in `SplitTrace.lean`). This file
compares the two slice isomorphisms there:
`TauCeti.ImplicitAtlasWithBoundary.pullback_map_sliceOrientationSheafIso_fstSlice_comp_eqToHom`
applies the general comparison of `Slice/LocalHomeomorph.lean`,
`IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_eqToHom_of_preimage_eq_preimage`,
to the inclusion `U → X_K^reg`, the two normal coordinates of `s_(K ∖ J)` on `W`
(`isNormalCoordinate_fstSlice_regLocusSplitTrace` and
`isNormalCoordinate_regLocusSlice_regLocusSplitTrace`) and the maps `regLocusSplitTraceToFstSlice`
and `regLocusSplitTraceToRegLocusSlice` from `W` to the two slices. The first slice carries here
the charts of `isNormalCoordinate_kuranishiSdiff_fstSlice`, those in which `s_(K ∖ J)` is a normal
coordinate, and not those of `IsNormalCoordinate.isNormalCoordinate_fstSlice` that
`regLocusSplitTraceToFstSlice_mem_interior_iff` uses.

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
normal coordinate of `C_IK`, charted by `isNormalCoordinate_kuranishiSdiff_fstSlice`, and
`C₂ = C_JK`. Their traces on `U` agree, as the common trace `W = regLocusSplitTrace hIJ hJK`, and
`s_(K ∖ J) ∘ f` is a normal coordinate of `W` for the models of both slices
(`isNormalCoordinate_fstSlice_regLocusSplitTrace` and
`isNormalCoordinate_regLocusSlice_regLocusSplitTrace`); given that these models have the same
dimension (`hE`, which holds where the two slices meet, by
`finrank_fstSliceModel_eq_of_mem_regLocusSplitOverlap`), these two charted structures give the
same orientation sheaf of `W`. Write `i₁, i₂, i_W` for the inclusions of `C₁, C₂, W`,
`g₁ : W → C₁` and `g₂ : W → C₂` for the maps `regLocusSplitTraceToFstSlice` and
`regLocusSplitTraceToRegLocusSlice`, and `Hom(Λ, -)` for the twist by `Λ = k ⊗ o(E_(K ∖ J))`. Two
morphisms `g₁^* Hom(Λ, i₁^* (orientationSheaf k X_K^reg)) ⟶ orientationSheaf k W` agree:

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
    let W := 𝒜.regLocusSplitTrace hIJ hJK
    let f := ContinuousMap.subtypeVal (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K))
    let g₁ := 𝒜.regLocusSplitTraceToFstSlice hIJ hJK
    let g₂ := 𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK
    let h₁ := 𝒜.isNormalCoordinate_kuranishiSdiff_fstSlice hIJ hJK
    let h₂ := 𝒜.isNormalCoordinate_regLocusSlice hJK
    letI := h₁.chartedSpace
    letI := h₂.chartedSpace
    letI := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g₁)).map
        (h₁.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _ g₁
        (𝒜.isLocalHomeomorph_regLocusSplitTraceToFstSlice hIJ hJK)).hom ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k
        (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
          (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))
        (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J))
        (c₁ := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace)
        (c₂ := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace) hE
        (𝒜.interior_regLocusSplitTrace_fstSlice_eq_regLocusSlice hIJ hJK)) =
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
            (h := TopCat.ofHom (ContinuousMap.subtypeVal W) ≫ TopCat.ofHom f)
            (by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
              𝒜.subtypeVal_comp_regLocusSplitTraceToFstSlice hIJ hJK])).hom.app
            (orientationSheaf k (𝒜.regLocus K)
              (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))) ≫
          (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g₂)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal C₂))
            (h := TopCat.ofHom (ContinuousMap.subtypeVal W) ≫ TopCat.ofHom f)
            (by rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
              𝒜.subtypeVal_comp_regLocusSplitTraceToRegLocusSlice hIJ hJK])).inv.app
            (orientationSheaf k (𝒜.regLocus K)
              (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K)))) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))))
        (TopCat.ofHom g₂)).inv.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal C₂))).obj
          (orientationSheaf k (𝒜.regLocus K)
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K)))) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g₂)).map
        (h₂.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _ g₂
        (𝒜.isLocalHomeomorph_regLocusSplitTraceToRegLocusSlice hIJ hJK)).hom := by
  let := 𝒜.regLocusChartedSpace K
  exact (𝒜.isNormalCoordinate_kuranishiSdiff_fstSlice hIJ hJK
    ).pullback_map_sliceOrientationSheafIso_comp_eqToHom_of_preimage_eq_preimage k
    (𝒜.isNormalCoordinate_regLocusSlice hJK) hE
    (𝒜.regLocusSplitDomain hIJ hJK).isOpenEmbedding'.isLocalHomeomorph
    (𝒜.regLocusSplitTrace_eq_preimage_fstSlice hIJ hJK) (𝒜.regLocusSplitTrace_def hIJ hJK)
    (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK)
    (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK)
    (𝒜.isLocalHomeomorph_regLocusSplitTraceToFstSlice hIJ hJK)
    (𝒜.subtypeVal_comp_regLocusSplitTraceToFstSlice hIJ hJK)
    (𝒜.isLocalHomeomorph_regLocusSplitTraceToRegLocusSlice hIJ hJK)
    (𝒜.subtypeVal_comp_regLocusSplitTraceToRegLocusSlice hIJ hJK)

end TauCeti.ImplicitAtlasWithBoundary

end
