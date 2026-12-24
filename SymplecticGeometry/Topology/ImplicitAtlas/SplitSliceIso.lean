/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.LocalHomeomorph
public import SymplecticGeometry.Topology.ImplicitAtlas.SplitTrace
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.InteriorEq

/-!
# The slice isomorphisms of the two steps of the split coordinate and of the slices over `X_J^reg`

Let `𝒜` be an implicit atlas with boundary and `I ⊆ J ⊆ K`. The split normal coordinate of
`C_IK` is taken in two steps, first `s_(K ∖ J)` and then `s_(J ∖ I)`. This file compares the
slice isomorphism of each step with that of the matching slice over `X_J^reg`: the first step
on the common trace `W` of the first slice and `C_JK`, the second step read on `C_IK`.

For the first step, the map `s_(K ∖ J)` on `X_K^reg` is a normal coordinate of two
slices: of the first slice of the split normal coordinate of `C_IK`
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

The second steps are compared in the same way, on `C_IK` itself:
`TauCeti.ImplicitAtlasWithBoundary.pullback_map_sliceOrientationSheafIso_sndSlice_comp` relates
the slice isomorphism of the second component of the split coordinate on the second slice, for
the charts of `IsNormalCoordinate.isNormalCoordinate_fstSlice` on the first slice, to that of
`s_(J ∖ I) ∘ ψ_JK` on `ψ_JK⁻¹(C_IJ) ⊆ C_JK`
(`isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint`), each pulled back to `C_IK`
and followed by the comparison of orientation sheaves along the map from `C_IK`. It reads each on
its preimage in `W` by the lemma of `IsNormalCoordinate`
`pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph'`,
through the homeomorphisms of `C_IK` onto these preimages
(`regLocusSliceSndSliceSplitTraceHomeomorph` and `regLocusSliceFootprintSplitTraceHomeomorph`),
and compares the two readings on `W`, for its two chart structures, by
`IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_of_interior_eq`.

The first step is then also read on `C_IK`, in the form that the first step of
`SymplecticGeometry.IsNormalCoordinate.twoStepSliceFstIso` takes. That uses the charts of
`IsNormalCoordinate.isNormalCoordinate_fstSlice` on the first slice, which are chosen from another
normal coordinate than those of `isNormalCoordinate_kuranishiSdiff_fstSlice`, with a function
that is equal to `s_(K ∖ J)` only by `TauCeti.fst_piFinsetSdiffSdiff_kuranishiSdiff`. So
`TauCeti.ImplicitAtlasWithBoundary.sliceOrientationSheafIso_fstSlice_hom_comp_eqToHom` first
identifies the two slice isomorphisms of the first slice, by the general step
`IsNormalCoordinate.sliceOrientationSheafIso_hom_comp_eqToHom_of_eq`. The inclusion of `C_IK`
into the first slice, through the second slice, is not a local homeomorphism; it factors through
`W` as `g₁ ∘ j` (`regLocusSliceToRegLocusSplitTrace`), and
`TauCeti.ImplicitAtlasWithBoundary.pullback_map_sliceOrientationSheafIso_fstSlice_comp` is the
pullback along `j` of the comparison on `W`, with the comparison along `g₁` changed to the charts
of the first step by `pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom`.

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

/-- **The two chart structures of the first slice give the same slice isomorphism.** For
`I ⊆ J ⊆ K`, write `h` for the split normal coordinate `L ∘ s_(K ∖ I)` of `C_IK`. Its first slice
`C₁ = h.fstSlice` is cut out by two normal coordinates with the same function: the first
component of `h` (`h.isNormalCoordinate_fstSlice`) and `s_(K ∖ J)`
(`isNormalCoordinate_kuranishiSdiff_fstSlice`), which agree by
`fst_piFinsetSdiffSdiff_kuranishiSdiff`. Their charts of `C₁` have the same manifold interior, and
through the equality of the two orientation sheaves of `C₁` that this gives, the slice
isomorphism of the first is that of the second. -/
theorem sliceOrientationSheafIso_fstSlice_hom_comp_eqToHom :
    letI := 𝒜.regLocusChartedSpace K
    let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
    let h₁ := 𝒜.isNormalCoordinate_kuranishiSdiff_fstSlice hIJ hJK
    (letI := h.isNormalCoordinate_fstSlice.chartedSpace;
      (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k).hom) ≫
        eqToHom (orientationSheaf_eq_of_interior_eq k
          (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))
          h.isNormalCoordinate_fstSlice.chartedSpace h₁.chartedSpace
          (h.isNormalCoordinate_fstSlice.interior_eq.trans h₁.interior_eq.symm)) =
      (letI := h₁.chartedSpace; (h₁.sliceOrientationSheafIso k).hom) := by
  let := 𝒜.regLocusChartedSpace K
  exact (𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
    ).isNormalCoordinate_fstSlice.sliceOrientationSheafIso_hom_comp_eqToHom_of_eq k
    (𝒜.isNormalCoordinate_kuranishiSdiff_fstSlice hIJ hJK)
    (funext fun y ↦ fst_piFinsetSdiffSdiff_kuranishiSdiff ℝ 𝒜.kuranishi hIJ hJK (y : T K))

/-- **The first-step slice isomorphisms on the first slice and on `C_JK`, read on `C_IK`.** Let
`I ⊆ J ⊆ K`, write `h` for the split normal coordinate `L ∘ s_(K ∖ I)` of `C = C_IK`, with
`C₁ = h.fstSlice` charted by `h.isNormalCoordinate_fstSlice` and `C₂ = C_JK` charted by
`isNormalCoordinate_regLocusSlice hJK`. Write `ψ₁ : C → h.sndSlice` for the inverse of
`h.sndSliceHomeomorph`, `i₂ : h.sndSlice → C₁` for the inclusion, `W` for the common trace with
its two chart structures, `g₁ : W → C₁` and `g₂ : W → C₂` for the maps
`regLocusSplitTraceToFstSlice` and `regLocusSplitTraceToRegLocusSlice`, `j : C → W` for the
inclusion `regLocusSliceToRegLocusSplitTrace`, so that `i₂ ∘ ψ₁ = g₁ ∘ j`, and `Hom(Λ, -)` for the
twist by `Λ = k ⊗ o(E_(K ∖ J))`. The map `i₂ ∘ ψ₁` is not a local homeomorphism, so the
orientation sheaves are compared through `W`: given that the two model spaces of `W` have the same
dimension (`hE`), two morphisms from `ψ₁^* i₂^* Hom(Λ, (orientationSheaf k X_K^reg)|_C₁)` to
`j^* g₂^* (orientationSheaf k C₂)` agree:

* `ψ₁^* i₂^*` of the slice isomorphism of `h.isNormalCoordinate_fstSlice`, then the
  identification `ψ₁^* i₂^* ≅ j^* g₁^*` and `j^*` of the comparison along `g₁`, of the equality of
  the two orientation sheaves of `W` and of the inverse of the comparison along `g₂`;
* the identification `ψ₁^* i₂^* ≅ j^* g₁^*`, then `j^*` of the right side of
  `pullback_map_sliceOrientationSheafIso_fstSlice_comp_eqToHom` without its last comparison: the
  twist moved past `g₁^*`, the twist of the identifications `g₁^* ≅ (f ∘ i_W)^* ≅ g₂^*` of the
  pullbacks from `X_K^reg`, the twist moved back before `g₂^*`, and `g₂^*` of the slice
  isomorphism of `s_(K ∖ J)` on `C₂`.

The first is the form in which the first step of `IsNormalCoordinate.twoStepSliceFstIso` meets
the chain of `pullback_map_sliceOrientationSheafIso_sndSlice_comp`. -/
theorem pullback_map_sliceOrientationSheafIso_fstSlice_comp
    (hE : finrank ℝ
        (((α : ↥(J \ I)) → E α) × ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) =
      finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J))))) :
    letI := 𝒜.regLocusChartedSpace K
    let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
    let C₂ := 𝒜.regLocusSlice hJK
    let W := 𝒜.regLocusSplitTrace hIJ hJK
    let f := ContinuousMap.subtypeVal (𝒜.regLocusSplitDomain hIJ hJK : Set (𝒜.regLocus K))
    let g₁ := 𝒜.regLocusSplitTraceToFstSlice hIJ hJK
    let g₂ := 𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK
    let j := 𝒜.regLocusSliceToRegLocusSplitTrace hIJ hJK
    let ψ₁ := h.sndSliceHomeomorph.symm.toContinuousMap
    let i₂ := ContinuousMap.subtypeVal h.sndSlice
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    have hψ₁ : TopCat.ofHom ψ₁ ≫ TopCat.ofHom i₂ = TopCat.ofHom j ≫ TopCat.ofHom g₁ := by
      dsimp only [ψ₁, i₂, g₁, j]
      rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
        ← 𝒜.restrictPreimage_comp_regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK,
        ← 𝒜.subtypeVal_comp_regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK]
      rfl
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ₁)).map
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom i₂)).map
          (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k).hom) ≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) hψ₁).hom.app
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
            (𝒜.isLocalHomeomorph_regLocusSplitTraceToRegLocusSlice hIJ hJK)).inv) =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) hψ₁).hom.app
        ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))))).obj
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj
            (orientationSheaf k (𝒜.regLocus K)
              (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K))))) ≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom j)
        (g := TopCat.ofHom g₁) rfl).inv.app _ ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom j)).map
        ((TopCat.Sheaf.pullbackSheafComposeIso
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))))
            (TopCat.ofHom g₁)).hom.app
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))).obj
              (orientationSheaf k (𝒜.regLocus K)
                (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K)))) ≫
          (sheafCompose _
              (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(K \ J)) → E α))))).map
            ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom g₁)
                (g := TopCat.ofHom (ContinuousMap.subtypeVal h.fstSlice))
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
            ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
              (TopCat.ofHom (ContinuousMap.subtypeVal C₂))).obj
              (orientationSheaf k (𝒜.regLocus K)
                (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim K)))) ≫
          (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom g₂)).map
            ((𝒜.isNormalCoordinate_regLocusSlice hJK).sliceOrientationSheafIso k).hom) := by
  -- unfold the abbreviations of the statement, so that the lemmas below rewrite it
  dsimp only
  let := 𝒜.regLocusChartedSpace K
  let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
  let h₁ := 𝒜.isNormalCoordinate_kuranishiSdiff_fstSlice hIJ hJK
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  let := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
  let := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
  let := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
  -- the slice isomorphism of the first slice for its charts as a slice of `h`, written through
  -- that for the charts of `s_(K ∖ J)`
  have e₁ : (h.isNormalCoordinate_fstSlice.sliceOrientationSheafIso k).hom =
      (letI := h₁.chartedSpace; (h₁.sliceOrientationSheafIso k).hom) ≫
        eqToHom (orientationSheaf_eq_of_interior_eq k
          (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))
          h₁.chartedSpace h.isNormalCoordinate_fstSlice.chartedSpace
          (h₁.interior_eq.trans h.isNormalCoordinate_fstSlice.interior_eq.symm)) := by
    rw [← 𝒜.sliceOrientationSheafIso_fstSlice_hom_comp_eqToHom hIJ hJK k]
    simp
  -- the comparison along `g₁` for the two chart structures of the first slice, stated with `@`
  -- since both are instances on the same type
  have e₂ := @pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom k
    _ _ _ _ _ _ _ _ _ _ _ _ _
    (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))) _ _ _ _ _
    (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))
    (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
      (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)))
    h₁.chartedSpace h.isNormalCoordinate_fstSlice.chartedSpace
    (h₁.interior_eq.trans h.isNormalCoordinate_fstSlice.interior_eq.symm)
    (𝒜.regLocusSplitTraceToFstSlice hIJ hJK)
    (𝒜.isLocalHomeomorph_regLocusSplitTraceToFstSlice hIJ hJK)
  have e₃ := 𝒜.pullback_map_sliceOrientationSheafIso_fstSlice_comp_eqToHom hIJ hJK k hE
  -- move `ψ₁^* i₂^*` of the slice isomorphism to `j^* g₁^*`
  rw [← Functor.comp_map, NatTrans.naturality_assoc, NatTrans.naturality_assoc, Functor.comp_map,
    ← Functor.map_comp]
  -- what is left is a comparison under `j^*`: `g₁^*` of the slice isomorphism, read for the charts
  -- of `s_(K ∖ J)`, followed by the comparisons on `W`, is the comparison on `W`
  congr 3
  rw [e₁, Functor.map_comp, Category.assoc, reassoc_of% e₂, reassoc_of% e₃]
  simp

/-- **The second-step slice isomorphisms on the first slice and on `C_JK`, read on `C_IK`.** Let
`I ⊆ J ⊆ K`, write `h` for the split normal coordinate `L ∘ s_(K ∖ I)` of `C = C_IK`, with
`C₁ = h.fstSlice` charted by `h.isNormalCoordinate_fstSlice` and `C₂ = C_JK` charted by
`isNormalCoordinate_regLocusSlice hJK`, and let `C` carry any charts on the model space of
`X_I^reg`. The second steps are the normal coordinate `n₁ = h.isNormalCoordinate_sndSlice` of the
second slice `h.sndSlice ⊆ C₁` and the normal coordinate
`n₂ = isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint` (`s_(J ∖ I) ∘ ψ_JK`) of
`ψ_JK⁻¹(C_IJ) ⊆ C₂`, both for `Λ = k ⊗ o(E_(J ∖ I))`. Write `ψ₁ : C → h.sndSlice` for the inverse
of `h.sndSliceHomeomorph`, `ψ₂ : C → ψ_JK⁻¹(C_IJ)` for `regLocusSlicePreimageHomeomorph`, `W` for
the common trace with its two chart structures, `g₁ : W → C₁` and `g₂ : W → C₂` for the maps
`regLocusSplitTraceToFstSlice` and `regLocusSplitTraceToRegLocusSlice`, and `j : C → W` for the
inclusion `regLocusSliceToRegLocusSplitTrace`. Given that the two model spaces of `W` have the same
dimension (`hE`, which holds where the two slices meet, by
`finrank_fstSliceModel_eq_of_mem_regLocusSplitOverlap`), `ψ₁^*` of the slice isomorphism of `n₁`
followed by the comparison of orientation sheaves along `ψ₁` is the composite of

* the twist moved past `ψ₁^*`, then the twist of the identification `ψ₁^* i₁^* ≅ j^* g₁^*`, of
  `j^*` of the comparison along `g₁`, the equality of the two orientation sheaves of `W` and the
  inverse of the comparison along `g₂`, and of the identification `j^* g₂^* ≅ ψ₂^* i₂^*`, where
  `i₁, i₂` are the inclusions of the two second slices, and the twist moved back before `ψ₂^*`;
* `ψ₂^*` of the slice isomorphism of `n₂`, followed by the comparison along `ψ₂`. -/
theorem pullback_map_sliceOrientationSheafIso_sndSlice_comp
    (hE : finrank ℝ
        (((α : ↥(J \ I)) → E α) × ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) =
      finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim J)))))
    {H'' : Type*} [TopologicalSpace H'']
    (I'' : ModelWithCorners ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) H'')
    [ChartedSpace H'' (𝒜.regLocusSlice (hIJ.trans hJK))] :
    letI := 𝒜.regLocusChartedSpace J
    letI := 𝒜.regLocusChartedSpace K
    let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
    let n₁ := h.isNormalCoordinate_sndSlice
    let n₂ := 𝒜.isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint hIJ hJK
    let g₁ := 𝒜.regLocusSplitTraceToFstSlice hIJ hJK
    let g₂ := 𝒜.regLocusSplitTraceToRegLocusSlice hIJ hJK
    let j := 𝒜.regLocusSliceToRegLocusSplitTrace hIJ hJK
    let ψ₁ := h.sndSliceHomeomorph.symm.toContinuousMap
    let ψ₂ := (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).toContinuousMap
    letI := h.isNormalCoordinate_fstSlice.chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    letI := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
    letI := n₁.chartedSpace
    letI := n₂.chartedSpace
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ₁)).map
        (n₁.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I'' _ ψ₁
        h.sndSliceHomeomorph.symm.isLocalHomeomorph).hom =
    (TopCat.Sheaf.pullbackSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α))))
        (TopCat.ofHom ψ₁)).hom.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))).obj
          (orientationSheaf k h.fstSlice
            (𝓘(ℝ, ((α : ↥(J \ I)) → E α)).prod
              (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I))))) ≫
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α))))).map
        ((TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom ψ₁)
            (g := TopCat.ofHom (ContinuousMap.subtypeVal h.sndSlice))
            (h := TopCat.ofHom j ≫ TopCat.ofHom g₁)
            (by
              dsimp only [ψ₁, ψ₂, g₁, g₂, j]
              rw [← TopCat.ofHom_comp, ← TopCat.ofHom_comp,
                ← 𝒜.restrictPreimage_comp_regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK,
                ← 𝒜.subtypeVal_comp_regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK]
              rfl)).hom.app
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
              (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)))) ≫
      (TopCat.Sheaf.pullbackSheafComposeIso
        (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : ↥(J \ I)) → E α))))
        (TopCat.ofHom ψ₂)).inv.app
        ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal
          (𝒜.regLocusSliceFootprint hJK ⁻¹' 𝒜.regLocusSlice hIJ)))).obj
          (orientationSheaf k (𝒜.regLocusSlice hJK)
            (modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim J)))) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ₂)).map
        (n₂.sliceOrientationSheafIso k).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I'' _ ψ₂
        (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).isLocalHomeomorph).hom := by
  -- unfold the abbreviations of the statement, so that the lemmas below rewrite it
  dsimp only
  let := 𝒜.regLocusChartedSpace J
  let := 𝒜.regLocusChartedSpace K
  let h := 𝒜.isNormalCoordinate_piFinsetSdiffSdiff_kuranishiSdiff hIJ hJK
  let := h.isNormalCoordinate_fstSlice.chartedSpace
  let := (𝒜.isNormalCoordinate_regLocusSlice hJK).chartedSpace
  let := (𝒜.isNormalCoordinate_fstSlice_regLocusSplitTrace hIJ hJK).chartedSpace
  let := (𝒜.isNormalCoordinate_regLocusSlice_regLocusSplitTrace hIJ hJK).chartedSpace
  -- the two second-step normal coordinates pulled back to `W`, in the form `ν ∘ g₁` and `ν ∘ g₂`
  -- that the lemma for a local homeomorphism takes
  have n₁ := 𝒜.isNormalCoordinate_sndSlice_regLocusSplitTrace hIJ hJK
  have n₂ := 𝒜.isNormalCoordinate_regLocusSliceFootprint_regLocusSplitTrace hIJ hJK
  -- read each second-step slice isomorphism on its preimage in `W`, through `C_IK`
  have e₁ := h.isNormalCoordinate_sndSlice
    |>.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph' k
      (𝒜.isLocalHomeomorph_regLocusSplitTraceToFstSlice hIJ hJK) n₁ I''
      (𝒜.regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK).isLocalHomeomorph
      h.sndSliceHomeomorph.symm.isLocalHomeomorph
      (𝒜.restrictPreimage_comp_regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK)
      (𝒜.subtypeVal_comp_regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK)
  have e₂ := (𝒜.isNormalCoordinate_kuranishiSdiff_comp_regLocusSliceFootprint hIJ hJK)
    |>.pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph' k
      (𝒜.isLocalHomeomorph_regLocusSplitTraceToRegLocusSlice hIJ hJK) n₂ I''
      (𝒜.regLocusSliceFootprintSplitTraceHomeomorph hIJ hJK).isLocalHomeomorph
      (𝒜.regLocusSlicePreimageHomeomorph hIJ hJK).isLocalHomeomorph
      (𝒜.restrictPreimage_comp_regLocusSliceFootprintSplitTraceHomeomorph hIJ hJK)
      (𝒜.subtypeVal_comp_regLocusSliceFootprintSplitTraceHomeomorph hIJ hJK)
  -- compare the two on `W`, for its two chart structures
  have e₃ := IsNormalCoordinate.pullback_map_sliceOrientationSheafIso_comp_of_interior_eq k n₁ n₂
    (𝒜.interior_regLocusSplitTrace_fstSlice_eq_regLocusSlice hIJ hJK) hE
    (𝒜.kuranishiSdiff_regLocusSliceFootprint_comp_regLocusSplitTraceToRegLocusSlice hIJ hJK).symm
    (𝒜.preimage_regLocusSplitTraceToRegLocusSlice_eq_preimage_sndSlice hIJ hJK).symm I''
    (𝒜.regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK).isLocalHomeomorph
    (𝒜.regLocusSliceFootprintSplitTraceHomeomorph hIJ hJK).isLocalHomeomorph
    (𝒜.subtypeVal_comp_regLocusSliceSndSliceSplitTraceHomeomorph hIJ hJK)
    (𝒜.subtypeVal_comp_regLocusSliceFootprintSplitTraceHomeomorph hIJ hJK)
  rw [e₁, e₃, e₂]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc]
  congr 2
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc, Iso.hom_inv_id_app_assoc]

end TauCeti.ImplicitAtlasWithBoundary

end
