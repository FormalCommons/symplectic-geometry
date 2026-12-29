/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Union
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetUnion.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Orientation
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationPullback

/-!
# The virtual orientation sheaf of a union of atlases

Let `𝒜₁` and `𝒜₂` be locally orientable implicit atlases with boundary on `X₁` and `X₂`, indexed
by the same set `A`, and `𝒜₁.union 𝒜₂` their union on `X₁ ⊕ X₂`, locally orientable by
`IsLocallyOrientable.union`. This file shows that the pullback of the virtual orientation sheaf
`𝔬` of the union along `Sum.inl : X₁ → X₁ ⊕ X₂` is the virtual orientation sheaf of `𝒜₁`, and
the same for `Sum.inr` and `𝒜₂`.

View `𝒜₁` as a map of thickenings to the union over `Sum.inl` (`thickeningMapInl`). For a
finite `I ⊆ A`, its inclusions `regZeroSetMap : Z₁_I → Z_I` of the regular zero sets, which lie
over `Sum.inl` (`ofHom_regZeroSetMap_comp_regZeroSetToBase`), its inclusions `regZeroSetSliceMap`
of their slices and its comparisons `regZeroSetTwistedOrientationIso` of the twisted
orientation sheaves `o_(X_I^reg) ⊗ o_(E_I)^∨`
(`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Orientation`, for the open embeddings
`isOpenEmbedding_thickeningMapInl`) make `𝒜₁` a map of atlases to the union over
`Sum.inl` (`virtualOrientationPullbackDataUnionInl`), with the identity of index sets and
groups. This is the case of `VirtualOrientationPullbackData.ofIsLocalHomeomorph` for the open
embeddings `regLocusMap` of the regular loci; its slice hypothesis is
`TauCeti.ImplicitAtlas.Core.ThickeningMap`
`.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso`. The
isomorphism `VirtualOrientationPullbackData.virtualOrientationSheafIso` of
`VirtualOrientationPullback.lean` then identifies the pullback along `Sum.inl` of the virtual
orientation sheaf of the union with that of `𝒜₁`. The same holds for `𝒜₂` and `Sum.inr`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationPullbackDataUnionInl`: `𝒜₁` as a map of
  atlases to `𝒜₁.union 𝒜₂` over `Sum.inl`.
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafUnionInlIso`: the pullback along
  `Sum.inl` of the virtual orientation sheaf of `𝒜₁.union 𝒜₂` is isomorphic to that of `𝒜₁`, by
  the isomorphism that carries the chart isomorphisms of the map above to those of `𝒜₁`
  (`pullback_mapIso_virtualOrientationSheafUnionInlIso_trans_virtualOrientationSheafChartIso`).
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationPullbackDataUnionInr` and
  `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafUnionInrIso`: the same for `Sum.inr`
  and `𝒜₂`, with the names containing `Inr` in place of `Inl`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the virtual orientation sheaf and its isomorphisms with
  `o_(X_I^reg) ⊗ o_(E_I)^∨` on the charts) and §5.2 (the disjoint union property).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry Set
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T₁ T₂ : Finset A → Type w} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₁ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₁ I ≃ₜ T₁ I)}
  {act₂ : ∀ I : Finset A, ((α : I) → Γ α) →* (T₂ I ≃ₜ T₂ I)}
  {X₁ X₂ : Type w} [TopologicalSpace X₁] [TopologicalSpace X₂] {bd₁ : Set X₁} {bd₂ : Set X₂}
  {d : ℤ} (𝒜₁ : ImplicitAtlasWithBoundary Γ E ρ T₁ act₁ X₁ bd₁ d)
  (𝒜₂ : ImplicitAtlasWithBoundary Γ E ρ T₂ act₂ X₂ bd₂ d) (k : Type w) [CommRing k]

/-! ### The first summand -/

/-- **The first summand of a union as a map of atlases.** The inclusion `Sum.inl : X₁ → X₁ ⊕ X₂`
with the identity of index sets and groups, the inclusions `regZeroSetMap` and
`regZeroSetSliceMap` of `thickeningMapInl` of the regular zero sets and their slices, and
the comparisons `regZeroSetTwistedOrientationIso` of `thickeningMapInl` of the twisted
orientation sheaves. -/
@[expose, simps! index groupHom regZeroSetMap sliceMap]
def virtualOrientationPullbackDataUnionInl :
    VirtualOrientationPullbackData 𝒜₁ (𝒜₁.union 𝒜₂) k (ofHom ⟨Sum.inl, continuous_inl⟩) :=
  VirtualOrientationPullbackData.ofIsLocalHomeomorph (𝒜₁.thickeningMapInl 𝒜₂).regLocusMap
    (𝒜₁.thickeningMapInl 𝒜₂).regZeroSetMap
    (fun _ _ h ↦ (𝒜₁.thickeningMapInl 𝒜₂).regZeroSetSliceMap h)
    (fun I ↦ ((𝒜₁.thickeningMapInl 𝒜₂).isOpenEmbedding_regLocusMap
      (𝒜₁.isOpenEmbedding_thickeningMapInl 𝒜₂ I)).isLocalHomeomorph)
    (𝒜₁.thickeningMapInl 𝒜₂).regLocusMap_regLocusAct
    (𝒜₁.thickeningMapInl 𝒜₂).ofHom_subtypeVal_comp_regLocusMap
    (𝒜₁.thickeningMapInl 𝒜₂).ofHom_regZeroSetMap_comp_regZeroSetToBase
    (fun _ _ h ↦ ((𝒜₁.thickeningMapInl 𝒜₂).ofHom_subtypeVal_comp_regZeroSetMap h).symm)
    (fun _ _ h ↦ (𝒜₁.thickeningMapInl 𝒜₂).ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint h)
    fun _ _ h ↦ by
      have hΦ := (𝒜₁.thickeningMapInl 𝒜₂)
        |>.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso k h
          (𝒜₁.isOpenEmbedding_thickeningMapInl 𝒜₂ _).isLocalHomeomorph
          (𝒜₁.isOpenEmbedding_thickeningMapInl 𝒜₂ _).isLocalHomeomorph
      rwa [ImplicitAtlas.Core.ThickeningMap.regZeroSetOrientationIso_def,
        ImplicitAtlas.Core.ThickeningMap.regZeroSetOrientationIso_def] at hΦ

/-- The twisted orientation isomorphisms of `virtualOrientationPullbackDataUnionInl` are the
comparisons `regZeroSetTwistedOrientationIso` of `thickeningMapInl`. -/
@[simp]
theorem virtualOrientationPullbackDataUnionInl_twistedOrientationIso (I : Finset A) :
    (𝒜₁.virtualOrientationPullbackDataUnionInl 𝒜₂ k).twistedOrientationIso I =
      (𝒜₁.thickeningMapInl 𝒜₂).regZeroSetTwistedOrientationIso k
        (𝒜₁.isOpenEmbedding_thickeningMapInl 𝒜₂ I).isLocalHomeomorph := by
  rw [ImplicitAtlas.Core.ThickeningMap.regZeroSetTwistedOrientationIso_def]
  -- the type of the field depends on `index`, so the definition cannot be rewritten; it is
  -- an application of `ofIsLocalHomeomorph`, whose projection lemma closes the goal
  exact VirtualOrientationPullbackData.ofIsLocalHomeomorph_twistedOrientationIso ..

/-- **The pulled back chart isomorphisms on the first summand.** The isomorphism
`VirtualOrientationPullbackData.chartIso` of `virtualOrientationPullbackDataUnionInl` at `I` is
the pullback along the map `regZeroSetMap I` of `thickeningMapInl` of the chart isomorphism of
the union at `I`, followed by the comparison `regZeroSetTwistedOrientationIso` of
`thickeningMapInl`. -/
theorem virtualOrientationPullbackDataUnionInl_chartIso (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) (I : Finset A) :
    (𝒜₁.virtualOrientationPullbackDataUnionInl 𝒜₂ k).chartIso (h₁.union h₂) I =
      (Sheaf.pullbackCompIsoOfComm _
          ((𝒜₁.thickeningMapInl 𝒜₂).ofHom_regZeroSetMap_comp_regZeroSetToBase I)).symm.app
          ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom ((𝒜₁.thickeningMapInl 𝒜₂).regZeroSetMap I))).mapIso
          ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso k (h₁.union h₂) I) ≪≫
        (𝒜₁.thickeningMapInl 𝒜₂).regZeroSetTwistedOrientationIso k
          (𝒜₁.isOpenEmbedding_thickeningMapInl 𝒜₂ I).isLocalHomeomorph := by
  rw [virtualOrientationPullbackDataUnionInl,
    VirtualOrientationPullbackData.ofIsLocalHomeomorph_chartIso,
    ImplicitAtlas.Core.ThickeningMap.regZeroSetTwistedOrientationIso_def]

/-- **The virtual orientation sheaf of a union on the first summand.** For locally orientable
atlases with boundary `𝒜₁` and `𝒜₂` with one index set, the pullback along `Sum.inl : X₁ → X₁ ⊕ X₂`
of the virtual orientation sheaf of `𝒜₁.union 𝒜₂` is isomorphic to the virtual orientation sheaf
of `𝒜₁`: the isomorphism `VirtualOrientationPullbackData.virtualOrientationSheafIso` of
`virtualOrientationPullbackDataUnionInl`. -/
def virtualOrientationSheafUnionInlIso (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) :
    (Sheaf.pullback _ (ofHom ⟨Sum.inl, continuous_inl⟩)).obj
        ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) ≅ 𝒜₁.virtualOrientationSheaf k :=
  (𝒜₁.virtualOrientationPullbackDataUnionInl 𝒜₂ k).virtualOrientationSheafIso (h₁.union h₂) h₁

theorem virtualOrientationSheafUnionInlIso_def (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) :
    𝒜₁.virtualOrientationSheafUnionInlIso 𝒜₂ k h₁ h₂ =
      (𝒜₁.virtualOrientationPullbackDataUnionInl 𝒜₂ k).virtualOrientationSheafIso
        (h₁.union h₂) h₁ :=
  (rfl)

/-- **The isomorphism of the virtual orientation sheaves on the first summand, on the charts.**
The pullback of `virtualOrientationSheafUnionInlIso` along the map `ψ₁_I : Z₁_I → X₁` from the
regular zero set of `𝒜₁` at `I`, followed by the chart isomorphism
`virtualOrientationSheafChartIso` of `𝒜₁`, is the isomorphism
`VirtualOrientationPullbackData.chartIso` of `virtualOrientationPullbackDataUnionInl`: the
pullback along the map `regZeroSetMap I` of `thickeningMapInl` of the chart isomorphism of
the union at `I`, followed by the comparison `regZeroSetTwistedOrientationIso` of
`thickeningMapInl`. By
`existsUnique_virtualOrientationSheafIso`, no other isomorphism has this property. -/
theorem pullback_mapIso_virtualOrientationSheafUnionInlIso_trans_virtualOrientationSheafChartIso
    (h₁ : 𝒜₁.IsLocallyOrientable) (h₂ : 𝒜₂.IsLocallyOrientable) (I : Finset A) :
    (Sheaf.pullback _ (𝒜₁.regZeroSetToBase I)).mapIso
        (𝒜₁.virtualOrientationSheafUnionInlIso 𝒜₂ k h₁ h₂) ≪≫
      𝒜₁.virtualOrientationSheafChartIso k h₁ I =
    (𝒜₁.virtualOrientationPullbackDataUnionInl 𝒜₂ k).chartIso (h₁.union h₂) I :=
  (𝒜₁.virtualOrientationPullbackDataUnionInl 𝒜₂ k)
    |>.pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso
      (h₁.union h₂) h₁ I


/-- **The second summand of a union as a map of atlases.** The inclusion `Sum.inr : X₂ → X₁ ⊕ X₂`
with the identity of index sets and groups, the inclusions `regZeroSetMap` and
`regZeroSetSliceMap` of `thickeningMapInr` of the regular zero sets and their slices, and
the comparisons `regZeroSetTwistedOrientationIso` of `thickeningMapInr` of the twisted
orientation sheaves. -/
@[expose, simps! index groupHom regZeroSetMap sliceMap]
def virtualOrientationPullbackDataUnionInr :
    VirtualOrientationPullbackData 𝒜₂ (𝒜₁.union 𝒜₂) k (ofHom ⟨Sum.inr, continuous_inr⟩) :=
  VirtualOrientationPullbackData.ofIsLocalHomeomorph (𝒜₁.thickeningMapInr 𝒜₂).regLocusMap
    (𝒜₁.thickeningMapInr 𝒜₂).regZeroSetMap
    (fun _ _ h ↦ (𝒜₁.thickeningMapInr 𝒜₂).regZeroSetSliceMap h)
    (fun I ↦ ((𝒜₁.thickeningMapInr 𝒜₂).isOpenEmbedding_regLocusMap
      (𝒜₁.isOpenEmbedding_thickeningMapInr 𝒜₂ I)).isLocalHomeomorph)
    (𝒜₁.thickeningMapInr 𝒜₂).regLocusMap_regLocusAct
    (𝒜₁.thickeningMapInr 𝒜₂).ofHom_subtypeVal_comp_regLocusMap
    (𝒜₁.thickeningMapInr 𝒜₂).ofHom_regZeroSetMap_comp_regZeroSetToBase
    (fun _ _ h ↦ ((𝒜₁.thickeningMapInr 𝒜₂).ofHom_subtypeVal_comp_regZeroSetMap h).symm)
    (fun _ _ h ↦ (𝒜₁.thickeningMapInr 𝒜₂).ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint h)
    fun _ _ h ↦ by
      have hΦ := (𝒜₁.thickeningMapInr 𝒜₂)
        |>.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso k h
          (𝒜₁.isOpenEmbedding_thickeningMapInr 𝒜₂ _).isLocalHomeomorph
          (𝒜₁.isOpenEmbedding_thickeningMapInr 𝒜₂ _).isLocalHomeomorph
      rwa [ImplicitAtlas.Core.ThickeningMap.regZeroSetOrientationIso_def,
        ImplicitAtlas.Core.ThickeningMap.regZeroSetOrientationIso_def] at hΦ

/-- The twisted orientation isomorphisms of `virtualOrientationPullbackDataUnionInr` are the
comparisons `regZeroSetTwistedOrientationIso` of `thickeningMapInr`. -/
@[simp]
theorem virtualOrientationPullbackDataUnionInr_twistedOrientationIso (I : Finset A) :
    (𝒜₁.virtualOrientationPullbackDataUnionInr 𝒜₂ k).twistedOrientationIso I =
      (𝒜₁.thickeningMapInr 𝒜₂).regZeroSetTwistedOrientationIso k
        (𝒜₁.isOpenEmbedding_thickeningMapInr 𝒜₂ I).isLocalHomeomorph := by
  rw [ImplicitAtlas.Core.ThickeningMap.regZeroSetTwistedOrientationIso_def]
  -- the type of the field depends on `index`, so the definition cannot be rewritten; it is
  -- an application of `ofIsLocalHomeomorph`, whose projection lemma closes the goal
  exact VirtualOrientationPullbackData.ofIsLocalHomeomorph_twistedOrientationIso ..

/-- **The pulled back chart isomorphisms on the second summand.** The isomorphism
`VirtualOrientationPullbackData.chartIso` of `virtualOrientationPullbackDataUnionInr` at `I` is
the pullback along the map `regZeroSetMap I` of `thickeningMapInr` of the chart isomorphism of
the union at `I`, followed by the comparison `regZeroSetTwistedOrientationIso` of
`thickeningMapInr`. -/
theorem virtualOrientationPullbackDataUnionInr_chartIso (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) (I : Finset A) :
    (𝒜₁.virtualOrientationPullbackDataUnionInr 𝒜₂ k).chartIso (h₁.union h₂) I =
      (Sheaf.pullbackCompIsoOfComm _
          ((𝒜₁.thickeningMapInr 𝒜₂).ofHom_regZeroSetMap_comp_regZeroSetToBase I)).symm.app
          ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom ((𝒜₁.thickeningMapInr 𝒜₂).regZeroSetMap I))).mapIso
          ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso k (h₁.union h₂) I) ≪≫
        (𝒜₁.thickeningMapInr 𝒜₂).regZeroSetTwistedOrientationIso k
          (𝒜₁.isOpenEmbedding_thickeningMapInr 𝒜₂ I).isLocalHomeomorph := by
  rw [virtualOrientationPullbackDataUnionInr,
    VirtualOrientationPullbackData.ofIsLocalHomeomorph_chartIso,
    ImplicitAtlas.Core.ThickeningMap.regZeroSetTwistedOrientationIso_def]

/-- **The virtual orientation sheaf of a union on the second summand.** For locally orientable
atlases with boundary `𝒜₁` and `𝒜₂` with one index set, the pullback along `Sum.inr : X₂ → X₁ ⊕ X₂`
of the virtual orientation sheaf of `𝒜₁.union 𝒜₂` is isomorphic to the virtual orientation sheaf
of `𝒜₂`: the isomorphism `VirtualOrientationPullbackData.virtualOrientationSheafIso` of
`virtualOrientationPullbackDataUnionInr`. -/
def virtualOrientationSheafUnionInrIso (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) :
    (Sheaf.pullback _ (ofHom ⟨Sum.inr, continuous_inr⟩)).obj
        ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) ≅ 𝒜₂.virtualOrientationSheaf k :=
  (𝒜₁.virtualOrientationPullbackDataUnionInr 𝒜₂ k).virtualOrientationSheafIso (h₁.union h₂) h₂

theorem virtualOrientationSheafUnionInrIso_def (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) :
    𝒜₁.virtualOrientationSheafUnionInrIso 𝒜₂ k h₁ h₂ =
      (𝒜₁.virtualOrientationPullbackDataUnionInr 𝒜₂ k).virtualOrientationSheafIso
        (h₁.union h₂) h₂ :=
  (rfl)

/-- **The isomorphism of the virtual orientation sheaves on the second summand, on the charts.**
The pullback of `virtualOrientationSheafUnionInrIso` along the map `ψ₂_I : Z₂_I → X₂` from the
regular zero set of `𝒜₂` at `I`, followed by the chart isomorphism
`virtualOrientationSheafChartIso` of `𝒜₂`, is the isomorphism
`VirtualOrientationPullbackData.chartIso` of `virtualOrientationPullbackDataUnionInr`: the
pullback along the map `regZeroSetMap I` of `thickeningMapInr` of the chart isomorphism of
the union at `I`, followed by the comparison `regZeroSetTwistedOrientationIso` of
`thickeningMapInr`. By
`existsUnique_virtualOrientationSheafIso`, no other isomorphism has this property. -/
theorem pullback_mapIso_virtualOrientationSheafUnionInrIso_trans_virtualOrientationSheafChartIso
    (h₁ : 𝒜₁.IsLocallyOrientable) (h₂ : 𝒜₂.IsLocallyOrientable) (I : Finset A) :
    (Sheaf.pullback _ (𝒜₂.regZeroSetToBase I)).mapIso
        (𝒜₁.virtualOrientationSheafUnionInrIso 𝒜₂ k h₁ h₂) ≪≫
      𝒜₂.virtualOrientationSheafChartIso k h₂ I =
    (𝒜₁.virtualOrientationPullbackDataUnionInr 𝒜₂ k).chartIso (h₁.union h₂) I :=
  (𝒜₁.virtualOrientationPullbackDataUnionInr 𝒜₂ k)
    |>.pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso
      (h₁.union h₂) h₂ I

end TauCeti.ImplicitAtlasWithBoundary

end
