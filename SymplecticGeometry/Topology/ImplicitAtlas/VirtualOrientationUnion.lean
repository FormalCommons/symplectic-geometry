/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Union
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetUnion.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.VirtualOrientation
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationPullback

/-!
# The virtual orientation sheaf of a union of atlases

Let `𝒜₁` and `𝒜₂` be locally orientable implicit atlases with boundary on `X₁` and `X₂`, indexed
by the same set `A`, and `𝒜₁.union 𝒜₂` their union on `X₁ ⊕ X₂`, locally orientable by
`IsLocallyOrientable.union`. This file shows that the pullback of the virtual orientation sheaf
`𝔬` of the union along `Sum.inl : X₁ → X₁ ⊕ X₂` is the virtual orientation sheaf of `𝒜₁`, and
the same for `Sum.inr` and `𝒜₂`.

View `𝒜₁` as a map of thickenings to the union over `Sum.inl` (`thickeningMapInl`). Its maps
are open embeddings (`isOpenEmbedding_thickeningMapInl`), so it is a map of atlases to the union
over `Sum.inl`, with the identity of index sets and groups:
`TauCeti.ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData`
(`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.VirtualOrientation`), whose
comparisons of the twisted orientation sheaves `o_(X_I^reg) ⊗ o_(E_I)^∨` are the comparisons
`regZeroSetTwistedOrientationIso` of `thickeningMapInl`. The isomorphism
`VirtualOrientationPullbackData.virtualOrientationSheafIso` of
`VirtualOrientationPullback.lean` then identifies the pullback along `Sum.inl` of the virtual
orientation sheaf of the union with that of `𝒜₁`. The same holds for `𝒜₂` and `Sum.inr`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafUnionInlIso`: the pullback along
  `Sum.inl` of the virtual orientation sheaf of `𝒜₁.union 𝒜₂` is isomorphic to that of `𝒜₁`, by
  the isomorphism that carries the chart isomorphisms of `thickeningMapInl` as a map of atlases
  to those of `𝒜₁`
  (`pullback_mapIso_virtualOrientationSheafUnionInlIso_trans_virtualOrientationSheafChartIso`).
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafUnionInrIso`: the same for `Sum.inr`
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

/-- **The virtual orientation sheaf of a union on the first summand.** For locally orientable
atlases with boundary `𝒜₁` and `𝒜₂` with one index set, the pullback along `Sum.inl : X₁ → X₁ ⊕ X₂`
of the virtual orientation sheaf of `𝒜₁.union 𝒜₂` is isomorphic to the virtual orientation sheaf
of `𝒜₁`: the isomorphism `VirtualOrientationPullbackData.virtualOrientationSheafIso` of the map of
atlases `ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData` of
`thickeningMapInl`. -/
def virtualOrientationSheafUnionInlIso (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) :
    (Sheaf.pullback _ (ofHom ⟨Sum.inl, continuous_inl⟩)).obj
        ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) ≅ 𝒜₁.virtualOrientationSheaf k :=
  ((𝒜₁.thickeningMapInl 𝒜₂).virtualOrientationPullbackData k
      fun I ↦ (𝒜₁.isOpenEmbedding_thickeningMapInl 𝒜₂ I).isLocalHomeomorph)
    |>.virtualOrientationSheafIso (h₁.union h₂) h₁

theorem virtualOrientationSheafUnionInlIso_def (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) :
    𝒜₁.virtualOrientationSheafUnionInlIso 𝒜₂ k h₁ h₂ =
      VirtualOrientationPullbackData.virtualOrientationSheafIso
        ((𝒜₁.thickeningMapInl 𝒜₂).virtualOrientationPullbackData k
          fun I ↦ (𝒜₁.isOpenEmbedding_thickeningMapInl 𝒜₂ I).isLocalHomeomorph)
        (h₁.union h₂) h₁ :=
  (rfl)

open VirtualOrientationPullbackData in
/-- **The isomorphism of the virtual orientation sheaves on the first summand, on the charts.**
The pullback of `virtualOrientationSheafUnionInlIso` along the map `ψ₁_I : Z₁_I → X₁` from the
regular zero set of `𝒜₁` at `I`, followed by the chart isomorphism
`virtualOrientationSheafChartIso` of `𝒜₁`, is the pullback along the map `regZeroSetMap I` of
`thickeningMapInl` of the chart isomorphism of the union at `I`, followed by the comparison
`regZeroSetTwistedOrientationIso` of `thickeningMapInl`. By
`existsUnique_virtualOrientationSheafIso`, no other isomorphism has this property. -/
theorem pullback_mapIso_virtualOrientationSheafUnionInlIso_trans_virtualOrientationSheafChartIso
    (h₁ : 𝒜₁.IsLocallyOrientable) (h₂ : 𝒜₂.IsLocallyOrientable) (I : Finset A) :
    (Sheaf.pullback _ (𝒜₁.regZeroSetToBase I)).mapIso
        (𝒜₁.virtualOrientationSheafUnionInlIso 𝒜₂ k h₁ h₂) ≪≫
      𝒜₁.virtualOrientationSheafChartIso k h₁ I =
    (Sheaf.pullbackCompIsoOfComm _
        ((𝒜₁.thickeningMapInl 𝒜₂).ofHom_regZeroSetMap_comp_regZeroSetToBase I)).symm.app
        ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) ≪≫
      (Sheaf.pullback _ (ofHom ((𝒜₁.thickeningMapInl 𝒜₂).regZeroSetMap I))).mapIso
        ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso k (h₁.union h₂) I) ≪≫
      (𝒜₁.thickeningMapInl 𝒜₂).regZeroSetTwistedOrientationIso k
        (𝒜₁.isOpenEmbedding_thickeningMapInl 𝒜₂ I).isLocalHomeomorph := by
  rw [virtualOrientationSheafUnionInlIso_def,
    pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso,
    ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData_chartIso]

/-! ### The second summand -/

/-- **The virtual orientation sheaf of a union on the second summand.** For locally orientable
atlases with boundary `𝒜₁` and `𝒜₂` with one index set, the pullback along `Sum.inr : X₂ → X₁ ⊕ X₂`
of the virtual orientation sheaf of `𝒜₁.union 𝒜₂` is isomorphic to the virtual orientation sheaf
of `𝒜₂`: the isomorphism `VirtualOrientationPullbackData.virtualOrientationSheafIso` of the map of
atlases `ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData` of
`thickeningMapInr`. -/
def virtualOrientationSheafUnionInrIso (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) :
    (Sheaf.pullback _ (ofHom ⟨Sum.inr, continuous_inr⟩)).obj
        ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) ≅ 𝒜₂.virtualOrientationSheaf k :=
  ((𝒜₁.thickeningMapInr 𝒜₂).virtualOrientationPullbackData k
      fun I ↦ (𝒜₁.isOpenEmbedding_thickeningMapInr 𝒜₂ I).isLocalHomeomorph)
    |>.virtualOrientationSheafIso (h₁.union h₂) h₂

theorem virtualOrientationSheafUnionInrIso_def (h₁ : 𝒜₁.IsLocallyOrientable)
    (h₂ : 𝒜₂.IsLocallyOrientable) :
    𝒜₁.virtualOrientationSheafUnionInrIso 𝒜₂ k h₁ h₂ =
      VirtualOrientationPullbackData.virtualOrientationSheafIso
        ((𝒜₁.thickeningMapInr 𝒜₂).virtualOrientationPullbackData k
          fun I ↦ (𝒜₁.isOpenEmbedding_thickeningMapInr 𝒜₂ I).isLocalHomeomorph)
        (h₁.union h₂) h₂ :=
  (rfl)

open VirtualOrientationPullbackData in
/-- **The isomorphism of the virtual orientation sheaves on the second summand, on the charts.**
The pullback of `virtualOrientationSheafUnionInrIso` along the map `ψ₂_I : Z₂_I → X₂` from the
regular zero set of `𝒜₂` at `I`, followed by the chart isomorphism
`virtualOrientationSheafChartIso` of `𝒜₂`, is the pullback along the map `regZeroSetMap I` of
`thickeningMapInr` of the chart isomorphism of the union at `I`, followed by the comparison
`regZeroSetTwistedOrientationIso` of `thickeningMapInr`. By
`existsUnique_virtualOrientationSheafIso`, no other isomorphism has this property. -/
theorem pullback_mapIso_virtualOrientationSheafUnionInrIso_trans_virtualOrientationSheafChartIso
    (h₁ : 𝒜₁.IsLocallyOrientable) (h₂ : 𝒜₂.IsLocallyOrientable) (I : Finset A) :
    (Sheaf.pullback _ (𝒜₂.regZeroSetToBase I)).mapIso
        (𝒜₁.virtualOrientationSheafUnionInrIso 𝒜₂ k h₁ h₂) ≪≫
      𝒜₂.virtualOrientationSheafChartIso k h₂ I =
    (Sheaf.pullbackCompIsoOfComm _
        ((𝒜₁.thickeningMapInr 𝒜₂).ofHom_regZeroSetMap_comp_regZeroSetToBase I)).symm.app
        ((𝒜₁.union 𝒜₂).virtualOrientationSheaf k) ≪≫
      (Sheaf.pullback _ (ofHom ((𝒜₁.thickeningMapInr 𝒜₂).regZeroSetMap I))).mapIso
        ((𝒜₁.union 𝒜₂).virtualOrientationSheafChartIso k (h₁.union h₂) I) ≪≫
      (𝒜₁.thickeningMapInr 𝒜₂).regZeroSetTwistedOrientationIso k
        (𝒜₁.isOpenEmbedding_thickeningMapInr 𝒜₂ I).isLocalHomeomorph := by
  rw [virtualOrientationSheafUnionInrIso_def,
    pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso,
    ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData_chartIso]

end TauCeti.ImplicitAtlasWithBoundary

end
