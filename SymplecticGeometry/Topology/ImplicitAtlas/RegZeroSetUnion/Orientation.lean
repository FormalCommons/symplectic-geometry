/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetOrientationPullback
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetUnion.Basic

/-!
# The orientation sheaves of the regular zero sets of a union of atlases with boundary

Let `𝒜₁` and `𝒜₂` be implicit atlases with boundary indexed by the same set `A`, and
`𝒜₁.union 𝒜₂` their union, whose thickening at a finite `I ⊆ A` is `X₁_I ⊕ X₂_I`. The regular
locus `X₁_I^reg` of `𝒜₁` is an open subspace of the regular locus `X_I^reg` of the union, through
`Sum.inl`, by the map `regLocusMap` of the map of thickenings
`TauCeti.ImplicitAtlasWithBoundary.thickeningMapInl`. The same holds for the regular zero sets, by
its map `regZeroSetMap`, written `j_I : Z₁_I → Z_I`. The charts `regLocusChartedSpace` of the two
regular loci are chosen independently, on models of the same dimension
(`TauCeti.ImplicitAtlasWithBoundary.regLocusDim_eq_regLocusDim`). This file compares the
orientation sheaves of the two regular loci, of the two regular zero sets, and the twisted sheaves
`o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zero sets. Each comparison is the case, for
`X₁_I^reg → X_I^reg` and `j_I`, of the general one of
`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetOrientationPullback`, whose lemmas
`isHom_regLocusOrientationPullbackIso_hom`, `isHom_regZeroSetOrientationPullbackIso_hom` and
`isHom_regZeroSetTwistedOrientationPullbackIso_hom` give its equivariance for `Γ_I` through
`TauCeti.ImplicitAtlas.Core.ThickeningMap.regLocusMap_regLocusAct` and the `_def` lemmas below:

* `TauCeti.ImplicitAtlasWithBoundary.regLocusInlOrientationIso`: the pullback along
  `X₁_I^reg → X_I^reg` of the orientation sheaf of `X_I^reg` is the orientation sheaf of
  `X₁_I^reg` (`regLocusOrientationPullbackIso`);
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetInlOrientationIso`: the pullback along `j_I` of the
  restriction `regZeroSetOrientationSheaf` to `Z_I` of the orientation sheaf of `X_I^reg` is the
  restriction to `Z₁_I` of that of `X₁_I^reg` (`regZeroSetOrientationPullbackIso`, for the square
  `TauCeti.ImplicitAtlas.Core.ThickeningMap.ofHom_subtypeVal_comp_regLocusMap`);
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetInlTwistedOrientationIso`: the same for the twisted
  sheaves of `regZeroSetOrientationEquivariantStructure`
  (`regZeroSetTwistedOrientationPullbackIso`).

The same holds for `Sum.inr` and `𝒜₂`, through
`TauCeti.ImplicitAtlasWithBoundary.thickeningMapInr`, with names containing `Inr`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the `Γ_I`-equivariant sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zeros of `s_I`), §5.2
  (the disjoint union property) and Definition A.6.2 (the orientation sheaf of a manifold).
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
  (𝒜₂ : ImplicitAtlasWithBoundary Γ E ρ T₂ act₂ X₂ bd₂ d) (k : Type w)

section Ring

variable [Ring k]

/-! ### The regular loci -/

/-- **The orientation sheaves of the regular loci of a union, on the first summand.** The
pullback, along the open embedding `X₁_I^reg → X_I^reg` of `thickeningMapInl`, of the
orientation sheaf of the regular locus of the union at `I` is isomorphic to the orientation sheaf
of the regular locus of `𝒜₁` at `I`, each for its charts `regLocusChartedSpace`: the case of
`regLocusOrientationPullbackIso` for that embedding, whose models have equal dimensions
(`regLocusDim_eq_regLocusDim`). -/
def regLocusInlOrientationIso (I : Finset A) :
    letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
    letI := 𝒜₁.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom ((𝒜₁.thickeningMapInl 𝒜₂).regLocusMap I))).obj
        (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus I)
          (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))) ≅
      orientationSheaf k (𝒜₁.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜₁.regLocusDim I)) :=
  𝒜₁.regLocusOrientationPullbackIso (𝒜₁.union 𝒜₂) k
    ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₁ I)
    ((𝒜₁.thickeningMapInl 𝒜₂).isOpenEmbedding_regLocusMap
      (𝒜₁.isOpenEmbedding_thickeningMapInl 𝒜₂ I)).isLocalHomeomorph

theorem regLocusInlOrientationIso_def (I : Finset A) :
    𝒜₁.regLocusInlOrientationIso 𝒜₂ k I =
      𝒜₁.regLocusOrientationPullbackIso (𝒜₁.union 𝒜₂) k
        ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₁ I)
        ((𝒜₁.thickeningMapInl 𝒜₂).isOpenEmbedding_regLocusMap
          (𝒜₁.isOpenEmbedding_thickeningMapInl 𝒜₂ I)).isLocalHomeomorph :=
  (rfl)

/-- **The orientation sheaves of the regular loci of a union, on the second summand.** The
pullback, along the open embedding `X₂_I^reg → X_I^reg` of `thickeningMapInr`, of the
orientation sheaf of the regular locus of the union at `I` is isomorphic to the orientation sheaf
of the regular locus of `𝒜₂` at `I`, each for its charts `regLocusChartedSpace`: the case of
`regLocusOrientationPullbackIso` for that embedding, whose models have equal dimensions
(`regLocusDim_eq_regLocusDim`). -/
def regLocusInrOrientationIso (I : Finset A) :
    letI := (𝒜₁.union 𝒜₂).regLocusChartedSpace I
    letI := 𝒜₂.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom ((𝒜₁.thickeningMapInr 𝒜₂).regLocusMap I))).obj
        (orientationSheaf k ((𝒜₁.union 𝒜₂).regLocus I)
          (modelWithCornersHalfSpaceOrSelf ((𝒜₁.union 𝒜₂).regLocusDim I))) ≅
      orientationSheaf k (𝒜₂.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜₂.regLocusDim I)) :=
  𝒜₂.regLocusOrientationPullbackIso (𝒜₁.union 𝒜₂) k
    ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₂ I)
    ((𝒜₁.thickeningMapInr 𝒜₂).isOpenEmbedding_regLocusMap
      (𝒜₁.isOpenEmbedding_thickeningMapInr 𝒜₂ I)).isLocalHomeomorph

theorem regLocusInrOrientationIso_def (I : Finset A) :
    𝒜₁.regLocusInrOrientationIso 𝒜₂ k I =
      𝒜₂.regLocusOrientationPullbackIso (𝒜₁.union 𝒜₂) k
        ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₂ I)
        ((𝒜₁.thickeningMapInr 𝒜₂).isOpenEmbedding_regLocusMap
          (𝒜₁.isOpenEmbedding_thickeningMapInr 𝒜₂ I)).isLocalHomeomorph :=
  (rfl)

end Ring

section CommRing

variable [CommRing k]

/-! ### The regular zero sets -/

/-- **The orientation sheaves of the regular zero sets of a union, on the first summand.** The
pullback, along the open embedding `Z₁_I → Z_I` of `thickeningMapInl`, of the restriction
`regZeroSetOrientationSheaf` to `Z_I` of the orientation sheaf of the regular locus of the union
at `I` is isomorphic to the restriction to `Z₁_I` of that of `𝒜₁` at `I`: the case of
`regZeroSetOrientationPullbackIso` for the maps `regLocusMap` and `regZeroSetMap`
of `thickeningMapInl` and their square `ofHom_subtypeVal_comp_regLocusMap`. -/
def regZeroSetInlOrientationIso (I : Finset A) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom ((𝒜₁.thickeningMapInl 𝒜₂).regZeroSetMap I))).obj
        ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k I) ≅
      𝒜₁.regZeroSetOrientationSheaf k I :=
  𝒜₁.regZeroSetOrientationPullbackIso (𝒜₁.union 𝒜₂) k
    ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₁ I)
    ((𝒜₁.thickeningMapInl 𝒜₂).ofHom_subtypeVal_comp_regLocusMap I)
    ((𝒜₁.thickeningMapInl 𝒜₂).isOpenEmbedding_regLocusMap
      (𝒜₁.isOpenEmbedding_thickeningMapInl 𝒜₂ I)).isLocalHomeomorph

theorem regZeroSetInlOrientationIso_def (I : Finset A) :
    𝒜₁.regZeroSetInlOrientationIso 𝒜₂ k I =
      𝒜₁.regZeroSetOrientationPullbackIso (𝒜₁.union 𝒜₂) k
        ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₁ I)
        ((𝒜₁.thickeningMapInl 𝒜₂).ofHom_subtypeVal_comp_regLocusMap I)
        ((𝒜₁.thickeningMapInl 𝒜₂).isOpenEmbedding_regLocusMap
          (𝒜₁.isOpenEmbedding_thickeningMapInl 𝒜₂ I)).isLocalHomeomorph :=
  (rfl)

/-- **The orientation sheaves of the regular zero sets of a union, on the second summand.** The
pullback, along the open embedding `Z₂_I → Z_I` of `thickeningMapInr`, of the restriction
`regZeroSetOrientationSheaf` to `Z_I` of the orientation sheaf of the regular locus of the union
at `I` is isomorphic to the restriction to `Z₂_I` of that of `𝒜₂` at `I`: the case of
`regZeroSetOrientationPullbackIso` for the maps `regLocusMap` and `regZeroSetMap`
of `thickeningMapInr` and their square `ofHom_subtypeVal_comp_regLocusMap`. -/
def regZeroSetInrOrientationIso (I : Finset A) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom ((𝒜₁.thickeningMapInr 𝒜₂).regZeroSetMap I))).obj
        ((𝒜₁.union 𝒜₂).regZeroSetOrientationSheaf k I) ≅
      𝒜₂.regZeroSetOrientationSheaf k I :=
  𝒜₂.regZeroSetOrientationPullbackIso (𝒜₁.union 𝒜₂) k
    ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₂ I)
    ((𝒜₁.thickeningMapInr 𝒜₂).ofHom_subtypeVal_comp_regLocusMap I)
    ((𝒜₁.thickeningMapInr 𝒜₂).isOpenEmbedding_regLocusMap
      (𝒜₁.isOpenEmbedding_thickeningMapInr 𝒜₂ I)).isLocalHomeomorph

theorem regZeroSetInrOrientationIso_def (I : Finset A) :
    𝒜₁.regZeroSetInrOrientationIso 𝒜₂ k I =
      𝒜₂.regZeroSetOrientationPullbackIso (𝒜₁.union 𝒜₂) k
        ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₂ I)
        ((𝒜₁.thickeningMapInr 𝒜₂).ofHom_subtypeVal_comp_regLocusMap I)
        ((𝒜₁.thickeningMapInr 𝒜₂).isOpenEmbedding_regLocusMap
          (𝒜₁.isOpenEmbedding_thickeningMapInr 𝒜₂ I)).isLocalHomeomorph :=
  (rfl)

/-! ### The twisted sheaves on the regular zero sets -/

/-- **The twisted orientation sheaves of the regular zero sets of a union, on the first
summand.** The pullback along the map `Z₁_I → Z_I` of `thickeningMapInl` of the sheaf
`o_(X_I^reg) ⊗ o_(E_I)^∨` of the union, the twist of `regZeroSetOrientationSheaf` by
`k ⊗ o(E_I)`, is isomorphic to the sheaf `o_(X₁_I^reg) ⊗ o_(E_I)^∨` of `𝒜₁`: the case of
`regZeroSetTwistedOrientationPullbackIso` for the maps `regLocusMap` and
`regZeroSetMap` of `thickeningMapInl`. -/
def regZeroSetInlTwistedOrientationIso (I : Finset A) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom ((𝒜₁.thickeningMapInl 𝒜₂).regZeroSetMap I))).obj
        ((𝒜₁.union 𝒜₂).regZeroSetTwistedOrientationSheaf k I) ≅
      𝒜₁.regZeroSetTwistedOrientationSheaf k I :=
  𝒜₁.regZeroSetTwistedOrientationPullbackIso (𝒜₁.union 𝒜₂) k
    ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₁ I)
    ((𝒜₁.thickeningMapInl 𝒜₂).ofHom_subtypeVal_comp_regLocusMap I)
    ((𝒜₁.thickeningMapInl 𝒜₂).isOpenEmbedding_regLocusMap
      (𝒜₁.isOpenEmbedding_thickeningMapInl 𝒜₂ I)).isLocalHomeomorph

theorem regZeroSetInlTwistedOrientationIso_def (I : Finset A) :
    𝒜₁.regZeroSetInlTwistedOrientationIso 𝒜₂ k I =
      𝒜₁.regZeroSetTwistedOrientationPullbackIso (𝒜₁.union 𝒜₂) k
        ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₁ I)
        ((𝒜₁.thickeningMapInl 𝒜₂).ofHom_subtypeVal_comp_regLocusMap I)
        ((𝒜₁.thickeningMapInl 𝒜₂).isOpenEmbedding_regLocusMap
          (𝒜₁.isOpenEmbedding_thickeningMapInl 𝒜₂ I)).isLocalHomeomorph :=
  (rfl)

/-- **The twisted orientation sheaves of the regular zero sets of a union, on the second
summand.** The pullback along the map `Z₂_I → Z_I` of `thickeningMapInr` of the sheaf
`o_(X_I^reg) ⊗ o_(E_I)^∨` of the union, the twist of `regZeroSetOrientationSheaf` by
`k ⊗ o(E_I)`, is isomorphic to the sheaf `o_(X₂_I^reg) ⊗ o_(E_I)^∨` of `𝒜₂`: the case of
`regZeroSetTwistedOrientationPullbackIso` for the maps `regLocusMap` and
`regZeroSetMap` of `thickeningMapInr`. -/
def regZeroSetInrTwistedOrientationIso (I : Finset A) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom ((𝒜₁.thickeningMapInr 𝒜₂).regZeroSetMap I))).obj
        ((𝒜₁.union 𝒜₂).regZeroSetTwistedOrientationSheaf k I) ≅
      𝒜₂.regZeroSetTwistedOrientationSheaf k I :=
  𝒜₂.regZeroSetTwistedOrientationPullbackIso (𝒜₁.union 𝒜₂) k
    ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₂ I)
    ((𝒜₁.thickeningMapInr 𝒜₂).ofHom_subtypeVal_comp_regLocusMap I)
    ((𝒜₁.thickeningMapInr 𝒜₂).isOpenEmbedding_regLocusMap
      (𝒜₁.isOpenEmbedding_thickeningMapInr 𝒜₂ I)).isLocalHomeomorph

theorem regZeroSetInrTwistedOrientationIso_def (I : Finset A) :
    𝒜₁.regZeroSetInrTwistedOrientationIso 𝒜₂ k I =
      𝒜₂.regZeroSetTwistedOrientationPullbackIso (𝒜₁.union 𝒜₂) k
        ((𝒜₁.union 𝒜₂).regLocusDim_eq_regLocusDim 𝒜₂ I)
        ((𝒜₁.thickeningMapInr 𝒜₂).ofHom_subtypeVal_comp_regLocusMap I)
        ((𝒜₁.thickeningMapInr 𝒜₂).isOpenEmbedding_regLocusMap
          (𝒜₁.isOpenEmbedding_thickeningMapInr 𝒜₂ I)).isLocalHomeomorph :=
  (rfl)

end CommRing

end TauCeti.ImplicitAtlasWithBoundary
