/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Shrinking
public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.VirtualOrientation

/-!
# The virtual orientation sheaf of a shrinking

Let `𝒜` be a locally orientable implicit atlas with boundary on `X`, and `S : 𝒜'.Shrinking 𝒜` a
shrinking of it: an atlas `𝒜'` on the same space, with the same index set, groups and obstruction
spaces, whose thickenings embed openly in those of `𝒜`. Then `𝒜'` is locally orientable
(`IsLocallyOrientable.of_shrinking`), and this file shows that `𝒜'` and `𝒜` have the same virtual
orientation sheaf.

The shrinking is a map of thickenings `Core.Shrinking.toThickeningMap` over the identity of `X`
whose maps are open embeddings (`isOpenEmbedding_thickeningMap`), so local homeomorphisms. It is
therefore a map of atlases from `𝒜'` to `𝒜` over the identity of `X`, with the identity of the
index sets and of the groups:
`TauCeti.ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData` of `S.toThickeningMap`
(`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.VirtualOrientation`). The isomorphism
`VirtualOrientationPullbackData.virtualOrientationSheafIsoOfId` of
`VirtualOrientationPullback.lean`, for data over the identity, then identifies `𝔬_X` with the
virtual orientation sheaf of `𝒜'`. This is the argument of `VirtualOrientationSubatlas.lean` for
a relabelled atlas, with the open embeddings of a shrinking in place of the homeomorphisms of a
relabelling.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafShrinkingIso`: the virtual orientation
  sheaves of `𝒜` and of a shrinking `𝒜'` are isomorphic, by an isomorphism that carries the chart
  isomorphisms of `𝒜`, pulled back along the maps `regZeroSetMap` of the shrinking, to those of
  `𝒜'`
  (`pullback_mapIso_virtualOrientationSheafShrinkingIso_trans_virtualOrientationSheafChartIso`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the virtual orientation sheaf and its isomorphisms with
  `o_(X_I^reg) ⊗ o_(E_I)^∨` on the charts) and §5.2 (shrinkings).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X bd d} (S : 𝒜'.Shrinking 𝒜)
  (k : Type w) [CommRing k]

/-- **The virtual orientation sheaf of a shrinking.** For a locally orientable atlas with
boundary `𝒜` and a shrinking `S : 𝒜'.Shrinking 𝒜`, the virtual orientation sheaf of `𝒜` is
isomorphic to that of `𝒜'`: the isomorphism
`VirtualOrientationPullbackData.virtualOrientationSheafIsoOfId` of the map of atlases
`ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData` of `S.toThickeningMap`, which
lies over the identity of `X`. -/
def virtualOrientationSheafShrinkingIso (h : 𝒜.IsLocallyOrientable) :
    𝒜.virtualOrientationSheaf k ≅ 𝒜'.virtualOrientationSheaf k :=
  -- the data lies over `ofHom (ContinuousMap.id X)`, which is `𝟙 (TopCat.of X)` by definition
  -- (`TopCat.ofHom_id`), so it is data over the identity
  VirtualOrientationPullbackData.virtualOrientationSheafIsoOfId
    (S.toThickeningMap.virtualOrientationPullbackData k
      fun I ↦ (S.isOpenEmbedding_thickeningMap I).isLocalHomeomorph) h (h.of_shrinking S)

theorem virtualOrientationSheafShrinkingIso_def (h : 𝒜.IsLocallyOrientable) :
    virtualOrientationSheafShrinkingIso S k h =
      VirtualOrientationPullbackData.virtualOrientationSheafIsoOfId
        (S.toThickeningMap.virtualOrientationPullbackData k
          fun I ↦ (S.isOpenEmbedding_thickeningMap I).isLocalHomeomorph) h (h.of_shrinking S) :=
  (rfl)

open VirtualOrientationPullbackData ImplicitAtlas.Core.ThickeningMap in
/-- **The isomorphism of the virtual orientation sheaves of a shrinking, on the charts.** The
pullback of `virtualOrientationSheafShrinkingIso` along the map `ψ'_I : Z'_I → X` from the
regular zero set of `𝒜'` at `I`, followed by the chart isomorphism
`virtualOrientationSheafChartIso` of `𝒜'`, is the pullback along `ψ'_I` of the identification of
`𝔬_X` with its pullback along the identity, then the identification of the two pullbacks of `𝔬_X`
along the square `ofHom_regZeroSetMap_comp_regZeroSetToBase` of `S.toThickeningMap`, then the
pullback along its map `regZeroSetMap I` of the chart isomorphism of `𝒜` at `I`, then its
comparison `regZeroSetTwistedOrientationIso`. By `existsUnique_virtualOrientationSheafIso`, no
other isomorphism has this property. -/
theorem pullback_mapIso_virtualOrientationSheafShrinkingIso_trans_virtualOrientationSheafChartIso
    (h : 𝒜.IsLocallyOrientable) (I : Finset A) :
    (Sheaf.pullback _ (𝒜'.regZeroSetToBase I)).mapIso
        (virtualOrientationSheafShrinkingIso S k h) ≪≫
      𝒜'.virtualOrientationSheafChartIso k (h.of_shrinking S) I =
    (Sheaf.pullback _ (𝒜'.regZeroSetToBase I)).mapIso
        ((Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k)).symm ≪≫
      (Sheaf.pullbackCompIsoOfComm _
          (S.toThickeningMap.ofHom_regZeroSetMap_comp_regZeroSetToBase I)).symm.app
          (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (S.toThickeningMap.regZeroSetMap I))).mapIso
          (𝒜.virtualOrientationSheafChartIso k h I) ≪≫
        S.toThickeningMap.regZeroSetTwistedOrientationIso k
          (S.isOpenEmbedding_thickeningMap I).isLocalHomeomorph := by
  rw [virtualOrientationSheafShrinkingIso_def,
    pullback_mapIso_virtualOrientationSheafIsoOfId_trans_virtualOrientationSheafChartIso,
    virtualOrientationPullbackData_chartIso]

end TauCeti.ImplicitAtlasWithBoundary

end
