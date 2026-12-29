/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Shrinking
public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetShrinking.Orientation
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationPullback
import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetShrinking.SliceOrientation

/-!
# The virtual orientation sheaf of a shrinking

Let `𝒜` be a locally orientable implicit atlas with boundary on `X`, and `S : 𝒜'.Shrinking 𝒜` a
shrinking of it: an atlas `𝒜'` on the same space, with the same index set, groups and obstruction
spaces, whose thickenings embed openly in those of `𝒜`. Then `𝒜'` is locally orientable
(`IsLocallyOrientable.of_shrinking`), and this file shows that `𝒜'` and `𝒜` have the same virtual
orientation sheaf.

For a finite set of indices `I`, the shrinking gives an open embedding `j_I : Z'_I → Z_I` of the
regular zero sets over the identity of `X` (`Core.Shrinking.regZeroSetMap`), the maps of the
slices `regZeroSetSliceMap`, and the comparison `regZeroSetTwistedOrientationIso` of the twisted
orientation sheaves `o_(X_I^reg) ⊗ o_(E_I)^∨` of the two atlases along `j_I`. With the identity of
the index sets and of the groups, these make `𝒜'` a map of atlases to `𝒜` over `𝟙 X`
(`Shrinking.virtualOrientationPullbackData`). Its equivariance and its compatibility with the
slices are `regZeroSetMap_restrictAction`, `isHom_regZeroSetTwistedOrientationIso_hom` and
`pullback_map_regZeroSetTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso`. The
isomorphism `VirtualOrientationPullbackData.virtualOrientationSheafIso` of
`VirtualOrientationPullback.lean` then identifies `(𝟙 X)^* 𝔬_X`, and so `𝔬_X` by Tau Ceti's
`TopCat.Sheaf.pullbackIdIso`, with the virtual orientation sheaf of `𝒜'`. This is the argument of
`VirtualOrientationSubatlas.lean` for a relabelled atlas, with the open embeddings of a shrinking
in place of the homeomorphisms of a relabelling.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.Shrinking.virtualOrientationPullbackData`: a shrinking as a
  map of atlases over the identity of `X`.
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafShrinkingIso`: the virtual orientation
  sheaves of `𝒜` and of a shrinking `𝒜'` are isomorphic, by an isomorphism that carries the chart
  isomorphisms of the map above to those of `𝒜'`
  (`pullback_mapIso_virtualOrientationSheafShrinkingIso_trans_virtualOrientationSheafChartIso`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the virtual orientation sheaf and its isomorphisms with
  `o_(X_I^reg) ⊗ o_(E_I)^∨` on the charts) and §5.2 (shrinkings).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry Set
open scoped TensorProduct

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

namespace Shrinking

/-- **A shrinking as a map of atlases.** A shrinking `S : 𝒜'.Shrinking 𝒜` maps `𝒜'` to `𝒜` over
the identity of `X`: a finite `I` goes to itself, with the identity of the groups, the open
embeddings `regZeroSetMap` and `regZeroSetSliceMap` of the regular zero sets and of their slices,
and the comparisons `regZeroSetTwistedOrientationIso` of the twisted orientation sheaves. -/
def virtualOrientationPullbackData :
    VirtualOrientationPullbackData 𝒜' 𝒜 k (𝟙 (TopCat.of X)) where
  index I := I
  index_mono _ _ h := h
  groupHom _ := MonoidHom.id _
  regZeroSetMap I := S.regZeroSetMap I
  ofHom_regZeroSetMap_comp_regZeroSetToBase I :=
    (S.ofHom_regZeroSetMap_comp_regZeroSetToBase I).trans (Category.comp_id _).symm
  regZeroSetMap_restrictAction := S.regZeroSetMap_restrictAction
  sliceMap _ _ h := S.regZeroSetSliceMap h
  ofHom_subtypeVal_comp_regZeroSetMap _ _ := S.ofHom_subtypeVal_comp_regZeroSetMap
  ofHom_sliceMap_comp_regZeroSetSliceFootprint _ _ :=
    S.ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint
  twistedOrientationIso I := S.regZeroSetTwistedOrientationIso k I
  isHom_twistedOrientationIso_hom I := by
    rw [EquivariantStructure.comap_id]
    exact S.isHom_regZeroSetTwistedOrientationIso_hom k I
  pullback_map_twistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso _ _ :=
    S.pullback_map_regZeroSetTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso k

theorem virtualOrientationPullbackData_index (I : Finset A) :
    (S.virtualOrientationPullbackData k).index I = I :=
  (rfl)

/-- **The pulled back chart isomorphisms of a shrinking.** The isomorphism
`VirtualOrientationPullbackData.chartIso` of `S.virtualOrientationPullbackData` at `I` is the
pullback along `regZeroSetMap` of the chart isomorphism of `𝒜` at `I`, followed by
`regZeroSetTwistedOrientationIso`. -/
theorem virtualOrientationPullbackData_chartIso (h : 𝒜.IsLocallyOrientable) (I : Finset A) :
    (S.virtualOrientationPullbackData k).chartIso h I =
      (Sheaf.pullbackCompIsoOfComm _
          ((S.ofHom_regZeroSetMap_comp_regZeroSetToBase I).trans
            (Category.comp_id _).symm)).symm.app
          (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (S.regZeroSetMap I))).mapIso
          (𝒜.virtualOrientationSheafChartIso k h I) ≪≫
        S.regZeroSetTwistedOrientationIso k I := by
  rw [VirtualOrientationPullbackData.chartIso_def]
  -- the fields of `virtualOrientationPullbackData`, which has no projection lemmas
  rfl

end Shrinking

/-- **The virtual orientation sheaf of a shrinking.** For a locally orientable atlas with
boundary `𝒜` and a shrinking `S : 𝒜'.Shrinking 𝒜`, the virtual orientation sheaf of `𝒜` is
isomorphic to that of `𝒜'`: the identification `TopCat.Sheaf.pullbackIdIso` of `𝔬_X` with its
pullback along the identity, followed by the isomorphism
`VirtualOrientationPullbackData.virtualOrientationSheafIso` of
`S.virtualOrientationPullbackData`. -/
def virtualOrientationSheafShrinkingIso (h : 𝒜.IsLocallyOrientable) :
    𝒜.virtualOrientationSheaf k ≅ 𝒜'.virtualOrientationSheaf k :=
  ((Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k)).symm ≪≫
    (S.virtualOrientationPullbackData k).virtualOrientationSheafIso h (h.of_shrinking S)

theorem virtualOrientationSheafShrinkingIso_def (h : 𝒜.IsLocallyOrientable) :
    virtualOrientationSheafShrinkingIso S k h =
      ((Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k)).symm ≪≫
        (S.virtualOrientationPullbackData k).virtualOrientationSheafIso h (h.of_shrinking S) :=
  (rfl)

open VirtualOrientationPullbackData in
/-- **The isomorphism of the virtual orientation sheaves of a shrinking, on the charts.** The
pullback of `virtualOrientationSheafShrinkingIso` along the map `ψ'_I : Z'_I → X` from the
regular zero set of `𝒜'` at `I`, followed by the chart isomorphism
`virtualOrientationSheafChartIso` of `𝒜'`, is the pullback along `ψ'_I` of the identification of
`𝔬_X` with its pullback along the identity, followed by the isomorphism
`VirtualOrientationPullbackData.chartIso` of `S.virtualOrientationPullbackData`: the pullback
along `regZeroSetMap` of the chart isomorphism of `𝒜` at `I`, followed by
`regZeroSetTwistedOrientationIso`. By `existsUnique_virtualOrientationSheafIso`, no other
isomorphism has this property. -/
theorem pullback_mapIso_virtualOrientationSheafShrinkingIso_trans_virtualOrientationSheafChartIso
    (h : 𝒜.IsLocallyOrientable) (I : Finset A) :
    (Sheaf.pullback _ (𝒜'.regZeroSetToBase I)).mapIso
        (virtualOrientationSheafShrinkingIso S k h) ≪≫
      𝒜'.virtualOrientationSheafChartIso k (h.of_shrinking S) I =
    (Sheaf.pullback _ (𝒜'.regZeroSetToBase I)).mapIso
        ((Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k)).symm ≪≫
      (S.virtualOrientationPullbackData k).chartIso h I := by
  rw [virtualOrientationSheafShrinkingIso_def, Functor.mapIso_trans, Iso.trans_assoc,
    pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso]

end TauCeti.ImplicitAtlasWithBoundary

end
