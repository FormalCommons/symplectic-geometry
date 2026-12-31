/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Orientation
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationPullback

/-!
# A map of thickenings as a map of atlases

Let `𝒜'` and `𝒜` be implicit atlases with boundary of the same virtual dimension, with the same
index set, groups, obstruction spaces and representations, and let
`F : 𝒜'.toCore.ThickeningMap g 𝒜.toCore` be a map of thickenings over `g : X' → X` whose maps
`f_I : X'_I → X_I` are local homeomorphisms. Then `F` is a map of atlases from `𝒜'` to `𝒜` over
`g`, in the sense of `VirtualOrientationPullbackData`, with the identity of index sets and
groups: the case of `VirtualOrientationPullbackData.ofIsLocalHomeomorph` for the maps
`regLocusMap`, `regZeroSetMap` and `regZeroSetSliceMap` of `F`. Its slice hypothesis is
`TauCeti.ImplicitAtlas.Core.ThickeningMap`
`.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso`
(`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Orientation`), and its comparisons of
the twisted orientation sheaves are the comparisons `regZeroSetTwistedOrientationIso` of `F`.

The isomorphism `g^* 𝔬_X ≅ 𝔬_X'` of the virtual orientation sheaves is then
`VirtualOrientationPullbackData.virtualOrientationSheafIso` of this data, and its chart lemma
`pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso` applies with
`virtualOrientationPullbackData_chartIso`.

## Main definitions and results

* `TauCeti.ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData`: a map of
  thickenings by local homeomorphisms as a map of atlases.
* `TauCeti.ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData_twistedOrientationIso`
  and `TauCeti.ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData_chartIso`: its
  comparisons of the twisted orientation sheaves and its chart isomorphisms.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the virtual orientation sheaf and its isomorphisms with `o_(X_I^reg) ⊗ o_(E_I)^∨` on the
  charts) and §5.2 (maps of atlases).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry

universe w

namespace TauCeti.ImplicitAtlas.Core.ThickeningMap

open ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T' T : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X' X : Type w} [TopologicalSpace X'] [TopologicalSpace X] {bd' : Set X'} {bd : Set X} {d : ℤ}
  {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X' bd' d}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {g : C(X', X)}
  (F : 𝒜'.toCore.ThickeningMap g 𝒜.toCore) (k : Type w) [CommRing k]

/-- **A map of thickenings as a map of atlases.** If every map `f_I` of the map of thickenings
`F` over `g : X' → X` is a local homeomorphism, then `F` maps `𝒜'` to `𝒜` over `g`: a finite `I`
goes to itself, with the identity of the groups, the maps `regZeroSetMap` and
`regZeroSetSliceMap` of `F` of the regular zero sets and of their slices, and the comparisons
`regZeroSetTwistedOrientationIso` of `F` of the twisted orientation sheaves. -/
@[expose, simps! index groupHom regZeroSetMap sliceMap]
def virtualOrientationPullbackData (hF : ∀ I, IsLocalHomeomorph (F.thickeningMap I)) :
    VirtualOrientationPullbackData 𝒜' 𝒜 k (ofHom g) :=
  VirtualOrientationPullbackData.ofIsLocalHomeomorph F.regLocusMap F.regZeroSetMap
    (fun _ _ h ↦ F.regZeroSetSliceMap h) (fun I ↦ F.isLocalHomeomorph_regLocusMap (hF I))
    F.regLocusMap_regLocusAct F.ofHom_subtypeVal_comp_regLocusMap
    F.ofHom_regZeroSetMap_comp_regZeroSetToBase
    (fun _ _ h ↦ (F.ofHom_subtypeVal_comp_regZeroSetMap h).symm)
    (fun _ _ h ↦ F.ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint h)
    fun _ _ h ↦ by
      have hΦ :=
        F.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso k h
          (hF _) (hF _)
      rwa [regZeroSetOrientationIso_def, regZeroSetOrientationIso_def] at hΦ

/-- The twisted orientation isomorphisms of `F.virtualOrientationPullbackData` are the
comparisons `regZeroSetTwistedOrientationIso` of `F`. -/
-- Stated at the type of the right side: the type of the left side is written with the fields
-- `regZeroSetMap` and `index` of `F.virtualOrientationPullbackData k hF`, which are
-- `F.regZeroSetMap I` and `I` only up to unfolding that definition, and `simp` needs the two
-- types to agree reducibly to close the goal.
@[simp]
theorem virtualOrientationPullbackData_twistedOrientationIso
    (hF : ∀ I, IsLocalHomeomorph (F.thickeningMap I)) (I : Finset A) :
    Eq (α := type_of% (F.regZeroSetTwistedOrientationIso k (hF I)))
      ((F.virtualOrientationPullbackData k hF).twistedOrientationIso I)
      (F.regZeroSetTwistedOrientationIso k (hF I)) := by
  rw [regZeroSetTwistedOrientationIso_def]
  -- the type of the field depends on `index`, so the definition cannot be rewritten; it is
  -- an application of `ofIsLocalHomeomorph`, whose projection lemma closes the goal
  exact VirtualOrientationPullbackData.ofIsLocalHomeomorph_twistedOrientationIso ..

/-- **The pulled back chart isomorphisms of a map of thickenings.** The isomorphism
`VirtualOrientationPullbackData.chartIso` of `F.virtualOrientationPullbackData` at `I` is the
pullback along the map `regZeroSetMap I` of `F` of the chart isomorphism of `𝒜` at `I`, followed
by the comparison `regZeroSetTwistedOrientationIso` of `F`. -/
theorem virtualOrientationPullbackData_chartIso
    (hF : ∀ I, IsLocalHomeomorph (F.thickeningMap I)) (h : 𝒜.IsLocallyOrientable)
    (I : Finset A) :
    (F.virtualOrientationPullbackData k hF).chartIso h I =
      (Sheaf.pullbackCompIsoOfComm _ (F.ofHom_regZeroSetMap_comp_regZeroSetToBase I)).symm.app
          (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (F.regZeroSetMap I))).mapIso
          (𝒜.virtualOrientationSheafChartIso k h I) ≪≫
        F.regZeroSetTwistedOrientationIso k (hF I) := by
  rw [virtualOrientationPullbackData,
    VirtualOrientationPullbackData.ofIsLocalHomeomorph_chartIso,
    regZeroSetTwistedOrientationIso_def]

end TauCeti.ImplicitAtlas.Core.ThickeningMap

end
