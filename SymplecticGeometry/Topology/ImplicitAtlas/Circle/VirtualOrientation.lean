/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.RegZeroSet.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Orientation
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationPullback

/-!
# The circle acting on the virtual orientation sheaf

Let `𝒮 : CircleEquivariantAtlas 𝒜` be an `S¹`-equivariant structure on an implicit atlas with
boundary `𝒜` on `X`, and `z : Circle`. The action of `z` is a map of thickenings
`toThickeningMap z` of `𝒜` to itself over the homeomorphism `z • · : X → X`, whose maps of
thickenings are homeomorphisms
(`SymplecticGeometry.Topology.ImplicitAtlas.Circle.RegZeroSet.Basic`). Its maps of the regular
loci, of the regular zero sets and of their slices, which are the actions of `z` on them, with
its comparisons of orientation sheaves
(`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Orientation`), make `z` a map of the
atlas `𝒜` to itself over `z • ·`, with the identity of the index sets and of the groups. This
is the case of
`TauCeti.ImplicitAtlasWithBoundary.VirtualOrientationPullbackData.ofIsLocalHomeomorph` for the
maps `regLocusMap` of `toThickeningMap z`; its slice hypothesis is
`TauCeti.ImplicitAtlas.Core.ThickeningMap`
`.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso`.

For a locally orientable `𝒜`, the isomorphism
`VirtualOrientationPullbackData.virtualOrientationSheafIso` of this map then identifies the
pullback of the virtual orientation sheaf `𝔬_X` along `z • ·` with `𝔬_X`.

## Main definitions and results

* `SymplecticGeometry.CircleEquivariantAtlas.virtualOrientationPullbackData`: the action of `z` as
  a map of atlases from `𝒜` to itself over `z • ·`.
* `SymplecticGeometry.CircleEquivariantAtlas.virtualOrientationSheafIso`: the pullback of `𝔬_X`
  along `z • ·` is isomorphic to `𝔬_X`, by an isomorphism that the chart isomorphisms of `𝒜`
  determine
  (`pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso`).

The file follows `SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationUnion`, which
does the same for the maps of thickenings of the summands of a union of atlases.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 4.1.3 (the virtual orientation sheaf and
  its isomorphisms with `o_(X_I^reg) ⊗ o_(E_I)^∨` on the charts) and Definition 8.3.1 (the
  action of the circle on the virtual orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory TopCat TauCeti TauCeti.ImplicitAtlasWithBoundary

universe w

namespace SymplecticGeometry.CircleEquivariantAtlas

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} [MulAction Circle X]
  [ContinuousSMul Circle X] (𝒮 : CircleEquivariantAtlas 𝒜) (k : Type w) [CommRing k]

/-- **An element of the circle as a map of atlases.** For `z : Circle`, the action of `z` maps
the atlas `𝒜` to itself over the homeomorphism `z • ·` of `X`: a finite `I` goes to itself, with
the identity of the groups, the maps `regZeroSetMap` and `regZeroSetSliceMap` of
`toThickeningMap z` of the regular zero sets and of their slices, which are the actions of `z`
on them (`regZeroSetMap_toThickeningMap`, `regZeroSetSliceMap_toThickeningMap`), and the
comparisons `regZeroSetTwistedOrientationIso` of `toThickeningMap z` of the twisted orientation
sheaves. -/
@[expose, simps! index groupHom regZeroSetMap sliceMap]
def virtualOrientationPullbackData (z : Circle) :
    VirtualOrientationPullbackData 𝒜 𝒜 k (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap) :=
  VirtualOrientationPullbackData.ofIsLocalHomeomorph (𝒮.toThickeningMap z).regLocusMap
    (𝒮.toThickeningMap z).regZeroSetMap
    (fun _ _ h ↦ (𝒮.toThickeningMap z).regZeroSetSliceMap h)
    (fun I ↦ (𝒮.toThickeningMap z).isLocalHomeomorph_regLocusMap
      (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z I))
    (𝒮.toThickeningMap z).regLocusMap_regLocusAct
    (𝒮.toThickeningMap z).ofHom_subtypeVal_comp_regLocusMap
    (𝒮.toThickeningMap z).ofHom_regZeroSetMap_comp_regZeroSetToBase
    (fun _ _ h ↦ ((𝒮.toThickeningMap z).ofHom_subtypeVal_comp_regZeroSetMap h).symm)
    (fun _ _ h ↦ (𝒮.toThickeningMap z).ofHom_regZeroSetSliceMap_comp_regZeroSetSliceFootprint h)
    fun _ _ h ↦ by
      have hΦ := (𝒮.toThickeningMap z)
        |>.pullback_map_regZeroSetSliceNormalOrientationIso_hom_comp_regZeroSetOrientationIso k h
          (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z _)
          (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z _)
      rwa [ImplicitAtlas.Core.ThickeningMap.regZeroSetOrientationIso_def,
        ImplicitAtlas.Core.ThickeningMap.regZeroSetOrientationIso_def] at hΦ

/-- The twisted orientation isomorphisms of `𝒮.virtualOrientationPullbackData k z` are the
comparisons `regZeroSetTwistedOrientationIso` of `toThickeningMap z`. -/
@[simp]
theorem virtualOrientationPullbackData_twistedOrientationIso (z : Circle) (I : Finset A) :
    (𝒮.virtualOrientationPullbackData k z).twistedOrientationIso I =
      (𝒮.toThickeningMap z).regZeroSetTwistedOrientationIso k
        (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z I) := by
  rw [ImplicitAtlas.Core.ThickeningMap.regZeroSetTwistedOrientationIso_def]
  -- the type of the field depends on `index`, so the definition cannot be rewritten; it is
  -- an application of `ofIsLocalHomeomorph`, whose projection lemma closes the goal
  exact VirtualOrientationPullbackData.ofIsLocalHomeomorph_twistedOrientationIso ..

/-- **The pulled back chart isomorphisms of an element of the circle.** The isomorphism
`VirtualOrientationPullbackData.chartIso` of `𝒮.virtualOrientationPullbackData k z` at `I` is
the identification of the two pullbacks of `𝔬_X` along the square
`ofHom_regZeroSetMap_comp_regZeroSetToBase` of `toThickeningMap z`, then the pullback along its
map `regZeroSetMap I`, the action of `z` on `Z_I`, of the chart isomorphism of `𝒜` at `I`, then
its comparison `regZeroSetTwistedOrientationIso`. -/
theorem virtualOrientationPullbackData_chartIso (h : 𝒜.IsLocallyOrientable) (z : Circle)
    (I : Finset A) :
    (𝒮.virtualOrientationPullbackData k z).chartIso h I =
      (Sheaf.pullbackCompIsoOfComm _
          ((𝒮.toThickeningMap z).ofHom_regZeroSetMap_comp_regZeroSetToBase I)).symm.app
          (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom ((𝒮.toThickeningMap z).regZeroSetMap I))).mapIso
          (𝒜.virtualOrientationSheafChartIso k h I) ≪≫
        (𝒮.toThickeningMap z).regZeroSetTwistedOrientationIso k
          (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z I) := by
  rw [virtualOrientationPullbackData,
    VirtualOrientationPullbackData.ofIsLocalHomeomorph_chartIso,
    ImplicitAtlas.Core.ThickeningMap.regZeroSetTwistedOrientationIso_def]

/-- **The circle on the virtual orientation sheaf.** For a locally orientable atlas with boundary
`𝒜` with an action `𝒮` of the circle and `z : Circle`, the pullback of the virtual orientation
sheaf `𝔬_X` of `𝒜` along the homeomorphism `z • ·` of `X` is isomorphic to `𝔬_X`: the
isomorphism `VirtualOrientationPullbackData.virtualOrientationSheafIso` of
`𝒮.virtualOrientationPullbackData k z`. -/
def virtualOrientationSheafIso (h : 𝒜.IsLocallyOrientable) (z : Circle) :
    (Sheaf.pullback _ (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap)).obj
        (𝒜.virtualOrientationSheaf k) ≅
      𝒜.virtualOrientationSheaf k :=
  (𝒮.virtualOrientationPullbackData k z).virtualOrientationSheafIso h h

theorem virtualOrientationSheafIso_def (h : 𝒜.IsLocallyOrientable) (z : Circle) :
    𝒮.virtualOrientationSheafIso k h z =
      (𝒮.virtualOrientationPullbackData k z).virtualOrientationSheafIso h h :=
  (rfl)

/-- **The circle on the virtual orientation sheaf, on the charts.** The pullback of
`virtualOrientationSheafIso` at `z` along the map `ψ_I : Z_I → X`, followed by the chart
isomorphism `virtualOrientationSheafChartIso` of `𝒜` at `I`, is the identification of the two
pullbacks of `𝔬_X` along the square `ofHom_regZeroSetMap_comp_regZeroSetToBase` of
`toThickeningMap z`, then the pullback along its map `regZeroSetMap I`, the action of `z` on
`Z_I`, of the chart isomorphism at `I`, then its comparison `regZeroSetTwistedOrientationIso`.
By `existsUnique_virtualOrientationSheafIso`, no other isomorphism has this property. -/
theorem pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso
    (h : 𝒜.IsLocallyOrientable) (z : Circle) (I : Finset A) :
    (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).mapIso (𝒮.virtualOrientationSheafIso k h z) ≪≫
      𝒜.virtualOrientationSheafChartIso k h I =
    (Sheaf.pullbackCompIsoOfComm _
        ((𝒮.toThickeningMap z).ofHom_regZeroSetMap_comp_regZeroSetToBase I)).symm.app
        (𝒜.virtualOrientationSheaf k) ≪≫
      (Sheaf.pullback _ (ofHom ((𝒮.toThickeningMap z).regZeroSetMap I))).mapIso
        (𝒜.virtualOrientationSheafChartIso k h I) ≪≫
      (𝒮.toThickeningMap z).regZeroSetTwistedOrientationIso k
        (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z I) := by
  rw [virtualOrientationSheafIso_def, ← virtualOrientationPullbackData_chartIso]
  exact (𝒮.virtualOrientationPullbackData k z)
    |>.pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso h h I

end SymplecticGeometry.CircleEquivariantAtlas

end
