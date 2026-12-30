/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.RegZeroSet.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.VirtualOrientation

/-!
# The circle acting on the virtual orientation sheaf

Let `𝒮 : CircleEquivariantAtlas 𝒜` be an `S¹`-equivariant structure on an implicit atlas with
boundary `𝒜` on `X`, and `z : Circle`. The action of `z` is a map of thickenings
`toThickeningMap z` of `𝒜` to itself over the homeomorphism `z • · : X → X`, whose maps of
thickenings are homeomorphisms
(`SymplecticGeometry.Topology.ImplicitAtlas.Circle.RegZeroSet.Basic`). So it is a map of the
atlas `𝒜` to itself over `z • ·`, with the identity of the index sets and of the groups:
`TauCeti.ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData` of `toThickeningMap z`
(`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.VirtualOrientation`), whose maps of the
regular zero sets and of their slices are the actions of `z` on them.

For a locally orientable `𝒜`, the isomorphism
`VirtualOrientationPullbackData.virtualOrientationSheafIso` of this map then identifies the
pullback of the virtual orientation sheaf `𝔬_X` along `z • ·` with `𝔬_X`. The identity and
composition laws of these isomorphisms
(`VirtualOrientationPullbackData.ofIsLocalHomeomorph_virtualOrientationSheafIso_id` and `_comp`)
make them an action of the circle on `𝔬_X` over its action on `X`.

## Main definitions and results

* `SymplecticGeometry.CircleEquivariantAtlas.orientationSheafAction`: the pullback of `𝔬_X`
  along `z • ·` is isomorphic to `𝔬_X`, by an isomorphism that the chart isomorphisms of `𝒜`
  determine
  (`pullback_mapIso_orientationSheafAction_trans_virtualOrientationSheafChartIso`).
* `SymplecticGeometry.CircleEquivariantAtlas.orientationSheafAction_one`,
  `SymplecticGeometry.CircleEquivariantAtlas.orientationSheafAction_mul`: these isomorphisms are
  an action, at `1` and at `z * w`.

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
/-- **The circle on the virtual orientation sheaf.** For a locally orientable atlas with boundary
`𝒜` with an action `𝒮` of the circle and `z : Circle`, the pullback of the virtual orientation
sheaf `𝔬_X` of `𝒜` along the homeomorphism `z • ·` of `X` is isomorphic to `𝔬_X`: the
isomorphism `VirtualOrientationPullbackData.virtualOrientationSheafIso` of the map of atlases
`ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData` of `toThickeningMap z`. These
isomorphisms are an action of the circle on `𝔬_X` over its action on `X`
(`orientationSheafAction_one`, `orientationSheafAction_mul`).

Milestone: *Circle-equivariant implicit atlas* (`JD0AN`, `C5AZ4@1`), the lift of the action to
the virtual orientation sheaf. -/
def orientationSheafAction (h : 𝒜.IsLocallyOrientable) (z : Circle) :
    (Sheaf.pullback _ (ofHom (Homeomorph.smul z : X ≃ₜ X).toContinuousMap)).obj
        (𝒜.virtualOrientationSheaf k) ≅
      𝒜.virtualOrientationSheaf k :=
  ((𝒮.toThickeningMap z).virtualOrientationPullbackData k
      (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z)).virtualOrientationSheafIso h h

theorem orientationSheafAction_def (h : 𝒜.IsLocallyOrientable) (z : Circle) :
    𝒮.orientationSheafAction k h z =
      ((𝒮.toThickeningMap z).virtualOrientationPullbackData k
        (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z)).virtualOrientationSheafIso h h :=
  (rfl)

open VirtualOrientationPullbackData in
/-- **The circle on the virtual orientation sheaf, on the charts.** The pullback of
`orientationSheafAction` at `z` along the map `ψ_I : Z_I → X`, followed by the chart
isomorphism `virtualOrientationSheafChartIso` of `𝒜` at `I`, is the identification of the two
pullbacks of `𝔬_X` along the square `ofHom_regZeroSetMap_comp_regZeroSetToBase` of
`toThickeningMap z`, then the pullback along its map `regZeroSetMap I`, the action of `z` on
`Z_I`, of the chart isomorphism at `I`, then its comparison `regZeroSetTwistedOrientationIso`.
By `existsUnique_virtualOrientationSheafIso`, no other isomorphism has this property. -/
theorem pullback_mapIso_orientationSheafAction_trans_virtualOrientationSheafChartIso
    (h : 𝒜.IsLocallyOrientable) (z : Circle) (I : Finset A) :
    (Sheaf.pullback _ (𝒜.regZeroSetToBase I)).mapIso (𝒮.orientationSheafAction k h z) ≪≫
      𝒜.virtualOrientationSheafChartIso k h I =
    (Sheaf.pullbackCompIsoOfComm _
        ((𝒮.toThickeningMap z).ofHom_regZeroSetMap_comp_regZeroSetToBase I)).symm.app
        (𝒜.virtualOrientationSheaf k) ≪≫
      (Sheaf.pullback _ (ofHom ((𝒮.toThickeningMap z).regZeroSetMap I))).mapIso
        (𝒜.virtualOrientationSheafChartIso k h I) ≪≫
      (𝒮.toThickeningMap z).regZeroSetTwistedOrientationIso k
        (𝒮.isLocalHomeomorph_toThickeningMap_thickeningMap z I) := by
  rw [orientationSheafAction_def,
    pullback_mapIso_virtualOrientationSheafIso_trans_virtualOrientationSheafChartIso,
    ImplicitAtlas.Core.ThickeningMap.virtualOrientationPullbackData_chartIso]

/-- **The action of the circle on the virtual orientation sheaf at `1`.** The isomorphism
`orientationSheafAction` at `1` is the identification of the pullbacks of `𝔬_X` along
`(1 : Circle) • ·` and along the identity of `X`, followed by the isomorphism `(𝟙 X)^* 𝔬_X ≅ 𝔬_X`
of `TopCat.Sheaf.pullbackIdIso`. -/
theorem orientationSheafAction_one (h : 𝒜.IsLocallyOrientable) :
    𝒮.orientationSheafAction k h 1 =
      eqToIso (by congr 2; ext x; simp) ≪≫
        (Sheaf.pullbackIdIso _ (TopCat.of X)).app (𝒜.virtualOrientationSheaf k) := by
  rw [orientationSheafAction_def]
  -- `ThickeningMap.virtualOrientationPullbackData` is an application of `ofIsLocalHomeomorph`,
  -- whose identity law closes the goal
  exact VirtualOrientationPullbackData.ofIsLocalHomeomorph_virtualOrientationSheafIso_id
    (eg := by ext x; simp) (eφ := fun I ↦ by ext x; simp)
    (eψ := fun I ↦ by ext x; simp) ..

/-- **The action of the circle on the virtual orientation sheaf at `z * w`.** Since
`(z * w) • x = z • w • x`, the isomorphism `orientationSheafAction` at `z * w` is the
identification of the pullback of `𝔬_X` along `(z * w) • ·` with the pullback along `w • ·` of
its pullback along `z • ·` (`TopCat.Sheaf.pullbackCompIsoOfEq`), followed by the pullback along
`w • ·` of `orientationSheafAction` at `z`, and then by `orientationSheafAction` at `w`. -/
theorem orientationSheafAction_mul (h : 𝒜.IsLocallyOrientable) (z w : Circle) :
    𝒮.orientationSheafAction k h (z * w) =
      (Sheaf.pullbackCompIsoOfEq _ (by ext x; simp [mul_smul])).symm.app
          (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (Homeomorph.smul w : X ≃ₜ X).toContinuousMap)).mapIso
          (𝒮.orientationSheafAction k h z) ≪≫
        𝒮.orientationSheafAction k h w := by
  simp only [orientationSheafAction_def]
  -- `ThickeningMap.virtualOrientationPullbackData` is an application of `ofIsLocalHomeomorph`,
  -- whose composition law closes the goal
  exact VirtualOrientationPullbackData.ofIsLocalHomeomorph_virtualOrientationSheafIso_comp
    (eφ := fun I ↦ by ext x; simp) (eψ := fun I ↦ by ext x; simp) ..

end SymplecticGeometry.CircleEquivariantAtlas

end
