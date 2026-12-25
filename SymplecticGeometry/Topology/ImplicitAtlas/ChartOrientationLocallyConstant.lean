/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Boundary
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
import SymplecticGeometry.CategoryTheory.Sites.LocallyConstant.Ihom
import SymplecticGeometry.Topology.Sheaves.Equivariant.LocallyConstant
import SymplecticGeometry.Topology.Sheaves.Restrict.Basic

/-!
# The chart orientation sheaf of a locally orientable atlas is locally constant

Let `𝒜` be an implicit atlas with boundary, `k` a commutative ring and `I` a finite set of
indices. The orientation sheaf `𝓛_I = chartOrientationSheaf 𝒜 k I` of the chart at `I` is the
sheaf on the regular footprint `V_I` of the `Γ_I`-invariant sections of the pushforward, along the
footprint map `p : Z_I → V_I`, of the `Γ_I`-equivariant sheaf `𝓕_I = o_(X_I^reg) ⊗ o_(E_I)^∨` on
the regular zero set `Z_I`. This file shows that `𝓛_I` is locally constant with value `k` when
the atlas is locally orientable:

* the restriction `regZeroSetOrientationSheaf 𝒜 k I` of the orientation sheaf of `X_I^reg` to
  `Z_I` is locally constant with value `k`, as the pullback
  (`CategoryTheory.Sheaf.IsLocallyConstantIn.pullback`) of the orientation sheaf of `X_I^reg`
  (`SymplecticGeometry.orientationSheaf_isLocallyConstant`);
* the twist by the orientation line `k ⊗ o_(E_I)` keeps this, since that line is free of rank one
  over `k`, with basis the scalar extension of `TauCeti.orientationModuleBasis`
  (`CategoryTheory.Sheaf.IsLocallyConstantIn.sheafCompose_ihom`);
* the footprint map is open (`TauCeti.ImplicitAtlas.Core.isOpenMap_regZeroSetFootprint`) and onto
  (`TauCeti.ImplicitAtlas.Core.surjective_regZeroSetFootprint`), its fibres are `Γ_I`-orbits
  (`exists_restrictAction_eq_of_regZeroSetFootprint_eq`), `Z_I` is Hausdorff and `Γ_I` finite,
  and for a locally orientable atlas the stabilizers act on the stalks of `𝓕_I` by the identity
  (`IsLocallyOrientable.stalkAction_regZeroSetOrientationEquivariantStructure`). So the sheaf of
  invariant sections is locally constant
  (`SymplecticGeometry.EquivariantStructure.isLocallyConstantIn_invariantPushforward`).

Nothing is asked of the orders of the groups `Γ_α` in `k`.

## Main results

* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOrientationSheaf_isLocallyConstant`: the
  orientation sheaf of `X_I^reg` restricted to `Z_I` is locally constant with value `k`.
* `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.chartOrientationSheaf_isLocallyConstant`:
  for a locally orientable atlas, the chart orientation sheaf `𝓛_I` is locally constant with
  value `k`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions
  4.1.1–4.1.3 and A.6.2.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace TensorProduct SymplecticGeometry

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]

/-- The restriction `regZeroSetOrientationSheaf 𝒜 k I` of the orientation sheaf of the regular
locus `X_I^reg` to the regular zero set `Z_I` is locally constant with value `k`. -/
theorem regZeroSetOrientationSheaf_isLocallyConstant (I : Finset A) :
    (𝒜.regZeroSetOrientationSheaf k I).IsLocallyConstantIn
      (Opens.grothendieckTopology (TopCat.of (𝒜.regZeroSet I)))
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure := by
  let := 𝒜.regLocusChartedSpace I
  rw [regZeroSetOrientationSheaf_def]
  exact (orientationSheaf_isLocallyConstant k _ _).pullback _

/-- **The chart orientation sheaf is locally constant.** For a locally orientable implicit atlas
with boundary `𝒜` and a commutative ring `k`, the orientation sheaf `chartOrientationSheaf 𝒜 k I`
of the chart at `I`, on the regular footprint `V_I`, is locally constant with value `k`. -/
theorem IsLocallyOrientable.chartOrientationSheaf_isLocallyConstant
    {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} (h : 𝒜.IsLocallyOrientable) (I : Finset A) :
    (𝒜.chartOrientationSheaf k I).IsLocallyConstantIn
      (Opens.grothendieckTopology (TopCat.of (𝒜.footprint I)))
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure := by
  -- the orientation line `k ⊗ o(E_I)` is free of rank one over `k`
  let e : ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)) ≅ 𝟙_ (ModuleCat.{w} k) :=
    (((orientationModuleBasis ((α : I) → E α)).baseChange k).equivFun.trans
      (LinearEquiv.funUnique Unit k k)).toModuleIso
  rw [chartOrientationSheaf_def]
  exact EquivariantStructure.isLocallyConstantIn_invariantPushforward _ _ _
    (𝒜.isOpenMap_regZeroSetFootprint I) (𝒜.surjective_regZeroSetFootprint I)
    (fun _ _ hyz ↦ 𝒜.exists_restrictAction_eq_of_regZeroSetFootprint_eq hyz)
    (fun hg ↦ h.stalkAction_regZeroSetOrientationEquivariantStructure k hg)
    ((𝒜.regZeroSetOrientationSheaf_isLocallyConstant k I).sheafCompose_ihom e)

end TauCeti.ImplicitAtlasWithBoundary

end
