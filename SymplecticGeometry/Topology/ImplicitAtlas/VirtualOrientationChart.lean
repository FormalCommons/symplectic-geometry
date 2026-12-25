/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ChartOrientationPullback
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualOrientationSheaf
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Descent
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
import SymplecticGeometry.Topology.Sheaves.Restrict.Basic
import SymplecticGeometry.Topology.Sheaves.Restrict.IsOpen

/-!
# The virtual orientation sheaf on the charts

Let `𝒜` be an implicit atlas with boundary on `X`, `k` a commutative ring and `I` a finite set of
indices, with regular footprint `V_I`, regular zero set `Z_I` and footprint map
`p : Z_I → V_I`. Pulled back along `ψ_I : Z_I → X`, the map `p` followed by the inclusion
`ι_I : V_I → X`, the virtual orientation sheaf `𝔬_X = virtualOrientationSheaf 𝒜 k` of a locally
orientable atlas is the sheaf `𝓕_I = o_(X_I^reg) ⊗ o_(E_I)^∨` of
`regZeroSetOrientationEquivariantStructure 𝒜 k I` on `Z_I`, by an isomorphism that commutes with
the action of `Γ_I`.

The isomorphism is a composite of four:

* `ψ_I^* 𝔬_X ≅ p^* ι_I^* 𝔬_X`, Tau Ceti's `TopCat.Sheaf.pullbackCompIsoOfEq`;
* `ι_I^* 𝔬_X ≅ 𝓛_I`, with `𝓛_I = chartOrientationSheaf 𝒜 k I`
  (`virtualOrientationSheafFootprintPullbackIso`): Mathlib's
  `Topology.IsOpenEmbedding.sheafPullbackIso` takes the pullback along the open inclusion to the
  restriction to `V_I`, `virtualOrientationSheafFootprintIso` compares the restrictions of `𝔬_X`
  and of `ι_I_* 𝓛_I`, and `IsOpen.sheafRestrictPushforwardIso` the latter with `𝓛_I`;
* its pullback along `p`;
* `p^* 𝓛_I ≅ 𝓕_I`, `chartOrientationSheafPullbackIso`, the one step that uses local
  orientability.

For the equivariance, `Γ_I` acts trivially on `V_I` and on `X`, and `ψ_I^* 𝔬_X` carries the
structure `SymplecticGeometry.EquivariantStructure.pullbackTrivial`. The first map is equivariant
by `SymplecticGeometry.EquivariantStructure.isHom_pullbackCompIsoOfEq_inv_app_pullback_trivial`,
the pullback along `p` of any morphism of sheaves on `V_I` by
`SymplecticGeometry.EquivariantStructure.isHom_trivial` and `IsHom.pullback`, and the last by
`isHom_chartOrientationSheafPullbackIso_hom`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafFootprintPullbackIso`: the pullback of
  `𝔬_X` to the regular footprint `V_I` is `chartOrientationSheaf 𝒜 k I`, for every atlas.
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafChartIso`: for a locally orientable
  atlas, the isomorphism `ψ_I^* 𝔬_X ≅ o_(X_I^reg) ⊗ o_(E_I)^∨` on `Z_I`.
* `TauCeti.ImplicitAtlasWithBoundary.virtualOrientationSheafChartIso_equivariant`: it commutes
  with the action of `Γ_I`.

Neither the invertibility of the orders of the groups `Γ_α` nor any hypothesis on `X` is used.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions
  4.1.1–4.1.3 and A.6.2.
-/

public section

open CategoryTheory Opposite TopCat TopologicalSpace SymplecticGeometry
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]

/-- **The virtual orientation sheaf on a regular footprint.** The pullback of the virtual
orientation sheaf `virtualOrientationSheaf 𝒜 k` along the inclusion of the regular footprint `V_I`
into `X` is the chart orientation sheaf `chartOrientationSheaf 𝒜 k I`: the pullback along the open
inclusion is the restriction to `V_I` (`Topology.IsOpenEmbedding.sheafPullbackIso`), which
`virtualOrientationSheafFootprintIso` identifies with the restriction of the pushforward of
`chartOrientationSheaf 𝒜 k I` to `X`, that is with `chartOrientationSheaf 𝒜 k I`
(`IsOpen.sheafRestrictPushforwardIso`). -/
noncomputable def virtualOrientationSheafFootprintPullbackIso (I : Finset A) :
    (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj
        (𝒜.virtualOrientationSheaf k) ≅ 𝒜.chartOrientationSheaf k I :=
  ((⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ : Opens (TopCat.of X)).isOpenEmbedding_ofHomVal
      |>.sheafPullbackIso (ModuleCat.{w} k)).app (𝒜.virtualOrientationSheaf k) ≪≫
    𝒜.virtualOrientationSheafFootprintIso k I ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ subset_rfl ≪≫
    (𝒜.isOpen_footprint I).sheafRestrictPushforwardIso _

/-- `virtualOrientationSheafFootprintPullbackIso` is `Topology.IsOpenEmbedding.sheafPullbackIso`,
followed by `virtualOrientationSheafFootprintIso` and `IsOpen.sheafRestrictPushforwardIso`. -/
theorem virtualOrientationSheafFootprintPullbackIso_def (I : Finset A) :
    𝒜.virtualOrientationSheafFootprintPullbackIso k I =
      ((⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩ : Opens (TopCat.of X)).isOpenEmbedding_ofHomVal
          |>.sheafPullbackIso (ModuleCat.{w} k)).app (𝒜.virtualOrientationSheaf k) ≪≫
        𝒜.virtualOrientationSheafFootprintIso k I ⟨𝒜.footprint I, 𝒜.isOpen_footprint I⟩
          subset_rfl ≪≫
        (𝒜.isOpen_footprint I).sheafRestrictPushforwardIso _ :=
  (rfl)

/-- **The virtual orientation sheaf on a chart.** For a locally orientable atlas with boundary
`𝒜`, the pullback of the virtual orientation sheaf `virtualOrientationSheaf 𝒜 k` along the map
`Z_I → X` from the regular zero set, the footprint map `Z_I → V_I` followed by the inclusion of
`V_I`, is isomorphic to the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of
`regZeroSetOrientationEquivariantStructure 𝒜 k I` on `Z_I`. It commutes with the action of `Γ_I`
(`virtualOrientationSheafChartIso_equivariant`).

Milestone: *Virtual orientation sheaf* (`2JTFD`, `TRYF2@1`), the equivariant isomorphisms of the
virtual orientation sheaf with the sheaves on the charts, without their compatibility with the
maps between the charts. -/
noncomputable def virtualOrientationSheafChartIso (h : 𝒜.IsLocallyOrientable) (I : Finset A) :
    (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.footprint I)))).obj (𝒜.virtualOrientationSheaf k) ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I) :=
  (Sheaf.pullbackCompIsoOfEq _ rfl).symm.app (𝒜.virtualOrientationSheaf k) ≪≫
    (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).mapIso
      (𝒜.virtualOrientationSheafFootprintPullbackIso k I) ≪≫
    𝒜.chartOrientationSheafPullbackIso k h I

/-- `virtualOrientationSheafChartIso` is the inverse of `TopCat.Sheaf.pullbackCompIsoOfEq`,
followed by the pullback along the footprint map of
`virtualOrientationSheafFootprintPullbackIso` and by `chartOrientationSheafPullbackIso`. -/
theorem virtualOrientationSheafChartIso_def (h : 𝒜.IsLocallyOrientable) (I : Finset A) :
    𝒜.virtualOrientationSheafChartIso k h I =
      (Sheaf.pullbackCompIsoOfEq _ rfl).symm.app (𝒜.virtualOrientationSheaf k) ≪≫
        (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).mapIso
          (𝒜.virtualOrientationSheafFootprintPullbackIso k I) ≪≫
        𝒜.chartOrientationSheafPullbackIso k h I :=
  (rfl)

/-- **The chart isomorphisms are equivariant.** The forward map of
`virtualOrientationSheafChartIso` commutes with the action of `Γ_I`, for the equivariant structure
`SymplecticGeometry.EquivariantStructure.pullbackTrivial` on the pullback of
`virtualOrientationSheaf 𝒜 k`, which comes from the trivial action on `X`, and
`regZeroSetOrientationEquivariantStructure 𝒜 k I` on `Z_I`. The inverse is equivariant by
`SymplecticGeometry.EquivariantStructure.IsHom.inv`. -/
theorem virtualOrientationSheafChartIso_equivariant (h : 𝒜.IsLocallyOrientable) (I : Finset A) :
    EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial (𝒜.virtualOrientationSheaf k) _ fun g y ↦ by
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
          𝒜.regZeroSetFootprint_restrictAction I])
      (𝒜.regZeroSetOrientationEquivariantStructure k I)
      (𝒜.virtualOrientationSheafChartIso k h I).hom := by
  rw [virtualOrientationSheafChartIso_def, Iso.trans_hom, Iso.trans_hom]
  exact (EquivariantStructure.isHom_pullbackCompIsoOfEq_inv_app_pullback_trivial _ _
    (𝒜.regZeroSetFootprint_restrictAction I)).comp
      (((EquivariantStructure.isHom_trivial _ _).pullback _ _).comp
        (𝒜.isHom_chartOrientationSheafPullbackIso_hom k h I))

end TauCeti.ImplicitAtlasWithBoundary

end
