/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart

/-!
# The action of `Γ_I` on the orientation sheaf of the regular locus

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`) whose
thickenings `X_I` live in a universe `Type w`. The group `Γ_I = ∏_(α ∈ I) Γ_α` acts on `X_I` by
homeomorphisms and maps the regular locus `X_I^reg` to itself, so it acts on `X_I^reg`:
`TauCeti.ImplicitAtlas.Core.regLocusAct`, stated for the data `TauCeti.ImplicitAtlas.Core` that
implicit atlases with and without boundary share.

With the charts `TauCeti.ImplicitAtlasWithBoundary.regLocusChartedSpace` of `X_I^reg`, the
transport of the orientation sheaf along these homeomorphisms is a `Γ_I`-equivariant structure,
in the sense of `SymplecticGeometry.EquivariantStructure`, on the orientation sheaf of `X_I^reg`:
`TauCeti.ImplicitAtlasWithBoundary.regLocusOrientationSheafEquivariantStructure`, the case of
`SymplecticGeometry.orientationSheafEquivariantStructure` for this action. The fields `iso_one`
and `iso_mul` of the structure are its conditions on the identity and on products. Neither local
orientability nor the invertibility of the orders of the groups `Γ_α` is assumed.

The other action of `Γ_I` that the orientation sheaf of the atlas is built from, on the
orientation line `k ⊗ o_(E_I)` of the obstruction space `E_I = ∏_(α ∈ I) E_α`, is Tau Ceti's:
`((Representation.externalPi fun α : I ↦ ρ α).orientation).baseChange k`, the scalar extension
of `Representation.orientation`, which acts by maps of pairs on the integral orientation line
`TauCeti.orientationModule`, free of rank one (`TauCeti.orientationModule.instInvertible`). As a
representation it satisfies the identity and composition laws by `map_one` and `map_mul`. Its
dual is `Representation.dualOrientationLine`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.1.1,
  4.1.3 and A.6.2.
-/

public section

noncomputable section

open SymplecticGeometry

universe w

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-- Each element of `Γ_I` maps the regular locus `X_I^reg` to itself. -/
theorem mapsTo_act_regLocus (I : Finset A) (g : (α : I) → Γ α) :
    Set.MapsTo (act I g) (𝒜.regLocus I) (𝒜.regLocus I) :=
  fun x hx ↦ 𝒜.act_mem_regLocus I g x hx

/-- The action of `Γ_I` on the regular locus `X_I^reg` by homeomorphisms: the restriction of its
action on `X_I`, which maps `X_I^reg` to itself. -/
def regLocusAct (I : Finset A) : ((α : I) → Γ α) →* (𝒜.regLocus I ≃ₜ 𝒜.regLocus I) :=
  (act I).restrictHomeomorph (𝒜.regLocus I) fun g ↦ 𝒜.mapsTo_act_regLocus I g

/-- The action of `Γ_I` on `X_I^reg` is the restriction of its action on `X_I`. -/
theorem regLocusAct_def (I : Finset A) :
    𝒜.regLocusAct I =
      (act I).restrictHomeomorph (𝒜.regLocus I) fun g ↦ 𝒜.mapsTo_act_regLocus I g :=
  (rfl)

/-- An element `g` of `Γ_I` acts on `X_I^reg` as it acts on `X_I`. -/
@[simp]
theorem regLocusAct_apply_coe (I : Finset A) (g : (α : I) → Γ α) (x : 𝒜.regLocus I) :
    (𝒜.regLocusAct I g x : T I) = act I g x := by
  rw [regLocusAct_def, MonoidHom.restrictHomeomorph_apply_coe]

end TauCeti.ImplicitAtlas.Core

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

variable (k : Type w) [Ring k]

/-- **The `Γ_I`-equivariant structure of the orientation sheaf of the regular locus** `X_I^reg`,
for its charts `regLocusChartedSpace I`: the isomorphism of `g` is the transport of the
orientation sheaf along the homeomorphism of `X_I^reg` by which `g` acts. -/
def regLocusOrientationSheafEquivariantStructure (I : Finset A) :
    letI := 𝒜.regLocusChartedSpace I
    EquivariantStructure (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
      (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) :=
  letI := 𝒜.regLocusChartedSpace I
  orientationSheafEquivariantStructure k _ (𝒜.regLocusAct I)

/-- The equivariant structure of the orientation sheaf of `X_I^reg` is the one of
`SymplecticGeometry.orientationSheafEquivariantStructure`, for the action `regLocusAct I`. -/
theorem regLocusOrientationSheafEquivariantStructure_def (I : Finset A) :
    𝒜.regLocusOrientationSheafEquivariantStructure k I =
      letI := 𝒜.regLocusChartedSpace I
      orientationSheafEquivariantStructure k _ (𝒜.regLocusAct I) :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary
