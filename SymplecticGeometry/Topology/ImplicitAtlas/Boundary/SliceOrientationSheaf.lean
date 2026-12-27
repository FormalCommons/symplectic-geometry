/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.RegLocusOrientation

/-!
# The slice of the boundary atlas and the boundary slice of the regular locus

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`, Pardon,
Definition 3.2.1), `𝒜'` its boundary atlas (`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`,
Pardon, Definition 3.2.3), and `I ⊆ J`. Where `halfSpaceFunctionalOrZero (regLocusDim J)` is
nonzero, `φ_J = regLocusBoundaryHomeomorph J` identifies the manifold boundary `∂X_J^reg`
with the regular locus `X'_J^reg` of `𝒜'`. This file compares, along `φ_J`, the normal
coordinates of the slice of `𝒜'` over `X'_I^reg` and of the boundary slice
`{x : ∂X_J^reg | ↑x ∈ regLocusSlice h}` of `𝒜`, from which their slice isomorphisms of
orientation sheaves (`SymplecticGeometry.IsNormalCoordinate.sliceOrientationSheafIso`) are
built.

## Main results

* `kuranishiSdiff_boundaryAtlas_comp_regLocusBoundaryHomeomorph`: the normal coordinate
  `s_(J∖I)` of the slice of `𝒜'`, composed with `φ_J`, is the restriction to `∂X_J^reg` of
  the normal coordinate `s_(J∖I)` of the slice of `𝒜`. This is the hypothesis `hν` of
  `SymplecticGeometry.IsNormalCoordinate`'s lemma
  `pullback_map_sliceOrientationSheafIso_comp_orientationSheafPullbackIsoOfFinrankEq` for
  `φ_J`, with the identity as the linear equivalence `L`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  and 3.2.3.
-/

public section

open Set

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

open SymplecticGeometry

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- **The normal coordinates of the two slices agree along `regLocusBoundaryHomeomorph`.** Where
`halfSpaceFunctionalOrZero (regLocusDim J)` is nonzero, the extra obstruction `s_(J∖I)` of the
boundary atlas on its regular locus at `J`, composed with `regLocusBoundaryHomeomorph J`, is the
restriction of the extra obstruction `s_(J∖I)` of `𝒜` to the manifold boundary of `X_J^reg`. -/
theorem kuranishiSdiff_boundaryAtlas_comp_regLocusBoundaryHomeomorph (I J : Finset A)
    (hf : halfSpaceFunctionalOrZero.{w} (𝒜.regLocusDim J) ≠ 0) :
    letI := 𝒜.regLocusChartedSpace J
    (fun x : ((halfSpaceFunctionalOrZero (𝒜.regLocusDim J)).halfSpaceModelWithCorners hf).boundary
        (𝒜.regLocus J) ↦ kuranishiSdiff 𝒜.kuranishi I J (x : 𝒜.regLocus J)) =
      (fun y : 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.regLocus J ↦
        kuranishiSdiff 𝒜.boundaryAtlas.toImplicitAtlasWithBoundary.kuranishi I J y) ∘
        𝒜.regLocusBoundaryHomeomorph J hf := by
  funext x
  simp only [Function.comp_apply, ImplicitAtlas.kuranishi_toImplicitAtlasWithBoundary]
  funext α
  rw [kuranishiSdiff_apply, kuranishiSdiff_apply, kuranishi_boundaryAtlas,
    coe_regLocusBoundaryHomeomorph_apply]

end TauCeti.ImplicitAtlasWithBoundary

end
