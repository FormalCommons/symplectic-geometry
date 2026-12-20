/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Chart
public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# The manifold boundary of a regular locus inside the boundary thickening

Let `𝒜` be an implicit atlas with boundary (`TauCeti.ImplicitAtlasWithBoundary`, Pardon,
Definition 3.2.1), and give the regular locus `X_I^reg` its charts
`TauCeti.ImplicitAtlasWithBoundary.regLocusChartedSpace I`, modelled with corners by
`SymplecticGeometry.modelWithCornersHalfSpaceOrSelf (regLocusDim I)`. Its manifold boundary is
`X_I^reg ∩ ∂X_I` (`TauCeti.ImplicitAtlasWithBoundary.boundary_regLocus`), so it maps into the
thickening `∂X_I` of the boundary atlas (`TauCeti.ImplicitAtlasWithBoundary.boundaryAtlas`,
Pardon, Definition 3.2.3). This file shows that this map identifies the manifold boundary of
`X_I^reg`, with the action of `Γ_I`, with an open invariant subset of `∂X_I`, the regular locus
of the boundary atlas at `I`. It is the comparison through which the stalks on the boundary of
the orientation sheaf of `X_I^reg` (Pardon, Definition A.6.2) are read in the local homology of
`∂X_I`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryInclusion I`: the map from the manifold
  boundary of `X_I^reg` to `∂X_I`, `x ↦ x`.
* `TauCeti.ImplicitAtlasWithBoundary.isOpenEmbedding_regLocusBoundaryInclusion`: it is an open
  embedding.
* `TauCeti.ImplicitAtlasWithBoundary.range_regLocusBoundaryInclusion`: its range is the regular
  locus `𝒜.boundaryAtlas.regLocus I` of the boundary atlas.
* `TauCeti.ImplicitAtlasWithBoundary.regLocusBoundaryInclusion_act`: it commutes with the actions
  of `Γ_I`, the restriction to the manifold boundary
  (`Homeomorph.restrictModelWithCornersBoundary`) of the action on `X_I^reg`, and the action
  of the boundary atlas on `∂X_I`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1,
  3.2.3 and A.6.2.
-/

public section

open Set Topology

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

/-- The map from the manifold boundary of the regular locus `X_I^reg`, for its charts
`regLocusChartedSpace I`, to the boundary `∂X_I` of the thickening, the thickening of the boundary
atlas at `I`. It sends a point to itself: the manifold boundary of `X_I^reg` is `X_I^reg ∩ ∂X_I`
(`boundary_regLocus`). -/
def regLocusBoundaryInclusion (I : Finset A) :
    @ModelWithCorners.boundary _ _ _ _ _ _ _ (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
      (𝒜.regLocus I) _ (𝒜.regLocusChartedSpace I) → 𝒜.boundary I :=
  fun x ↦ ⟨x.val, by simpa [boundary_regLocus] using x.property⟩

/-- The map from the manifold boundary of `X_I^reg` to `∂X_I` sends a point to itself. -/
@[simp]
theorem coe_regLocusBoundaryInclusion_apply (I : Finset A)
    (x : @ModelWithCorners.boundary _ _ _ _ _ _ _
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocus I) _
      (𝒜.regLocusChartedSpace I)) :
    (𝒜.regLocusBoundaryInclusion I x : T I) = x :=
  (rfl)

/-- The range of the map from the manifold boundary of `X_I^reg` to `∂X_I` is the regular locus
of the boundary atlas at `I`, the points of `∂X_I` that lie in `X_I^reg`. -/
theorem range_regLocusBoundaryInclusion (I : Finset A) :
    range (𝒜.regLocusBoundaryInclusion I) = 𝒜.boundaryAtlas.regLocus I := by
  rw [regLocus_boundaryAtlas]
  ext y
  refine ⟨?_, fun hy ↦ ⟨⟨⟨y, hy⟩, ?_⟩, rfl⟩⟩
  · rintro ⟨x, rfl⟩
    exact x.val.property
  · simp [boundary_regLocus, y.property]

/-- **The manifold boundary of `X_I^reg` is an open subset of `∂X_I`**: the map from the manifold
boundary of the regular locus `X_I^reg` to the boundary `∂X_I` of the thickening is an open
embedding. -/
theorem isOpenEmbedding_regLocusBoundaryInclusion (I : Finset A) :
    IsOpenEmbedding (𝒜.regLocusBoundaryInclusion I) := by
  refine (isOpenEmbedding_iff _).2 ⟨?_, ?_⟩
  · refine IsEmbedding.subtypeVal.of_comp_iff.1 ?_
    rw [show Subtype.val ∘ 𝒜.regLocusBoundaryInclusion I = Subtype.val ∘ Subtype.val from
      funext (𝒜.coe_regLocusBoundaryInclusion_apply I)]
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  · rw [range_regLocusBoundaryInclusion, regLocus_boundaryAtlas]
    exact (𝒜.isOpen_regLocus I).preimage continuous_subtypeVal

/-- **The map from the manifold boundary of `X_I^reg` to `∂X_I` is equivariant.** It intertwines
the restriction to the manifold boundary (`Homeomorph.restrictModelWithCornersBoundary`) of the
action of `g ∈ Γ_I` on `X_I^reg` with the action of `g` on `∂X_I` of the boundary atlas. -/
theorem regLocusBoundaryInclusion_act (I : Finset A) (g : (α : I) → Γ α)
    (x : @ModelWithCorners.boundary _ _ _ _ _ _ _
      (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) (𝒜.regLocus I) _
      (𝒜.regLocusChartedSpace I)) :
    letI := 𝒜.regLocusChartedSpace I
    𝒜.regLocusBoundaryInclusion I
        (Homeomorph.restrictModelWithCornersBoundary
          (ImplicitAtlas.restrictAct act 𝒜.regLocus 𝒜.act_mem_regLocus I g)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)) rfl x) =
      ImplicitAtlas.restrictAct act 𝒜.boundary 𝒜.act_mem_boundary I g
        (𝒜.regLocusBoundaryInclusion I x) := by
  ext
  simp

end TauCeti.ImplicitAtlasWithBoundary

end
