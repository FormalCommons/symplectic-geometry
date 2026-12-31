/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Boundary.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Shrinking
import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.OpenEmbedding

/-!
# Local orientability under shrinking

A shrinking `𝒜' → 𝒜` of implicit atlases
(`TauCeti.ImplicitAtlas.Core.Shrinking`, in
`SymplecticGeometry/Topology/ImplicitAtlas/Shrinking.lean`) consists of equivariant open
embeddings `ι_I : X'_I → X_I` that carry regular zeros of `𝒜'` to regular zeros of `𝒜`, so local
orientability passes from `𝒜` to `𝒜'` by
`TauCeti.ImplicitAtlas.IsLocallyOrientable.of_isOpenEmbedding`. For atlases with boundary, `ι_I`
also satisfies `ι_I⁻¹(∂X_I) = ∂X'_I`, and
`TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.of_isOpenEmbedding` applies.

## Main results

* `TauCeti.ImplicitAtlas.IsLocallyOrientable.of_shrinking`: a shrinking of a locally orientable
  implicit atlas is locally orientable.
* `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.of_shrinking`: the same for atlases with
  boundary.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.1.2 and
  Section 5.2 [Pardon2016].
-/

public section

universe w

namespace TauCeti

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ}

/-- **A shrinking of a locally orientable implicit atlas is locally orientable.** The open
embeddings `ι_I` of a shrinking `𝒜' → 𝒜` commute with the actions and carry regular zeros of
`𝒜'` to regular zeros of `𝒜`. -/
theorem ImplicitAtlas.IsLocallyOrientable.of_shrinking {𝒜 : ImplicitAtlas Γ E ρ T act X d}
    {𝒜' : ImplicitAtlas Γ E ρ T' act' X d} (h : 𝒜.IsLocallyOrientable)
    (S : 𝒜'.toCore.Shrinking 𝒜.toCore) : 𝒜'.IsLocallyOrientable :=
  h.of_isOpenEmbedding S.thickeningMap S.isOpenEmbedding_thickeningMap
    (fun I g z ↦ (S.thickeningMap_act I g z).symm) S.regLocus_subset_preimage_regLocus
    fun _ _ hx₀ ↦ S.thickeningMap_mem_kuranishiZeroSet_iff.2 hx₀

/-- **A shrinking of a locally orientable implicit atlas with boundary is locally orientable.**
The open embeddings `ι_I` of a shrinking `𝒜' → 𝒜` commute with the actions, carry regular zeros
of `𝒜'` to regular zeros of `𝒜`, and satisfy `ι_I⁻¹(∂X_I) = ∂X'_I`. -/
theorem ImplicitAtlasWithBoundary.IsLocallyOrientable.of_shrinking {bd : Set X}
    {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
    {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X bd d} (h : 𝒜.IsLocallyOrientable)
    (S : 𝒜'.Shrinking 𝒜) : 𝒜'.IsLocallyOrientable :=
  h.of_isOpenEmbedding S.thickeningMap S.isOpenEmbedding_thickeningMap
    (fun I g z ↦ (S.thickeningMap_act I g z).symm) S.regLocus_subset_preimage_regLocus
    (fun _ _ hx₀ ↦ S.thickeningMap_mem_kuranishiZeroSet_iff.2 hx₀)
    fun _ _ ↦ S.thickeningMap_mem_boundary_iff

end TauCeti

end
