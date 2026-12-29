/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap

/-!
# The regular loci and regular zero sets of a shrinking

Let `S : 𝒜'.Shrinking 𝒜` be a shrinking of implicit atlases
(`TauCeti.ImplicitAtlas.Core.Shrinking`, in `SymplecticGeometry.Topology.ImplicitAtlas.Shrinking`),
with open embeddings `ι_I : X'_I → X_I` of the thickenings. A shrinking is a map of thickenings
over the identity of `X` (`TauCeti.ImplicitAtlas.Core.Shrinking.toThickeningMap`), so the maps
of the regular loci `X'_I^reg → X_I^reg`, of the regular zero sets `Z'_I → Z_I` and, for `I ⊆ J`,
of the slices over the regular loci at `I`, together with their equivariance, membership and
`TopCat` squares, are those of `S.toThickeningMap`
(`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap`): `S.toThickeningMap.regLocusMap`,
`S.toThickeningMap.regZeroSetMap`, `S.toThickeningMap.regLocusSliceMap` and
`S.toThickeningMap.regZeroSetSliceMap`.

This file keeps what holds for a shrinking and not for a general map of thickenings: the four
maps are open embeddings, since the `ι_I` are
(`TauCeti.ImplicitAtlas.Core.Shrinking.isOpenEmbedding_regLocusMap`,
`TauCeti.ImplicitAtlas.Core.Shrinking.isOpenEmbedding_regZeroSetMap`,
`TauCeti.ImplicitAtlasWithBoundary.Shrinking.isOpenEmbedding_regLocusSliceMap`,
`TauCeti.ImplicitAtlasWithBoundary.Shrinking.isOpenEmbedding_regZeroSetSliceMap`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 4.1.3 (the sheaves on the regular zero sets)
  and §5.2 (shrinkings).
-/

public section

open Topology

universe w

namespace TauCeti.ImplicitAtlas.Core.Shrinking

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}
  (S : 𝒜'.Shrinking 𝒜)

/-- The map `X'_I^reg → X_I^reg` of a shrinking is an open embedding. -/
theorem isOpenEmbedding_regLocusMap (I : Finset A) :
    IsOpenEmbedding (S.toThickeningMap.regLocusMap I) :=
  S.toThickeningMap.isOpenEmbedding_regLocusMap (S.isOpenEmbedding_toThickeningMap I)

/-- The map `Z'_I → Z_I` of a shrinking is an open embedding. -/
theorem isOpenEmbedding_regZeroSetMap (I : Finset A) :
    IsOpenEmbedding (S.toThickeningMap.regZeroSetMap I) :=
  S.toThickeningMap.isOpenEmbedding_regZeroSetMap (S.isOpenEmbedding_toThickeningMap I)

end TauCeti.ImplicitAtlas.Core.Shrinking

/-! ### The slices over the regular loci -/

namespace TauCeti.ImplicitAtlasWithBoundary.Shrinking

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X bd d} (S : 𝒜'.Shrinking 𝒜)

/-- For `I ⊆ J`, the map of the slices of the regular loci of a shrinking is an open embedding. -/
theorem isOpenEmbedding_regLocusSliceMap {I J : Finset A} (h : I ⊆ J) :
    IsOpenEmbedding (S.toThickeningMap.regLocusSliceMap h) :=
  S.toThickeningMap.isOpenEmbedding_regLocusSliceMap h (S.isOpenEmbedding_toThickeningMap J)

/-- For `I ⊆ J`, the map `W'_IJ → W_IJ` of a shrinking is an open embedding. -/
theorem isOpenEmbedding_regZeroSetSliceMap {I J : Finset A} (h : I ⊆ J) :
    IsOpenEmbedding (S.toThickeningMap.regZeroSetSliceMap h) :=
  S.toThickeningMap.isOpenEmbedding_regZeroSetSliceMap h (S.isOpenEmbedding_toThickeningMap J)

end TauCeti.ImplicitAtlasWithBoundary.Shrinking

end
