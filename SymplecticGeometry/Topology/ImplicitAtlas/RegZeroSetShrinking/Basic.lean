/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Shrinking
public import SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Basic

/-!
# The regular loci and regular zero sets of a shrinking

Let `S : 𝒜'.Shrinking 𝒜` be a shrinking of implicit atlases
(`TauCeti.ImplicitAtlas.Core.Shrinking`, in `SymplecticGeometry.Topology.ImplicitAtlas.Shrinking`),
with open embeddings `ι_I : X'_I → X_I` of the thickenings. A shrinking is a map of thickenings
over the identity of `X` (`TauCeti.ImplicitAtlas.Core.Shrinking.toThickeningMap`), so the maps
of the regular loci `X'_I^reg → X_I^reg`, of the regular zero sets `Z'_I → Z_I` and, for `I ⊆ J`,
of the slices over the regular loci at `I`, together with their equivariance, membership and
`TopCat` squares, are those of `S.toThickeningMap`
(`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Basic`): `S.toThickeningMap.regLocusMap`,
`S.toThickeningMap.regZeroSetMap`, `S.toThickeningMap.regLocusSliceMap` and
`S.toThickeningMap.regZeroSetSliceMap`.

This file keeps what holds for a shrinking and not for a general map of thickenings and is used
in the library: the map of the regular loci is an open embedding, since the `ι_I` are
(`TauCeti.ImplicitAtlas.Core.Shrinking.isOpenEmbedding_regLocusMap`). The maps of the regular zero
sets and of the slices are open embeddings too: apply
`TauCeti.ImplicitAtlas.Core.ThickeningMap.isOpenEmbedding_regZeroSetMap`,
`TauCeti.ImplicitAtlas.Core.ThickeningMap.isOpenEmbedding_regLocusSliceMap` or
`TauCeti.ImplicitAtlas.Core.ThickeningMap.isOpenEmbedding_regZeroSetSliceMap` to
`S.isOpenEmbedding_thickeningMap`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 4.1.3 (the sheaves on the regular zero sets)
  and §5.2 (shrinkings).
-/

public section

open Topology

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
  S.toThickeningMap.isOpenEmbedding_regLocusMap (S.isOpenEmbedding_thickeningMap I)

end TauCeti.ImplicitAtlas.Core.Shrinking

end
