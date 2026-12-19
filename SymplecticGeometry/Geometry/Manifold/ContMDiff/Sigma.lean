/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Sigma

/-!
# Smooth maps on a product with a disjoint union

Tau Ceti's `TauCeti/Geometry/Manifold/ContMDiff/Sigma.lean` checks the smoothness of a map out of
a disjoint union `Σ i, M i` on each component (`TauCeti.contMDiff_sigma_iff`). This file does the
same for a map out of a product `N × Σ i, M i`, such as a family of maps out of a disjoint union
parametrized by `N`: near `(a, ⟨i, x⟩)` the product is read through `Prod.map id (Sigma.mk i)`,
which is a local diffeomorphism by Tau Ceti's `TauCeti.isLocalDiffeomorph_sigmaMk`, and
`IsLocalDiffeomorphAt.contMDiffAt_comp_prodMap_iff` moves smoothness across it.

## Main results

* `TauCeti.contMDiffAt_prod_sigma_iff`: a map out of `N × Σ i, M i` is `C^n` at `(a, ⟨i, x⟩)`
  exactly when its restriction to `N × M i` is `C^n` at `(a, x)`.
* `TauCeti.contMDiff_prod_sigma_iff`: a map out of `N × Σ i, M i` is `C^n` exactly when its
  restriction to each `N × M i` is.
-/

public section

open scoped ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {ι : Type*} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P] {n : ℕ∞ω}

namespace TauCeti

/-- A map out of `N × Σ i, M i` is `C^n` at `(a, ⟨i, x⟩)` exactly when its restriction to
`N × M i` is `C^n` at `(a, x)`. -/
theorem contMDiffAt_prod_sigma_iff {f : N × (Σ i, M i) → P} {a : N} {i : ι} {x : M i} :
    ContMDiffAt (I'.prod I) I'' n f (a, ⟨i, x⟩) ↔
      ContMDiffAt (I'.prod I) I'' n (fun p : N × M i ↦ f (p.1, ⟨i, p.2⟩)) (a, x) :=
  ((isLocalDiffeomorph_sigmaMk (I := I) (n := n) i x).contMDiffAt_comp_prodMap_iff le_rfl).symm

/-- A map out of `N × Σ i, M i` is `C^n` exactly when its restriction to each `N × M i` is. -/
theorem contMDiff_prod_sigma_iff {f : N × (Σ i, M i) → P} :
    ContMDiff (I'.prod I) I'' n f ↔
      ∀ i, ContMDiff (I'.prod I) I'' n fun p : N × M i ↦ f (p.1, ⟨i, p.2⟩) :=
  ⟨fun hf i ⟨a, x⟩ ↦ contMDiffAt_prod_sigma_iff.1 (hf (a, ⟨i, x⟩)),
    fun hf ⟨a, ⟨i, x⟩⟩ ↦ contMDiffAt_prod_sigma_iff.2 (hf i (a, x))⟩

end TauCeti

end
