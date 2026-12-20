/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousOn

/-!
# Punctured neighbourhoods in a disjoint union

In a disjoint union `Σ i, σ i`, the punctured neighbourhoods of a point `⟨i, x⟩` are the images of
the punctured neighbourhoods of `x` in `σ i`, as Mathlib's `Sigma.nhds_mk` says for the
neighbourhoods.

## Main results

* `Sigma.nhdsNE_mk`: the punctured neighbourhoods of a point of a disjoint union.
-/

public section

open Set Filter Topology

namespace Sigma

variable {ι : Type*} {σ : ι → Type*} [∀ i, TopologicalSpace (σ i)]

/-- The punctured neighbourhoods of a point `⟨i, x⟩` of a disjoint union are the images of the
punctured neighbourhoods of `x` in its summand. -/
theorem nhdsNE_mk (i : ι) (x : σ i) :
    𝓝[≠] (⟨i, x⟩ : Sigma σ) = Filter.map (Sigma.mk i) (𝓝[≠] x) := by
  have h : Sigma.mk i ⁻¹' {(⟨i, x⟩ : Sigma σ)}ᶜ = {x}ᶜ := by ext; simp
  rw [← h, IsOpenEmbedding.sigmaMk.map_nhdsWithin_preimage_eq]

end Sigma

end
