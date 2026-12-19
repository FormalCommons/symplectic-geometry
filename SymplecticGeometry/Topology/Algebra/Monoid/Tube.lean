/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Compactness.Compact
import SymplecticGeometry.Topology.Compactness.Compact

/-!
# A tube lemma for graphs, with a uniform additive margin

Let `f : X → E` be a continuous map into a space with a zero and a continuous addition, and
`O ⊆ X × E` an open set that contains the graph of `f` over a compact set `s`. Then `O` contains
`(x, f x + v)` for every `x ∈ s` and every `v` close enough to `0`, uniformly in `x`
(`IsCompact.eventually_forall_add_mem`). This is the tube lemma
`IsCompact.isOpen_setOfPred_forall_prodMk_mem`, applied to the preimage of `O` under the map
`(v, x) ↦ (x, f x + v)`.
-/

public section

open Filter Topology

variable {E X : Type*} [TopologicalSpace X]

/-- **A tube lemma for graphs.** If an open set `O ⊆ X × E` contains the graph of a continuous
map `f : X → E` over a compact set `s`, then `(x, f x + v) ∈ O` for every `x ∈ s` and every `v`
close enough to `0`. -/
theorem IsCompact.eventually_forall_add_mem [AddZeroClass E] [TopologicalSpace E]
    [ContinuousAdd E] {s : Set X} (hs : IsCompact s) {f : X → E} (hf : Continuous f)
    {O : Set (X × E)} (hO : IsOpen O) (hfO : ∀ x ∈ s, (x, f x) ∈ O) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ x ∈ s, (x, f x + v) ∈ O := by
  have hΦ : Continuous fun z : E × X ↦ (z.2, f z.2 + z.1) :=
    continuous_snd.prodMk ((hf.comp continuous_snd).add continuous_fst)
  exact (hs.isOpen_setOfPred_forall_prodMk_mem (hΦ.isOpen_preimage O hO)).mem_nhds
    fun x hx ↦ by simpa using hfO x hx

end
