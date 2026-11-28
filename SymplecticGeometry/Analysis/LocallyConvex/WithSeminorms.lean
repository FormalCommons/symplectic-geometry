/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# A tube lemma for graphs, with a uniform additive margin

Let `f : X → E` be a continuous map into a space with a zero and a continuous addition, and
`O ⊆ X × E` an open set that contains the graph of `f` over a compact set `s`. Then `O` contains
`(x, f x + v)` for every `x ∈ s` and every `v` close enough to `0`, uniformly in `x`
(`IsCompact.eventually_forall_add_mem`). This is Mathlib's
`IsCompact.eventually_forall_of_forall_eventually`, applied to the map `(v, x) ↦ (x, f x + v)`.

In a polynormable space, the neighbourhood of `0` can be taken to be the open unit ball of one
continuous seminorm `q` (`IsCompact.exists_continuous_seminorm_forall_add_mem`), through the basis
of Mathlib's `PolynormableSpace.hasBasis_zero_ball`. Over `ℝ` such a ball is convex, which is how
the lemma serves to glue local approximations with a partition of unity.
-/

public section

open Set Filter Topology

variable {E X : Type*} [TopologicalSpace X]

/-- **A tube lemma for graphs.** If an open set `O ⊆ X × E` contains the graph of a continuous
map `f : X → E` over a compact set `s`, then `(x, f x + v) ∈ O` for every `x ∈ s` and every `v`
close enough to `0`. -/
theorem IsCompact.eventually_forall_add_mem [AddZeroClass E] [TopologicalSpace E]
    [ContinuousAdd E] {s : Set X} (hs : IsCompact s) {f : X → E} (hf : Continuous f)
    {O : Set (X × E)} (hO : IsOpen O) (hfO : ∀ x ∈ s, (x, f x) ∈ O) :
    ∀ᶠ v in 𝓝 (0 : E), ∀ x ∈ s, (x, f x + v) ∈ O := by
  refine hs.eventually_forall_of_forall_eventually fun x hx ↦ ?_
  have hΦ : Continuous fun z : E × X ↦ (z.2, f z.2 + z.1) :=
    continuous_snd.prodMk ((hf.comp continuous_snd).add continuous_fst)
  exact hΦ.continuousAt.preimage_mem_nhds (hO.mem_nhds (by simpa using hfO x hx))

variable (𝕜 : Type*) [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [PolynormableSpace 𝕜 E]

/-- **A tube lemma for graphs, with a seminorm.** If an open set `O ⊆ X × E` contains the graph of
a continuous map `f : X → E` into a polynormable space over a compact set `s`, then some continuous
seminorm `q` on `E` has `(x, f x + v) ∈ O` for every `x ∈ s` and every `v` with `q v < 1`. -/
theorem IsCompact.exists_continuous_seminorm_forall_add_mem {s : Set X} (hs : IsCompact s)
    {f : X → E} (hf : Continuous f) {O : Set (X × E)} (hO : IsOpen O)
    (hfO : ∀ x ∈ s, (x, f x) ∈ O) :
    ∃ q : Seminorm 𝕜 E, Continuous q ∧ ∀ x ∈ s, ∀ v, q v < 1 → (x, f x + v) ∈ O := by
  have := PolynormableSpace.isTopologicalAddGroup 𝕜 E
  obtain ⟨q, hq, hqO⟩ := (PolynormableSpace.hasBasis_zero_ball 𝕜 E).eventually_iff.1
    (hs.eventually_forall_add_mem hf hO hfO)
  exact ⟨q, hq, fun x hx v hv ↦ hqO (by simpa using hv) x hx⟩

end
