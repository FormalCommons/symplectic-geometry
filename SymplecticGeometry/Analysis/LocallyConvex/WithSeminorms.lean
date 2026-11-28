/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms
import SymplecticGeometry.Topology.Algebra.Monoid.Tube

/-!
# A tube lemma for graphs, with a seminorm

Let `f : X → E` be a continuous map into a polynormable space, and `O ⊆ X × E` an open set that
contains the graph of `f` over a compact set `s`. Then one continuous seminorm `q` on `E` has
`(x, f x + v) ∈ O` for every `x ∈ s` and every `v` with `q v < 1`
(`IsCompact.exists_continuous_seminorm_forall_add_mem`). It follows from
`IsCompact.eventually_forall_add_mem` through the basis of Mathlib's
`PolynormableSpace.hasBasis_zero_ball`. Over `ℝ` such a ball is convex, which is how the lemma
serves to glue local approximations with a partition of unity.
-/

public section

variable {E X : Type*} [TopologicalSpace X]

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
