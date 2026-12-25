/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow
import Mathlib.Topology.Compactness.Compact

/-!
# Orbits of nearby points over a compact set of times

For a flow `φ` on a topological space, a compact set `K` of times and a set `U` that is a
neighbourhood of `φ t x` for every `t ∈ K`, the orbits of all points near `x` lie in `U` at every
time of `K` (`Flow.eventually_forall_apply_mem_of_isCompact`). This is the tube lemma
`IsCompact.eventually_forall_of_forall_eventually`, applied to the joint continuity of the flow.
Its main use is at a fixed point `c` of `φ`, where the condition reads `U ∈ 𝓝 c`. Tau Ceti makes
the same step inline in the proof of `Flow.lowerSemicontinuousWithinAt_exitTime`
(`TauCeti/Dynamics/Flow/ExitTime.lean`).

For small times the same holds without compactness: points near `x`, moved by times near `0`,
stay in any neighbourhood of `x` (`Flow.eventually_apply_mem_of_mem_nhds`).
-/

public section

open Filter Topology

namespace Flow

variable {τ α : Type*} [TopologicalSpace τ] [AddZero τ] [TopologicalSpace α]

/-- **Orbits of nearby points stay close over a compact set of times.** If `U` is a neighbourhood
of `φ t x` for every time `t` of a compact set `K`, then for every `y` close enough to `x`,
`φ t y ∈ U` for all `t ∈ K`. -/
theorem eventually_forall_apply_mem_of_isCompact (φ : Flow τ α) {x : α} {K : Set τ}
    (hK : IsCompact K) {U : Set α} (hU : ∀ t ∈ K, U ∈ 𝓝 (φ t x)) :
    ∀ᶠ y in 𝓝 x, ∀ t ∈ K, φ t y ∈ U :=
  hK.eventually_forall_of_forall_eventually fun t ht ↦
    (φ.continuous continuous_snd continuous_fst).continuousAt.preimage_mem_nhds (hU t ht)

/-- **Points near `x`, moved by small times, stay near `x`.** If `U` is a neighbourhood of `x`,
then `φ t y ∈ U` for every time `t` near `0` and every point `y` near `x`. -/
theorem eventually_apply_mem_of_mem_nhds (φ : Flow τ α) {x : α} {U : Set α} (hU : U ∈ 𝓝 x) :
    ∀ᶠ p : τ × α in 𝓝 0 ×ˢ 𝓝 x, φ p.1 p.2 ∈ U := by
  rw [← nhds_prod_eq]
  exact (φ.continuous continuous_fst continuous_snd).continuousAt.preimage_mem_nhds
    (by rwa [Flow.map_zero_apply])

end Flow

end
