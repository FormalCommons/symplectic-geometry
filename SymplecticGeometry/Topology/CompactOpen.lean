/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.CompactOpen

/-!
# Convergence in the compact-open topology from joint convergence

A complement to Mathlib's `Mathlib/Topology/CompactOpen.lean`: a family of continuous maps
`F a : C(X, Y)` converges to `f` along a filter `l` in the compact-open topology as soon as
`F a x'` tends to `f x` when `a` tends along `l` and `x'` to `x` together, for every `x`
(`ContinuousMap.tendsto_nhds_of_forall_tendsto_prod`). The proof covers each compact set by
finitely many of the neighbourhoods that this joint convergence gives
(`IsCompact.mem_prod_nhdsSet_of_forall`).
-/

public section

open Filter Set Topology

namespace ContinuousMap

variable {α X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Joint convergence implies convergence in the compact-open topology.** If `F a x'` tends to
`f x` as `a` tends along `l` and `x'` to `x` together, for every `x`, then `F a` tends to `f`
along `l` in `C(X, Y)`. -/
theorem tendsto_nhds_of_forall_tendsto_prod {l : Filter α} {F : α → C(X, Y)} {f : C(X, Y)}
    (h : ∀ x, Tendsto (fun p : α × X ↦ F p.1 p.2) (l ×ˢ 𝓝 x) (𝓝 (f x))) :
    Tendsto F l (𝓝 f) := by
  rw [tendsto_nhds_compactOpen]
  intro K hK U hU hKU
  -- Near each point of `K`, the maps eventually take values in `U`; `K` is compact.
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1
    (hK.mem_prod_nhdsSet_of_forall fun x hx ↦ h x (hU.mem_nhds (hKU hx)))
  filter_upwards [hA] with a ha x hx
  exact hAB (show (a, x) ∈ A ×ˢ B from ⟨ha, subset_of_mem_nhdsSet hB hx⟩)

end ContinuousMap
