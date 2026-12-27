/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.NhdsWithin

/-!
# Neighbourhoods under finite products of maps

Let `G i : X i → Y i` be finitely many maps such that the image under `G i` of the filter of
neighbourhoods of a point `x i` within a set `s i` is finer than the neighbourhoods of `G i (x i)`:
each neighbourhood of `x i` within `s i` is mapped onto a neighbourhood of `G i (x i)`. Then the
product map `Pi.map G` has the same property at `x` within the box `univ.pi s`
(`nhds_piMap_le_map_nhdsWithin_univ_pi`). For instance, a product of local homeomorphisms of the
subspaces `s i` maps neighbourhoods within the product of the `s i` onto neighbourhoods. The proof
is `Filter.map_piMap_pi_finite`; the statement is the analogue for neighbourhoods within a set of
`IsOpenMap.piMap`.
-/

public section

open Set Filter
open scoped Topology

/-- Let `ι` be finite, and for each `i` let the image under `G i : X i → Y i` of the
neighbourhoods of `x i` within `s i` be finer than the neighbourhoods of `G i (x i)`. Then the
image under `Pi.map G` of the neighbourhoods of `x` within `univ.pi s` is finer than the
neighbourhoods of `Pi.map G x`. -/
theorem nhds_piMap_le_map_nhdsWithin_univ_pi {ι : Type*} [Finite ι] {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] {s : ∀ i, Set (X i)}
    {x : ∀ i, X i} {G : ∀ i, X i → Y i} (hG : ∀ i, 𝓝 (G i (x i)) ≤ map (G i) (𝓝[s i] x i)) :
    𝓝 (Pi.map G x) ≤ map (Pi.map G) (𝓝[univ.pi s] x) := by
  rw [nhds_pi, nhdsWithin_pi_univ_eq, ← Filter.pi, map_piMap_pi_finite]
  exact Filter.pi_mono hG

end
