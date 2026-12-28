/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.NhdsWithin

/-!
# Neighbourhoods and dense sets in products

Let `G i : X i → Y i` be finitely many maps such that the neighbourhoods of `G i (x i)` are finer
than the image under `G i` of the neighbourhoods of a point `x i` within a set `s i`: each
neighbourhood of `x i` within `s i` is mapped onto a neighbourhood of `G i (x i)`. Then the
product map `Pi.map G` has the same property at `x` within the box `univ.pi s`
(`nhds_piMap_le_map_nhdsWithin_univ_pi`). For instance, a product of local homeomorphisms of the
subspaces `s i` maps neighbourhoods within the product of the `s i` onto neighbourhoods. The proof
is `Filter.map_piMap_pi_finite`; the statement is the analogue for neighbourhoods within a set of
`IsOpenMap.piMap`.

In a product of spaces in which no point `x i` is isolated, the points none of whose coordinates
is `x i` form a dense set (`dense_setOf_forall_ne`), by `dense_pi` and
`dense_compl_singleton`.
-/

public section

open Set Filter
open scoped Topology

/-- Let `ι` be finite, and for each `i` let the neighbourhoods of `G i (x i)` be finer than the
image under `G i : X i → Y i` of the neighbourhoods of `x i` within `s i`. Then the neighbourhoods
of `Pi.map G x` are finer than the image under `Pi.map G` of the neighbourhoods of `x` within
`univ.pi s`. -/
theorem nhds_piMap_le_map_nhdsWithin_univ_pi {ι : Type*} [Finite ι] {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] {s : ∀ i, Set (X i)}
    {x : ∀ i, X i} {G : ∀ i, X i → Y i} (hG : ∀ i, 𝓝 (G i (x i)) ≤ map (G i) (𝓝[s i] x i)) :
    𝓝 (Pi.map G x) ≤ map (Pi.map G) (𝓝[univ.pi s] x) := by
  rw [nhds_pi, nhdsWithin_pi_univ_eq, ← Filter.pi, map_piMap_pi_finite]
  exact Filter.pi_mono hG

/-- In a product of spaces `X i` in which no point `x i` is isolated, the points `t` with
`t i ≠ x i` for every `i` form a dense set. -/
theorem dense_setOf_forall_ne {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (x : ∀ i, X i) [∀ i, NeBot (𝓝[≠] x i)] : Dense {t : ∀ i, X i | ∀ i, t i ≠ x i} := by
  simpa [Set.pi] using dense_pi univ fun i _ ↦ dense_compl_singleton (x i)

end
