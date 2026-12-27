/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.NhdsWithin

/-!
# Images of neighbourhoods under finite products of maps

Let `G i : X i → Y i` be finitely many maps, each of which sends every neighbourhood of a point
`x i` within a set `s i` onto a neighbourhood of `G i (x i)`. Then the product map
`y ↦ (G i (y i))_i` sends every neighbourhood of `x` within the box `univ.pi s` onto a
neighbourhood of `(G i (x i))_i` (`image_pi_mem_nhds_of_forall_image_mem_nhds`). For instance,
a product of local homeomorphisms of the subspaces `s i` maps neighbourhoods within the product of
the `s i` onto neighbourhoods.
-/

public section

open Set Filter
open scoped Topology

/-- Let `ι` be finite, and let each `G i : X i → Y i` send every neighbourhood of `x i` within
`s i` onto a neighbourhood of `G i (x i)`. Then the product map `y ↦ (G i (y i))_i` sends every
neighbourhood of `x` within `univ.pi s` onto a neighbourhood of `(G i (x i))_i`. -/
theorem image_pi_mem_nhds_of_forall_image_mem_nhds {ι : Type*} [Finite ι] {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] {s : ∀ i, Set (X i)}
    {x : ∀ i, X i} {G : ∀ i, X i → Y i}
    (hG : ∀ i, ∀ V ∈ 𝓝[s i] x i, G i '' V ∈ 𝓝 (G i (x i))) {V : Set (∀ i, X i)}
    (hV : V ∈ 𝓝[univ.pi s] x) :
    (fun y i ↦ G i (y i)) '' V ∈ 𝓝 fun i ↦ G i (x i) := by
  rw [nhdsWithin_pi_univ_eq] at hV
  -- `nhdsWithin_pi_univ_eq` states the filter as an infimum of comaps, which is `Filter.pi`
  change V ∈ Filter.pi (fun i ↦ 𝓝[s i] x i) at hV
  rw [Filter.mem_pi'] at hV
  obtain ⟨I, t, ht, hsub⟩ := hV
  refine mem_of_superset (set_pi_mem_nhds finite_univ fun i _ ↦ hG i (t i) (ht i)) ?_
  intro y hy
  choose x' hx' hGx' using fun i ↦ hy i (mem_univ i)
  exact ⟨x', hsub fun i _ ↦ hx' i, funext hGx'⟩

end
