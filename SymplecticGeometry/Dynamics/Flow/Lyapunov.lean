/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Dynamics.Flow.Basic
import TauCeti.Topology.Frontier

/-!
# Sets that a flow with a Lyapunov function cannot enter

Let `φ` be a flow of `ℝ` on a topological space and `f` a real function that never increases
along the orbits of `φ`. Let `W` be a set out of which `f` cannot be left upwards: every point
`y ∈ W` lies in a subset `D ⊆ W` on whose frontier `f` is everywhere smaller than `f y`. Then an
orbit starting outside `W` stays outside it for all positive times
(`Flow.isForwardInvariant_compl_of_forall_frontier_lt`): to enter some `D` it would have to cross
the frontier of `D`, where `f` is lower than at the point it reaches.

The example to have in mind is a union of sets `D i`, such as discs around local maxima of `f`,
with `f > c i` on `D i` and `f ≤ c i` on the frontier of `D i`
(`SymplecticGeometry.forall_exists_subset_frontier_lt_iUnion`).

## Main results

* `Flow.isForwardInvariant_compl_of_forall_frontier_lt`: the complement of `W` is forward
  invariant under a flow along which `f` never increases.
* `SymplecticGeometry.forall_exists_subset_frontier_lt_iUnion`: a union of superlevel pieces
  satisfies the hypothesis on `W`.
-/

public section

open Set

variable {M : Type*} [TopologicalSpace M] {f : M → ℝ} {W : Set M}

/-- **An antitone flow does not enter a set that `f` drops into.** Let `φ` be a flow along which
`f` never increases, and let every point `y` of `W` lie in a subset `D ⊆ W` with `f z < f y` for
every `z` on the frontier of `D`. Then the complement of `W` is forward invariant under `φ`. -/
theorem Flow.isForwardInvariant_compl_of_forall_frontier_lt (φ : Flow ℝ M)
    (hanti : ∀ x, Antitone fun t ↦ f (φ t x))
    (hW : ∀ y ∈ W, ∃ D ⊆ W, y ∈ D ∧ ∀ z ∈ frontier D, f z < f y) :
    IsForwardInvariant φ Wᶜ := by
  intro t ht x hx hxt
  obtain ⟨D, hDW, hxD, hfr⟩ := hW _ hxt
  have hc : Continuous fun s ↦ φ s x := φ.continuous_eval_const _
  obtain ⟨_, ⟨s, hs, rfl⟩, hsD⟩ :=
    (isPreconnected_Icc.image _ hc.continuousOn).inter_frontier_nonempty
      ⟨_, ⟨t, right_mem_Icc.2 ht, rfl⟩, hxD⟩
      ⟨_, ⟨0, left_mem_Icc.2 ht, rfl⟩, by
        simp only [φ.map_zero_apply]; exact fun h ↦ hx (hDW h)⟩
  exact (hfr _ hsD).not_ge (hanti x hs.2)

namespace SymplecticGeometry

/-- A union of sets `D i`, with `f > c i` on `D i` and `f ≤ c i` on the frontier of `D i`, has the
property that `Flow.isForwardInvariant_compl_of_forall_frontier_lt` asks of `W`. -/
theorem forall_exists_subset_frontier_lt_iUnion {ι : Type*} {D : ι → Set M} {c : ι → ℝ}
    (hD : ∀ i, ∀ x ∈ D i, c i < f x) (hfr : ∀ i, ∀ x ∈ frontier (D i), f x ≤ c i) :
    ∀ y ∈ ⋃ i, D i, ∃ D' ⊆ ⋃ i, D i, y ∈ D' ∧ ∀ z ∈ frontier D', f z < f y := by
  intro y hy
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  exact ⟨D i, subset_iUnion D i, hi, fun z hz ↦ (hfr i z hz).trans_lt (hD i y hi)⟩

end SymplecticGeometry

end
