/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Dynamics.Flow
public import Mathlib.Topology.Instances.Real.Lemmas
public import TauCeti.Dynamics.Flow.Stable
import Mathlib.Topology.Order.MonotoneConvergence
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

Let `f` instead decrease strictly along the orbit of each point that the flow moves, as `f` does
along its negative gradient flow. On a `T₁` space, an orbit converging to `a` in the past and to
`b ≠ a` in the future cannot be a rest point, as a rest point is the only limit of its orbit, so
`f` decreases strictly along each orbit in `Wᵘ(a) ∩ Wˢ(b)`
(`Flow.strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet`). If `f` is continuous at `a`
and `b`, its values on such an orbit then lie strictly between `f b` and `f a`
(`Flow.mem_Ioo_of_mem_unstableSet_inter_stableSet`), by Mathlib's `StrictAnti.lt_of_tendsto` and
`StrictAnti.gt_of_tendsto`. The first follows the proof of Tau Ceti's
`strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet`, in the namespace
`TauCeti.IsBottAdaptedPseudoGradient` (`TauCeti/Geometry/Manifold/Morse/Bott/LevelCrossing.lean`),
for any flow and a function that decreases strictly off the rest points in place of an adapted
pseudo-gradient.

## Main results

* `Flow.isForwardInvariant_compl_of_forall_frontier_lt`: the complement of `W` is forward
  invariant under a flow along which `f` never increases.
* `SymplecticGeometry.forall_exists_subset_frontier_lt_iUnion`: a union of superlevel pieces
  satisfies the hypothesis on `W`.
* `Flow.strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet`,
  `Flow.mem_Ioo_of_mem_unstableSet_inter_stableSet`: a function that decreases strictly off the
  rest points decreases strictly along an orbit between two distinct points, and takes on it only
  values strictly between its values there.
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
  have hc : Continuous fun s ↦ φ s x := φ.continuous continuous_id continuous_const
  obtain ⟨_, ⟨s, hs, rfl⟩, hsD⟩ :=
    (isPreconnected_Icc.image _ hc.continuousOn).inter_frontier_nonempty
      ⟨_, ⟨t, right_mem_Icc.2 ht, rfl⟩, hxD⟩
      ⟨_, ⟨0, left_mem_Icc.2 ht, rfl⟩, by
        simp only [φ.map_zero_apply]; exact fun h ↦ hx (hDW h)⟩
  exact (hfr _ hsD).not_ge (hanti x hs.2)

namespace Flow

section StrictLyapunov

variable {X : Type*} [TopologicalSpace X] [T1Space X] {φ : Flow ℝ X} {f : X → ℝ} {a b x : X}

/-- **A function strictly decreasing off the rest points decreases strictly along a connecting
orbit.** Let `f` strictly decrease along the orbit of every point that the flow `φ` moves. Then
`f` strictly decreases along the orbit of a point of `Wᵘ(a) ∩ Wˢ(b)` with `a ≠ b`. -/
theorem strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y)) (hab : a ≠ b)
    (hx : x ∈ unstableSet φ a ∩ stableSet φ b) : StrictAnti fun t ↦ f (φ t x) := by
  refine hstrict x (not_forall.1 fun hfix ↦ hab ?_)
  -- A rest point is the limit of its own orbit in both directions of time.
  exact (eq_of_mem_unstableSet hfix hx.1).symm.trans (eq_of_mem_stableSet hfix hx.2)

/-- **A connecting orbit lies strictly between the values at its ends.** Let `f` strictly decrease
along the orbit of every point that the flow `φ` moves, and be continuous at `a` and `b`. Then a
point `x` of `Wᵘ(a) ∩ Wˢ(b)` with `a ≠ b` satisfies `f b < f x < f a`. -/
theorem mem_Ioo_of_mem_unstableSet_inter_stableSet
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y)) (hfa : ContinuousAt f a)
    (hfb : ContinuousAt f b) (hab : a ≠ b) (hx : x ∈ unstableSet φ a ∩ stableSet φ b) :
    f x ∈ Set.Ioo (f b) (f a) := by
  have hanti := strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet hstrict hab hx
  exact ⟨by simpa only [map_zero_apply] using
      hanti.lt_of_tendsto (hfb.tendsto.comp (mem_stableSet.1 hx.2)) 0,
    by simpa only [map_zero_apply] using
      hanti.gt_of_tendsto (hfa.tendsto.comp (mem_unstableSet.1 hx.1)) 0⟩

end StrictLyapunov

end Flow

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
