/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Stable sets of a flow that are a single point, and orbits that do not reach their limit

Let `φ` be a flow of `ℝ` on a topological space and `p` a rest point of `φ`. If, near `p`, the
only point of the stable set of `p` is `p` itself, then the stable set of `p` is `{p}`
(`Flow.stableSet_eq_singleton_of_eventually`): the orbit of any point of the stable set enters
that neighbourhood, where it can only be at `p`, and flowing back from the rest point `p` gives
the point itself.

This local-to-global step is the end of the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero`
(`TauCeti/Geometry/Manifold/Morse/Stable/Manifold.lean`), there written inline for unstable sets.
The proof here takes the same steps for stable sets of an arbitrary flow.

In a Hausdorff space, the orbit of a point `x ≠ p` of the stable set of `p` never reaches `p`
(`Flow.apply_ne_of_mem_stableSet`): `p` is a rest point (`Flow.fixed_of_mem_stableSet`), so
flowing back from it gives `p` again.

Each point of the stable set of `p` is the image, under the flow at minus some natural number
`n`, of a point of the stable set in a given neighbourhood of `p`
(`Flow.stableSet_subset_iUnion_image_inter`), since its orbit at the times `n` tends to `p`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  §2.1.d.
-/

public section

open Filter Set Topology

namespace Flow

variable {α : Type*} [TopologicalSpace α]

/-- **A stable set that is locally a point is a point.** Let `p` be a rest point of a flow `φ`
of `ℝ`. If every point of the stable set of `p` close enough to `p` is `p`, then the stable set
of `p` is `{p}`. -/
theorem stableSet_eq_singleton_of_eventually {φ : Flow ℝ α} {p : α} (hfix : ∀ t, φ t p = p)
    (h : ∀ᶠ y in 𝓝 p, y ∈ stableSet φ p → y = p) :
    stableSet φ p = {p} := by
  refine Subset.antisymm (fun x hx ↦ ?_) (singleton_subset_iff.2 ?_)
  · obtain ⟨T, hT⟩ := ((mem_stableSet.1 hx).eventually h).exists
    rw [mem_singleton_iff, ← φ.map_neg_apply_map T x,
      hT ((apply_mem_stableSet_iff φ T).2 hx), hfix]
  · simpa [mem_stableSet, hfix] using tendsto_const_nhds

/-- **An orbit does not reach its limit.** In a Hausdorff space, the orbit of a point `x ≠ p` of
the stable set of `p` under a flow of `ℝ` never passes through `p`. -/
theorem apply_ne_of_mem_stableSet [T2Space α] {φ : Flow ℝ α} {p x : α}
    (hx : x ∈ stableSet φ p) (hxp : x ≠ p) (t : ℝ) : φ t x ≠ p := fun h ↦ hxp <| by
  rw [← φ.map_neg_apply_map t x, h, fixed_of_mem_stableSet hx]

/-- **Stable sets are swept out from a neighbourhood of their point.** Let `φ` be a flow of `ℝ`
and `O` a neighbourhood of `p`. Every point of the stable set of `p` is `φ (-n) y` for some
natural number `n` and some point `y` of the stable set of `p` in `O`. -/
theorem stableSet_subset_iUnion_image_inter {φ : Flow ℝ α} {p : α} {O : Set α} (hO : O ∈ 𝓝 p) :
    stableSet φ p ⊆ ⋃ n : ℕ, φ (-n) '' (stableSet φ p ∩ O) := fun x hx ↦ by
  obtain ⟨n, hn⟩ :=
    ((mem_stableSet.1 hx).comp tendsto_natCast_atTop_atTop).eventually hO |>.exists
  exact mem_iUnion.2 ⟨n, φ n x, ⟨(apply_mem_stableSet_iff φ n).2 hx, hn⟩, φ.map_neg_apply_map _ x⟩

end Flow

end
