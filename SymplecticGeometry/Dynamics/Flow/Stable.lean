/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
import Mathlib.Order.Filter.AtTopBot.Archimedean
import SymplecticGeometry.Dynamics.Flow.Orbit.Basic

/-!
# Stable sets of a flow that are a single point, and orbits that do not reach their limit

Let `φ` be a flow of `ℝ` on a topological space and `p` a rest point of `φ`. If, near `p`, the
only point of the stable set of `p` is `p` itself, then the stable set of `p` is `{p}`
(`Flow.stableSet_eq_singleton_of_eventually`): the orbit of any point of the stable set enters
that neighbourhood, where it can only be at `p`, and a point whose orbit passes through the rest
point `p` is `p` (`Flow.eq_of_fixed_of_mem_orbit`).

This local-to-global step is the end of the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.unstableSet_eq_singleton_of_manifoldMorseIndex_eq_zero`
(`TauCeti/Geometry/Manifold/Morse/Stable/Manifold.lean`), there written inline for unstable sets.
The proof here takes the same steps for stable sets of an arbitrary flow.

In a Hausdorff space, the orbit of a point `x ≠ p` of the stable set of `p` never reaches `p`
(`Flow.apply_ne_of_mem_stableSet`): `p` is a rest point (`Flow.fixed_of_mem_stableSet`), and
a point whose orbit contains a rest point is that rest point.

In a T1 space, a rest point in `Wᵘ(a) ∩ Wˢ(b)` forces `a = b`
(`Flow.eq_of_mem_unstableSet_inter_stableSet_of_forall_eq`): its orbit is constant, so both of
its limits are the point itself (Tau Ceti's `Flow.eq_of_mem_unstableSet` and
`Flow.eq_of_mem_stableSet`). For the same reason, the flow moves every point `x ≠ p` of the stable
or unstable set of `p` (`Flow.exists_apply_ne_of_mem_stableSet_of_ne`,
`Flow.exists_apply_ne_of_mem_unstableSet_of_ne`), and every point of `Wᵘ(a) ∩ Wˢ(b)` with
`a ≠ b` (`Flow.exists_apply_ne_of_mem_unstableSet_inter_stableSet_of_ne`).

In a Hausdorff space, every point of a chain `x 0, …, x (k + 1)` joined by trajectories
`z j ∈ Wᵘ(x j) ∩ Wˢ(x (j + 1))` is a rest point (`Flow.fixed_of_chain`).

Each point of the stable set of `p` is the image, under the flow at minus some natural number
`n`, of a point of the stable set in a given neighbourhood of `p`
(`Flow.stableSet_subset_iUnion_image_inter`), since its orbit at the times `n` tends to `p`.

If the forward orbits of the points of the stable set of `p` near `p` stay in a set `U`, then one
time `s` serves all the points of the stable set near a given one `z₀`: their orbits lie in `U`
from time `s` on (`Flow.exists_eventually_forall_le_mem_of_eventually`). The orbit of `z₀`
enters an open neighbourhood of `p` at some time `s`, and by continuity of the time-`s` map so
do those of the points near `z₀`. The proof takes the steps of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.exists_eventually_mem_linearForwardTimes`
(`TauCeti/Geometry/Manifold/Morse/Stable/Frame.lean`), there for the part of a Morse chart where
the flow of an adapted pseudo-gradient is linear.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], §2.1.d.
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
    exact mem_singleton_iff.2 <| eq_of_fixed_of_mem_orbit hfix <|
      (mem_orbit_iff φ).2 ⟨T, hT ((apply_mem_stableSet_iff φ T).2 hx)⟩
  · simpa [mem_stableSet, hfix] using tendsto_const_nhds

/-- **An orbit does not reach its limit.** In a Hausdorff space, the orbit of a point `x ≠ p` of
the stable set of `p` under a flow of `ℝ` never passes through `p`. -/
theorem apply_ne_of_mem_stableSet [T2Space α] {φ : Flow ℝ α} {p x : α}
    (hx : x ∈ stableSet φ p) (hxp : x ≠ p) (t : ℝ) : φ t x ≠ p := fun h ↦
  hxp <| eq_of_fixed_of_mem_orbit (fixed_of_mem_stableSet hx) ((mem_orbit_iff φ).2 ⟨t, h⟩)

/-- **A rest point on an orbit from `a` to `b` forces `a = b`.** In a T1 space, if a point `x`
fixed by every time map of a flow `φ` of `ℝ` lies in `Wᵘ(a) ∩ Wˢ(b)`, then `a = b`. -/
theorem eq_of_mem_unstableSet_inter_stableSet_of_forall_eq [T1Space α] {φ : Flow ℝ α}
    {a b x : α} (hx : ∀ t, φ t x = x) (h : x ∈ unstableSet φ a ∩ stableSet φ b) : a = b :=
  (eq_of_mem_unstableSet hx h.1).symm.trans (eq_of_mem_stableSet hx h.2)

/-- **Every point of a chain of trajectories is a rest point.** In a Hausdorff space, let
`x 0, …, x (k + 1)` be points and `z j ∈ Wᵘ(x j) ∩ Wˢ(x (j + 1))` for a flow `φ` of `ℝ`. Then
every time map of `φ` fixes each `x i`, as the source or the target of some `z j`. The chain has
at least one trajectory: a single point need not be a rest point. -/
theorem fixed_of_chain [T2Space α] {φ : Flow ℝ α} {k : ℕ} {x : Fin (k + 2) → α}
    {z : Fin (k + 1) → α}
    (hz : ∀ j : Fin (k + 1), z j ∈ unstableSet φ (x j.castSucc) ∩ stableSet φ (x j.succ))
    (i : Fin (k + 2)) (t : ℝ) : φ t (x i) = x i :=
  Fin.cases (fixed_of_mem_unstableSet (hz 0).1 t) (fun j ↦ fixed_of_mem_stableSet (hz j).2 t) i

/-- **The flow moves a point on an orbit between two different points.** In a T1 space, if `x`
lies in `Wᵘ(a) ∩ Wˢ(b)` for a flow `φ` of `ℝ` and `a ≠ b`, then `φ t x ≠ x` for some time `t`. -/
theorem exists_apply_ne_of_mem_unstableSet_inter_stableSet_of_ne [T1Space α] {φ : Flow ℝ α}
    {a b x : α} (h : x ∈ unstableSet φ a ∩ stableSet φ b) (hab : a ≠ b) : ∃ t, φ t x ≠ x :=
  not_forall.1 fun hx ↦ hab (eq_of_mem_unstableSet_inter_stableSet_of_forall_eq hx h)

/-- **The flow moves a point of a stable set other than its limit.** In a T1 space, if `x ≠ p`
lies in the stable set of `p` under a flow `φ` of `ℝ`, then `φ t x ≠ x` for some time `t`. -/
theorem exists_apply_ne_of_mem_stableSet_of_ne [T1Space α] {φ : Flow ℝ α} {p x : α}
    (hx : x ∈ stableSet φ p) (hxp : x ≠ p) : ∃ t, φ t x ≠ x :=
  not_forall.1 fun h ↦ hxp (eq_of_mem_stableSet h hx)

/-- **The flow moves a point of an unstable set other than its limit.** In a T1 space, if
`x ≠ p` lies in the unstable set of `p` under a flow `φ` of `ℝ`, then `φ t x ≠ x` for some time
`t`. -/
theorem exists_apply_ne_of_mem_unstableSet_of_ne [T1Space α] {φ : Flow ℝ α} {p x : α}
    (hx : x ∈ unstableSet φ p) (hxp : x ≠ p) : ∃ t, φ t x ≠ x :=
  not_forall.1 fun h ↦ hxp (eq_of_mem_unstableSet h hx)

/-- **Stable sets are swept out from a neighbourhood of their point.** Let `φ` be a flow of `ℝ`
and `O` a neighbourhood of `p`. Every point of the stable set of `p` is `φ (-n) y` for some
natural number `n` and some point `y` of the stable set of `p` in `O`. -/
theorem stableSet_subset_iUnion_image_inter {φ : Flow ℝ α} {p : α} {O : Set α} (hO : O ∈ 𝓝 p) :
    stableSet φ p ⊆ ⋃ n : ℕ, φ (-n) '' (stableSet φ p ∩ O) := fun x hx ↦ by
  obtain ⟨n, hn⟩ :=
    ((mem_stableSet.1 hx).comp tendsto_natCast_atTop_atTop).eventually hO |>.exists
  exact mem_iUnion.2 ⟨n, φ n x, ⟨(apply_mem_stableSet_iff φ n).2 hx, hn⟩, φ.map_neg_apply_map _ x⟩

/-- **One time serves the points of a stable set near a given one.** Let `φ` be a flow of `ℝ`,
`p` a point and `U` a set such that the forward orbit of every point of the stable set of `p`
close enough to `p` stays in `U`. Then for each point `z₀` of the stable set of `p` there is a time
`s` such that the orbit of every point of the stable set close enough to `z₀` lies in `U` from
time `s` on. -/
theorem exists_eventually_forall_le_mem_of_eventually {φ : Flow ℝ α} {p z₀ : α} {U : Set α}
    (h : ∀ᶠ y in 𝓝 p, y ∈ stableSet φ p → ∀ t, 0 ≤ t → φ t y ∈ U)
    (hz₀ : z₀ ∈ stableSet φ p) :
    ∃ s, ∀ᶠ z in 𝓝 z₀, z ∈ stableSet φ p → ∀ u, s ≤ u → φ u z ∈ U := by
  obtain ⟨V, hVU, hVo, hpV⟩ := eventually_nhds_iff.1 h
  obtain ⟨s, hs⟩ := ((mem_stableSet.1 hz₀).eventually (hVo.mem_nhds hpV)).exists
  refine ⟨s, ?_⟩
  filter_upwards [(φ.continuous continuous_const continuous_id).continuousAt.preimage_mem_nhds
    (hVo.mem_nhds hs)] with z hzV hz u hsu
  have hu := hVU _ hzV ((apply_mem_stableSet_iff φ s).2 hz) (u - s) (sub_nonneg.2 hsu)
  rwa [← φ.map_add, sub_add_cancel] at hu

end Flow

end
