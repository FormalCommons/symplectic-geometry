/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
import TauCeti.Dynamics.Flow.Basic

/-!
# Limits of points on orbits whose starting points converge

Let `φ` be a flow of `ℝ` on a Hausdorff space and `f` a continuous real function that is antitone
along every orbit of `φ`. Let `z i → z₀` along a filter, and let the points `φ (s i) (z i)` tend to
a point `m`. This file says where `m` can lie.

* If `z₀` lies in the stable set of `r` and the times `s i` are eventually nonnegative, then `m`
  lies on the orbit of `z₀`, or `f m ≤ f r`
  (`Flow.mem_orbit_or_le_of_tendsto_of_mem_stableSet`). In backward time, with `z₀` in the
  unstable set of `p`, `m` lies on the orbit of `z₀`, or `f p ≤ f m`
  (`Flow.mem_orbit_or_le_of_tendsto_of_mem_unstableSet`).
* If the orbit segments from `z i` to `φ (u i) (z i)` contain the points `φ (s i) (z i)`, their
  starting points tend to a point of the stable set of `p` and their end points to a point of
  the unstable set of `p`, then `m` lies on the orbit of one of these two limits, or on the level
  `f m = f p` (`Flow.mem_orbit_or_mem_orbit_or_eq_of_mem_stableSet_of_mem_unstableSet`).

Where the times stay bounded, `m` lies on the orbit of `z₀` by the joint continuity of the flow
(`Flow.mem_orbit_of_tendsto_of_abs_le`): this is Tau Ceti's
`Flow.tendsto_abs_atTop_of_forall_apply_ne` in its contrapositive form. Where the times tend to
`+∞`, the value `f (φ (s i) (z i))` is eventually at most `f (φ S (z i))` for each fixed `S`, so
`f m ≤ f (φ S z₀)`, which tends to `f r` as `S → ∞`.
This is the elementary step behind the compactness of spaces of broken trajectories of a negative
gradient flow.

With no function `f`, in any topological space: if `t i → ∞` and the orbit segments
`φ u (z i)`, `u ∈ [0, t i]`, eventually lie in a closed set `K`, then the forward orbit of `z₀`
lies in `K` (`Flow.apply_mem_of_tendsto_of_forall_mem_Icc`), and so does the backward orbit of
each limit of the end points `φ (t i) (z i)`
(`Flow.apply_mem_of_tendsto_apply_of_forall_mem_Icc`), since each time map of the flow is
continuous.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3
  (compactness of spaces of trajectories).
-/

public section

open Filter Set Topology

namespace Flow

variable {α : Type*} [TopologicalSpace α] [T2Space α] {φ : Flow ℝ α} {f : α → ℝ}
  {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → α} {s : ι → ℝ} {z₀ m : α}

/-- **Limits at bounded times lie on the orbit.** Let `z i → z₀` along a nontrivial filter, and
let `φ (s i) (z i) → m` with times `s i` that are eventually bounded in absolute value. Then `m`
lies on the orbit of `z₀`. This is the contrapositive of Tau Ceti's
`Flow.tendsto_abs_atTop_of_forall_apply_ne`. -/
theorem mem_orbit_of_tendsto_of_abs_le (hz : Tendsto z l (𝓝 z₀)) {C : ℝ}
    (hs : ∀ᶠ i in l, |s i| ≤ C) (hm : Tendsto (fun i ↦ φ (s i) (z i)) l (𝓝 m)) :
    m ∈ φ.orbit z₀ := by
  by_contra h
  obtain ⟨i, hi, hCi⟩ := ((tendsto_abs_atTop_of_forall_apply_ne φ
    (fun t ht ↦ h (by rw [← ht]; exact mem_orbit φ z₀ t)) hz hm).eventually_gt_atTop C |>.and
      hs).exists
  exact hi.not_ge hCi

/-- **Forward limits on an orbit or below its end.** Let `f` be continuous and antitone along the
orbits of a flow `φ` on a Hausdorff space. Let `z i → z₀` along a nontrivial filter, where `z₀`
lies in the stable set of `r`, and let `φ (s i) (z i) → m` with times `s i` that are eventually
nonnegative. Then `m` lies on the orbit of `z₀`, or `f m ≤ f r`. -/
theorem mem_orbit_or_le_of_tendsto_of_mem_stableSet (hf : Continuous f)
    (hanti : ∀ y, Antitone fun t ↦ f (φ t y)) {r : α} (hz : Tendsto z l (𝓝 z₀))
    (hr : z₀ ∈ φ.stableSet r) (hs : ∀ᶠ i in l, 0 ≤ s i)
    (hm : Tendsto (fun i ↦ φ (s i) (z i)) l (𝓝 m)) : m ∈ φ.orbit z₀ ∨ f m ≤ f r := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  have hst : Tendsto s l atTop :=
    (tendsto_abs_atTop_of_forall_apply_ne φ (fun t ht ↦ h (by rw [← ht]; exact mem_orbit φ z₀ t)) hz
      hm).congr' (hs.mono fun i hi ↦ abs_of_nonneg hi)
  refine ge_of_tendsto ((hf.tendsto r).comp (mem_stableSet.1 hr)) (Eventually.of_forall fun S ↦ ?_)
  exact le_of_tendsto_of_tendsto ((hf.tendsto m).comp hm)
    (((hf.comp (φ.continuous_toFun S)).tendsto z₀).comp hz)
    ((hst.eventually_ge_atTop S).mono fun i hi ↦ hanti (z i) hi)

/-- **Backward limits on an orbit or above its start.** Let `f` be continuous and antitone along
the orbits of a flow `φ` on a Hausdorff space. Let `z i → z₀` along a nontrivial filter, where
`z₀` lies in the unstable set of `p`, and let `φ (s i) (z i) → m` with times `s i` that are
eventually nonpositive. Then `m` lies on the orbit of `z₀`, or `f p ≤ f m`. This is the time
reversal of `Flow.mem_orbit_or_le_of_tendsto_of_mem_stableSet`. -/
theorem mem_orbit_or_le_of_tendsto_of_mem_unstableSet (hf : Continuous f)
    (hanti : ∀ y, Antitone fun t ↦ f (φ t y)) {p : α} (hz : Tendsto z l (𝓝 z₀))
    (hp : z₀ ∈ φ.unstableSet p) (hs : ∀ᶠ i in l, s i ≤ 0)
    (hm : Tendsto (fun i ↦ φ (s i) (z i)) l (𝓝 m)) : m ∈ φ.orbit z₀ ∨ f p ≤ f m := by
  have h := mem_orbit_or_le_of_tendsto_of_mem_stableSet (φ := φ.reverse) (s := fun i ↦ -s i)
    hf.neg (fun y ↦ antitone_reverse_neg (hanti y)) hz (by rwa [stableSet_reverse])
    (hs.mono fun i hi ↦ neg_nonneg.2 hi) (by simpa only [reverse_apply, neg_neg] using hm)
  rw [orbit_reverse] at h
  exact h.imp_right fun h ↦ by simpa only [Pi.neg_apply, neg_le_neg_iff] using h

/-- **Limits of points on orbit segments through a rest point.** Let `f` be continuous and
antitone along the orbits of a flow `φ` on a Hausdorff space. Along a nontrivial filter, let the
starting points `z i` of orbit segments tend to a point `z₀` of the stable set of `p`, and their
end points `φ (u i) (z i)` tend to a point `w₀` of the unstable set of `p`. If points
`φ (s i) (z i)` of these segments, with `s i ∈ [0, u i]` eventually, tend to `m`, then `m` lies
on the orbit of `z₀`, or on the orbit of `w₀`, or `f m = f p`. -/
theorem mem_orbit_or_mem_orbit_or_eq_of_mem_stableSet_of_mem_unstableSet (hf : Continuous f)
    (hanti : ∀ y, Antitone fun t ↦ f (φ t y)) {p w₀ : α} {u : ι → ℝ} (hz : Tendsto z l (𝓝 z₀))
    (hw : Tendsto (fun i ↦ φ (u i) (z i)) l (𝓝 w₀)) (hz₀ : z₀ ∈ φ.stableSet p)
    (hw₀ : w₀ ∈ φ.unstableSet p) (hs : ∀ᶠ i in l, s i ∈ Icc 0 (u i))
    (hm : Tendsto (fun i ↦ φ (s i) (z i)) l (𝓝 m)) :
    m ∈ φ.orbit z₀ ∨ m ∈ φ.orbit w₀ ∨ f m = f p := by
  have hshift (i : ι) : φ (s i - u i) (φ (u i) (z i)) = φ (s i) (z i) := by
    rw [← map_add, sub_add_cancel]
  rcases mem_orbit_or_le_of_tendsto_of_mem_stableSet hf hanti hz hz₀
    (hs.mono fun i hi ↦ hi.1) hm with h | hle
  · exact Or.inl h
  rcases mem_orbit_or_le_of_tendsto_of_mem_unstableSet (s := fun i ↦ s i - u i) hf hanti hw hw₀
    (hs.mono fun i hi ↦ sub_nonpos.2 hi.2) (by simpa only [hshift] using hm) with h | hge
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (le_antisymm hle hge))

end Flow

namespace Flow

variable {α : Type*} [TopologicalSpace α] {φ : Flow ℝ α} {K : Set α}
  {ι : Type*} {l : Filter ι} [l.NeBot] {z : ι → α} {t : ι → ℝ} {z₀ w₀ : α}

/-- **Forward orbits of limits of passages through a closed set stay in it.** Let `K` be closed,
and along a nontrivial filter let `z i → z₀` and `t i → ∞`, such that eventually the orbit
segment `φ u (z i)`, `u ∈ [0, t i]`, lies in `K`. Then `φ u z₀ ∈ K` for every `u ≥ 0`. -/
theorem apply_mem_of_tendsto_of_forall_mem_Icc (hK : IsClosed K) (hz : Tendsto z l (𝓝 z₀))
    (ht : Tendsto t l atTop) (hseg : ∀ᶠ i in l, ∀ u ∈ Icc 0 (t i), φ u (z i) ∈ K) {u : ℝ}
    (hu : 0 ≤ u) : φ u z₀ ∈ K :=
  hK.mem_of_tendsto (((φ.continuous_toFun u).tendsto _).comp hz) <| by
    filter_upwards [hseg, ht.eventually_ge_atTop u] with i hi hui
    exact hi u ⟨hu, hui⟩

/-- **Backward orbits of limits of passages through a closed set stay in it.** Let `K` be closed,
and along a nontrivial filter let `t i → ∞` and `φ (t i) (z i) → w₀`, such that eventually the
orbit segment `φ u (z i)`, `u ∈ [0, t i]`, lies in `K`. Then `φ u w₀ ∈ K` for every `u ≤ 0`. -/
theorem apply_mem_of_tendsto_apply_of_forall_mem_Icc (hK : IsClosed K)
    (hw : Tendsto (fun i ↦ φ (t i) (z i)) l (𝓝 w₀)) (ht : Tendsto t l atTop)
    (hseg : ∀ᶠ i in l, ∀ u ∈ Icc 0 (t i), φ u (z i) ∈ K) {u : ℝ} (hu : u ≤ 0) : φ u w₀ ∈ K :=
  hK.mem_of_tendsto (((φ.continuous_toFun u).tendsto _).comp hw) <| by
    filter_upwards [hseg, ht.eventually_ge_atTop (-u)] with i hi hui
    rw [Function.comp_apply, ← map_add]
    exact hi (u + t i) ⟨by linarith, by linarith⟩

end Flow

end
