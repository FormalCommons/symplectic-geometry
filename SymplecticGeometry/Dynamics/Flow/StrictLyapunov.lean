/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Metrizable.Basic
public import TauCeti.Dynamics.Flow.Stable
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Dynamics.Flow.Breaking
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# Breaking and sequential compactness for a flow with a strict Lyapunov function

Let `φ` be a flow of `ℝ` on a compact space and `g` a continuous real function that never
increases along the orbits of `φ`, and that is constant only along the orbits of rest points.
This file shows that the orbits of `φ` converge, up to time shifts and a subsequence, to broken
trajectories, as for the negative gradient flow of a Morse function.

These two hypotheses, `hanti : ∀ y, Antitone fun t ↦ g (φ t y)` and
`hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y`, are the convention of the library for a
strict Lyapunov function. A function that strictly decreases along the orbit of each point that
`φ` moves, `hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ g (φ t y)`, satisfies both
(`Flow.antitone_apply_of_strictAnti`, `Flow.apply_eq_self_of_forall_apply_eq_of_strictAnti`).
Only the strict bounds on a connecting orbit need `hstrict` itself:

* Along an orbit from `a` to `b ≠ a` such a function decreases strictly
  (`Flow.strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet`), and, if it is continuous at
  `a` and `b`, takes there only values strictly between `g b` and `g a`
  (`Flow.mem_Ioo_of_mem_unstableSet_inter_stableSet`), by Mathlib's `StrictAnti.lt_of_tendsto`
  and `StrictAnti.gt_of_tendsto`. The first follows the proof of Tau Ceti's
  `strictAnti_flow_of_mem_biUnion_unstableSet_inter_biUnion_stableSet`, in the namespace
  `TauCeti.IsBottAdaptedPseudoGradient` (`TauCeti/Geometry/Manifold/Morse/Bott/LevelCrossing.lean`),
  for any flow and a function that decreases strictly off the rest points in place of an adapted
  pseudo-gradient.

If `g` is continuous and decreases strictly along the forward orbits of a compact set `C` on the
level `c₃`, then for `c < c₃` some time `T > 0` carries `C` into `{c < g < c₁}`, for a level `c₁`
strictly between `c` and `c₃` (`Flow.exists_pos_exists_forall_apply_mem_Ioo`). The proof follows
that of Tau Ceti's `TauCeti.exists_pos_exists_forall_value_negativeGradientFlow_mem_Ioo`
(`TauCeti/Analysis/Calculus/Morse/CompactSublevel.lean`), for any flow and a function that
decreases strictly along the orbits of `C` in place of the negative gradient flow.

Under `hanti` and `hrest`:

* An orbit that stays, forward or backward in time, in a closed set holding only finitely many rest
  points converges to one of them (`Flow.exists_mem_stableSet_of_forall_mem_of_antitone`,
  `Flow.exists_mem_unstableSet_of_forall_mem_of_antitone`), by Tau Ceti's
  `Flow.exists_tendsto_atTop_of_antitone`.
* An orbit from `a` to `b` is a rest point if `g a ≤ g b`
  (`Flow.eq_of_mem_unstableSet_inter_stableSet_of_le`); so an orbit from a point to itself is
  that point, and `g b < g a` along an orbit from `a` to `b ≠ a`.
* On a compact metric space, an isolated rest point `x` is the centre of a closed ball in which
  every orbit trapped forward (backward) in time converges to `x` forward (backward) in time
  (`Flow.exists_pos_forall_mem_closedBall_of_antitone`), by the first item.
* At an isolated rest point `x` of a flow on a compact metrizable space, a sequence converging
  into the stable set of `x` from outside it breaks at `x`
  (`Flow.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet_of_antitone`, and its time
  reversal). This is Tau Ceti's `Flow.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet`
  on such a ball, for a metric compatible with the topology.
* If the flow has finitely many rest points, a sequence of points on orbits from `p` to `r`
  converges, after a subsequence and time shifts, to a trajectory broken along a chain of rest
  points with strictly decreasing values of `g`
  (`Flow.exists_subseq_tendsto_broken_of_antitone`).

The proofs adapt Tau Ceti's proofs for the flow of an adapted pseudo-gradient to any flow with a
strict Lyapunov function: `TauCeti.IsAdaptedPseudoGradient.mem_stableSet_of_forall_mem`,
`TauCeti.IsAdaptedPseudoGradient.mem_unstableSet_of_forall_mem` and
`TauCeti.IsAdaptedPseudoGradient.eq_of_mem_unstableSet_inter_stableSet` for the first two items,
`TauCeti.IsAdaptedPseudoGradient.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet` and
`TauCeti.IsAdaptedPseudoGradient.exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet` for the
third and fourth, and
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_subseq_tendsto_broken_of_tendsto_mem_stableSet`
and `TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.exists_subseq_tendsto_broken` for the last.
Where those order the chain by the Morse index, which decreases by the Morse–Smale condition, the
chains here are ordered by the values of `g`, and the induction runs over the number of rest points
below a given value. This ordering and this induction follow Tau Ceti's
`TauCeti.IsBottAdaptedPseudoGradient.exists_subseq_tendsto_broken_of_tendsto_mem_stableSet`, which
counts critical values where the proof here counts rest points.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3
  (compactness of spaces of trajectories).
-/

public section

open Filter Metric Set Topology

namespace Flow

variable {α : Type*} [TopologicalSpace α] {φ : Flow ℝ α} {g : α → ℝ}

/-! ### Strict decrease off the rest points -/

section Strict

/-- **A function strictly decreasing off the rest points never increases along the orbits.** If
`g` strictly decreases along the orbit of every point that `φ` moves, then `g` is antitone along
every orbit. This is Tau Ceti's `Flow.antitone_apply_of_lt` for this form of the hypothesis. -/
theorem antitone_apply_of_strictAnti
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ g (φ t y)) (y : α) :
    Antitone fun t ↦ g (φ t y) :=
  antitone_apply_of_lt (fun x t ht hne ↦ by
    simpa only [map_zero_apply] using hstrict x ⟨t, hne⟩ ht) y

/-- **A function strictly decreasing off the rest points is constant only along rest points.** If
`g` strictly decreases along the orbit of `y` whenever `φ` moves `y`, and `g` is constant along
the orbit of `y`, then `y` is a rest point. -/
theorem apply_eq_self_of_forall_apply_eq_of_strictAnti {y : α}
    (hstrict : (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ g (φ t y))
    (hy : ∀ t, g (φ t y) = g y) (t : ℝ) : φ t y = y := by
  by_contra hne
  exact zero_ne_one ((hstrict ⟨t, hne⟩).injective (by simp only [hy]))

end Strict

/-! ### A short descent from a level -/

/-- **A compact part of a level descends, but not far in a short time.** Let `g` be continuous,
`C` a compact set on the level `c₃` of `g`, along whose forward orbits `g` decreases strictly, and
`c < c₃`. There are a time `T > 0` and a level `c₁` with `c < c₁ < c₃` such that `φ T` carries
every point of `C` to a point where `g` takes a value strictly between `c` and `c₁`. -/
theorem exists_pos_exists_forall_apply_mem_Ioo (hg : Continuous g) {C : Set α} (hC : IsCompact C)
    {c c₃ : ℝ} (hc : c < c₃) (hCc : ∀ x ∈ C, g x = c₃)
    (hlt : ∀ x ∈ C, ∀ t > 0, g (φ t x) < g x) :
    ∃ T > 0, ∃ c₁, c < c₁ ∧ c₁ < c₃ ∧ ∀ x ∈ C, g (φ T x) ∈ Ioo c c₁ := by
  have hcont : Continuous fun z : ℝ × α ↦ g (φ z.1 z.2) :=
    hg.comp (φ.continuous continuous_fst continuous_snd)
  -- For a short time the points of `C` stay above the level `c`.
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ C, c < g (φ t x) :=
    hC.eventually_forall_of_forall_eventually fun x hx ↦
      hcont.continuousAt.eventually (lt_mem_nhds (by simpa [hCc x hx] using hc))
  obtain ⟨T, hTC, hT⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hlt' : ∀ x ∈ C, g (φ T x) < c₃ := fun x hx ↦ hCc x hx ▸ hlt x hx T hT
  obtain rfl | hne := C.eq_empty_or_nonempty
  · exact ⟨T, hT, (c + c₃) / 2, by linarith, by linarith, by simp⟩
  obtain ⟨x₀, hx₀, hmax⟩ := hC.exists_isMaxOn hne
    (hcont.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hmax' : ∀ x ∈ C, g (φ T x) ≤ g (φ T x₀) := fun x hx ↦ hmax hx
  refine ⟨T, hT, (g (φ T x₀) + c₃) / 2, ?_, ?_, fun x hx ↦ ⟨hTC x hx, ?_⟩⟩
  · linarith [hTC x₀ hx₀, hlt' x₀ hx₀]
  · linarith [hlt' x₀ hx₀]
  · linarith [hlt' x₀ hx₀, hmax' x hx]

/-! ### Trapped orbits and the strict decrease of `g` -/

section Trapped

variable [CompactSpace α] [T2Space α]

/-- **A trapped forward orbit converges to a rest point.** Let `g` be continuous, antitone along
the orbit of `w`, and constant only along the orbits of rest points. If the forward orbit of `w`
stays in a closed set `K` whose rest points lie in a finite set `C`, it converges to a point
of `C`. -/
theorem exists_mem_stableSet_of_forall_mem_of_antitone (hg : Continuous g) {w : α}
    (hanti : Antitone fun t ↦ g (φ t w))
    (hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y) {K C : Set α} (hK : IsClosed K)
    (hC : C.Finite) (hKC : ∀ x ∈ K, (∀ t, φ t x = x) → x ∈ C)
    (hw : ∀ t, 0 ≤ t → φ t w ∈ K) : ∃ p ∈ C, w ∈ stableSet φ p := by
  obtain ⟨p, hp, hlim⟩ := exists_tendsto_atTop_of_antitone φ hg w hanti hC fun z hz hconst ↦
    hKC z (hK.mem_of_mapClusterPt hz (eventually_atTop.2 ⟨0, hw⟩)) (hrest z hconst)
  exact ⟨p, hp, mem_stableSet.2 hlim⟩

/-- **A trapped backward orbit converges to a rest point.** The time reversal of
`Flow.exists_mem_stableSet_of_forall_mem_of_antitone`: if the backward orbit of `w` stays in a
closed set `K` whose rest points lie in a finite set `C`, it converges in backward time to a point
of `C`. -/
theorem exists_mem_unstableSet_of_forall_mem_of_antitone (hg : Continuous g) {w : α}
    (hanti : Antitone fun t ↦ g (φ t w))
    (hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y) {K C : Set α} (hK : IsClosed K)
    (hC : C.Finite) (hKC : ∀ x ∈ K, (∀ t, φ t x = x) → x ∈ C)
    (hw : ∀ t, t ≤ 0 → φ t w ∈ K) : ∃ p ∈ C, w ∈ unstableSet φ p := by
  obtain ⟨p, hp, hlim⟩ := exists_tendsto_atBot_of_antitone φ hg w hanti hC fun z hz hconst ↦
    hKC z (hK.mem_of_mapClusterPt hz (eventually_atBot.2 ⟨0, hw⟩)) (hrest z hconst)
  exact ⟨p, hp, mem_unstableSet.2 hlim⟩

end Trapped

section Order

variable [T1Space α]

/-- **An orbit from `a` to `b` with `g a ≤ g b` is a rest point.** Let `g` be continuous at `a` and
at `b`, antitone along the orbits, and constant only along the orbits of rest points. If the orbit
of `y` converges to `a` in backward time and to `b` in forward time, and `g a ≤ g b`, then
`y = a` and `y = b`. -/
theorem eq_of_mem_unstableSet_inter_stableSet_of_le {a b y : α} (hga : ContinuousAt g a)
    (hgb : ContinuousAt g b) (hanti : ∀ y, Antitone fun t ↦ g (φ t y))
    (hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y)
    (hy : y ∈ unstableSet φ a ∩ stableSet φ b) (hab : g a ≤ g b) : y = a ∧ y = b := by
  have hle_a (t : ℝ) : g (φ t y) ≤ g a :=
    le_of_mem_unstableSet_of_antitone ((apply_mem_unstableSet_iff φ t).2 hy.1) hga (hanti _)
  have hle_b (t : ℝ) : g b ≤ g (φ t y) :=
    le_of_mem_stableSet_of_antitone ((apply_mem_stableSet_iff φ t).2 hy.2) hgb (hanti _)
  have hy0 (t : ℝ) : g (φ t y) = g (φ 0 y) :=
    le_antisymm ((hle_a t).trans (hab.trans (hle_b 0))) ((hle_a 0).trans (hab.trans (hle_b t)))
  have hfix := hrest y fun t ↦ by rw [hy0 t, map_zero_apply]
  exact ⟨eq_of_mem_unstableSet hfix hy.1, eq_of_mem_stableSet hfix hy.2⟩

/-- **An orbit from a point back to itself is that point.** If `g` is continuous at `x`, antitone
along the orbits and constant only along the orbits of rest points, and the orbit of `y` converges
to `x` in backward and in forward time, then `y = x`. -/
theorem eq_of_mem_unstableSet_inter_stableSet_of_antitone {x y : α} (hg : ContinuousAt g x)
    (hanti : ∀ y, Antitone fun t ↦ g (φ t y))
    (hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y)
    (hy : y ∈ unstableSet φ x ∩ stableSet φ x) : y = x :=
  (eq_of_mem_unstableSet_inter_stableSet_of_le hg hg hanti hrest hy le_rfl).1

/-- **`g` drops strictly along an orbit between distinct points.** If `g` is continuous at `a` and
at `b`, antitone along the orbits and constant only along the orbits of rest points, and the orbit
of `y` converges to `a` in backward time and to `b ≠ a` in forward time, then `g b < g a`. -/
theorem lt_of_mem_unstableSet_inter_stableSet_of_antitone {a b y : α} (hab : a ≠ b)
    (hga : ContinuousAt g a) (hgb : ContinuousAt g b) (hanti : ∀ y, Antitone fun t ↦ g (φ t y))
    (hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y)
    (hy : y ∈ unstableSet φ a ∩ stableSet φ b) : g b < g a :=
  lt_of_not_ge fun h ↦ hab <| by
    obtain ⟨ha, hb⟩ := eq_of_mem_unstableSet_inter_stableSet_of_le hga hgb hanti hrest hy h
    exact ha.symm.trans hb

/-- **A function strictly decreasing off the rest points decreases strictly along a connecting
orbit.** Let `g` strictly decrease along the orbit of every point that the flow `φ` moves. Then
`g` strictly decreases along the orbit of a point of `Wᵘ(a) ∩ Wˢ(b)` with `a ≠ b`. -/
theorem strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet {a b x : α}
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ g (φ t y)) (hab : a ≠ b)
    (hx : x ∈ unstableSet φ a ∩ stableSet φ b) : StrictAnti fun t ↦ g (φ t x) := by
  refine hstrict x (not_forall.1 fun hfix ↦ hab ?_)
  -- A rest point is the limit of its own orbit in both directions of time.
  exact (eq_of_mem_unstableSet hfix hx.1).symm.trans (eq_of_mem_stableSet hfix hx.2)

/-- **A connecting orbit lies strictly between the values at its ends.** Let `g` strictly decrease
along the orbit of every point that the flow `φ` moves, and be continuous at `a` and `b`. Then a
point `x` of `Wᵘ(a) ∩ Wˢ(b)` with `a ≠ b` satisfies `g b < g x < g a`.

The hypotheses of `Flow.lt_of_mem_unstableSet_inter_stableSet_of_antitone` give `g b < g a` but
not these strict bounds, since they allow `g` to be constant on a half-orbit. -/
theorem mem_Ioo_of_mem_unstableSet_inter_stableSet {a b x : α}
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ g (φ t y)) (hga : ContinuousAt g a)
    (hgb : ContinuousAt g b) (hab : a ≠ b) (hx : x ∈ unstableSet φ a ∩ stableSet φ b) :
    g x ∈ Ioo (g b) (g a) := by
  have hanti := strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet hstrict hab hx
  exact ⟨by simpa only [map_zero_apply] using
      hanti.lt_of_tendsto (hgb.tendsto.comp (mem_stableSet.1 hx.2)) 0,
    by simpa only [map_zero_apply] using
      hanti.gt_of_tendsto (hga.tendsto.comp (mem_unstableSet.1 hx.1)) 0⟩

end Order

/-! ### Breaking at an isolated rest point -/

/-- **An isolated rest point traps orbits in a closed ball about it.** Let `φ` be a flow on a
compact metric space, with a continuous function `g` antitone along the orbits and constant only
along the orbits of rest points, and let `x` be an isolated rest point. Then for some `r > 0`
every orbit that stays in `closedBall x r` for all positive times converges to `x`, and every
orbit that stays there for all negative times converges to `x` in backward time. -/
theorem exists_pos_forall_mem_closedBall_of_antitone {α : Type*} [MetricSpace α] [CompactSpace α]
    {φ : Flow ℝ α} {g : α → ℝ} (hg : Continuous g) (hanti : ∀ y, Antitone fun t ↦ g (φ t y))
    (hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y) {x : α}
    (hx : ∀ᶠ y in 𝓝 x, (∀ t, φ t y = y) → y = x) :
    ∃ r > 0, (∀ w, (∀ t, 0 ≤ t → φ t w ∈ closedBall x r) → w ∈ stableSet φ x) ∧
      ∀ w, (∀ t, t ≤ 0 → φ t w ∈ closedBall x r) → w ∈ unstableSet φ x := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hx
  have hK : ∀ y ∈ closedBall x (ε / 2), (∀ t, φ t y = y) → y ∈ ({x} : Set α) := fun y hy hfix ↦
    hball (mem_ball.1 (closedBall_subset_ball (half_lt_self hε) hy)) hfix
  refine ⟨ε / 2, half_pos hε, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · obtain ⟨p, rfl, hp⟩ := exists_mem_stableSet_of_forall_mem_of_antitone hg (hanti w) hrest
      isClosed_closedBall (finite_singleton x) hK hw
    exact hp
  · obtain ⟨p, rfl, hp⟩ := exists_mem_unstableSet_of_forall_mem_of_antitone hg (hanti w) hrest
      isClosed_closedBall (finite_singleton x) hK hw
    exact hp

section Breaking

variable [TopologicalSpace.MetrizableSpace α] [CompactSpace α]

/-- **Sequences converging into a stable set break at its rest point.** Let `φ` be a flow on a
compact metrizable space, with a continuous function `g` antitone along the orbits and constant
only along the orbits of rest points. Let `x` be an isolated rest point, and `u` a sequence
converging to a point `y` of the stable set of `x`, with infinitely many terms off that stable set.
Then along indices `n k → ∞` and times `t k → +∞` the points `φ (t k) (u (n k))` converge to a
point of the unstable set of `x` other than `x`. -/
theorem exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet_of_antitone (hg : Continuous g)
    (hanti : ∀ y, Antitone fun t ↦ g (φ t y))
    (hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y) {x : α}
    (hx : ∀ᶠ y in 𝓝 x, (∀ t, φ t y = y) → y = x) {y : α} (hy : y ∈ stableSet φ x) {u : ℕ → α}
    (hu : Tendsto u atTop (𝓝 y)) (hux : ∃ᶠ n in atTop, u n ∉ stableSet φ x) :
    ∃ z ∈ unstableSet φ x, z ≠ x ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
      Tendsto n atTop atTop ∧ Tendsto t atTop atTop ∧
        Tendsto (fun k ↦ φ (t k) (u (n k))) atTop (𝓝 z) := by
  let _ : MetricSpace α := TopologicalSpace.metrizableSpaceMetric α
  obtain ⟨r, hr, hfwd, hbwd⟩ := exists_pos_forall_mem_closedBall_of_antitone hg hanti hrest hx
  obtain ⟨z, hz, hzr, n, t, hn, ht, hlim⟩ :=
    exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet hr isClosed_sphere.isCompact
      hfwd hbwd hy hu hux
  refine ⟨z, hz, fun h ↦ hr.ne ?_, n, t, hn, ht, hlim⟩
  rw [← hzr, h, dist_self]

/-- **Sequences converging into an unstable set break at its rest point.** The time reversal of
`Flow.exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet_of_antitone`: if `u` converges to a
point of the unstable set of an isolated rest point `x`, with infinitely many terms off it, then
along indices `n k → ∞` and times `t k → -∞` the points `φ (t k) (u (n k))` converge to a point of
the stable set of `x` other than `x`. -/
theorem exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet_of_antitone (hg : Continuous g)
    (hanti : ∀ y, Antitone fun t ↦ g (φ t y))
    (hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y) {x : α}
    (hx : ∀ᶠ y in 𝓝 x, (∀ t, φ t y = y) → y = x) {y : α} (hy : y ∈ unstableSet φ x)
    {u : ℕ → α} (hu : Tendsto u atTop (𝓝 y)) (hux : ∃ᶠ n in atTop, u n ∉ unstableSet φ x) :
    ∃ z ∈ stableSet φ x, z ≠ x ∧ ∃ (n : ℕ → ℕ) (t : ℕ → ℝ),
      Tendsto n atTop atTop ∧ Tendsto t atTop atBot ∧
        Tendsto (fun k ↦ φ (t k) (u (n k))) atTop (𝓝 z) := by
  let _ : MetricSpace α := TopologicalSpace.metrizableSpaceMetric α
  obtain ⟨r, hr, hfwd, hbwd⟩ := exists_pos_forall_mem_closedBall_of_antitone hg hanti hrest hx
  obtain ⟨z, hz, hzr, n, t, hn, ht, hlim⟩ :=
    exists_tendsto_mem_stableSet_of_tendsto_mem_unstableSet hr isClosed_sphere.isCompact
      hfwd hbwd hy hu hux
  refine ⟨z, hz, fun h ↦ hr.ne ?_, n, t, hn, ht, hlim⟩
  rw [← hzr, h, dist_self]

/-! ### Sequential compactness -/

/-- **Forward broken limits.** Let `φ` be a flow on a compact metrizable space with finitely many
rest points, and `g` a continuous function antitone along the orbits and constant only along the
orbits of rest points. Let `v` be a sequence of points of the stable set of `r`, converging to a
point `y` of the stable set of `b`. Then a subsequence of `v` converges, after time shifts tending
to `+∞`, to a trajectory broken along a chain of rest points `b = x 0, x 1, …, x k = r` with
strictly decreasing values of `g`. The component from `x i` to `x (i + 1)` passes through `z i`,
the limit of the points of the orbits of the subsequence at the times `s i`, and `s i' - s i`
tends to `+∞` whenever `i < i'`. -/
theorem exists_subseq_tendsto_broken_of_tendsto_mem_stableSet_of_antitone (hg : Continuous g)
    (hanti : ∀ y, Antitone fun t ↦ g (φ t y))
    (hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y)
    (hfin : {x | ∀ t, φ t x = x}.Finite) {b r y : α} (hy : y ∈ stableSet φ b) {v : ℕ → α}
    (hv : Tendsto v atTop (𝓝 y)) (hvr : ∀ j, v j ∈ stableSet φ r) :
    ∃ (k : ℕ) (x : Fin (k + 1) → α) (z : Fin k → α) (s : Fin k → ℕ → ℝ) (n : ℕ → ℕ),
      StrictMono n ∧ x 0 = b ∧ x (Fin.last k) = r ∧
      (∀ i t, φ t (x i) = x i) ∧ StrictAnti (fun i ↦ g (x i)) ∧
      (∀ i, z i ∈ unstableSet φ (x i.castSucc) ∩ stableSet φ (x i.succ)) ∧
      (∀ i, Tendsto (s i) atTop atTop) ∧
      (∀ i i', i < i' → Tendsto (fun j ↦ s i' j - s i j) atTop atTop) ∧
      ∀ i, Tendsto (fun j ↦ φ (s i j) (v (n j))) atTop (𝓝 (z i)) := by
  -- Break the limit at `b`, follow the outgoing orbit to the next rest point `b'`, with
  -- `g b' < g b`, and continue from there, by induction on the number of rest points below `g b`.
  induction hm : ({c | ∀ t, φ t c = c} ∩ {c | g c < g b}).ncard using Nat.strong_induction_on
    generalizing b y v with
  | _ m ih =>
    have hb := fixed_of_mem_stableSet hy
    -- The rest points other than `b` form a closed set, so `b` is isolated.
    have hiso : ∀ᶠ y in 𝓝 b, (∀ t, φ t y = y) → y = b := by
      filter_upwards [(hfin.sdiff (t := {b})).isClosed.isOpen_compl.mem_nhds (by simp)]
        with y hy hyc
      by_contra hyb
      exact hy ⟨hyc, hyb⟩
    by_cases hbr : b = r
    · subst hbr
      exact ⟨0, fun _ ↦ b, Fin.elim0, Fin.elim0, id, strictMono_id, rfl, rfl, fun _ ↦ hb,
        fun i j hij ↦ (hij.ne (Subsingleton.elim (α := Fin 1) i j)).elim, fun i ↦ i.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    obtain ⟨w, hwU, hwb, n₁, t, hn₁, ht, hlim⟩ :=
      exists_tendsto_mem_unstableSet_of_tendsto_mem_stableSet_of_antitone hg hanti hrest hiso hy hv
        (Frequently.of_forall fun j ↦ (disjoint_stableSet hbr).notMem_of_mem_right (hvr j))
    obtain ⟨ψ, hψ, hn₁ψ⟩ := strictMono_subseq_of_tendsto_atTop hn₁
    obtain ⟨b', -, hwb'⟩ := exists_mem_stableSet_of_forall_mem_of_antitone hg (hanti w) hrest
      isClosed_univ hfin (fun x _ hx ↦ hx) (w := w) fun _ _ ↦ mem_univ _
    have hbb' : b ≠ b' := by
      rintro rfl
      exact hwb (eq_of_mem_unstableSet_inter_stableSet_of_antitone hg.continuousAt hanti hrest
        ⟨hwU, hwb'⟩)
    have hlt := lt_of_mem_unstableSet_inter_stableSet_of_antitone hbb' hg.continuousAt
      hg.continuousAt hanti hrest ⟨hwU, hwb'⟩
    have hcard : ({c | ∀ t, φ t c = c} ∩ {c | g c < g b'}).ncard < m := by
      rw [← hm]
      refine ncard_lt_ncard ⟨fun c hc ↦ ⟨hc.1, hc.2.trans hlt⟩, fun h ↦ ?_⟩
        (hfin.subset inter_subset_left)
      exact lt_irrefl (g b') (h ⟨fixed_of_mem_stableSet hwb', hlt⟩).2
    obtain ⟨k, x, z, s, n, hn, hx0, hxk, hxc, hxi, hz, hs, hss, hzlim⟩ :=
      ih _ hcard hwb' (hlim.comp hψ.tendsto_atTop)
        (fun j ↦ isInvariant_stableSet _ r _ (hvr _)) rfl
    have hT : Tendsto (fun j ↦ t (ψ (n j))) atTop atTop :=
      ht.comp (hψ.tendsto_atTop.comp hn.tendsto_atTop)
    refine ⟨k + 1, Fin.cons b x, Fin.cons w z,
      Fin.cons (fun j ↦ t (ψ (n j))) (fun i j ↦ s i j + t (ψ (n j))), n₁ ∘ ψ ∘ n,
      hn₁ψ.comp hn, rfl, by rw [← Fin.succ_last, Fin.cons_succ, hxk],
      Fin.forall_fin_succ.2 ⟨hb, hxc⟩,
      ?_, Fin.forall_fin_succ.2 ⟨?_, fun i ↦ ?_⟩,
      Fin.forall_fin_succ.2 ⟨hT, fun i ↦ (hs i).atTop_add_atTop hT⟩, ?_,
      Fin.forall_fin_succ.2 ⟨(hlim.comp hψ.tendsto_atTop).comp hn.tendsto_atTop, fun i ↦ ?_⟩⟩
    · rw [Fin.strictAnti_iff_succ_lt] at hxi ⊢
      refine Fin.forall_fin_succ.2 ⟨by simpa [hx0] using hlt, fun i ↦ ?_⟩
      simpa [← Fin.succ_castSucc] using hxi i
    · simpa [hx0] using And.intro hwU hwb'
    · simpa [← Fin.succ_castSucc] using hz i
    · intro i i' hii'
      induction i' using Fin.cases with
      | zero => exact absurd hii' (Fin.not_lt_zero i)
      | succ i' =>
        induction i using Fin.cases with
        | zero => simpa using hs i'
        | succ i => simpa using hss i i' (Fin.succ_lt_succ_iff.1 hii')
    · simpa [map_add] using hzlim i

/-- **Sequential compactness of orbits, with broken limits.** Let `φ` be a flow on a compact
metrizable space with finitely many rest points, and `g` a continuous function antitone along the
orbits and constant only along the orbits of rest points. Let `u` be a sequence of points on
orbits from `p` to `r`. Then a subsequence of `u` converges, after time shifts, to a trajectory
broken along a chain of rest points `p = x 0, x 1, …, x k = r` with strictly decreasing values of
`g`. The component from `x i` to `x (i + 1)` passes through `z i`, the limit of the points of the
orbits of the subsequence at the times `s i`, and `s i' - s i` tends to `+∞` whenever `i < i'`. -/
theorem exists_subseq_tendsto_broken_of_antitone (hg : Continuous g)
    (hanti : ∀ y, Antitone fun t ↦ g (φ t y))
    (hrest : ∀ y, (∀ t, g (φ t y) = g y) → ∀ t, φ t y = y)
    (hfin : {x | ∀ t, φ t x = x}.Finite) {p r : α} {u : ℕ → α}
    (hu : ∀ j, u j ∈ unstableSet φ p ∩ stableSet φ r) :
    ∃ (k : ℕ) (x : Fin (k + 1) → α) (z : Fin k → α) (s : Fin k → ℕ → ℝ) (n : ℕ → ℕ),
      StrictMono n ∧ x 0 = p ∧ x (Fin.last k) = r ∧
      (∀ i t, φ t (x i) = x i) ∧ StrictAnti (fun i ↦ g (x i)) ∧
      (∀ i, z i ∈ unstableSet φ (x i.castSucc) ∩ stableSet φ (x i.succ)) ∧
      (∀ i i', i < i' → Tendsto (fun j ↦ s i' j - s i j) atTop atTop) ∧
      ∀ i, Tendsto (fun j ↦ φ (s i j) (u (n j))) atTop (𝓝 (z i)) := by
  -- Flow each `u j` backward until it lies in the `j`-th set of a countable basis at `p`. The
  -- resulting points converge to `p`, a point of the stable set of `p`, and break forward.
  obtain ⟨B, hB⟩ := (𝓝 p).exists_antitone_basis
  choose τ hτ using fun j ↦ ((mem_unstableSet.1 (hu j).1).eventually_mem (hB.mem j)).exists
  obtain ⟨k, x, z, s, n, hn, hx0, hxk, hxc, hxi, hz, -, hss, hzlim⟩ :=
    exists_subseq_tendsto_broken_of_tendsto_mem_stableSet_of_antitone hg hanti hrest hfin
      (self_mem_stableSet_iff.2 (fixed_of_mem_unstableSet (hu 0).1)) (hB.tendsto hτ)
      fun j ↦ isInvariant_stableSet _ r _ (hu j).2
  refine ⟨k, x, z, fun i j ↦ s i j + τ (n j), n, hn, hx0, hxk, hxc, hxi, hz,
    fun i i' hii' ↦ ?_, fun i ↦ ?_⟩
  · simpa only [add_sub_add_right_eq_sub] using hss i i' hii'
  · simpa only [map_add] using hzlim i

end Breaking

end Flow

end
