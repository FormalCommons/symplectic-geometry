/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords
import SymplecticGeometry.Dynamics.Flow.Orbit.Limit
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainOrbits
import SymplecticGeometry.Order.Filter.Frequently
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# Limits of points on the orbits of converging chains

Let chains `c a` of `SymplecticGeometry.BoxChainData` through `n + 1` boxes converge to a chain
`c₀`. Each `c a` follows the negative gradient flow between its boxes; inside a box of parameter
`τ > 0` its piece is a piece of the box of box time `-Real.log τ`, so that its exit point is the
image of its entrance point at that time, and a piece of parameter `0` enters in the stable set
and leaves in the unstable set of the critical point of the box. This file shows that a limit of
points of the orbits `BoxChainData.chainOrbits (c a)` on a level `L` that is not a critical value
of `f`, strictly between the values at the ends of the chains, lies in
`BoxChainData.chainOrbits c₀`. The proof uses of the pieces of positive parameter only the
relation between their entrance and exit points.

The file then applies this to the chains of the ends of
`BoxChainData.exists_homeomorph_brokenEndChains`: their points on the regular levels between
the ends, the broken trajectories that they record, depend continuously on the point of the cube.

The point `m a` lies on the orbit of one of the points of `c a`: its first point, an entrance
point or an exit point. Along a finer filter the kind of point is fixed, and the time from that
point to `m a` is of one sign. In forward time the proof goes from that point to the next one of
the chain, as long as the time to `m a` exceeds the time between them; it stops

* between two points joined by a bounded time, where `m₀` lies on the orbit of the limit point
  (`Flow.mem_orbit_of_tendsto_of_abs_le`);
* inside a box whose parameter tends to `0`, where the two-sided form
  `Flow.mem_orbit_or_mem_orbit_or_eq_of_mem_stableSet_of_mem_unstableSet` puts `m₀` on the orbit
  of the limit entrance or exit point, or on the level of the critical point of the box, which is
  not `L`;
* at a box where the pieces break, or after the last exit point, by the one-sided form
  `Flow.mem_orbit_or_le_of_tendsto_of_mem_stableSet`, where the other alternative contradicts the
  position of `L`.

Each forward step is stated once for an arbitrary flow, and the steps through a box and past an
end of the chain for any continuous function antitone along its orbits. The backward steps are
these forward steps for the reversed flow `Flow.reverse` and `-f`, which exchanges stable and
unstable sets (`Flow.stableSet_reverse`), as
`Flow.mem_orbit_or_le_of_tendsto_of_mem_unstableSet` is derived from its forward form.

## Main results

* `SymplecticGeometry.BoxChainData.mem_chainOrbits_of_tendsto_of_snd_eq`: the limit lies on the
  orbits of the limit chain, when each exit point of positive parameter `τ` is the image of its
  entrance point at time `-Real.log τ`.
* `SymplecticGeometry.BoxChainData.mem_chainOrbits_of_tendsto`: the same for pieces of
  `BoxChainData.segmentPieces`, in boxes whose maps read the flow.
* `SymplecticGeometry.BoxChainData.IsGluingTower.chainLevelPoints_eq_of_mem_chainOrbits`: for a
  chart `e` of the chains of the ends over the chart of the induction, a point of the orbits of
  `e q` on a regular level between the ends is the point of `e q` on that level.
* `SymplecticGeometry.BoxChainData.IsGluingTower.continuous_chainLevelPoints`: for a continuous
  map `e` onto the chains of the ends with the properties of the homeomorphism of
  `BoxChainData.exists_homeomorph_brokenEndChains`, the points of `e q` on the regular levels
  between the ends depend continuously on `q`. A cluster point of these points at `q` lies on the
  orbits of `e q` by `BoxChainData.mem_chainOrbits_of_tendsto`, and those orbits meet such a level
  only once (`BoxChainData.eq_of_mem_chainOrbits_of_apply_eq_of_runsAlongBroken`); since `M` is
  compact, this gives the continuity.
* `SymplecticGeometry.BoxChainData.IsGluingTower.continuous_chainLevelPoints_brokenTrajectorySpace`:
  the same map, as a map into `Flow.brokenTrajectorySpace`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3
  (compactness of spaces of trajectories).
-/

public section

open Bundle Filter Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

section Flow

variable {α : Type*} [TopologicalSpace α] {φ : Flow ℝ α} {κ : Type*} {l : Filter κ}
  {m : κ → α} {m₀ : α} {S : Set α}

/-- A step forward along a chain: either the times `t a` from `z a` to `m a` stay below the times
`u a` from `z a` to the next point `w a`, or along a finer filter `m a` lies at the nonnegative
time `t a - u a` after `w a`. -/
private theorem forward_split {Q : Prop} {z w : κ → α} {t u : κ → ℝ}
    (hw : ∀ᶠ a in l, w a = φ (u a) (z a)) (ht : ∀ᶠ a in l, 0 ≤ t a ∧ φ (t a) (z a) = m a)
    (hle : (∀ᶠ a in l, t a ≤ u a) → Q)
    (hnext : ∀ l' ≤ l, l'.NeBot →
      (∀ᶠ a in l', 0 ≤ t a - u a ∧ φ (t a - u a) (w a) = m a) → Q) : Q := by
  by_cases h : ∀ᶠ a in l, t a ≤ u a
  · exact hle h
  obtain ⟨l', hl', hne, hlt⟩ := (not_eventually.1 h).exists_le_eventually
  refine hnext l' hl' hne ?_
  filter_upwards [hw.filter_mono hl', ht.filter_mono hl', hlt] with a hwa hta hlt
  refine ⟨by linarith [not_le.1 hlt], ?_⟩
  rw [hwa, ← Flow.map_add, sub_add_cancel, hta.2]

variable [T2Space α]

/-- Going forward from `z a` to `w a = φ T (z a)`: if the limits of points at nonnegative times
after `w a` lie in `S`, so do those after `z a`, provided the orbit of `z₀ = lim z` lies in
`S`. -/
private theorem forward_gap {z w : κ → α} {z₀ : α} {T : ℝ} (hz : Tendsto z l (𝓝 z₀))
    (hz₀ : φ.orbit z₀ ⊆ S) (hw : ∀ a, w a = φ T (z a)) (hm : Tendsto m l (𝓝 m₀))
    (hnext : ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', 0 ≤ t a ∧ φ (t a) (w a) = m a) → m₀ ∈ S) :
    ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', 0 ≤ t a ∧ φ (t a) (z a) = m a) → m₀ ∈ S := by
  intro l' hl' hne t ht
  refine forward_split (u := fun _ ↦ T) (Eventually.of_forall hw) ht (fun hle ↦ hz₀ ?_)
    fun l'' hl'' hne' ht' ↦ hnext l'' (hl''.trans hl') hne' _ ht'
  exact Flow.mem_orbit_of_tendsto_of_abs_le (hz.mono_left hl') (C := T)
    ((ht.and hle).mono fun a h ↦ abs_le.2 ⟨by linarith [h.1.1, h.2], h.2⟩)
    ((hm.mono_left hl').congr' (ht.mono fun a h ↦ h.2.symm))

omit [T2Space α] in
/-- Backward steps for `φ` are forward steps for `φ.reverse`: if the limits of points at
nonnegative times after `z a` under the reversed flow lie in `S`, so do the limits of points at
nonpositive times from `z a` under `φ`. -/
private theorem nonpos_of_forward_reverse {z : κ → α}
    (h : ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', 0 ≤ t a ∧ φ.reverse (t a) (z a) = m a) → m₀ ∈ S) :
    ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', t a ≤ 0 ∧ φ (t a) (z a) = m a) → m₀ ∈ S :=
  fun l' hl' hne t ht ↦ h l' hl' hne (fun a ↦ -t a)
    (ht.mono fun a h ↦ ⟨neg_nonneg.2 h.1, by rw [Flow.reverse_apply, neg_neg, h.2]⟩)

omit [T2Space α] in
/-- The converse of `nonpos_of_forward_reverse`. -/
private theorem forward_reverse_of_nonpos {z : κ → α}
    (h : ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', t a ≤ 0 ∧ φ (t a) (z a) = m a) → m₀ ∈ S) :
    ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', 0 ≤ t a ∧ φ.reverse (t a) (z a) = m a) → m₀ ∈ S :=
  fun l' hl' hne t ht ↦ h l' hl' hne (fun a ↦ -t a)
    (ht.mono fun a h ↦ ⟨neg_nonpos.2 h.1, by rw [← Flow.reverse_apply, h.2]⟩)

/-- Going backward from `z a = φ T (w a)` to `w a`: if the limits of points at nonpositive times
from `w a` lie in `S`, so do those from `z a`, provided the orbit of `z₀ = lim z` lies in `S`.
This is `forward_gap` for the reversed flow. -/
private theorem backward_gap {z w : κ → α} {z₀ : α} {T : ℝ} (hz : Tendsto z l (𝓝 z₀))
    (hz₀ : φ.orbit z₀ ⊆ S) (hw : ∀ a, z a = φ T (w a)) (hm : Tendsto m l (𝓝 m₀))
    (hnext : ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', t a ≤ 0 ∧ φ (t a) (w a) = m a) → m₀ ∈ S) :
    ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', t a ≤ 0 ∧ φ (t a) (z a) = m a) → m₀ ∈ S :=
  nonpos_of_forward_reverse (forward_gap (φ := φ.reverse) hz (by rwa [Flow.orbit_reverse])
    (fun a ↦ by rw [hw, Flow.reverse_apply, Flow.map_neg_apply_map])
    hm (forward_reverse_of_nonpos hnext))

omit [T2Space α] in
/-- If the limits of points at nonnegative times after `z a`, and those at nonpositive times,
lie in `S`, then so does the limit of points `m a` that lie frequently on the orbit of `z a`. -/
private theorem mem_of_frequently {z : κ → α}
    (hF : ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', 0 ≤ t a ∧ φ (t a) (z a) = m a) → m₀ ∈ S)
    (hB : ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', t a ≤ 0 ∧ φ (t a) (z a) = m a) → m₀ ∈ S)
    (h : ∃ᶠ a in l, ∃ t, φ t (z a) = m a) : m₀ ∈ S := by
  classical
  obtain ⟨l', hl', hne, hex⟩ := h.exists_le_eventually
  let t : κ → ℝ := fun a ↦ if ha : ∃ t, φ t (z a) = m a then ha.choose else 0
  have ht : ∀ᶠ a in l', φ (t a) (z a) = m a := hex.mono fun a ha ↦ by
    simp only [t, ha, ↓reduceDIte]
    exact ha.choose_spec
  by_cases hs : ∀ᶠ a in l', t a ≤ 0
  · exact hB l' hl' hne t (hs.and ht)
  obtain ⟨l'', hl'', hne', hlt⟩ := (not_eventually.1 hs).exists_le_eventually
  refine hF l'' (hl''.trans hl') hne' t ?_
  filter_upwards [ht.filter_mono hl'', hlt] with a hta hlt
  exact ⟨(not_le.1 hlt).le, hta⟩

/-- Going forward through a piece from `z a` to `w a`, for a function `f` that is antitone along
the orbits of `φ`, on a level `L` that is not the value of `f` at `p`. Where the parameter `τ a`
is nonzero, `w a = φ (T a) (z a)`; where it is `0`, `z a` lies in the stable set of `p`, as does
`z₀ = lim z` if `τ₀ = lim τ` is `0`. If the limits of points `m a` at times in `[0, T a]` after
`z a` lie in `S`, and so do those at nonnegative times after `w a`, then so do those at
nonnegative times after `z a`, provided the orbit of `z₀` lies in `S`. -/
private theorem forward_piece {f : α → ℝ} (hf : Continuous f)
    (hanti : ∀ y, Antitone fun t ↦ f (φ t y)) {z w : κ → α} {z₀ p : α} {τ T : κ → ℝ} {τ₀ L : ℝ}
    (hz : Tendsto z l (𝓝 z₀)) (hτ : Tendsto τ l (𝓝 τ₀)) (hm : Tendsto m l (𝓝 m₀))
    (hfm₀ : f m₀ = L) (hfm : ∀ a, f (m a) = L) (hp : f p ≠ L) (hz₀ : φ.orbit z₀ ⊆ S)
    (hzero : ∀ a, τ a = 0 → z a ∈ φ.stableSet p) (hzero₀ : τ₀ = 0 → z₀ ∈ φ.stableSet p)
    (hflow : ∀ a, τ a ≠ 0 → w a = φ (T a) (z a))
    (hbox : ∀ l' ≤ l, l'.NeBot → ∀ s : κ → ℝ,
      (∀ᶠ a in l', τ a ≠ 0 ∧ 0 ≤ s a ∧ s a ≤ T a ∧ φ (s a) (z a) = m a) → m₀ ∈ S)
    (hnext : ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', 0 ≤ t a ∧ φ (t a) (w a) = m a) → m₀ ∈ S) :
    ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', 0 ≤ t a ∧ φ (t a) (z a) = m a) → m₀ ∈ S := by
  intro l' hl' hne t ht
  by_cases h0 : ∀ᶠ a in l', τ a ≠ 0
  · exact forward_split (h0.mono hflow) ht
      (fun hle ↦ hbox l' hl' hne t ((h0.and (ht.and hle)).mono fun a h ↦
        ⟨h.1, h.2.1.1, h.2.2, h.2.1.2⟩))
      fun l'' hl'' hne' ht' ↦ hnext l'' (hl''.trans hl') hne' _ ht'
  obtain ⟨l'', hl'', hne', hz'⟩ := (not_eventually.1 h0).exists_le_eventually
  have hzτ : ∀ᶠ a in l'', τ a = 0 := hz'.mono fun _ ↦ not_not.1
  have ht' := ht.filter_mono hl''
  replace hl'' := hl''.trans hl'
  have hτ₀ : τ₀ = 0 := tendsto_nhds_unique (hτ.mono_left hl'')
    (tendsto_const_nhds.congr' (hzτ.mono fun _ ha ↦ ha.symm))
  obtain ⟨a, ha, hta⟩ := (hzτ.and ht').exists
  have hle : f p ≤ L := by
    rw [← hfm a, ← hta.2]
    exact Flow.le_of_mem_stableSet_of_antitone (Flow.isInvariant_stableSet _ _ (t a) (hzero a ha))
      hf.continuousAt (hanti _)
  rcases Flow.mem_orbit_or_le_of_tendsto_of_mem_stableSet hf hanti (hz.mono_left hl'')
    (hzero₀ hτ₀) (ht'.mono fun a h ↦ h.1)
    ((hm.mono_left hl'').congr' (ht'.mono fun a h ↦ h.2.symm)) with h | h
  · exact hz₀ h
  · exact absurd (le_antisymm hle (hfm₀ ▸ h)) hp

/-- Going forward after the end `z a` of a chain, for a function `f` that is antitone along the
orbits of `φ`, on a level `L` above the value of `f` at `p` if `b` and at `q` otherwise. If `b`,
each `z a` lies in the unstable set of `p`; otherwise `z₀ = lim z` lies in the stable set of
`q`. Then the limits of points `m a` at nonnegative times after `z a` lie on the orbit of `z₀`,
so in `S` if that orbit lies in `S`. -/
private theorem forward_end {f : α → ℝ} (hf : Continuous f)
    (hanti : ∀ y, Antitone fun t ↦ f (φ t y)) {z : κ → α} {z₀ p q : α} {b : Bool} {L : ℝ}
    (hz : Tendsto z l (𝓝 z₀)) (hm : Tendsto m l (𝓝 m₀)) (hfm₀ : f m₀ = L)
    (hfm : ∀ a, f (m a) = L) (hL : f (cond b p q) < L)
    (hb : b = true → ∀ a, z a ∈ φ.unstableSet p) (hq : b = false → z₀ ∈ φ.stableSet q)
    (hz₀ : φ.orbit z₀ ⊆ S) :
    ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', 0 ≤ t a ∧ φ (t a) (z a) = m a) → m₀ ∈ S := by
  intro l' hl' hne t ht
  cases b with
  | false =>
    rcases Flow.mem_orbit_or_le_of_tendsto_of_mem_stableSet hf hanti (hz.mono_left hl') (hq rfl)
      (ht.mono fun a h ↦ h.1) ((hm.mono_left hl').congr' (ht.mono fun a h ↦ h.2.symm))
      with h | h
    · exact hz₀ h
    · simp only [Bool.cond_false] at hL
      linarith
  | true =>
    obtain ⟨a, hta⟩ := ht.exists
    have := Flow.le_of_mem_unstableSet_of_antitone
      (Flow.isInvariant_unstableSet _ _ (t a) (hb rfl a)) hf.continuousAt (hanti _)
    rw [hta.2, hfm a] at this
    simp only [Bool.cond_true] at hL
    linarith

end Flow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf) {n : ℕ} {κ : Type*}
  {l : Filter κ} {c : κ → Chains M (n + 1)} {c₀ : Chains M (n + 1)} {m : κ → M} {m₀ : M}
  {L : ℝ}

section Steps

variable {D}

/-- Inside box `j`, between the entrance point and the exit point of pieces of positive
parameter: the limit lies on the orbit of the limit entrance or exit point. -/
private theorem mem_chainOrbits_of_mem_box [l.NeBot] (j : Fin (n + 1))
    (hc : Tendsto c l (𝓝 c₀)) (hm : Tendsto m l (𝓝 m₀)) (hfm₀ : f m₀ = L)
    (hcrit : D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hLcrit : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, f p ≠ L)
    (hzero₀ : c₀.2.1 j = 0 → (c₀.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
      (c₀.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    {s : κ → ℝ}
    (hs : ∀ᶠ a in l, (c a).2.1 j ≠ 0 ∧
      ((c a).2.2 j).2 = negGradientFlow g hf (-Real.log ((c a).2.1 j)) ((c a).2.2 j).1 ∧
      0 ≤ s a ∧ s a ≤ -Real.log ((c a).2.1 j) ∧
      negGradientFlow g hf (s a) ((c a).2.2 j).1 = m a) :
    m₀ ∈ D.chainOrbits c₀ := by
  have hm' : Tendsto (fun a ↦ negGradientFlow g hf (s a) ((c a).2.2 j).1) l (𝓝 m₀) :=
    hm.congr' (hs.mono fun a h ↦ h.2.2.2.2.symm)
  by_cases hτ₀ : c₀.2.1 j = 0
  · obtain ⟨h₁, h₂⟩ := hzero₀ hτ₀
    rcases Flow.mem_orbit_or_mem_orbit_or_eq_of_mem_stableSet_of_mem_unstableSet hf.continuous
      (antitone_negGradientFlow g hf) (hc.snd_nhds.snd_nhds.apply_nhds j).fst_nhds
      (u := fun a ↦ -Real.log ((c a).2.1 j))
      ((hc.snd_nhds.snd_nhds.apply_nhds j).snd_nhds.congr' (hs.mono fun a h ↦ h.2.1)) h₁ h₂
      (hs.mono fun a h ↦ ⟨h.2.2.1, h.2.2.2.1⟩) hm' with h | h | h
    · exact D.orbit_entrance_subset_chainOrbits c₀ j h
    · exact D.orbit_exit_subset_chainOrbits c₀ j h
    · exact absurd (h.symm.trans hfm₀) (hLcrit _ hcrit)
  · have hu : Tendsto (fun a ↦ -Real.log ((c a).2.1 j)) l (𝓝 (-Real.log (c₀.2.1 j))) :=
      ((Real.continuousAt_log hτ₀).tendsto.comp (hc.snd_nhds.fst_nhds.apply_nhds j)).neg
    refine D.orbit_entrance_subset_chainOrbits c₀ j (Flow.mem_orbit_of_tendsto_of_abs_le
      (hc.snd_nhds.snd_nhds.apply_nhds j).fst_nhds (C := -Real.log (c₀.2.1 j) + 1)
      (((hu.eventually (eventually_lt_nhds (lt_add_one _))).and hs).mono fun a h ↦
        abs_le.2 ⟨?_, ?_⟩) hm')
    · linarith [h.1, h.2.2.2.1, h.2.2.2.2.1]
    · linarith [h.1, h.2.2.2.2.1]

/-- Forward through box `j`: from the entrance point on to the exit point. -/
private theorem forward_box (j : Fin (n + 1)) (hc : Tendsto c l (𝓝 c₀))
    (hm : Tendsto m l (𝓝 m₀)) (hfm₀ : f m₀ = L) (hfm : ∀ a, f (m a) = L)
    (hcrit : D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hLcrit : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, f p ≠ L)
    (hzero : ∀ a, (c a).2.1 j = 0 →
      ((c a).2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)))
    (hzero₀ : c₀.2.1 j = 0 → (c₀.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
      (c₀.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hflow : ∀ a, (c a).2.1 j ≠ 0 →
      ((c a).2.2 j).2 = negGradientFlow g hf (-Real.log ((c a).2.1 j)) ((c a).2.2 j).1)
    (hnext : ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', 0 ≤ t a ∧ negGradientFlow g hf (t a) ((c a).2.2 j).2 = m a) →
        m₀ ∈ D.chainOrbits c₀) :
    ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', 0 ≤ t a ∧ negGradientFlow g hf (t a) ((c a).2.2 j).1 = m a) →
        m₀ ∈ D.chainOrbits c₀ :=
  forward_piece hf.continuous (antitone_negGradientFlow g hf)
    (hc.snd_nhds.snd_nhds.apply_nhds j).fst_nhds (hc.snd_nhds.fst_nhds.apply_nhds j) hm hfm₀ hfm
    (hLcrit _ hcrit) (D.orbit_entrance_subset_chainOrbits c₀ j) hzero (fun h ↦ (hzero₀ h).1)
    hflow (fun _ hl' _ _ hs ↦ mem_chainOrbits_of_mem_box j (hc.mono_left hl')
      (hm.mono_left hl') hfm₀ hcrit hLcrit hzero₀
      (hs.mono fun a h ↦ ⟨h.1, hflow a h.1, h.2.1, h.2.2.1, h.2.2.2⟩)) hnext

/-- Backward through box `j`: from the exit point back to the entrance point. This is
`forward_piece` for the reversed flow and `-f`, as `forward_box` is for the flow and `f`. -/
private theorem backward_box (j : Fin (n + 1)) (hc : Tendsto c l (𝓝 c₀))
    (hm : Tendsto m l (𝓝 m₀)) (hfm₀ : f m₀ = L) (hfm : ∀ a, f (m a) = L)
    (hcrit : D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hLcrit : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, f p ≠ L)
    (hzero : ∀ a, (c a).2.1 j = 0 →
      ((c a).2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hzero₀ : c₀.2.1 j = 0 → (c₀.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
      (c₀.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    (hflow : ∀ a, (c a).2.1 j ≠ 0 →
      ((c a).2.2 j).2 = negGradientFlow g hf (-Real.log ((c a).2.1 j)) ((c a).2.2 j).1)
    (hnext : ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', t a ≤ 0 ∧ negGradientFlow g hf (t a) ((c a).2.2 j).1 = m a) →
        m₀ ∈ D.chainOrbits c₀) :
    ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', t a ≤ 0 ∧ negGradientFlow g hf (t a) ((c a).2.2 j).2 = m a) →
        m₀ ∈ D.chainOrbits c₀ := by
  refine nonpos_of_forward_reverse (forward_piece (f := -f) (L := -L) (p := D.c (j + 1))
    hf.continuous.neg
    (fun y ↦ Flow.antitone_reverse_neg (antitone_negGradientFlow g hf y))
    (hc.snd_nhds.snd_nhds.apply_nhds j).snd_nhds (hc.snd_nhds.fst_nhds.apply_nhds j) hm
    (by simp [hfm₀]) (by simp [hfm]) (by simpa using hLcrit _ hcrit)
    (by simpa only [Flow.orbit_reverse] using D.orbit_exit_subset_chainOrbits c₀ j)
    (by simpa only [Flow.stableSet_reverse] using hzero)
    (by simpa only [Flow.stableSet_reverse] using fun h ↦ (hzero₀ h).2)
    (T := fun a ↦ -Real.log ((c a).2.1 j)) (fun a h ↦ ?_) (fun _ hl' _ s hs ↦ ?_)
    (forward_reverse_of_nonpos hnext))
  · rw [Flow.reverse_apply, hflow a h, Flow.map_neg_apply_map]
  refine mem_chainOrbits_of_mem_box j (hc.mono_left hl') (hm.mono_left hl') hfm₀ hcrit hLcrit
    hzero₀ (s := fun a ↦ -Real.log ((c a).2.1 j) - s a) (hs.mono fun a h ↦
      ⟨h.1, hflow a h.1, by linarith [h.2.2.1], by linarith [h.2.1], ?_⟩)
  rw [← h.2.2.2, Flow.reverse_apply, hflow a h.1, ← Flow.map_add, sub_eq_neg_add]

/-- Forward after the last exit point. -/
private theorem forward_last (hc : Tendsto c l (𝓝 c₀)) (hm : Tendsto m l (𝓝 m₀))
    (hfm₀ : f m₀ = L) (hfm : ∀ a, f (m a) = L) {be : Bool} {ye : M}
    (hL : f (cond be (D.c (n + 1)) ye) < L)
    (hbe : be = true → ∀ a,
      ((c a).2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)))
    (hye : be = false → (c₀.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye) :
    ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', 0 ≤ t a ∧ negGradientFlow g hf (t a) ((c a).2.2 (Fin.last n)).2 = m a) →
        m₀ ∈ D.chainOrbits c₀ :=
  forward_end hf.continuous (antitone_negGradientFlow g hf)
    (hc.snd_nhds.snd_nhds.apply_nhds _).snd_nhds hm hfm₀ hfm hL hbe hye
    (D.orbit_exit_subset_chainOrbits c₀ _)

/-- Backward before the first point. This is `forward_end` for the reversed flow and `-f`, as
`forward_last` is for the flow and `f`. -/
private theorem backward_fst (hc : Tendsto c l (𝓝 c₀)) (hm : Tendsto m l (𝓝 m₀))
    (hfm₀ : f m₀ = L) (hfm : ∀ a, f (m a) = L) {bs : Bool} {xs : M}
    (hL : L < f (cond bs (D.c 1) xs))
    (hbs : bs = true → ∀ a, (c a).1 ∈ (negGradientFlow g hf).stableSet (D.c 1))
    (hxs : bs = false → c₀.1 ∈ (negGradientFlow g hf).unstableSet xs) :
    ∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
      (∀ᶠ a in l', t a ≤ 0 ∧ negGradientFlow g hf (t a) (c a).1 = m a) →
        m₀ ∈ D.chainOrbits c₀ :=
  nonpos_of_forward_reverse (forward_end (f := -f) (L := -L) (p := D.c 1) (q := xs)
    hf.continuous.neg
    (fun y ↦ Flow.antitone_reverse_neg (antitone_negGradientFlow g hf y)) hc.fst_nhds hm
    (by simp [hfm₀]) (by simp [hfm]) (neg_lt_neg hL)
    (by simpa only [Flow.unstableSet_reverse] using hbs)
    (by simpa only [Flow.stableSet_reverse] using hxs)
    (by simpa only [Flow.orbit_reverse] using D.orbit_fst_subset_chainOrbits c₀))

end Steps

/-- **A limit of points on the orbits of converging chains lies on the orbits of the limit
chain.** Let chains `c a` through `n + 1` boxes converge to `c₀` along a nontrivial filter. Let
each `c a` follow the flow between its boxes, have at each box `i` of parameter `τ ≠ 0` its exit
point at time `-Real.log τ` after its entrance point, and at each box of parameter `0` a piece
that enters in the stable set and leaves in the unstable set of the critical point `D.c (i + 1)`;
let the pieces of `c₀` of parameter `0` do the same. Let `bs` and `be` say whether the chains
are broken at their first and their last box (then the parameter of that box is `0` for each
`c a`), and put `xs' = D.c 1` if `bs` and `xs' = xs` otherwise, `ye' = D.c (n + 1)` if `be` and
`ye' = ye` otherwise, where `c₀` starts in the unstable set of `xs` if `bs` is false and leaves
its last box in the stable set of `ye` if `be` is false. If `L` lies strictly between `f ye'` and
`f xs'` and is not a critical value of `f`, and points `m a` of
`BoxChainData.chainOrbits (c a)` on the level `L` tend to `m₀`, then `m₀` lies in
`BoxChainData.chainOrbits c₀`. `BoxChainData.mem_chainOrbits_of_tendsto` is the form for pieces
of `BoxChainData.segmentPieces`. -/
theorem mem_chainOrbits_of_tendsto_of_snd_eq [l.NeBot] (hc : Tendsto c l (𝓝 c₀))
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hcT : ∀ a, D.FollowsFlow (c a))
    (hflow : ∀ a (i : Fin (n + 1)), (c a).2.1 i ≠ 0 →
      ((c a).2.2 i).2 = negGradientFlow g hf (-Real.log ((c a).2.1 i)) ((c a).2.2 i).1)
    (hzero : ∀ a (i : Fin (n + 1)), (c a).2.1 i = 0 →
      ((c a).2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        ((c a).2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)))
    (hzero₀ : ∀ i : Fin (n + 1), c₀.2.1 i = 0 →
      (c₀.2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        (c₀.2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)))
    {bs be : Bool} (hbs : bs = true → ∀ a, (c a).2.1 0 = 0)
    (hbe : be = true → ∀ a, (c a).2.1 (Fin.last n) = 0) {xs ye : M}
    (hxs : bs = false → c₀.1 ∈ (negGradientFlow g hf).unstableSet xs)
    (hye : be = false → (c₀.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye)
    (hL : L ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hLcrit : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, f p ≠ L) (hm : ∀ a, m a ∈ D.chainOrbits (c a))
    (hfm : ∀ a, f (m a) = L) (hm₀ : Tendsto m l (𝓝 m₀)) :
    m₀ ∈ D.chainOrbits c₀ := by
  have hfm₀ : f m₀ = L := tendsto_nhds_unique ((hf.continuous.tendsto m₀).comp hm₀)
    (tendsto_const_nhds.congr fun a ↦ (hfm a).symm)
  have hbe' : be = true → ∀ a,
      ((c a).2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)) :=
    fun h a ↦ by simpa using (hzero a (Fin.last n) (hbe h a)).2
  have hbs' : bs = true → ∀ a, (c a).1 ∈ (negGradientFlow g hf).stableSet (D.c 1) := fun h a ↦
    ((hcT a).entrance_zero_mem_iff (Flow.isInvariant_stableSet _ _)).1
      (by simpa using (hzero a 0 (hbs h a)).1)
  -- Forward: from the last exit point back to the first point.
  have hF : ∀ j : Fin (n + 1),
      (∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
        (∀ᶠ a in l', 0 ≤ t a ∧ negGradientFlow g hf (t a) ((c a).2.2 j).2 = m a) →
          m₀ ∈ D.chainOrbits c₀) ∧
      (∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
        (∀ᶠ a in l', 0 ≤ t a ∧ negGradientFlow g hf (t a) ((c a).2.2 j).1 = m a) →
          m₀ ∈ D.chainOrbits c₀) := by
    intro j
    induction j using Fin.reverseInduction with
    | last =>
      have h := forward_last hc hm₀ hfm₀ hfm hL.1 hbe' hye
      exact ⟨h, forward_box _ hc hm₀ hfm₀ hfm (hcrit _) hLcrit (fun a h ↦ (hzero a _ h).1)
        (hzero₀ _) (hflow · _) h⟩
    | cast j ih =>
      have h := forward_gap (hc.snd_nhds.snd_nhds.apply_nhds j.castSucc).snd_nhds
        (D.orbit_exit_subset_chainOrbits c₀ j.castSucc) (fun a ↦ (hcT a).entrance_succ j) hm₀ ih.2
      exact ⟨h, forward_box _ hc hm₀ hfm₀ hfm (hcrit _) hLcrit (fun a h ↦ (hzero a _ h).1)
        (hzero₀ _) (hflow · _) h⟩
  have hFfst := forward_gap hc.fst_nhds (D.orbit_fst_subset_chainOrbits c₀)
    (fun a ↦ (hcT a).entrance_zero) hm₀ (hF 0).2
  -- Backward: from the first point on to the last exit point.
  have hBfst := backward_fst hc hm₀ hfm₀ hfm hL.2 hbs' hxs
  have hB : ∀ j : Fin (n + 1),
      (∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
        (∀ᶠ a in l', t a ≤ 0 ∧ negGradientFlow g hf (t a) ((c a).2.2 j).1 = m a) →
          m₀ ∈ D.chainOrbits c₀) ∧
      (∀ l' ≤ l, l'.NeBot → ∀ t : κ → ℝ,
        (∀ᶠ a in l', t a ≤ 0 ∧ negGradientFlow g hf (t a) ((c a).2.2 j).2 = m a) →
          m₀ ∈ D.chainOrbits c₀) := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have h := backward_gap (hc.snd_nhds.snd_nhds.apply_nhds 0).fst_nhds
        (D.orbit_entrance_subset_chainOrbits c₀ 0) (fun a ↦ (hcT a).entrance_zero) hm₀ hBfst
      exact ⟨h, backward_box _ hc hm₀ hfm₀ hfm (hcrit _) hLcrit (fun a h ↦ (hzero a _ h).2)
        (hzero₀ _) (hflow · _) h⟩
    | succ j ih =>
      have h := backward_gap (hc.snd_nhds.snd_nhds.apply_nhds j.succ).fst_nhds
        (D.orbit_entrance_subset_chainOrbits c₀ j.succ) (fun a ↦ (hcT a).entrance_succ j) hm₀
        ih.2
      exact ⟨h, backward_box _ hc hm₀ hfm₀ hfm (hcrit _) hLcrit (fun a h ↦ (hzero a _ h).2)
        (hzero₀ _) (hflow · _) h⟩
  -- Each `m a` lies on the orbit of a point of `c a`; one kind of point occurs frequently.
  by_contra hmem
  have h₁ : ∀ᶠ a in l, ¬∃ t, negGradientFlow g hf t (c a).1 = m a :=
    not_frequently.1 fun h ↦ hmem (mem_of_frequently hFfst hBfst h)
  have h₂ : ∀ᶠ a in l, ∀ j : Fin (n + 1),
      (¬∃ t, negGradientFlow g hf t ((c a).2.2 j).1 = m a) ∧
        ¬∃ t, negGradientFlow g hf t ((c a).2.2 j).2 = m a :=
    eventually_all.2 fun j ↦
      (not_frequently.1 fun h ↦ hmem (mem_of_frequently (hF j).2 (hB j).1 h)).and
        (not_frequently.1 fun h ↦ hmem (mem_of_frequently (hF j).1 (hB j).2 h))
  obtain ⟨a, ha₁, ha₂⟩ := (h₁.and h₂).exists
  rcases D.mem_chainOrbits_iff.1 (hm a) with h | ⟨j, h | h | h⟩
  · exact ha₁ h
  · exact (ha₂ j).1 h
  · exact (ha₂ j).2 h
  · exact hLcrit _ (hcrit j) (by rw [← h]; exact hfm a)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **A limit of points on the orbits of converging chains lies on the orbits of the limit
chain**, for chains whose pieces of parameter `τ ≠ 0` are pieces of their box of box time
`-Real.log τ` (`BoxChainData.segmentPieces`), with box parameters in `[0, 1]` and maps `Φ j`
that read the flow in their boxes (`BoxChainData.ReadsFlow`). The other hypotheses and the
conclusion are those of `BoxChainData.mem_chainOrbits_of_tendsto_of_snd_eq`. -/
theorem mem_chainOrbits_of_tendsto (hΦ : D.ReadsFlow) [l.NeBot] (hc : Tendsto c l (𝓝 c₀))
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hcT : ∀ a, D.FollowsFlow (c a)) (hτ : ∀ a i, (c a).2.1 i ∈ Icc (0 : ℝ) 1)
    (hseg : ∀ a (i : Fin (n + 1)), (c a).2.1 i ≠ 0 →
      ∃ (γ' : (D.B i).unstable → (D.B i).stable) (X : Set ((D.B i).stable × (D.B i).unstable)),
        (c a).2.2 i ∈ D.segmentPieces i γ' X (-Real.log ((c a).2.1 i)))
    (hzero : ∀ a (i : Fin (n + 1)), (c a).2.1 i = 0 →
      ((c a).2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        ((c a).2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)))
    (hzero₀ : ∀ i : Fin (n + 1), c₀.2.1 i = 0 →
      (c₀.2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        (c₀.2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)))
    {bs be : Bool} (hbs : bs = true → ∀ a, (c a).2.1 0 = 0)
    (hbe : be = true → ∀ a, (c a).2.1 (Fin.last n) = 0) {xs ye : M}
    (hxs : bs = false → c₀.1 ∈ (negGradientFlow g hf).unstableSet xs)
    (hye : be = false → (c₀.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye)
    (hL : L ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hLcrit : ∀ p ∈ criticalPoints 𝓘(ℝ, E) f, f p ≠ L) (hm : ∀ a, m a ∈ D.chainOrbits (c a))
    (hfm : ∀ a, f (m a) = L) (hm₀ : Tendsto m l (𝓝 m₀)) :
    m₀ ∈ D.chainOrbits c₀ :=
  D.mem_chainOrbits_of_tendsto_of_snd_eq hc hcrit hcT (fun a i h ↦ by
      obtain ⟨γ', X, hq⟩ := hseg a i h
      exact D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ
        (neg_nonneg.2 (Real.log_nonpos (hτ a i).1 (hτ a i).2)) hq)
    hzero hzero₀ hbs hbe hxs hye hL hLcrit hm hfm hm₀

section GluingTower

open Metric

variable {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {μ' : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {bs be : Bool} {k : ℕ} {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ}
  {K : Set (D.B n).unstable}

/-- **A point of the orbits of a chain of the ends on a regular level is its point there.** Let
`P` be the chart through `n + 1` boxes of the induction (`BoxChainData.IsGluingTower`), for the
data `D'` of `D` with the fields `ρ₀`, `r` and `T`, where the maps `Φ j` of `D` read the flow in
their boxes and the boxes sit at critical points, and let `e` be a chart of the chains of the ends
`D'.brokenEndChains G bs be a K` (`BoxChainData.IsBrokenEndChainsChart`), for the size `a₀` of the
cube. Put `xs' = D.c 1` if `bs` and `xs' = xs` otherwise, `ye' = D.c (n + 1)` if `be` and
`ye' = ye` otherwise. If the level `lv i`, strictly between `f ye'` and `f xs'`, is not a critical
value of `f`, then every point `m` of `BoxChainData.chainOrbits (e q)` on that level is the point
`BoxChainData.chainLevelPoints` of `e q` at `i`. -/
theorem IsGluingTower.chainLevelPoints_eq_of_mem_chainOrbits
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    {ι : Type*} {lv : ι → ℝ}
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hlv : ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) {m : M}
    (hm : m ∈ D.chainOrbits (e q : Chains M (n + 1))) (hfm : f m = lv i) :
    D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
      (f (cond bs (D.c 1) xs)) i = m := by
  set D' : BoxChainData g hf := { D with ρ₀ := ρ₀, r := r, T := T }
  -- The orbits of a chain do not depend on the fields `ρ₀`, `r` and `T` of the data.
  have hD : ∀ c : Chains M (n + 1), D'.chainOrbits c = D.chainOrbits c :=
    D.chainOrbits_eq_of_c_eq rfl
  exact D.chainLevelPoints_eq hm hfm fun m' hm' hfm' ↦
    D'.eq_of_mem_chainOrbits_of_apply_eq_of_runsAlongBroken (hΦ.of_le ht.r_le)
      (D'.followsFlow_of_mem_pieceChains (ht.mem_paramChains_of_isBrokenEndChainsChart he q))
      (fun j ↦ hcrit j (by omega)) (he.runsAlongBroken ht.isGluingChart.le_one q)
      i.property hlv (hD _ ▸ hm') (hD _ ▸ hm) hfm' hfm

/-- **The points of the chains of the ends on the levels depend continuously on the cube.** Let
`P` be the chart through `n + 1` boxes of the induction (`BoxChainData.IsGluingTower`), for the
data `D'` of `D` with the fields `ρ₀`, `r` and `T`, where the maps `Φ j` of `D` read the flow in
their boxes and the boxes sit at critical points. Let `e` be a continuous chart of the chains of
the ends `D'.brokenEndChains G bs be a K` (`BoxChainData.IsBrokenEndChainsChart`), for the size
`a₀` of the cube: its chains start in the unstable set of `xs` when `bs` is false and leave the
last box in the stable set of `ye` when `be` is false. Put `xs' = D.c 1` if `bs` and `xs' = xs`
otherwise, `ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise. If no level of `lv` strictly
between `f ye'` and `f xs'` is a critical value of `f`, then the points of the chain `e q` on these
levels depend continuously on `q`.

When `xs' ≠ ye'`, these points lie in the space of broken trajectories from `xs'` to `ye'`
(`BoxChainData.IsGluingTower.chainLevelPoints_mem_brokenTrajectorySpace`), so that the map is
continuous into that space. -/
theorem IsGluingTower.continuous_chainLevelPoints
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) {ι : Type*} {lv : ι → ℝ}
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) :
    Continuous fun q ↦ D.chainLevelPoints (e q : Chains M (n + 1)) lv
      (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) := by
  set D' : BoxChainData g hf := { D with ρ₀ := ρ₀, r := r, T := T }
  have hΦ' : D'.ReadsFlow := hΦ.of_le ht.r_le
  have hcrit' : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f :=
    fun j ↦ hcrit j (by omega)
  have hpc := fun p ↦ ht.mem_paramChains_of_isBrokenEndChainsChart he p
  have hrun := fun p ↦ he.runsAlongBroken ht.isGluingChart.le_one p
  -- The box parameters of the chains of the ends lie in `[0, a] ⊆ [0, 1]`.
  have hτ : ∀ p i, (e p : Chains M (n + 1)).2.1 i ∈ Icc (0 : ℝ) 1 :=
    he.param_mem_Icc ht.isGluingChart.le_one
  -- The orbits of a chain do not depend on the fields `ρ₀`, `r` and `T` of the data.
  have hD : ∀ c : Chains M (n + 1), D'.chainOrbits c = D.chainOrbits c :=
    D.chainOrbits_eq_of_c_eq rfl
  -- Each chain of the ends meets each of the levels on its orbits.
  have hspec : ∀ q (i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))),
      D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)) i ∈ D.chainOrbits (e q : Chains M (n + 1)) ∧
        f (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)) i) = lv i := fun q i ↦ by
    refine D.chainLevelPoints_spec ?_
    rw [← hD]
    exact D'.exists_mem_chainOrbits_apply_eq_of_runsAlongBroken hΦ'
      (D'.followsFlow_of_mem_pieceChains (hpc q)) hcrit' (hrun q)
      (Ioo_subset_Icc_self i.property) (hlv i)
  refine continuous_pi fun i ↦ continuous_iff_continuousAt.2 fun q ↦ ?_
  -- `M` is compact, so it is enough that every cluster point is the point of `e q` at `i`.
  refine tendsto_nhds_of_unique_mapClusterPt fun m₀ hm₀ ↦ ?_
  obtain ⟨U, hU, hUm⟩ := mapClusterPt_iff_ultrafilter.1 hm₀
  -- A cluster point lies on the orbits of `e q`, on the level `lv i`.
  have hmem : m₀ ∈ D'.chainOrbits (e q : Chains M (n + 1)) :=
    D'.mem_chainOrbits_of_tendsto hΦ'
      (((continuous_subtypeVal.comp hec).tendsto q).mono_left hU) hcrit'
      (fun p ↦ D'.followsFlow_of_mem_pieceChains (hpc p))
      hτ (fun p ↦ he.isPadEndsChart.exists_mem_segmentPieces_of_ne_zero p)
      (fun p ↦ (hrun p).mem_stableSet_unstableSet) (hrun q).mem_stableSet_unstableSet
      (fun h p ↦ (hrun p).param_zero_eq_zero h) (fun h p ↦ (hrun p).param_last_eq_zero h)
      (hrun q).fst_mem_unstableSet (hrun q).exit_last_mem_stableSet i.property (hlv i)
      (fun p ↦ hD _ ▸ (hspec p i).1) (fun p ↦ (hspec p i).2) hUm
  have hfm₀ : f m₀ = lv i :=
    tendsto_nhds_unique ((hf.continuous.tendsto m₀).comp hUm)
      (tendsto_const_nhds.congr fun p ↦ ((hspec p i).2).symm)
  -- The orbits of `e q` meet the level `lv i` in one point only.
  exact (IsGluingTower.chainLevelPoints_eq_of_mem_chainOrbits D ht hΦ hcrit he (hlv i) q
    (hD _ ▸ hmem) hfm₀).symm

/-- **The broken trajectories of the chains of the ends depend continuously on the cube.** Under
the hypotheses of `BoxChainData.IsGluingTower.continuous_chainLevelPoints`, with `xs' ≠ ye'`, the
map that sends `q` to the points of the chain `e q` on the levels is continuous into the space of
broken trajectories from `xs'` to `ye'`
(`BoxChainData.IsGluingTower.chainLevelPoints_mem_brokenTrajectorySpace`). -/
theorem IsGluingTower.continuous_chainLevelPoints_brokenTrajectorySpace
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A μ' μ γ h T₀) (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hec : Continuous e) (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye) {ι : Type*}
    {lv : ι → ℝ}
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i) :
    Continuous fun q ↦ (⟨D.chainLevelPoints (e q : Chains M (n + 1)) lv
      (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
        IsGluingTower.chainLevelPoints_mem_brokenTrajectorySpace D ht hΦ hcrit he hne hlv q⟩ :
      (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)) :=
  (IsGluingTower.continuous_chainLevelPoints D ht hΦ hcrit he hec hlv).subtype_mk _

end GluingTower

end BoxChainData

end SymplecticGeometry

end
