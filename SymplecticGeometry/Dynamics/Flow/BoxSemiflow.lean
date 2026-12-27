/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.Topology.Algebra.Ring.Real
import SymplecticGeometry.Algebra.Order.Archimedean.Basic
import SymplecticGeometry.Topology.ContinuousOn
import SymplecticGeometry.Topology.MetricSpace.Pseudo.Constructions

/-!
# Semiflows on a box

Let `Eₛ` and `Eᵤ` be seminormed additive groups and `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ`. This file defines
when `Φ` is a semiflow on the box `closedBall 0 r ×ˢ closedBall 0 r`: `Φ 0` is the identity there,
and the semigroup law `Φ (a + b) = Φ a ∘ Φ b` holds for nonnegative times at the points of the box
that `Φ b` keeps in the box. The law is asked only there because `Φ` is typically a flow read
through a chart, which means nothing outside the chart. It is one of the hypotheses on the flow of
the continuous-time λ-lemma (`SymplecticGeometry.Dynamics.LambdaLemma.Flow`).

## Main definitions

* `SymplecticGeometry.IsBoxSemiflow`: `Φ` is a semiflow on the box of radius `r`.
* `SymplecticGeometry.IsBoxLocalFlow`: `Φ 0` is the identity on the box, the group law holds there
  for all real times, `Φ` is jointly continuous over the times `[-1, 1]`, and its time maps over
  `[-1, 1]` keep both axes.

## Main results

* `SymplecticGeometry.IsBoxSemiflow.mono`: a semiflow on a box is a semiflow on every smaller
  box.
* `SymplecticGeometry.IsBoxLocalFlow.mono`: the same for a flow on the box over the times
  `[-1, 1]`.
* `SymplecticGeometry.IsBoxLocalFlow.isBoxSemiflow`,
  `SymplecticGeometry.IsBoxLocalFlow.isBoxSemiflow_neg`: a flow on the box over the times
  `[-1, 1]`, such as a flow read through a chart (`Flow.IsBoxRead`), is a semiflow on the box,
  forward and backward in time.
* `SymplecticGeometry.IsBoxLocalFlow.swap_neg`: a flow on the box over the times `[-1, 1]`, run
  backward in time and conjugated by `Prod.swap`, is a flow on the box of `Eᵤ × Eₛ` over the
  same times.
* `SymplecticGeometry.IsBoxLocalFlow.apply_apply_neg`: such a flow at time `t` undoes the flow at
  time `-t` at a point of the box that the latter keeps in the box.
* `SymplecticGeometry.IsBoxLocalFlow.forall_apply_apply_neg_mem_and_apply_apply_neg`: when the
  backward orbit of a point of the box over `[0, t]` lies in the box, so does the forward orbit
  over `[0, t]` from its end, which returns to the point.
* `SymplecticGeometry.IsBoxLocalFlow.forall_apply_neg_apply_mem_and_apply_neg_apply`: the same
  with the two directions of time exchanged.
* `SymplecticGeometry.IsBoxLocalFlow.continuousOn_Icc_zero_one`,
  `SymplecticGeometry.IsBoxLocalFlow.continuousOn_neg`: joint continuity of such a flow forward
  and backward in time over `[0, 1]`, and
  `SymplecticGeometry.IsBoxLocalFlow.continuousOn_apply_neg`: at each point of the box,
  `s ↦ Φ (-s) q` is continuous on `[0, 1]`.
* `SymplecticGeometry.IsBoxLocalFlow.mapsTo_closure`: a time-`t` map, `t ∈ [-1, 1]`, that maps a
  subset of the box into a closed set maps its closure there too.
* `SymplecticGeometry.IsBoxLocalFlow.forall_apply_neg_mem_of_forall_mem_ball`: a backward orbit
  over `[0, v]`, `v ≤ 1`, that is in the open box at each time it is in the box stays in the box.
* `SymplecticGeometry.IsBoxSemiflow.swap`: a semiflow on the box, conjugated by `Prod.swap`, is
  a semiflow on the box of `Eᵤ × Eₛ`.
* `SymplecticGeometry.IsBoxSemiflow.forall_mem_Icc_of_step`: induction along the semiflow in
  steps of length at most one, over the times at which the orbit segments of a set of points lie
  in the box. It is `SymplecticGeometry.forall_mem_Icc_of_step` for `ℝ` and `h = 1`, with the
  semigroup law supplied to the step.
* `SymplecticGeometry.snd_flow_eq_zero_of_forall_flow_mem`,
  `SymplecticGeometry.fst_flow_eq_zero_of_forall_flow_mem`: if the time-`v` maps, `0 < v ≤ 1`,
  keep the stable axis `y = 0` (the unstable axis `x = 0`) on the box, then so do the orbit
  segments in the box that start on it.
* `SymplecticGeometry.IsBoxSemiflow.tendsto_flow_of_forall_flow_mem`: for a semiflow on the box
  that is continuous on `[0, 1] × box`, a limit of orbit segments in the box is one, and the flow
  passes to the limit along them.
* `SymplecticGeometry.eventually_forall_flow_mem_of_mem_ball`: from a point of the open box that
  `Φ 0` fixes, and along which `Φ` is continuous in time from the right at `0`, short orbit
  segments stay in the closed box, and
  `SymplecticGeometry.eventually_forall_flow_mem_of_mem_ball_of_continuousOn` is the same for `Φ`
  jointly continuous on `[0, 1] × box`.
* `SymplecticGeometry.eventually_forall_mem_forall_flow_mem_of_isCompact`: one time bound that
  works for all points of a compact set `K` inside the open box, for `Φ` jointly continuous within
  `[0, 1] × K` at the points of `{0} × K`, by the tube lemma; the pointwise lemma above is the
  case of a singleton `K`, and
  `SymplecticGeometry.IsBoxLocalFlow.eventually_forall_mem_forall_flow_mem_of_isCompact` is the
  same for a flow on the box over the times `[-1, 1]`;
  `SymplecticGeometry.IsBoxLocalFlow.eventually_forall_mem_forall_flow_mem_closedBall_of_lt`
  applies it to the whole closed box of such a flow, in proper spaces, with the segments in any
  larger closed box.
* `SymplecticGeometry.forall_flow_mem_and_flow_neg_flow_eq_of_forall_flow_mem`: under the group
  law across signs at `x`, if the orbit of `x` over `[t, 0]` lies in the box, then `Φ (-t)`
  carries `Φ t x` back to `x`, and `Φ t x` has its orbit in the box over `[0, T - t]` whenever
  the orbit of `x` lies in the box over `[0, T]`.
* `SymplecticGeometry.eventually_forall_mem_forall_flow_mem_and_flow_neg_flow_eq_of_isCompact`:
  short negative times, with one bound for all points of a compact set inside the open box,
  satisfy the hypothesis of the previous lemma; the lemma of the same name in the namespace
  `SymplecticGeometry.IsBoxLocalFlow`,
  `IsBoxLocalFlow.eventually_forall_mem_forall_flow_mem_and_flow_neg_flow_eq_of_isCompact`,
  is the same for a flow on the box over the times `[-1, 1]`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Filter Metric Set Topology

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [SeminormedAddGroup Eₛ] [SeminormedAddGroup Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- `Φ` is a semiflow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ`: `Φ 0` is the identity on the box,
and `Φ (a + b) x = Φ a (Φ b x)` for all times `a, b ≥ 0` and every point `x` of the box such
that `Φ b x` also lies in the box. -/
structure IsBoxSemiflow (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r : ℝ) : Prop where
  /-- `Φ 0` is the identity on the box. -/
  map_zero : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 x = x
  /-- The semigroup law, at points of the box whose image at the inner time lies in the box. -/
  map_add : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
    Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x)

/-- A semiflow on a box is a semiflow on every smaller box. -/
theorem IsBoxSemiflow.mono {r' : ℝ} (hΦ : IsBoxSemiflow Φ r) (hr : r' ≤ r) :
    IsBoxSemiflow Φ r' :=
  have hsub : closedBall (0 : Eₛ) r' ×ˢ closedBall (0 : Eᵤ) r' ⊆
      closedBall 0 r ×ˢ closedBall 0 r :=
    closedBall_prod_closedBall_subset_of_le hr
  { map_zero := fun x hx ↦ hΦ.map_zero x (hsub hx)
    map_add := fun a ha b hb x hx h ↦ hΦ.map_add a ha b hb x (hsub hx) (hsub h) }

/-- A semiflow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ`, conjugated by `Prod.swap`, is a semiflow
on the box of `Eᵤ × Eₛ` of the same radius. -/
theorem IsBoxSemiflow.swap (hΦ : IsBoxSemiflow Φ r) :
    IsBoxSemiflow (fun t (p : Eᵤ × Eₛ) ↦ (Φ t p.swap).swap) r where
  map_zero x hx := by simp [hΦ.map_zero x.swap ⟨hx.2, hx.1⟩]
  map_add a ha b hb x hx h := by
    simp only [Prod.swap_swap]
    rw [hΦ.map_add a ha b hb x.swap ⟨hx.2, hx.1⟩ ⟨h.2, h.1⟩]

/-- **Step-by-step induction along a semiflow on the box.** Let `s` be a set of points of the box
whose orbit segments over `[0, t]` lie in the box. A property `P u` of the time `u` that holds at
`0`, and passes from `u` to `v + u` whenever `0 ≤ u`, `0 < v ≤ 1` and `u + v ≤ t`, given that each
`x ∈ s` has `Φ u x` in the box and `Φ (v + u) x = Φ v (Φ u x)`, holds at every time of `[0, t]`. -/
theorem IsBoxSemiflow.forall_mem_Icc_of_step (hΦ : IsBoxSemiflow Φ r) {s : Set (Eₛ × Eᵤ)}
    (hs : s ⊆ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) {t : ℝ}
    (hst : ∀ x ∈ s, ∀ u ∈ Icc 0 t, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    {P : ℝ → Prop} (h0 : P 0)
    (hstep : ∀ u ≥ (0 : ℝ), ∀ v ∈ Ioc (0 : ℝ) 1, u + v ≤ t →
      (∀ x ∈ s, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧
        Φ (v + u) x = Φ v (Φ u x)) → P u → P (v + u)) :
    ∀ u ∈ Icc 0 t, P u :=
  SymplecticGeometry.forall_mem_Icc_of_step one_pos h0 fun u hu v hv huv ↦
    hstep u hu v hv huv fun x hx ↦
      have hux : u ∈ Icc 0 t := ⟨hu, by linarith [hv.1]⟩
      ⟨hst x hx u hux, hΦ.map_add v hv.1.le u hu x (hs hx) (hst x hx u hux)⟩

/-- **Orbit segments in the box keep the stable axis.** Let `Φ` be a semiflow on the box
`‖x‖, ‖y‖ ≤ r` whose time-`v` maps, `0 < v ≤ 1`, keep the stable axis `y = 0` on the box. If a
point of the box on the stable axis has its orbit segment over `[0, t]`, `t ≥ 0`, in the box, then
`Φ t` of it lies on the stable axis. -/
theorem snd_flow_eq_zero_of_forall_flow_mem
    (hΦ : IsBoxSemiflow Φ r)
    (hax : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      x.2 = 0 → (Φ v x).2 = 0)
    {q : Eₛ × Eᵤ} (hq : q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) (hq0 : q.2 = 0)
    {t : ℝ} (ht : 0 ≤ t)
    (hseg : ∀ u ∈ Icc 0 t, Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    (Φ t q).2 = 0 :=
  hΦ.forall_mem_Icc_of_step (s := {q}) (singleton_subset_iff.2 hq)
    (fun x hx ↦ by rw [mem_singleton_iff.1 hx]; exact hseg) (P := fun u ↦ (Φ u q).2 = 0)
    (by rw [hΦ.map_zero q hq, hq0])
    (fun _ _ v hv _ horb hu ↦ by
      obtain ⟨hqu, hqe⟩ := horb q (mem_singleton q)
      rw [hqe]
      exact hax v hv _ hqu hu) t ⟨ht, le_rfl⟩

/-- **Orbit segments in the box keep the unstable axis.** Let `Φ` be a semiflow on the box
`‖x‖, ‖y‖ ≤ r` whose time-`v` maps, `0 < v ≤ 1`, keep the unstable axis `x = 0` on the box. If a
point of the box on the unstable axis has its orbit segment over `[0, t]`, `t ≥ 0`, in the box,
then `Φ t` of it lies on the unstable axis. -/
theorem fst_flow_eq_zero_of_forall_flow_mem
    (hΦ : IsBoxSemiflow Φ r)
    (hax : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      x.1 = 0 → (Φ v x).1 = 0)
    {q : Eₛ × Eᵤ} (hq : q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) (hq0 : q.1 = 0)
    {t : ℝ} (ht : 0 ≤ t)
    (hseg : ∀ u ∈ Icc 0 t, Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    (Φ t q).1 = 0 := by
  -- Conjugating by `Prod.swap` exchanges the two axes.
  have h := snd_flow_eq_zero_of_forall_flow_mem hΦ.swap
    (fun v hv x hx hx0 ↦ by
      rw [Prod.snd_swap]
      exact hax v hv x.swap ⟨hx.2, hx.1⟩ (by rwa [Prod.fst_swap]))
    (q := q.swap) ⟨hq.2, hq.1⟩ (by rwa [Prod.snd_swap]) ht
    (fun u hu ↦ by rw [Prod.swap_swap]; exact ⟨(hseg u hu).2, (hseg u hu).1⟩)
  rwa [Prod.swap_swap, Prod.snd_swap] at h

/-- **Limits of orbit segments in the box.** Let `Φ` be a semiflow on the box `‖x‖, ‖y‖ ≤ r`
with `(t, x) ↦ Φ t x` continuous on `[0, 1] × box`. If, along a nontrivial filter, the times
`τ i ≥ 0` tend to `t` and the points `x i` of the box tend to `x₀`, and the orbit segment of each
`x i` over `[0, τ i]` lies in the box, then the orbit segment of `x₀` over `[0, t]` lies in the
box and `Φ (τ i) (x i)` tends to `Φ t x₀`. -/
theorem IsBoxSemiflow.tendsto_flow_of_forall_flow_mem (hΦ : IsBoxSemiflow Φ r)
    (hΦc : ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)))
    {ι : Type*} {U : Filter ι} [U.NeBot] {τ : ι → ℝ} {x : ι → Eₛ × Eᵤ} {t : ℝ}
    {x₀ : Eₛ × Eᵤ} (hτ : Tendsto τ U (𝓝 t)) (hx : Tendsto x U (𝓝 x₀))
    (hxb : ∀ᶠ i in U, x i ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hseg : ∀ᶠ i in U, 0 ≤ τ i ∧
      ∀ u ∈ Icc 0 (τ i), Φ u (x i) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    (∀ u ∈ Icc 0 t, Φ u x₀ ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Tendsto (fun i ↦ Φ (τ i) (x i)) U (𝓝 (Φ t x₀)) := by
  set box := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hbox : IsClosed box := isClosed_closedBall.prod isClosed_closedBall
  have hx₀ : x₀ ∈ box := hbox.mem_of_tendsto hx hxb
  have ht : 0 ≤ t := ge_of_tendsto hτ (hseg.mono fun _ hi ↦ hi.1)
  -- `Q u`: along every family of times tending to `u` inside `[0, τ i]`, the flow tends to
  -- `Φ u x₀`.
  let Q : ℝ → Prop := fun u ↦ ∀ σ : ι → ℝ, Tendsto σ U (𝓝 u) →
    (∀ᶠ i in U, 0 ≤ σ i ∧ σ i ≤ τ i) → Tendsto (fun i ↦ Φ (σ i) (x i)) U (𝓝 (Φ u x₀))
  have hQb : ∀ {u : ℝ} {σ : ι → ℝ}, Tendsto (fun i ↦ Φ (σ i) (x i)) U (𝓝 (Φ u x₀)) →
      (∀ᶠ i in U, 0 ≤ σ i ∧ σ i ≤ τ i) → Φ u x₀ ∈ box := fun h hσ ↦
    hbox.mem_of_tendsto h ((hseg.and hσ).mono fun i hi ↦ hi.1.2 _ ⟨hi.2.1, hi.2.2⟩)
  have hQ : ∀ u ∈ Icc 0 t, Q u := by
    refine SymplecticGeometry.forall_mem_Icc_of_step one_pos (fun σ hσ hστ ↦ ?_)
      fun u hu v hv _ hQu σ hσ hστ ↦ ?_
    · have h01 : ∀ᶠ i in U, σ i ∈ Icc (0 : ℝ) 1 :=
        (hστ.and (hσ.eventually (eventually_le_nhds zero_lt_one))).mono fun i hi ↦ ⟨hi.1.1, hi.2⟩
      exact (hΦc _ ⟨⟨le_rfl, zero_le_one⟩, hx₀⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hσ.prodMk_nhds hx, (h01.and hxb).mono fun _ hi ↦ hi⟩)
    · -- Split `σ i` as `min v (σ i) + max (σ i - v) 0`, the second time tending to `u`.
      have hρ : Tendsto (fun i ↦ max (σ i - v) 0) U (𝓝 u) := by
        simpa [max_eq_left hu] using (hσ.sub_const v).max (tendsto_const_nhds (x := (0 : ℝ)))
      have hρτ : ∀ᶠ i in U, 0 ≤ max (σ i - v) 0 ∧ max (σ i - v) 0 ≤ τ i :=
        hστ.mono fun i hi ↦ ⟨le_max_right _ _, (max_le (by linarith [hv.1]) hi.1).trans hi.2⟩
      have hu₁ := hQu _ hρ hρτ
      have hub := hQb hu₁ hρτ
      have hmin : Tendsto (fun i ↦ min v (σ i)) U (𝓝 v) := by
        simpa [min_eq_left (by linarith : v ≤ v + u)] using
          (tendsto_const_nhds (x := v)).min hσ
      have hlim : Tendsto (fun i ↦ Φ (min v (σ i)) (Φ (max (σ i - v) 0) (x i))) U
          (𝓝 (Φ v (Φ u x₀))) :=
        (hΦc _ ⟨⟨hv.1.le, hv.2⟩, hub⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
          ⟨hmin.prodMk_nhds hu₁, (hστ.and (hρτ.and hseg)).mono fun i hi ↦
            ⟨⟨le_min hv.1.le hi.1.1, (min_le_left _ _).trans hv.2⟩,
              hi.2.2.2 _ hi.2.1⟩⟩)
      rw [hΦ.map_add v hv.1.le u hu x₀ hx₀ hub]
      refine hlim.congr' ((hστ.and (hρτ.and (hseg.and hxb))).mono fun i hi ↦ ?_)
      rw [← hΦ.map_add _ (le_min hv.1.le hi.1.1) _ hi.2.1.1 _ hi.2.2.2 (hi.2.2.1.2 _ hi.2.1)]
      congr 1
      rcases le_total (σ i) v with h | h
      · simp [h]
      · simp [h]
  refine ⟨fun u hu ↦ ?_, hQ t ⟨ht, le_rfl⟩ τ hτ (hseg.mono fun _ hi ↦ ⟨hi.1, le_rfl⟩)⟩
  have hστ : ∀ᶠ i in U, 0 ≤ min u (τ i) ∧ min u (τ i) ≤ τ i :=
    hseg.mono fun _ hi ↦ ⟨le_min hu.1 hi.1, min_le_right _ _⟩
  refine hQb (hQ u hu _ ?_ hστ) hστ
  simpa [min_eq_left hu.2] using (tendsto_const_nhds (x := u)).min hτ

/-- **Short orbit segments from a compact subset of the open box stay in the box, uniformly.**
Let `K` be a compact subset of the open box `‖x‖, ‖y‖ < r` whose points `Φ 0` fixes, and let
`(t, x) ↦ Φ t x` be continuous within `[0, 1] ×ˢ K` at the points `(0, q)`, `q ∈ K`. Then for
every time `t` close enough to `0`, the orbit segment over `[0, t]` of every point of `K` lies in
the closed box. -/
theorem eventually_forall_mem_forall_flow_mem_of_isCompact {K : Set (Eₛ × Eᵤ)}
    (hK : IsCompact K) (hKr : K ⊆ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r)
    (h₀ : ∀ q ∈ K, Φ 0 q = q)
    (hΦc : ∀ q ∈ K,
      ContinuousWithinAt (fun p : ℝ × (Eₛ × Eᵤ) ↦ Φ p.1 p.2) (Icc 0 1 ×ˢ K) (0, q)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q ∈ K, ∀ u ∈ Icc 0 t,
      Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  -- Near each `(0, q)` with `q ∈ K`, the points of `[0, 1] ×ˢ K` go into the open box.
  have hloc : ∀ q ∈ K, ∀ᶠ p : ℝ × (Eₛ × Eᵤ) in 𝓝 (0, q),
      p.1 ∈ Icc 0 1 → p.2 ∈ K → Φ p.1 p.2 ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r := by
    intro q hq
    have hmem : ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r ∈ 𝓝 (Φ 0 q) := by
      rw [h₀ q hq]
      exact (isOpen_ball.prod isOpen_ball).mem_nhds (hKr hq)
    exact (mem_nhdsWithin_iff_eventually.1 (hΦc q hq hmem)).mono
      fun p hp h₁ h₂ ↦ hp ⟨h₁, h₂⟩
  -- The tube lemma makes the neighbourhood of times uniform over `K`.
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hK.eventually_forall_of_forall_eventually (P := fun s q ↦
      s ∈ Icc 0 1 → q ∈ K → Φ s q ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) hloc)
  filter_upwards [Iio_mem_nhds (lt_min hε zero_lt_one)] with t ht q hq u hu
  have hu₁ : u < min ε 1 := hu.2.trans_lt ht
  have hu' : u ∈ ball (0 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact hu₁.trans_le (min_le_left _ _)
  exact prod_mono ball_subset_closedBall ball_subset_closedBall
    (hball u hu' q hq ⟨hu.1, hu₁.le.trans (min_le_right _ _)⟩ hq)

/-- **Short orbit segments from the open box stay in the box.** If `Φ 0` fixes a point `q` of
the open box `‖x‖, ‖y‖ < r` and `s ↦ Φ s q` is continuous from the right at `0`, then for every
time `t` close enough to `0` the orbit segment of `q` over `[0, t]` lies in the closed box. This is
`SymplecticGeometry.eventually_forall_mem_forall_flow_mem_of_isCompact` for `K = {q}`. -/
theorem eventually_forall_flow_mem_of_mem_ball {q : Eₛ × Eᵤ}
    (hq : q ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) (h₀ : Φ 0 q = q)
    (hcont : ContinuousWithinAt (fun s ↦ Φ s q) (Ici 0) 0) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u ∈ Icc 0 t,
      Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  refine (eventually_forall_mem_forall_flow_mem_of_isCompact isCompact_singleton
    (singleton_subset_iff.2 hq) (fun _ h ↦ h ▸ h₀) fun y hy ↦ ?_).mono
    fun t ht ↦ ht q rfl
  rw [mem_singleton_iff.1 hy]
  exact (hcont.mono Icc_subset_Ici_self).prod_singleton_right

/-- **Short orbit segments from the open box stay in the box**, for `(t, x) ↦ Φ t x` continuous
on `[0, 1]` times the closed box: the continuity in time at `q` that
`SymplecticGeometry.eventually_forall_flow_mem_of_mem_ball` asks for follows. -/
theorem eventually_forall_flow_mem_of_mem_ball_of_continuousOn {q : Eₛ × Eᵤ}
    (hq : q ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) (h₀ : Φ 0 q = q)
    (hΦc : ContinuousOn (fun p : ℝ × (Eₛ × Eᵤ) ↦ Φ p.1 p.2)
      (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r))) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ u ∈ Icc 0 t,
      Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  have hqb := prod_mono ball_subset_closedBall ball_subset_closedBall hq
  refine eventually_forall_flow_mem_of_mem_ball hq h₀ ?_
  exact ((hΦc.comp (Continuous.prodMk_left q).continuousOn fun _ hs ↦ ⟨hs, hqb⟩) 0
    ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)

/-- **Moving a point back along an orbit segment in the box.** Let `Φ 0` fix `x`, and let the
group law `Φ (a + b) x = Φ a (Φ b x)` hold for all real times `a`, `b` such that `Φ b x` lies in
the box of radius `r` in both factors. If `t ≤ 0` and the orbit of `x` over `[t, 0]` lies in the
box, then
* the orbit of `Φ t x` over `[0, -t]` lies in the box;
* `Φ (-t)` carries `Φ t x` back to `x`;
* for every `T` such that the orbit of `x` over `[0, T]` lies in the box, the orbit of `Φ t x`
  over `[0, T - t]` lies in the box. -/
theorem forall_flow_mem_and_flow_neg_flow_eq_of_forall_flow_mem {x : Eₛ × Eᵤ}
    (h₀ : Φ 0 x = x)
    (hadd : ∀ a b : ℝ,
      Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x))
    {t : ℝ} (ht : t ≤ 0)
    (hback : ∀ u ∈ Icc t 0, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    (∀ u ∈ Icc 0 (-t), Φ u (Φ t x) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Φ (-t) (Φ t x) = x ∧
      ∀ T : ℝ, (∀ u ∈ Icc 0 T, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
        ∀ u ∈ Icc 0 (T - t), Φ u (Φ t x) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  have htK := hback t ⟨le_rfl, ht⟩
  -- Forward from `Φ t x` is forward from `x`, shifted by `t`.
  refine ⟨fun u hu ↦ ?_, by rw [← hadd (-t) t htK, neg_add_cancel, h₀], fun T hT u hu ↦ ?_⟩
  · rw [← hadd u t htK]
    exact hback _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  rw [← hadd u t htK]
  rcases le_total (u + t) 0 with h | h
  · exact hback _ ⟨by linarith [hu.1], h⟩
  · exact hT _ ⟨h, by linarith [hu.2]⟩

/-- **Moving the points of a compact subset of the open box back for a short time,
uniformly.** Let `K` be a compact subset of the open box `‖x‖, ‖y‖ < r`. Let `Φ 0` fix every
point `x` of `K`, let the group law `Φ (a + b) x = Φ a (Φ b x)` hold for all real times `a`, `b`
such that `Φ b x` lies in the box of radius `r` in both factors, and let `(s, x) ↦ Φ (-s) x` be
continuous within `[0, 1] ×ˢ K` at the points `(0, x)`, `x ∈ K`. Then for every `t ≤ 0` close
enough to `0`, and every `x ∈ K`:
* the orbit of `x` over `[t, 0]` lies in the box;
* the orbit of `Φ t x` over `[0, -t]` lies in the box;
* `Φ (-t)` carries `Φ t x` back to `x`;
* for every `T` such that the orbit of `x` over `[0, T]` lies in the box, the orbit of `Φ t x`
  over `[0, T - t]` lies in the box.

The first item is `SymplecticGeometry.eventually_forall_mem_forall_flow_mem_of_isCompact` for the
reversed flow `s ↦ Φ (-s)`; the others follow from it by
`SymplecticGeometry.forall_flow_mem_and_flow_neg_flow_eq_of_forall_flow_mem`. -/
theorem eventually_forall_mem_forall_flow_mem_and_flow_neg_flow_eq_of_isCompact
    {K : Set (Eₛ × Eᵤ)} (hK : IsCompact K) (hKr : K ⊆ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r)
    (h₀ : ∀ x ∈ K, Φ 0 x = x)
    (hadd : ∀ x ∈ K, ∀ a b : ℝ,
      Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x))
    (hΦc : ∀ x ∈ K,
      ContinuousWithinAt (fun p : ℝ × (Eₛ × Eᵤ) ↦ Φ (-p.1) p.2) (Icc 0 1 ×ˢ K) (0, x)) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → ∀ x ∈ K,
      (∀ u ∈ Icc t 0, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      (∀ u ∈ Icc 0 (-t), Φ u (Φ t x) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Φ (-t) (Φ t x) = x ∧
      ∀ T : ℝ, (∀ u ∈ Icc 0 T, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
        ∀ u ∈ Icc 0 (T - t), Φ u (Φ t x) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  -- The orbits over `[t, 0]` are the orbits over `[0, -t]` of the reversed flow.
  have hrev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ K, ∀ u ∈ Icc 0 (-t),
      Φ (-u) x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    (show Tendsto (fun t : ℝ ↦ -t) (𝓝 0) (𝓝 0) by simpa using tendsto_neg (0 : ℝ)).eventually
      (eventually_forall_mem_forall_flow_mem_of_isCompact (Φ := fun s ↦ Φ (-s)) hK hKr
        (fun x hx ↦ by rw [neg_zero, h₀ x hx]) hΦc)
  filter_upwards [hrev] with t hrev ht0 x hx
  have hback : ∀ u ∈ Icc t 0, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    fun u hu ↦ by simpa using hrev x hx (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  exact ⟨hback, forall_flow_mem_and_flow_neg_flow_eq_of_forall_flow_mem (h₀ x hx) (hadd x hx) ht0
    hback⟩

/-- **A flow on the box over the times `[-1, 1]`.** On the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ`,
`Φ 0` is the identity; `Φ (a + b) x = Φ a (Φ b x)` for all real `a`, `b` and every point `x` of
the box such that `Φ b x` lies in the box; `(t, x) ↦ Φ t x` is continuous on `[-1, 1]` times the
box; and for `s ∈ [-1, 1]`, `Φ s` maps the points `(0, y)` of the box into the axis `x = 0`, and
the points `(x, 0)` of the box into the axis `y = 0`. -/
structure IsBoxLocalFlow (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r : ℝ) : Prop where
  /-- `Φ 0` is the identity on the box. -/
  map_zero : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 x = x
  /-- The group law for all real times, at points whose image at the inner time is in the box. -/
  map_add : ∀ a b : ℝ, ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
    Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x)
  /-- Joint continuity for times in `[-1, 1]`. -/
  continuousOn : ContinuousOn (fun p : ℝ × (Eₛ × Eᵤ) ↦ Φ p.1 p.2)
    (Icc (-1) 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r))
  /-- The time-`s` maps, `s ∈ [-1, 1]`, keep the unstable axis `x = 0`. -/
  fst_apply_zero_left : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ y ∈ closedBall (0 : Eᵤ) r, (Φ s (0, y)).1 = 0
  /-- The time-`s` maps, `s ∈ [-1, 1]`, keep the stable axis `y = 0`. -/
  snd_apply_zero_right : ∀ s ∈ Icc (-1 : ℝ) 1, ∀ x ∈ closedBall (0 : Eₛ) r, (Φ s (x, 0)).2 = 0

namespace IsBoxLocalFlow

/-- A flow on the box over the times `[-1, 1]` is a semiflow on the box
(`SymplecticGeometry.IsBoxSemiflow`): the group law for times `≥ 0` is a case of the group law
for all real times. -/
theorem isBoxSemiflow (hΦ : IsBoxLocalFlow Φ r) : IsBoxSemiflow Φ r :=
  ⟨hΦ.map_zero, fun a _ b _ ↦ hΦ.map_add a b⟩

/-- A flow on the box over the times `[-1, 1]`, run backward in time, is a semiflow on the box
(`SymplecticGeometry.IsBoxSemiflow`): the group law for times `≤ 0` is a case of the group law
for all real times. -/
theorem isBoxSemiflow_neg (hΦ : IsBoxLocalFlow Φ r) : IsBoxSemiflow (fun t ↦ Φ (-t)) r :=
  ⟨fun x hx ↦ by simpa using hΦ.map_zero x hx, fun a _ b _ x hx hb ↦ by
    simpa only [neg_add] using hΦ.map_add (-a) (-b) x hx hb⟩

/-- A flow on the box over the times `[-1, 1]`, run backward in time and conjugated by
`Prod.swap`, is a flow on the box of `Eᵤ × Eₛ` over the times `[-1, 1]`. -/
theorem swap_neg (hΦ : IsBoxLocalFlow Φ r) :
    IsBoxLocalFlow (fun t (p : Eᵤ × Eₛ) ↦ (Φ (-t) p.swap).swap) r where
  map_zero x hx := by simp [hΦ.map_zero x.swap ⟨hx.2, hx.1⟩]
  map_add a b x hx h := by
    simp only [Prod.swap_swap, neg_add]
    rw [hΦ.map_add (-a) (-b) x.swap ⟨hx.2, hx.1⟩ ⟨h.2, h.1⟩]
  continuousOn := continuous_swap.comp_continuousOn <| hΦ.continuousOn.comp
    (continuous_fst.neg.prodMk (continuous_swap.comp continuous_snd)).continuousOn
    fun p hp ↦ ⟨by simp only [Pi.neg_apply, mem_Icc]; constructor <;> linarith [hp.1.1, hp.1.2],
      hp.2.2, hp.2.1⟩
  fst_apply_zero_left s hs y hy :=
    hΦ.snd_apply_zero_right (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ y hy
  snd_apply_zero_right s hs x hx :=
    hΦ.fst_apply_zero_left (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ x hx

/-- A flow on a box over the times `[-1, 1]` is one on every smaller box. -/
theorem mono {r' : ℝ} (hΦ : IsBoxLocalFlow Φ r) (hr : r' ≤ r) :
    IsBoxLocalFlow Φ r' :=
  have hsub : closedBall (0 : Eₛ) r' ×ˢ closedBall (0 : Eᵤ) r' ⊆
      closedBall 0 r ×ˢ closedBall 0 r :=
    closedBall_prod_closedBall_subset_of_le hr
  { map_zero := fun x hx ↦ hΦ.map_zero x (hsub hx)
    map_add := fun a b x hx hb ↦ hΦ.map_add a b x (hsub hx) (hsub hb)
    continuousOn := hΦ.continuousOn.mono (prod_mono subset_rfl hsub)
    fst_apply_zero_left := fun s hs y hy ↦
      hΦ.fst_apply_zero_left s hs y (closedBall_subset_closedBall hr hy)
    snd_apply_zero_right := fun s hs x hx ↦
      hΦ.snd_apply_zero_right s hs x (closedBall_subset_closedBall hr hx) }

/-- A flow on the box over the times `[-1, 1]` depends only on the values of its time maps on the
box. -/
theorem congr {Ψ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} (hΦ : IsBoxLocalFlow Φ r)
    (h : ∀ t, EqOn (Φ t) (Ψ t) (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)) :
    IsBoxLocalFlow Ψ r where
  map_zero x hx := by rw [← h 0 hx, hΦ.map_zero x hx]
  map_add a b x hx hb := by
    rw [← h b hx] at hb
    rw [← h (a + b) hx, ← h b hx, ← h a hb, hΦ.map_add a b x hx hb]
  continuousOn := hΦ.continuousOn.congr fun p hp ↦ (h p.1 hp.2).symm
  fst_apply_zero_left s hs y hy := by
    rw [← h s ⟨mem_closedBall_self (nonneg_of_mem_closedBall hy), hy⟩]
    exact hΦ.fst_apply_zero_left s hs y hy
  snd_apply_zero_right s hs x hx := by
    rw [← h s ⟨hx, mem_closedBall_self (nonneg_of_mem_closedBall hx)⟩]
    exact hΦ.snd_apply_zero_right s hs x hx

/-- Under a flow on the box, `Φ t` undoes `Φ (-t)` at a point `x` of the box that `Φ (-t)` keeps
in the box, for every real `t`. -/
theorem apply_apply_neg (hΦ : IsBoxLocalFlow Φ r) (t : ℝ) {x : Eₛ × Eᵤ}
    (hx : x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (ht : Φ (-t) x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    Φ t (Φ (-t) x) = x := by
  rw [← hΦ.map_add t (-t) x hx ht, add_neg_cancel, hΦ.map_zero x hx]

/-- **The forward orbit back along a backward orbit in the box stays in the box.** Let `Φ` be a
flow on the box over the times `[-1, 1]`, let `x` be a point of the box and let `t ≥ 0`. If the
backward orbit of `x` over `[0, t]` lies in the box, then the forward orbit of `Φ (-t) x` over
`[0, t]` lies in the box, and `Φ t` carries `Φ (-t) x` back to `x`. -/
theorem forall_apply_apply_neg_mem_and_apply_apply_neg (hΦ : IsBoxLocalFlow Φ r) {x : Eₛ × Eᵤ}
    (hx : x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) {t : ℝ} (ht : 0 ≤ t)
    (hback : ∀ u ∈ Icc 0 t, Φ (-u) x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    (∀ u ∈ Icc 0 t, Φ u (Φ (-t) x) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Φ t (Φ (-t) x) = x := by
  obtain ⟨hseg, hret, -⟩ := forall_flow_mem_and_flow_neg_flow_eq_of_forall_flow_mem
    (hΦ.map_zero x hx) (fun a b ↦ hΦ.map_add a b x hx) (neg_nonpos.2 ht)
    fun u hu ↦ by simpa only [neg_neg] using hback (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [neg_neg] at hseg hret
  exact ⟨hseg, hret⟩

/-- **The backward orbit back along a forward orbit in the box stays in the box.** Let `Φ` be a
flow on the box over the times `[-1, 1]`, let `x` be a point of the box and let `t ≥ 0`. If the
forward orbit of `x` over `[0, t]` lies in the box, then the backward orbit of `Φ t x` over
`[0, t]` lies in the box, and `Φ (-t)` carries `Φ t x` back to `x`. -/
theorem forall_apply_neg_apply_mem_and_apply_neg_apply (hΦ : IsBoxLocalFlow Φ r) {x : Eₛ × Eᵤ}
    (hx : x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) {t : ℝ} (ht : 0 ≤ t)
    (hfwd : ∀ u ∈ Icc 0 t, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    (∀ u ∈ Icc 0 t, Φ (-u) (Φ t x) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Φ (-t) (Φ t x) = x := by
  obtain ⟨hseg, hret, -⟩ := forall_flow_mem_and_flow_neg_flow_eq_of_forall_flow_mem
    (Φ := fun s ↦ Φ (-s)) (by simpa only [neg_zero] using hΦ.map_zero x hx)
    (fun a b hb ↦ by simpa only [neg_add] using hΦ.map_add (-a) (-b) x hx hb)
    (neg_nonpos.2 ht) fun u hu ↦ hfwd (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  simp only [neg_neg] at hseg hret
  exact ⟨hseg, hret⟩

/-- Joint continuity of a flow on the box for times in `[0, 1]`. -/
theorem continuousOn_Icc_zero_one (hΦ : IsBoxLocalFlow Φ r) :
    ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)) :=
  hΦ.continuousOn.mono (prod_mono (Icc_subset_Icc (by norm_num) le_rfl) subset_rfl)

/-- Joint continuity of a flow on the box for times in `[-1, 0]`. -/
theorem continuousOn_neg (hΦ : IsBoxLocalFlow Φ r) :
    ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ (-q.1) q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)) :=
  hΦ.continuousOn.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
    fun p hp ↦ ⟨by simp only [Pi.neg_apply, mem_Icc]; constructor <;> linarith [hp.1.1, hp.1.2],
      hp.2⟩

/-- At each point `q` of the box, `s ↦ Φ (-s) q` is continuous on `[0, 1]`. -/
theorem continuousOn_apply_neg (hΦ : IsBoxLocalFlow Φ r) {q : Eₛ × Eᵤ}
    (hq : q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    ContinuousOn (fun s ↦ Φ (-s) q) (Icc 0 1) :=
  hΦ.continuousOn_neg.comp (by fun_prop) fun _ hs ↦ mk_mem_prod hs hq

/-- **The image of a closure under a time-`t` map of a flow on the box.** Let `Φ` be a flow on the
box of radius `r` over the times `[-1, 1]` and `t ∈ [-1, 1]`. If `Φ t` maps a subset `A` of the
box into a closed set `C`, it maps the closure of `A` into `C`, since `Φ t` is continuous on the
box. -/
theorem mapsTo_closure (hΦ : IsBoxLocalFlow Φ r) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    {A C : Set (Eₛ × Eᵤ)} (hA : A ⊆ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hC : IsClosed C) (h : MapsTo (Φ t) A C) : MapsTo (Φ t) (closure A) C := by
  have hsub : closure A ⊆ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    (isClosed_closedBall.prod isClosed_closedBall).closure_subset_iff.2 hA
  have hcont : ContinuousOn (Φ t) (closure A) :=
    hΦ.continuousOn.comp (by fun_prop) fun x hx ↦ mk_mem_prod ht (hsub hx)
  simpa only [hC.closure_eq] using h.closure_of_continuousOn hcont

/-- **A backward orbit that is in the open box whenever it is in the box stays in the box.** Let
`Φ` be a flow on the box of radius `r` over the times `[-1, 1]`, `z` a point of the box and
`v ≤ 1`. If, for every `s ∈ [0, v]`, `Φ (-s) z` lies in the open box `‖x‖ < r`, `‖y‖ < r` as soon
as it lies in the closed box, then `Φ (-s) z` lies in the closed box for every `s ∈ [0, v]`. -/
theorem forall_apply_neg_mem_of_forall_mem_ball (hΦ : IsBoxLocalFlow Φ r) {z : Eₛ × Eᵤ}
    (hz : z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) {v : ℝ} (hv : v ≤ 1)
    (hopen : ∀ s ∈ Icc 0 v, Φ (-s) z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r →
      Φ (-s) z ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) :
    ∀ s ∈ Icc 0 v, Φ (-s) z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  -- The orbit segment is preconnected, starts in the open box, and meets the closure of the open
  -- box only inside it, so it lies in the open box.
  intro s hs
  have hv1 : Icc 0 v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hv
  have hV : ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r ⊆ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    prod_mono ball_subset_closedBall ball_subset_closedBall
  have h0 : (0 : ℝ) ∈ Icc 0 v := ⟨le_rfl, hs.1.trans hs.2⟩
  have hz0 : Φ (-0) z = z := by rw [neg_zero, hΦ.map_zero z hz]
  have hzV : z ∈ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r := hz0 ▸ hopen 0 h0 (hz0.symm ▸ hz)
  have hseg := (isPreconnected_Icc.image _ ((hΦ.continuousOn_apply_neg hz).mono hv1))
    |>.subset_of_closure_inter_subset (isOpen_ball.prod isOpen_ball) ⟨z, ⟨0, h0, hz0⟩, hzV⟩
      (by
        rintro _ ⟨hc, u, hu, rfl⟩
        exact hopen u hu ((isClosed_closedBall.prod isClosed_closedBall).closure_subset_iff.2
          hV hc))
  exact hV (hseg (mem_image_of_mem _ hs))

/-- **Short orbit segments from a compact subset of the open box stay in the box, uniformly,
under a flow on the box.** Let `Φ` be a flow on the box of radius `r` over the times `[-1, 1]`
and `K` a compact subset of the open box. Then for every time `t` close enough to `0`, the orbit
segment over `[0, t]` of every point of `K` lies in the closed box. This is
`SymplecticGeometry.eventually_forall_mem_forall_flow_mem_of_isCompact`, with its hypotheses
supplied by the flow. -/
theorem eventually_forall_mem_forall_flow_mem_of_isCompact (hΦ : IsBoxLocalFlow Φ r)
    {K : Set (Eₛ × Eᵤ)} (hK : IsCompact K) (hKr : K ⊆ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q ∈ K, ∀ u ∈ Icc 0 t,
      Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  have hKb : K ⊆ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    hKr.trans (prod_mono ball_subset_closedBall ball_subset_closedBall)
  exact SymplecticGeometry.eventually_forall_mem_forall_flow_mem_of_isCompact hK hKr
    (fun q hq ↦ hΦ.map_zero q (hKb hq)) fun q hq ↦
      hΦ.continuousOn_Icc_zero_one.mono (prod_mono subset_rfl hKb) _ ⟨⟨le_rfl, zero_le_one⟩, hq⟩

/-- **Short orbit segments from the closed box stay in any larger closed box, uniformly, under a
flow on the box.** Let `Φ` be a flow on the box of radius `r` over the times `[-1, 1]`, in proper
spaces, and let `r < r'`. Then for every time `t` close enough to `0`, the orbit segment over
`[0, t]` of every point of the closed box of radius `r` lies in the closed box of radius `r'`.
This is `SymplecticGeometry.eventually_forall_mem_forall_flow_mem_of_isCompact` for the closed
box of radius `r`, with its hypotheses supplied by the flow. -/
theorem eventually_forall_mem_forall_flow_mem_closedBall_of_lt [ProperSpace Eₛ] [ProperSpace Eᵤ]
    (hΦ : IsBoxLocalFlow Φ r) {r' : ℝ} (hr : r < r') :
    ∀ᶠ t in 𝓝 (0 : ℝ), ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ∀ u ∈ Icc 0 t,
      Φ u q ∈ closedBall (0 : Eₛ) r' ×ˢ closedBall (0 : Eᵤ) r' :=
  SymplecticGeometry.eventually_forall_mem_forall_flow_mem_of_isCompact
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    (prod_mono (closedBall_subset_ball hr) (closedBall_subset_ball hr)) hΦ.map_zero
    fun _ hq ↦ hΦ.continuousOn_Icc_zero_one _ ⟨⟨le_rfl, zero_le_one⟩, hq⟩

/-- **Moving the points of a compact subset of the open box back for a short time, uniformly,
under a flow on the box.** Let `Φ` be a flow on the box of radius `r` over the times `[-1, 1]`
and `K` a compact subset of the open box. Then for every `t ≤ 0` close enough to `0`, and every
`x ∈ K`:
* the orbit of `x` over `[t, 0]` lies in the box;
* the orbit of `Φ t x` over `[0, -t]` lies in the box;
* `Φ (-t)` carries `Φ t x` back to `x`;
* for every `T` such that the orbit of `x` over `[0, T]` lies in the box, the orbit of `Φ t x`
  over `[0, T - t]` lies in the box.

This is
`SymplecticGeometry.eventually_forall_mem_forall_flow_mem_and_flow_neg_flow_eq_of_isCompact`, with
its hypotheses supplied by the flow. -/
theorem eventually_forall_mem_forall_flow_mem_and_flow_neg_flow_eq_of_isCompact
    (hΦ : IsBoxLocalFlow Φ r) {K : Set (Eₛ × Eᵤ)} (hK : IsCompact K)
    (hKr : K ⊆ ball (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) :
    ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → ∀ x ∈ K,
      (∀ u ∈ Icc t 0, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      (∀ u ∈ Icc 0 (-t), Φ u (Φ t x) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Φ (-t) (Φ t x) = x ∧
      ∀ T : ℝ, (∀ u ∈ Icc 0 T, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
        ∀ u ∈ Icc 0 (T - t), Φ u (Φ t x) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  have hKb : K ⊆ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    hKr.trans (prod_mono ball_subset_closedBall ball_subset_closedBall)
  exact SymplecticGeometry.eventually_forall_mem_forall_flow_mem_and_flow_neg_flow_eq_of_isCompact
    hK hKr (fun x hx ↦ hΦ.map_zero x (hKb hx)) (fun x hx a b ↦ hΦ.map_add a b x (hKb hx))
    fun x hx ↦ hΦ.continuousOn_neg.mono (prod_mono subset_rfl hKb) _ ⟨⟨le_rfl, zero_le_one⟩, hx⟩

end IsBoxLocalFlow

end SymplecticGeometry

end
