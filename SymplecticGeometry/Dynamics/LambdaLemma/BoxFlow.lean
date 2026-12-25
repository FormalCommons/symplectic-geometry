/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.Flow
import SymplecticGeometry.Algebra.Order.Archimedean.Basic

/-!
# A flow on a box, forward and backward in time

The gluing of Morse trajectories through a box around a hyperbolic critical point uses, besides
the box estimates `SymplecticGeometry.FlowBoxEstimates` of the forward flow, a few properties of
the flow `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` read on the box `‖x‖ ≤ r`, `‖y‖ ≤ r` at negative times:
the group law for all real times at points kept in the box, joint continuity backward in time
over `[0, 1]`, and that the time-`(-s)` maps keep both axes. These are all consequences of
`Φ` being a flow on the box over the times `[-1, 1]` (`SymplecticGeometry.IsBoxLocalFlow`), and
this file bundles that structure with the box estimates. It also follows forward orbits of
points of the box near its stable axis over a fixed time.

## Main definitions

* `SymplecticGeometry.IsBoxFlow Φ r`: `Φ` is a flow on the box over the times `[-1, 1]` and its
  time-`s` maps, `0 < s ≤ 1`, have the box estimates for some slope bound.

## Main results

* `SymplecticGeometry.IsBoxFlow.snd_apply_eq_zero`,
  `SymplecticGeometry.IsBoxFlow.fst_apply_eq_zero`,
  `SymplecticGeometry.IsBoxFlow.norm_snd_le_norm_snd_apply`,
  `SymplecticGeometry.IsBoxFlow.norm_snd_lt_norm_snd_apply`,
  `SymplecticGeometry.IsBoxFlow.norm_fst_apply_le`: the time-`s` maps, `0 < s ≤ 1`, keep
  both axes, do not decrease the unstable coordinate, strictly increase it where it is
  nonzero, and do not increase the stable coordinate, from the box estimates.
* `SymplecticGeometry.IsBoxFlow.apply_neg_mem_and_fst_eq_zero`,
  `SymplecticGeometry.IsBoxFlow.forall_apply_apply_neg_mem`: the backward orbit of a point of the
  unstable axis in the box, its boundary included, stays in the box on that axis, and the forward
  orbit from each of its points back to the starting point stays in the box.
* `SymplecticGeometry.IsBoxFlow.apply_neg_mem_and_norm_snd_lt`: a short backward orbit from a
  nonzero point of the unstable axis in the box, its boundary included, stays in the box on that
  axis, with a strictly shorter unstable coordinate.
* `SymplecticGeometry.IsBoxFlow.eventually_forall_apply_neg_mem`: near a point of the unstable
  axis in the box, its boundary included, the backward orbits over `[0, v]`, `v ≤ 1`, of the
  points of the box stay in the box.
* `SymplecticGeometry.IsBoxFlow.forall_apply_neg_mem_and_eventually_apply_neg_mem`: over a fixed
  time `T ≥ 0`, the backward orbits of the points of the box near a point `(0, v₁)` of the unstable
  axis stay in the box and end near `Φ (-T) (0, v₁)`.
* `SymplecticGeometry.IsBoxFlow.apply_mem_and_snd_eq_zero`: the forward orbit of a point of the
  stable axis in the box stays in the box, on that axis.
* `SymplecticGeometry.IsBoxFlow.eventually_forall_apply_mem_and_tendsto`: points of the box near
  such a point have their orbit segments over a fixed time `[0, T]` in the box, and their images
  at time `T` tend to that of the point.
* `SymplecticGeometry.IsBoxFlow.mono`: a flow on a box is a flow on every smaller box.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- **A flow on the box, forward and backward in time.** `Φ` is a flow on the box `‖x‖ ≤ r`,
`‖y‖ ≤ r` over the times `[-1, 1]` (`SymplecticGeometry.IsBoxLocalFlow`), and its time-`s` maps,
`0 < s ≤ 1`, have the box estimates for some slope bound (`SymplecticGeometry.FlowBoxEstimates`).
-/
structure IsBoxFlow (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r : ℝ) : Prop extends IsBoxLocalFlow Φ r where
  /-- The time-`s` maps, `0 < s ≤ 1`, have the box estimates for some slope bound. -/
  exists_flowBoxEstimates : ∃ S : ℝ≥0, FlowBoxEstimates Φ r S

namespace IsBoxFlow

/-- The time-`s` maps of a flow on the box, `0 < s ≤ 1`, keep the stable axis `y = 0`. -/
theorem snd_apply_eq_zero (hΦ : IsBoxFlow Φ r) :
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      q.2 = 0 → (Φ s q).2 = 0 :=
  hΦ.exists_flowBoxEstimates.choose_spec.flowConeEstimates.snd_apply_eq_zero

/-- The time-`s` maps of a flow on the box, `0 < s ≤ 1`, keep the unstable axis `x = 0`. -/
theorem fst_apply_eq_zero (hΦ : IsBoxFlow Φ r) :
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      q.1 = 0 → (Φ s q).1 = 0 :=
  hΦ.exists_flowBoxEstimates.choose_spec.flowConeEstimates.fst_apply_eq_zero

/-- The time-`s` maps of a flow on the box, `0 < s ≤ 1`, do not decrease the norm of the
unstable coordinate. -/
theorem norm_snd_le_norm_snd_apply [CompleteSpace Eᵤ] (hΦ : IsBoxFlow Φ r) :
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ‖q.2‖ ≤ ‖(Φ s q).2‖ :=
  hΦ.exists_flowBoxEstimates.choose_spec.flowConeEstimates.norm_snd_le_norm_snd_apply

/-- The time-`s` maps of a flow on the box, `0 < s ≤ 1`, strictly increase the norm of a nonzero
unstable coordinate. -/
theorem norm_snd_lt_norm_snd_apply [CompleteSpace Eᵤ] (hΦ : IsBoxFlow Φ r) :
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      q.2 ≠ 0 → ‖q.2‖ < ‖(Φ s q).2‖ :=
  hΦ.exists_flowBoxEstimates.choose_spec.norm_snd_lt_norm_snd_apply

/-- The time-`s` maps of a flow on the box, `0 < s ≤ 1`, do not increase the norm of the stable
coordinate of a point of the box. -/
theorem norm_fst_apply_le (hΦ : IsBoxFlow Φ r) :
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ‖(Φ s q).1‖ ≤ ‖q.1‖ :=
  hΦ.exists_flowBoxEstimates.choose_spec.norm_fst_apply_le

/-- A flow on a box is a flow on every smaller box. -/
theorem mono {r' : ℝ} (hΦ : IsBoxFlow Φ r) (hr : r' ≤ r) : IsBoxFlow Φ r' :=
  ⟨hΦ.toIsBoxLocalFlow.mono hr, hΦ.exists_flowBoxEstimates.imp fun _ h ↦ h.mono hr⟩

/-- **Backward from the unstable axis, an orbit stays in the box.** Let `Φ` be a flow on the box
of radius `r` (`SymplecticGeometry.IsBoxFlow`). For a point `q` of the box on the unstable axis
`x = 0`, its boundary included, and every `t ≥ 0`, the point `Φ (-t) q` lies in the box, on the
unstable axis. -/
theorem apply_neg_mem_and_fst_eq_zero [CompleteSpace Eᵤ] (hΦ : IsBoxFlow Φ r) {q : Eₛ × Eᵤ}
    (hq : q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) (hq0 : q.1 = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    Φ (-t) q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧ (Φ (-t) q).1 = 0 :=
  (forall_flow_neg_mem_of_fst_eq_zero hΦ.toIsBoxLocalFlow
    (fun s hs x hx _ ↦ hΦ.norm_snd_le_norm_snd_apply s hs x hx) hq0
    (mem_closedBall_zero_iff.1 hq.2) t ht).imp_right And.left

/-- **The forward orbit back to a point of the unstable axis stays in the box.** Let `Φ` be a flow
on the box of radius `r` (`SymplecticGeometry.IsBoxFlow`), let `q` be a point of the box on the
unstable axis, its boundary included, and let `t ≥ 0`. Then the forward orbit of `Φ (-t) q` over
`[0, t]` lies in the box. That it ends at `q` is
`SymplecticGeometry.IsBoxLocalFlow.apply_apply_neg`. -/
theorem forall_apply_apply_neg_mem [CompleteSpace Eᵤ] (hΦ : IsBoxFlow Φ r) {q : Eₛ × Eᵤ}
    (hq : q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) (hq0 : q.1 = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    ∀ u ∈ Icc 0 t, Φ u (Φ (-t) q) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  have h := (forall_flow_mem_and_flow_neg_flow_eq_of_forall_flow_mem (hΦ.map_zero q hq)
    (fun a b ↦ hΦ.map_add a b q hq) (neg_nonpos.2 ht) fun u hu ↦ by
      simpa using (hΦ.apply_neg_mem_and_fst_eq_zero hq hq0 (neg_nonneg.2 hu.2)).1).1
  rwa [neg_neg] at h

/-- **Backward from the unstable axis, the unstable coordinate gets shorter.** Let `Φ` be a flow
on the box of radius `r` (`SymplecticGeometry.IsBoxFlow`), and let `y ≠ 0` with `‖y‖ ≤ r`, so
that `(0, y)` may lie on the boundary of the box. For `0 < s ≤ 1`, the point `Φ (-s) (0, y)` lies
in the box, on the unstable axis, and its unstable coordinate has norm `< ‖y‖`. -/
theorem apply_neg_mem_and_norm_snd_lt [CompleteSpace Eᵤ] (hΦ : IsBoxFlow Φ r) {y : Eᵤ}
    (hy : ‖y‖ ≤ r) (hy0 : y ≠ 0) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    Φ (-s) (0, y) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧
      (Φ (-s) (0, y)).1 = 0 ∧ ‖(Φ (-s) (0, y)).2‖ < ‖y‖ := by
  have hy' : ((0 : Eₛ), y) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    ⟨mem_closedBall_self ((norm_nonneg y).trans hy), mem_closedBall_zero_iff.2 hy⟩
  obtain ⟨hK, hfst⟩ := hΦ.apply_neg_mem_and_fst_eq_zero hy' rfl hs.1.le
  refine ⟨hK, hfst, ?_⟩
  -- The time-`s` map carries `Φ (-s) (0, y)` back to `(0, y)`, and strictly expands its
  -- unstable coordinate, which is nonzero since the time-`s` map keeps the stable axis.
  have hback := hΦ.apply_apply_neg s hy' hK
  have h0 : (Φ (-s) (0, y)).2 ≠ 0 := fun h0 ↦ hy0 (by
    simpa [hback] using hΦ.snd_apply_eq_zero s hs _ hK h0)
  simpa [hback] using hΦ.norm_snd_lt_norm_snd_apply s hs _ hK h0

/-- **Short backward orbits near the unstable axis stay in the box.** Let `Φ` be a flow on the
box of radius `r` (`SymplecticGeometry.IsBoxFlow`), let `p` be a point of the box on the unstable
axis, its boundary `‖p.2‖ = r` allowed, and let `0 ≤ v ≤ 1`. Then every point `z` of the box near
enough to `p` has its backward orbit `Φ (-s) z`, `s ∈ [0, v]`, in the box. -/
theorem eventually_forall_apply_neg_mem [CompleteSpace Eᵤ] (hΦ : IsBoxFlow Φ r)
    {p : Eₛ × Eᵤ} (hp : p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) (hp0 : p.1 = 0)
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ z in 𝓝 p, z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r →
      ∀ s ∈ Icc 0 v, Φ (-s) z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := by
  set K := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hKc : IsClosed K := isClosed_closedBall.prod isClosed_closedBall
  rcases le_or_gt r 0 with hr | hr
  · -- On a box of radius `r ≤ 0`, every point lies on the unstable axis.
    exact Eventually.of_forall fun z hz s hs ↦ (hΦ.apply_neg_mem_and_fst_eq_zero hz
      (norm_le_zero_iff.1 ((mem_closedBall_zero_iff.1 hz.1).trans hr)) hs.1).1
  have hv1 : Icc 0 v ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl hv.2
  -- The backward orbit of `p` stays on the unstable axis; by continuity and compactness of
  -- `[0, v]`, the backward orbits of the points of the box near `p` keep a stable coordinate of
  -- norm `< r` over `[0, v]`.
  have hloc : ∀ s ∈ Icc 0 v, ∀ᶠ q : (Eₛ × Eᵤ) × ℝ in 𝓝 (p, s),
      q.2 ∈ Icc (0 : ℝ) 1 → q.1 ∈ K → ‖(Φ (-q.2) q.1).1‖ < r := by
    intro s hs
    have h0 : (Φ (-s) p).1 = 0 := (hΦ.apply_neg_mem_and_fst_eq_zero hp hp0 hs.1).2
    have hmem : {q : Eₛ × Eᵤ | ‖q.1‖ < r} ∈ 𝓝 (Φ (-s) p) :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).mem_nhds
        (by simpa [h0] using hr)
    have h := mem_nhdsWithin_iff_eventually.1
      (hΦ.continuousOn_neg (s, p) ⟨hv1 hs, hp⟩ hmem)
    exact ((continuous_swap.tendsto (p, s)).eventually h).mono
      fun q hq h1 h2 ↦ hq ⟨h1, h2⟩
  obtain ⟨N, hN, hNo, hpN⟩ := _root_.eventually_nhds_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := v)).eventually_forall_of_forall_eventually
      (P := fun z s ↦ s ∈ Icc (0 : ℝ) 1 → z ∈ K → ‖(Φ (-s) z).1‖ < r) hloc)
  refine _root_.eventually_nhds_iff.2 ⟨N, fun z hz hzK ↦ ?_, hNo, hpN⟩
  -- First the points `z` of `N` with `‖z.2‖ < r`: along their backward orbit in the box the
  -- unstable coordinate does not grow, so the orbit stays in the open box over `[0, v]`.
  have hint : ∀ z ∈ N ∩ closedBall (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r,
      ∀ s ∈ Icc 0 v, Φ (-s) z ∈ K := by
    rintro z ⟨hzN, hz1, hz2⟩
    have hzK : z ∈ K := ⟨hz1, ball_subset_closedBall hz2⟩
    refine hΦ.forall_apply_neg_mem_of_forall_mem_ball hzK hv.2 fun s hs hsK ↦
      ⟨mem_ball_zero_iff.2 (hN z hzN s hs (hv1 hs) hzK), mem_ball_zero_iff.2 ?_⟩
    refine lt_of_le_of_lt ?_ (mem_ball_zero_iff.1 hz2)
    rcases hs.1.eq_or_lt with h | h
    · simp [← h, hΦ.map_zero z hzK]
    · simpa [hΦ.apply_apply_neg s hzK hsK] using
        hΦ.norm_snd_le_norm_snd_apply s ⟨h, (hv1 hs).2⟩ _ hsK
  -- Then the boundary `‖z.2‖ = r`: `z` lies in the closure of the points of `N` treated above.
  intro s hs
  have hclos : closure (closedBall (0 : Eₛ) r ×ˢ ball (0 : Eᵤ) r) = K := by
    rw [closure_prod_eq, closure_closedBall, closure_ball 0 hr.ne']
  exact hΦ.mapsTo_closure ⟨by linarith [hs.2, hv.2], by linarith [hs.1]⟩
    (inter_subset_right.trans (prod_mono subset_rfl ball_subset_closedBall)) hKc
    (fun x hx ↦ hint x hx s hs) (hNo.inter_closure ⟨hz, hclos ▸ hzK⟩)

/-- **Backward orbits from near a point of the unstable axis follow its backward orbit.** Let `Φ`
be a flow on the box of radius `r` (`SymplecticGeometry.IsBoxFlow`), let `‖v₁‖ ≤ r`, so that
`(0, v₁)` may lie on the boundary of the box, let `T ≥ 0`, and let `U` be a neighbourhood of
`Φ (-T) (0, v₁)`. Then
* the backward orbit `Φ (-u) (0, v₁)`, `u ∈ [0, T]`, lies in the box, on the unstable axis;
* every point `z` of the box near enough to `(0, v₁)` has its backward orbit `Φ (-u) z`,
  `u ∈ [0, T]`, in the box and `Φ (-T) z ∈ U`; the forward orbit of `Φ (-T) z` over `[0, T]`
  lies in the box, and `Φ T (Φ (-T) z) = z`. -/
theorem forall_apply_neg_mem_and_eventually_apply_neg_mem [CompleteSpace Eᵤ]
    (hΦ : IsBoxFlow Φ r) {v₁ : Eᵤ} (hv₁ : ‖v₁‖ ≤ r) {T : ℝ} (hT : 0 ≤ T)
    {U : Set (Eₛ × Eᵤ)} (hU : U ∈ 𝓝 (Φ (-T) (0, v₁))) :
    (∀ u ∈ Icc 0 T, Φ (-u) (0, v₁) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧
      (Φ (-u) (0, v₁)).1 = 0) ∧
    ∀ᶠ z in 𝓝 ((0 : Eₛ), v₁), z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r →
      (∀ u ∈ Icc 0 T, Φ (-u) z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Φ (-T) z ∈ U ∧
      (∀ u ∈ Icc 0 T, Φ u (Φ (-T) z) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Φ T (Φ (-T) z) = z := by
  set K := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hx : ((0 : Eₛ), v₁) ∈ K :=
    ⟨mem_closedBall_self ((norm_nonneg v₁).trans hv₁), mem_closedBall_zero_iff.2 hv₁⟩
  have haxis : ∀ u, 0 ≤ u → Φ (-u) (0, v₁) ∈ K ∧ (Φ (-u) (0, v₁)).1 = 0 :=
    fun u hu ↦ hΦ.apply_neg_mem_and_fst_eq_zero hx rfl hu
  refine ⟨fun u hu ↦ haxis u hu.1, ?_⟩
  have : (𝓝[K] ((0 : Eₛ), v₁)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hx)
  -- Once the backward segments over `[0, u]` from near `(0, v₁)` lie in the box, `Φ (-u)` is
  -- continuous within the box at `(0, v₁)`.
  have htend : ∀ u, 0 ≤ u → (∀ᶠ z in 𝓝[K] ((0 : Eₛ), v₁), ∀ u' ∈ Icc 0 u, Φ (-u') z ∈ K) →
      Tendsto (Φ (-u)) (𝓝[K] ((0 : Eₛ), v₁)) (𝓝 (Φ (-u) (0, v₁))) := fun u hu hP ↦
    (hΦ.toIsBoxLocalFlow.isBoxSemiflow_neg.tendsto_flow_of_forall_flow_mem hΦ.continuousOn_neg
      (U := 𝓝[K] ((0 : Eₛ), v₁)) (τ := fun _ ↦ u) (x := id) tendsto_const_nhds
      (tendsto_id.mono_left nhdsWithin_le_nhds)
      self_mem_nhdsWithin (hP.mono fun _ hz ↦ ⟨hu, hz⟩)).2
  -- By steps of length at most one: for every `u ∈ [0, T]`, the points of the box near
  -- `(0, v₁)` have their backward orbit over `[0, u]` in the box.
  have key : ∀ u ∈ Icc 0 T, ∀ᶠ z in 𝓝[K] ((0 : Eₛ), v₁), ∀ u' ∈ Icc 0 u, Φ (-u') z ∈ K := by
    refine SymplecticGeometry.forall_mem_Icc_of_step one_pos ?_ fun u hu v hv _ hP ↦ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hzK u' hu'
      rw [le_antisymm hu'.2 hu'.1, neg_zero, hΦ.map_zero z hzK]
      exact hzK
    -- One more step of length `v ≤ 1` backward from `Φ (-u) (0, v₁)`.
    filter_upwards [self_mem_nhdsWithin, hP, (htend u hu hP).eventually
      (hΦ.eventually_forall_apply_neg_mem (haxis u hu).1 (haxis u hu).2 ⟨hv.1.le, hv.2⟩)]
      with z hzK hzu hzs u' hu'
    have huK := hzu u ⟨hu, le_rfl⟩
    rcases le_total u' u with h | h
    · exact hzu u' ⟨hu'.1, h⟩
    · rw [show u' = (u' - u) + u by ring, neg_add, hΦ.map_add _ (-u) z hzK huK]
      exact hzs huK _ ⟨by linarith, by linarith [hu'.2]⟩
  have hTT := key T ⟨hT, le_rfl⟩
  filter_upwards [eventually_nhdsWithin_iff.1 (hTT.and ((htend T hT hTT).eventually hU))]
    with z hz hzK
  obtain ⟨hback, hzU⟩ := hz hzK
  obtain ⟨hseg, hret, -⟩ := forall_flow_mem_and_flow_neg_flow_eq_of_forall_flow_mem
    (hΦ.map_zero z hzK) (fun a b ↦ hΦ.map_add a b z hzK) (neg_nonpos.2 hT)
    fun u hu ↦ by simpa only [neg_neg] using hback (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
  rw [neg_neg] at hseg hret
  exact ⟨hback, hzU, hseg, hret⟩

/-- **Forward from the stable axis, an orbit stays in the box.** Let `Φ` be a flow on the box of
radius `r` (`SymplecticGeometry.IsBoxFlow`). For a point `q` of the box on the stable axis
`y = 0` and every `t ≥ 0`, the point `Φ t q` lies in the box, on the stable axis. -/
theorem apply_mem_and_snd_eq_zero (hΦ : IsBoxFlow Φ r) {q : Eₛ × Eᵤ}
    (hq : q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) (hq0 : q.2 = 0) {t : ℝ}
    (ht : 0 ≤ t) :
    Φ t q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧ (Φ t q).2 = 0 := by
  obtain ⟨S, hS⟩ := hΦ.exists_flowBoxEstimates
  -- Steps of length at most one, each kept in the box by the box estimates.
  refine forall_mem_Icc_of_step (t := t) (P := fun u ↦
      Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧ (Φ u q).2 = 0) one_pos
    (by rw [hΦ.map_zero q hq]; exact ⟨hq, hq0⟩) (fun u _ v hv _ ⟨huK, hu0⟩ ↦ ?_) t ⟨ht, le_rfl⟩
  rw [hΦ.map_add v u q hq huK]
  exact ⟨hS.apply_mem_of_snd_eq_zero v hv _ huK hu0, hΦ.snd_apply_eq_zero v hv _ huK hu0⟩

/-- **Orbits from near the stable axis follow the axis orbit for a fixed time.** Let `Φ` be a flow
on the box of radius `r` (`SymplecticGeometry.IsBoxFlow`), `q` a point of the box on the stable
axis, its boundary included, and `T ≥ 0`. Then every point `z` of the box close enough to `q` has
its orbit segment over `[0, T]` in the box, and `Φ T z` tends to `Φ T q` as `z` tends to `q`
within the box. -/
theorem eventually_forall_apply_mem_and_tendsto [CompleteSpace Eᵤ] (hΦ : IsBoxFlow Φ r)
    {q : Eₛ × Eᵤ} (hq : q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) (hq0 : q.2 = 0)
    {T : ℝ} (hT : 0 ≤ T) :
    (∀ᶠ z in 𝓝[closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r] q,
      ∀ u ∈ Icc 0 T, Φ u z ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      Tendsto (Φ T) (𝓝[closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r] q) (𝓝 (Φ T q)) := by
  -- By induction in steps of length at most one, on the claim that orbit segments near `q` lie
  -- in the box. The time-`v` maps keep the slab `‖x‖ ≤ r`, so a short orbit segment can leave the
  -- box only through its unstable side, which points near the axis orbit do not reach
  -- (`SymplecticGeometry.forall_mem_box_of_mem_box`). Limits of the flow along such segments
  -- come from `SymplecticGeometry.IsBoxSemiflow.tendsto_flow_of_forall_flow_mem`.
  set K := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hr : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hq.2)
  have : (𝓝[K] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (subset_closure hq)
  have hstab : ∀ v ∈ Ioc (0 : ℝ) 1, ∀ x ∈ K, ‖(Φ v x).1‖ ≤ r := fun v hv x hx ↦
    (hΦ.norm_fst_apply_le v hv x hx).trans (mem_closedBall_zero_iff.1 hx.1)
  have hlimit : ∀ {u : ℝ}, 0 ≤ u → (∀ᶠ z in 𝓝[K] q, ∀ w ∈ Icc 0 u, Φ w z ∈ K) →
      Tendsto (Φ u) (𝓝[K] q) (𝓝 (Φ u q)) := fun hu hA ↦
    (hΦ.isBoxSemiflow.tendsto_flow_of_forall_flow_mem (x := id) (U := 𝓝[K] q)
      hΦ.continuousOn_Icc_zero_one tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
      self_mem_nhdsWithin (hA.mono fun _ h ↦ ⟨hu, h⟩)).2
  have hseg : ∀ᶠ z in 𝓝[K] q, ∀ u ∈ Icc 0 T, Φ u z ∈ K := by
    refine forall_mem_Icc_of_step one_pos (P := fun u ↦ ∀ᶠ z in 𝓝[K] q, ∀ w ∈ Icc 0 u, Φ w z ∈ K)
      ?_ (fun u hu v hv _ hA ↦ ?_) T ⟨hT, le_rfl⟩
    · filter_upwards [self_mem_nhdsWithin] with z hz w hw
      rw [show w = 0 from le_antisymm hw.2 hw.1, hΦ.map_zero z hz]
      exact hz
    -- The axis orbit at time `u` is a point `p` of the box on the stable axis, near which the
    -- time-`v` map is continuous within the box.
    obtain ⟨hp, hp0⟩ := hΦ.apply_mem_and_snd_eq_zero hq hq0 hu
    have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2⟩
    have hcv : ContinuousOn (Φ v) K :=
      hΦ.continuousOn_Icc_zero_one.comp (f := fun x ↦ (v, x)) (by fun_prop) fun x hx ↦ ⟨hv', hx⟩
    have hu1 : ∀ᶠ z in 𝓝[K] q, Φ u z ∈ K := hA.mono fun z hz ↦ hz u ⟨hu, le_rfl⟩
    have hlim : Tendsto (fun z ↦ Φ v (Φ u z)) (𝓝[K] q) (𝓝 (Φ v (Φ u q))) :=
      (hcv _ hp).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlimit hu hA, hu1⟩)
    -- Near `q`, the time-`v` map sends `Φ u z` into the box: its stable coordinate stays in the
    -- slab, and its unstable one is close to that of `Φ v p`, which is zero.
    have hmem : ∀ᶠ z in 𝓝[K] q, Φ v (Φ u z) ∈ K := by
      have hvp : (Φ v (Φ u q)).2 = 0 := hΦ.snd_apply_eq_zero v hv _ hp hp0
      rcases hr.eq_or_lt with rfl | hr
      · -- The box of radius `0` is a single point.
        filter_upwards [hu1] with z hz
        have hzp : Φ u z = Φ u q := by
          simp only [K, closedBall_zero, mem_prod, mem_singleton_iff] at hz hp
          exact Prod.ext (hz.1.trans hp.1.symm) (hz.2.trans hp.2.symm)
        rw [hzp]
        exact ⟨mem_closedBall_zero_iff.2 (hstab v hv _ hp), by simp [hvp]⟩
      · filter_upwards [hu1, hlim.eventually ((isOpen_lt (f := fun x : Eₛ × Eᵤ ↦ ‖x.2‖)
          (by fun_prop) continuous_const).mem_nhds
          (show ‖(Φ v (Φ u q)).2‖ < r by simpa [hvp] using hr))] with z hz hz'
        exact ⟨mem_closedBall_zero_iff.2 (hstab v hv _ hz), mem_closedBall_zero_iff.2 hz'.le⟩
    filter_upwards [hA, hu1, hmem, self_mem_nhdsWithin] with z hzA hz hzv hzK w hw
    rcases le_or_gt w u with hwu | hwu
    · exact hzA w ⟨hw.1, hwu⟩
    -- After time `u`, the orbit segment of `Φ u z` of length `v` has both ends in the box.
    have hseg := forall_mem_box_of_mem_box hz hΦ.isBoxSemiflow
      (hΦ.continuousOn_Icc_zero_one.comp (f := fun t ↦ (t, Φ u z)) (by fun_prop)
        fun t ht ↦ ⟨ht, hz⟩) hstab
      hΦ.snd_apply_eq_zero hΦ.norm_snd_lt_norm_snd_apply hv' hzv (w - u)
      ⟨by linarith, by linarith [hw.2]⟩
    rwa [← hΦ.map_add (w - u) u z hzK hz, sub_add_cancel] at hseg
  exact ⟨hseg, hlimit hT hseg⟩

end IsBoxFlow

end SymplecticGeometry

end
