/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.Flow
import SymplecticGeometry.Algebra.Order.Floor.Semiring

/-!
# A flow on a box, forward and backward in time

The gluing of Morse trajectories through a box around a hyperbolic critical point uses, besides
the box estimates `SymplecticGeometry.FlowBoxEstimates` of the forward flow, a few properties of
the flow `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` read on the box `‖x‖ ≤ r`, `‖y‖ ≤ r` at negative times:
the group law for all real times at points kept in the box, joint continuity backward in time
over `[0, 1]`, and that the time-`(-s)` maps keep both axes. These are all consequences of
`Φ` being a flow on the box over the times `[-1, 1]` (`SymplecticGeometry.IsBoxLocalFlow`), and
this file bundles that structure with the box estimates.

## Main definitions

* `SymplecticGeometry.IsBoxFlow Φ r`: `Φ` is a flow on the box over the times `[-1, 1]` and its
  time-`s` maps, `0 < s ≤ 1`, have the box estimates for some slope bound.

## Main results

* `SymplecticGeometry.IsBoxFlow.snd_apply_eq_zero`,
  `SymplecticGeometry.IsBoxFlow.fst_apply_eq_zero`,
  `SymplecticGeometry.IsBoxFlow.norm_snd_le_norm_snd_apply`,
  `SymplecticGeometry.IsBoxFlow.norm_snd_lt_norm_snd_apply`: the time-`s` maps, `0 < s ≤ 1`, keep
  both axes, do not decrease the unstable coordinate, and strictly increase it where it is
  nonzero, from the box estimates.
* `SymplecticGeometry.IsBoxFlow.apply_neg_mem_and_norm_snd_lt`: a short backward orbit from a
  nonzero point of the unstable axis in the box, its boundary included, stays in the box on that
  axis, with a strictly shorter unstable coordinate.
* `SymplecticGeometry.IsBoxFlow.apply_mem_and_snd_eq_zero`: the forward orbit of a point of the
  stable axis in the box stays in the box, on that axis.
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

/-- A flow on a box is a flow on every smaller box. -/
theorem mono {r' : ℝ} (hΦ : IsBoxFlow Φ r) (hr : r' ≤ r) : IsBoxFlow Φ r' :=
  ⟨hΦ.toIsBoxLocalFlow.mono hr, hΦ.exists_flowBoxEstimates.imp fun _ h ↦ h.mono hr⟩

/-- **Backward from the unstable axis, the unstable coordinate gets shorter.** Let `Φ` be a flow
on the box of radius `r` (`SymplecticGeometry.IsBoxFlow`), and let `y ≠ 0` with `‖y‖ ≤ r`, so
that `(0, y)` may lie on the boundary of the box. For `0 < s ≤ 1`, the point `Φ (-s) (0, y)` lies
in the box, on the unstable axis, and its unstable coordinate has norm `< ‖y‖`. -/
theorem apply_neg_mem_and_norm_snd_lt [CompleteSpace Eᵤ] (hΦ : IsBoxFlow Φ r) {y : Eᵤ}
    (hy : ‖y‖ ≤ r) (hy0 : y ≠ 0) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    Φ (-s) (0, y) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ∧
      (Φ (-s) (0, y)).1 = 0 ∧ ‖(Φ (-s) (0, y)).2‖ < ‖y‖ := by
  set K := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  have hr : 0 ≤ r := (norm_nonneg y).trans hy
  have hy' : ((0 : Eₛ), y) ∈ K := ⟨mem_closedBall_self hr, mem_closedBall_zero_iff.2 hy⟩
  have hs' : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  -- `Φ (-s) (0, c • y)` lies in the box for `0 ≤ c < 1`, hence at `c = 1` by continuity.
  have hK : Φ (-s) (0, y) ∈ K := by
    have hcK : ∀ c ∈ Icc (0 : ℝ) 1, ((0 : Eₛ), c • y) ∈ K := fun c hc ↦
      ⟨mem_closedBall_self hr, mem_closedBall_zero_iff.2 (by
        rw [norm_smul, Real.norm_of_nonneg hc.1]
        exact (mul_le_of_le_one_left (norm_nonneg y) hc.2).trans hy)⟩
    have hcont : ContinuousOn (fun c : ℝ ↦ Φ (-s) (0, c • y)) (Icc 0 1) :=
      hΦ.continuousOn.comp (by fun_prop) fun c hc ↦ mk_mem_prod hs' (hcK c hc)
    have hIcc : Icc (0 : ℝ) 1 ∈ 𝓝[<] 1 :=
      mem_of_superset (Ico_mem_nhdsLT zero_lt_one) Ico_subset_Icc_self
    have ht : Tendsto (fun c : ℝ ↦ Φ (-s) (0, c • y)) (𝓝[<] 1) (𝓝 (Φ (-s) (0, y))) := by
      simpa using ((hcont 1 ⟨zero_le_one, le_rfl⟩).tendsto).mono_left (nhdsWithin_le_of_mem hIcc)
    refine (isClosed_closedBall.prod isClosed_closedBall).mem_of_tendsto ht ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with c hc
    have hcy : ‖c • y‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg hc.1]
      exact (mul_lt_of_lt_one_left (norm_pos_iff.2 hy0) hc.2).trans_le hy
    exact (forall_flow_neg_mem_of_fst_eq_zero hΦ.toIsBoxLocalFlow
      (fun v hv x hx _ ↦ hΦ.norm_snd_le_norm_snd_apply v hv x hx) (x := (0, c • y)) rfl hcy
      s hs.1.le).1
  refine ⟨hK, hΦ.fst_apply_zero_left (-s) hs' y hy'.2, ?_⟩
  -- The time-`s` map carries `Φ (-s) (0, y)` back to `(0, y)`, and strictly expands its
  -- unstable coordinate, which is nonzero since the time-`s` map keeps the stable axis.
  have hback : Φ s (Φ (-s) (0, y)) = (0, y) := by
    rw [← hΦ.map_add s (-s) _ hy' hK, add_neg_cancel, hΦ.map_zero _ hy']
  have h0 : (Φ (-s) (0, y)).2 ≠ 0 := fun h0 ↦ hy0 (by
    simpa [hback] using hΦ.snd_apply_eq_zero s hs _ hK h0)
  simpa [hback] using hΦ.norm_snd_lt_norm_snd_apply s hs _ hK h0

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

end IsBoxFlow

end SymplecticGeometry

end
