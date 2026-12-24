/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.Flow

/-!
# A flow on a box, forward and backward in time

The gluing of Morse trajectories through a box around a hyperbolic critical point uses, besides
the box estimates `SymplecticGeometry.FlowBoxEstimates` of the forward flow, a few properties of
the flow `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` read on the box `‖x‖ ≤ r`, `‖y‖ ≤ r` at negative times:
the group law for all real times at points kept in the box, joint continuity backward in time
over `[0, 1]`, and that the time-`(-s)` maps keep both axes. This file bundles them.

## Main definitions

* `SymplecticGeometry.IsBoxFlow Φ r`: `Φ 0` is the identity on the box, `Φ` has the box
  estimates for some slope bound, it is jointly continuous forward and backward over `[0, 1]`,
  it obeys the group law for all real times at points that it keeps in the box, and its
  time-`(-s)` maps, `0 < s ≤ 1`, keep both axes.

## Main results

* `SymplecticGeometry.IsBoxFlow.isBoxSemiflow`, `SymplecticGeometry.IsBoxFlow.isBoxSemiflow_neg`:
  a flow on the box is a semiflow on the box, forward and backward in time.
* `SymplecticGeometry.IsBoxFlow.snd_apply_eq_zero`,
  `SymplecticGeometry.IsBoxFlow.fst_apply_eq_zero`,
  `SymplecticGeometry.IsBoxFlow.norm_snd_le_norm_snd_apply`: the time-`s` maps, `0 < s ≤ 1`, keep
  both axes and do not decrease the unstable coordinate, from the box estimates.
* `SymplecticGeometry.IsBoxFlow.continuousOn_apply_neg`: at each point of the box, `s ↦ Φ (-s) q`
  is continuous on `[0, 1]`.
* `SymplecticGeometry.IsBoxFlow.mono`: a flow on a box is a flow on every smaller box.
* `SymplecticGeometry.IsBoxLocalFlow.isBoxFlow`: a flow on the box over the times `[-1, 1]`
  whose time-`s` maps, `0 < s ≤ 1`, have the box estimates is a flow on the box.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Metric Set
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- **A flow on the box, forward and backward in time.** On the box `‖x‖ ≤ r`, `‖y‖ ≤ r`, `Φ 0`
is the identity and the time-`s` maps of `Φ`, `0 < s ≤ 1`, have the box estimates for some slope
bound (`SymplecticGeometry.FlowBoxEstimates`); `(s, q) ↦ Φ s q` and `(s, q) ↦ Φ (-s) q` are
continuous for `s ∈ [0, 1]` and `q` in the box; `Φ` obeys the group law for all real times at
points that it keeps in the box; and its time-`(-s)` maps, `0 < s ≤ 1`, keep both axes. -/
structure IsBoxFlow (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r : ℝ) : Prop where
  /-- `Φ 0` is the identity on the box. -/
  map_zero : ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 q = q
  /-- The time-`s` maps, `0 < s ≤ 1`, have the box estimates for some slope bound. -/
  exists_flowBoxEstimates : ∃ S : ℝ≥0, FlowBoxEstimates Φ r S
  /-- Joint continuity for times in `[0, 1]`. -/
  continuousOn : ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
    (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r))
  /-- Joint continuity for times in `[-1, 0]`. -/
  continuousOn_neg : ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ (-q.1) q.2)
    (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r))
  /-- The group law for all real times, at points whose image at the inner time is in the box. -/
  map_add : ∀ s s' : ℝ, ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
    Φ s' q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (s + s') q = Φ s (Φ s' q)
  /-- The time-`(-s)` maps, `0 < s ≤ 1`, keep the stable axis `y = 0`. -/
  snd_apply_neg_eq_zero : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ
    closedBall (0 : Eᵤ) r, q.2 = 0 → (Φ (-s) q).2 = 0
  /-- The time-`(-s)` maps, `0 < s ≤ 1`, keep the unstable axis `x = 0`. -/
  fst_apply_neg_eq_zero : ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ
    closedBall (0 : Eᵤ) r, q.1 = 0 → (Φ (-s) q).1 = 0

namespace IsBoxFlow

/-- A flow on the box is a semiflow on the box (`SymplecticGeometry.IsBoxSemiflow`): the group
law for times `≥ 0` is a case of the group law for all real times. -/
theorem isBoxSemiflow (hΦ : IsBoxFlow Φ r) : IsBoxSemiflow Φ r :=
  (isBoxSemiflow_and_isBoxSemiflow_neg hΦ.map_zero hΦ.map_add).1

/-- A flow on the box, run backward in time, is a semiflow on the box
(`SymplecticGeometry.IsBoxSemiflow`): the group law for times `≤ 0` is a case of the group law
for all real times. -/
theorem isBoxSemiflow_neg (hΦ : IsBoxFlow Φ r) : IsBoxSemiflow (fun t ↦ Φ (-t)) r :=
  (isBoxSemiflow_and_isBoxSemiflow_neg hΦ.map_zero hΦ.map_add).2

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

/-- At each point `q` of the box, `s ↦ Φ (-s) q` is continuous on `[0, 1]`. -/
theorem continuousOn_apply_neg (hΦ : IsBoxFlow Φ r) {q : Eₛ × Eᵤ}
    (hq : q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    ContinuousOn (fun s ↦ Φ (-s) q) (Icc 0 1) :=
  hΦ.continuousOn_neg.comp (by fun_prop) fun _ hs ↦ mk_mem_prod hs hq

/-- A flow on a box is a flow on every smaller box. -/
theorem mono {r' : ℝ} (hΦ : IsBoxFlow Φ r) (hr : r' ≤ r) : IsBoxFlow Φ r' :=
  have hsub : closedBall (0 : Eₛ) r' ×ˢ closedBall (0 : Eᵤ) r' ⊆
      closedBall 0 r ×ˢ closedBall 0 r :=
    prod_mono (closedBall_subset_closedBall hr) (closedBall_subset_closedBall hr)
  { map_zero := fun q hq ↦ hΦ.map_zero q (hsub hq)
    exists_flowBoxEstimates := hΦ.exists_flowBoxEstimates.imp fun _ h ↦ h.mono hr
    continuousOn := hΦ.continuousOn.mono (prod_mono subset_rfl hsub)
    continuousOn_neg := hΦ.continuousOn_neg.mono (prod_mono subset_rfl hsub)
    map_add := fun s s' q hq h ↦ hΦ.map_add s s' q (hsub hq) (hsub h)
    snd_apply_neg_eq_zero := fun s hs q hq ↦ hΦ.snd_apply_neg_eq_zero s hs q (hsub hq)
    fst_apply_neg_eq_zero := fun s hs q hq ↦ hΦ.fst_apply_neg_eq_zero s hs q (hsub hq) }

end IsBoxFlow

/-- **A flow on the box over `[-1, 1]` with the box estimates is a flow on the box.** If `Φ` is a
flow on the box of radius `r` over the times `[-1, 1]` (`SymplecticGeometry.IsBoxLocalFlow`) and
its time-`s` maps, `0 < s ≤ 1`, have the box estimates for some slope bound, then `Φ` is a flow
on that box forward and backward in time (`SymplecticGeometry.IsBoxFlow`). -/
theorem IsBoxLocalFlow.isBoxFlow (h : IsBoxLocalFlow Φ r)
    (hS : ∃ S : ℝ≥0, FlowBoxEstimates Φ r S) : IsBoxFlow Φ r where
  map_zero := h.map_zero
  exists_flowBoxEstimates := hS
  continuousOn := h.continuousOn.mono (prod_mono (Icc_subset_Icc (by norm_num) le_rfl) subset_rfl)
  continuousOn_neg := h.continuousOn.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
    fun p hp ↦ ⟨by simp only [Pi.neg_apply, mem_Icc]; constructor <;> linarith [hp.1.1, hp.1.2],
      hp.2⟩
  map_add := h.map_add
  snd_apply_neg_eq_zero := fun s hs ⟨x, y⟩ hq hy ↦ by
    dsimp only at hy; subst hy
    exact h.snd_apply_zero_right (-s) ⟨neg_le_neg hs.2, by linarith [hs.1]⟩ x hq.1
  fst_apply_neg_eq_zero := fun s hs ⟨x, y⟩ hq hx ↦ by
    dsimp only at hx; subst hx
    exact h.fst_apply_zero_left (-s) ⟨neg_le_neg hs.2, by linarith [hs.1]⟩ y hq.2

end SymplecticGeometry

end
