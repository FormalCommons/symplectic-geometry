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
over `[0, 1]`, and that the time-`(-s)` maps keep both axes. These are all consequences of
`Φ` being a flow on the box over the times `[-1, 1]` (`SymplecticGeometry.IsBoxLocalFlow`), and
this file bundles that structure with the box estimates.

## Main definitions

* `SymplecticGeometry.IsBoxFlow Φ r`: `Φ` is a flow on the box over the times `[-1, 1]` and its
  time-`s` maps, `0 < s ≤ 1`, have the box estimates for some slope bound.

## Main results

* `SymplecticGeometry.IsBoxFlow.continuousOn_Icc_zero_one`,
  `SymplecticGeometry.IsBoxFlow.continuousOn_neg`: joint continuity forward and backward in
  time over `[0, 1]`.
* `SymplecticGeometry.IsBoxFlow.snd_apply_neg_eq_zero`,
  `SymplecticGeometry.IsBoxFlow.fst_apply_neg_eq_zero`: the time-`(-s)` maps, `0 < s ≤ 1`, keep
  both axes.
* `SymplecticGeometry.IsBoxFlow.snd_apply_eq_zero`,
  `SymplecticGeometry.IsBoxFlow.fst_apply_eq_zero`,
  `SymplecticGeometry.IsBoxFlow.norm_snd_le_norm_snd_apply`: the time-`s` maps, `0 < s ≤ 1`, keep
  both axes and do not decrease the unstable coordinate, from the box estimates.
* `SymplecticGeometry.IsBoxFlow.continuousOn_apply_neg`: at each point of the box, `s ↦ Φ (-s) q`
  is continuous on `[0, 1]`.
* `SymplecticGeometry.IsBoxFlow.mono`: a flow on a box is a flow on every smaller box.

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

/-- **A flow on the box, forward and backward in time.** `Φ` is a flow on the box `‖x‖ ≤ r`,
`‖y‖ ≤ r` over the times `[-1, 1]` (`SymplecticGeometry.IsBoxLocalFlow`), and its time-`s` maps,
`0 < s ≤ 1`, have the box estimates for some slope bound (`SymplecticGeometry.FlowBoxEstimates`).
-/
structure IsBoxFlow (Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ) (r : ℝ) : Prop extends IsBoxLocalFlow Φ r where
  /-- The time-`s` maps, `0 < s ≤ 1`, have the box estimates for some slope bound. -/
  exists_flowBoxEstimates : ∃ S : ℝ≥0, FlowBoxEstimates Φ r S

namespace IsBoxFlow

/-- Joint continuity of a flow on the box for times in `[0, 1]`. -/
theorem continuousOn_Icc_zero_one (hΦ : IsBoxFlow Φ r) :
    ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)) :=
  hΦ.continuousOn.mono (prod_mono (Icc_subset_Icc (by norm_num) le_rfl) subset_rfl)

/-- Joint continuity of a flow on the box for times in `[-1, 0]`. -/
theorem continuousOn_neg (hΦ : IsBoxFlow Φ r) :
    ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ (-q.1) q.2)
      (Icc 0 1 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)) :=
  hΦ.continuousOn.comp (continuous_fst.neg.prodMk continuous_snd).continuousOn
    fun p hp ↦ ⟨by simp only [Pi.neg_apply, mem_Icc]; constructor <;> linarith [hp.1.1, hp.1.2],
      hp.2⟩

/-- The time-`(-s)` maps of a flow on the box, `0 < s ≤ 1`, keep the stable axis `y = 0`. -/
theorem snd_apply_neg_eq_zero (hΦ : IsBoxFlow Φ r) :
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      q.2 = 0 → (Φ (-s) q).2 = 0 := fun s hs ⟨x, y⟩ hq hy ↦ by
  dsimp only at hy; subst hy
  exact hΦ.snd_apply_zero_right (-s) ⟨neg_le_neg hs.2, by linarith [hs.1]⟩ x hq.1

/-- The time-`(-s)` maps of a flow on the box, `0 < s ≤ 1`, keep the unstable axis `x = 0`. -/
theorem fst_apply_neg_eq_zero (hΦ : IsBoxFlow Φ r) :
    ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      q.1 = 0 → (Φ (-s) q).1 = 0 := fun s hs ⟨x, y⟩ hq hx ↦ by
  dsimp only at hx; subst hx
  exact hΦ.fst_apply_zero_left (-s) ⟨neg_le_neg hs.2, by linarith [hs.1]⟩ y hq.2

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
  ⟨hΦ.toIsBoxLocalFlow.mono hr, hΦ.exists_flowBoxEstimates.imp fun _ h ↦ h.mono hr⟩

end IsBoxFlow

end SymplecticGeometry

end
