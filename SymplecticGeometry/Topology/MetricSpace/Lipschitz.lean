/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Compactness.Compact

/-!
# Uniform Lipschitz balls around a compact set

If a map is Lipschitz on a closed ball of positive radius around each point of a compact set `K`,
then one constant and one radius serve for every point of `K`
(`IsCompact.exists_forall_lipschitzOnWith_closedBall`). The proof covers `K` by finitely many of
the open balls of the same radii, and takes half a Lebesgue number of that cover as the radius.
-/

public section

open Metric Set

open scoped NNReal

variable {α β : Type*} [PseudoMetricSpace α] [PseudoEMetricSpace β]

/-- **Uniform Lipschitz balls around a compact set.** If `f` is Lipschitz on a closed ball of
positive radius around every point of a compact set `K`, there are a constant `C` and a radius
`r > 0` such that `f` is `C`-Lipschitz on the closed ball of radius `r` around every point of
`K`. -/
theorem IsCompact.exists_forall_lipschitzOnWith_closedBall {K : Set α} (hK : IsCompact K)
    {f : α → β} (h : ∀ x ∈ K, ∃ C : ℝ≥0, ∃ r > 0, LipschitzOnWith C f (closedBall x r)) :
    ∃ C : ℝ≥0, ∃ r > 0, ∀ x ∈ K, LipschitzOnWith C f (closedBall x r) := by
  choose! C r hr hC using h
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x ↦ ball x (r x))
    fun x hx ↦ ball_mem_nhds x (hr x hx)
  -- A Lebesgue number `δ` of the finite cover: every ball of radius `δ` around a point of `K`
  -- lies in one of the balls `ball x (r x)`, `x ∈ t`.
  obtain ⟨δ, hδ, hδt⟩ := lebesgue_number_lemma_of_metric (c := fun x : t ↦ ball (x : α) (r x)) hK
    (fun _ ↦ isOpen_ball) (by simpa [iUnion_subtype] using hKt)
  refine ⟨t.sup C, δ / 2, half_pos hδ, fun y hy ↦ ?_⟩
  obtain ⟨⟨x, hx⟩, hyx⟩ := hδt y hy
  exact ((hC x (htK x hx)).mono ((closedBall_subset_ball (half_lt_self hδ)).trans
    (hyx.trans ball_subset_closedBall))).weaken (Finset.le_sup hx)

end
