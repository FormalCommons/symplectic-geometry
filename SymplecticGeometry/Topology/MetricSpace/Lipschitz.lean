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
the balls of half the radii.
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
  classical
  choose! C r hr hC using h
  obtain ⟨t, htK, hKt⟩ := hK.elim_nhds_subcover (fun x ↦ ball x (r x / 2))
    fun x hx ↦ ball_mem_nhds x (half_pos (hr x hx))
  -- A radius below each `r x / 2`, `x ∈ t`.
  obtain ⟨ρ, hρ, hρt⟩ : ∃ ρ > 0, ∀ x ∈ t, ρ ≤ r x / 2 := by
    clear hKt
    induction t using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a s _ ih =>
      obtain ⟨ρ, hρ, hρs⟩ := ih fun x hx ↦ htK x (Finset.mem_insert_of_mem hx)
      refine ⟨min ρ (r a / 2), lt_min hρ (half_pos (hr a (htK a (Finset.mem_insert_self a s)))),
        fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hρs x hx)
  refine ⟨t.sup C, ρ, hρ, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hKt hy)
  refine ((hC x (htK x hx)).mono fun z hz ↦ ?_).weaken (Finset.le_sup hx)
  rw [mem_closedBall] at hz ⊢
  linarith [dist_triangle z y x, mem_ball.1 hyx, hρt x hx]

end
