/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Compactness.Compact

/-!
# Uniform Lipschitz balls around a compact set

If a map is Lipschitz on a closed ball of positive radius around each point of a compact set `K`,
then one constant and one radius serve for every point of `K`
(`IsCompact.exists_forall_lipschitzOnWith_closedBall`). The proof covers `K` by finitely many of
the open balls of the same radii, and takes half a Lebesgue number of that cover as the radius.

A real function that is `C`-Lipschitz on the closed balls of one radius around the points of a
compact set is bounded on the union of those balls
(`IsCompact.exists_bound_of_forall_lipschitzOnWith_closedBall`).

A function that near `q₀` agrees with `Φ ∘ r`, where `r` tends to `x₀` and `Φ` is `L`-Lipschitz
on a neighbourhood of `x₀`, satisfies the same bound in terms of `r` on a neighbourhood of `q₀`
(`Filter.Tendsto.exists_nhds_norm_sub_le_of_eventuallyEq`).
-/

public section

open Filter Metric Set

open scoped NNReal Topology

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

/-- **A function Lipschitz on balls around a compact set is bounded on them.** If a real function
`f` is `C`-Lipschitz on the closed ball of radius `ρ > 0` around every point of a compact set
`K`, then `|f|` is bounded on the union of these balls. -/
theorem IsCompact.exists_bound_of_forall_lipschitzOnWith_closedBall {K : Set α}
    (hK : IsCompact K) {f : α → ℝ} {C : ℝ≥0} {ρ : ℝ} (hρ : 0 < ρ)
    (hf : ∀ y ∈ K, LipschitzOnWith C f (closedBall y ρ)) :
    ∃ R, ∀ y ∈ K, ∀ x ∈ closedBall y ρ, |f x| ≤ R := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (f := f) fun y hy ↦
    ((hf y hy).continuousOn.continuousAt (closedBall_mem_nhds y hρ)).continuousWithinAt
  refine ⟨M + C * ρ, fun y hy x hx ↦ ?_⟩
  have h₁ := (hf y hy).dist_le_mul x hx y (mem_closedBall_self hρ.le)
  have h₂ : C * dist x y ≤ C * ρ := by gcongr; exact hx
  have h₃ := hM y hy
  rw [Real.dist_eq] at h₁
  rw [Real.norm_eq_abs] at h₃
  linarith [abs_sub_abs_le_abs_sub (f x) (f y)]

/-- **A Lipschitz bound pulled back along a convergent map.** Let `r q` tend to `x₀` as `q` tends
to `q₀`, let `Φ` satisfy `‖Φ x - Φ y‖ ≤ L * ‖x - y‖` for all `x`, `y` in a neighbourhood `V` of
`x₀`, and let `c` agree with `Φ ∘ r` near `q₀`. Then on a neighbourhood of `q₀`, any two values of
`c` differ by at most `L` times the distance of the corresponding values of `r`. -/
theorem Filter.Tendsto.exists_nhds_norm_sub_le_of_eventuallyEq {Q E F : Type*}
    [TopologicalSpace Q] [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {r : Q → E}
    {q₀ : Q} {x₀ : E} (hr : Tendsto r (𝓝 q₀) (𝓝 x₀)) {Φ : E → F} {L : ℝ} {V : Set E}
    (hV : V ∈ 𝓝 x₀) (hΦ : ∀ x ∈ V, ∀ y ∈ V, ‖Φ x - Φ y‖ ≤ L * ‖x - y‖) {c : Q → F}
    (hc : c =ᶠ[𝓝 q₀] Φ ∘ r) :
    ∃ U ∈ 𝓝 q₀, ∀ q ∈ U, ∀ q' ∈ U, ‖c q - c q'‖ ≤ L * ‖r q - r q'‖ := by
  refine ⟨_, (hr.eventually_mem hV).and hc, fun q ⟨hqV, hqc⟩ q' ⟨hq'V, hq'c⟩ ↦ ?_⟩
  rw [hqc, hq'c, Function.comp_apply, Function.comp_apply]
  exact hΦ _ hqV _ hq'V

end
