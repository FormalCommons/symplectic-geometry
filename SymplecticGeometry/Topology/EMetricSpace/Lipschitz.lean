/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Continuity of families of Lipschitz maps and of their right inverses

A companion to Mathlib's `continuousOn_prod_of_continuousOn_lipschitzOnWith'`: for maps `g a`
that are `K`-Lipschitz on `t` for each `a ∈ s`, and continuous in `a` on `s` at each point of
`t`, the map `(a, b) ↦ (g a b, b)` is continuous on `s ×ˢ t`.

The same Mathlib lemma also gives the continuity of right inverses: if maps `Ψ p` are
`K`-antilipschitz on a set with `K` independent of `p`, and continuous in `p` pointwise, then right
inverses `u p` of them are continuous in `(p, y)`
(`continuousOn_prod_of_antilipschitzWith_of_rightInvOn`). Mathlib's
`AntilipschitzWith.to_rightInvOn'` makes each `u p` `K`-Lipschitz, and the antilipschitz estimate
bounds `dist (u p y) (u p₀ y)` by `K * dist (Ψ p (u p₀ y)) (Ψ p₀ (u p₀ y))`.
-/

public section

open Filter Set Topology

open scoped NNReal

variable {α β γ : Type*} [TopologicalSpace α] [PseudoEMetricSpace β] [PseudoEMetricSpace γ]

/-- If `g a` is `K`-Lipschitz on `t` for every `a ∈ s`, and `a ↦ g a b` is continuous on `s` for
every `b ∈ t`, then `(a, b) ↦ (g a b, b)` is continuous on `s ×ˢ t`. -/
theorem continuousOn_prodMk_of_continuousOn_lipschitzOnWith' {s : Set α} {t : Set β}
    {g : α → β → γ} {K : ℝ≥0} (ha : ∀ a ∈ s, LipschitzOnWith K (g a) t)
    (hb : ∀ b ∈ t, ContinuousOn (fun a ↦ g a b) s) :
    ContinuousOn (fun x : α × β ↦ (g x.1 x.2, x.2)) (s ×ˢ t) :=
  (continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun x : α × β ↦ g x.1 x.2) K ha
    hb).prodMk continuousOn_snd


section Metric

variable {P E F : Type*} [TopologicalSpace P] [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- Let `Ψ p : E → F`, for `p ∈ A`, be `K`-antilipschitz on `s` with `K` independent of `p`, and
continuous in `p` on `A` at each point of `s`. Then right inverses `u p` of `Ψ p` on `T` with values
in `s` are continuous in `(p, y)` on `A ×ˢ T`. -/
theorem continuousOn_prod_of_antilipschitzWith_of_rightInvOn {Ψ : P → E → F} {u : P → F → E}
    {A : Set P} {s : Set E} {T : Set F} {K : ℝ≥0}
    (hK : ∀ p ∈ A, AntilipschitzWith K (s.domRestrict (Ψ p)))
    (hu : ∀ p ∈ A, MapsTo (u p) T s) (hΨu : ∀ p ∈ A, RightInvOn (u p) (Ψ p) T)
    (hΨ : ∀ v ∈ s, ContinuousOn (fun p ↦ Ψ p v) A) :
    ContinuousOn (fun q : P × F ↦ u q.1 q.2) (A ×ˢ T) := by
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' _ K
    (fun p hp ↦ lipschitzOnWith_iff_restrict.2 ((hK p hp).to_rightInvOn' (hu p hp) (hΨu p hp)))
    fun y hy p₀ hp₀ ↦ ?_
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hc : Tendsto (fun p ↦ K * dist (Ψ p (u p₀ y)) (Ψ p₀ (u p₀ y))) (𝓝[A] p₀) (𝓝 0) := by
    simpa using Filter.Tendsto.const_mul (K : ℝ)
      (tendsto_iff_dist_tendsto_zero.1 (hΨ _ (hu p₀ hp₀ hy) p₀ hp₀))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hc
  filter_upwards [self_mem_nhdsWithin] with p hp
  have := (hK p hp).le_mul_dist ⟨u p y, hu p hp hy⟩ ⟨u p₀ y, hu p₀ hp₀ hy⟩
  simp only [Subtype.dist_eq, domRestrict_apply, hΨu p hp hy] at this
  exact this.trans_eq (by rw [hΨu p₀ hp₀ hy, dist_comm])

end Metric

end
