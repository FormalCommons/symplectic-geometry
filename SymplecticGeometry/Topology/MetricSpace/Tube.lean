/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# The tube lemma with a metric ball

For a compact set `K` of a topological space and a point `y` of a pseudometric space, an open set
of the product that contains `K ×ˢ {y}` contains `K ×ˢ ball y ε` for some `ε > 0`. This is
Mathlib's `generalized_tube_lemma` for `K` and the singleton `{y}`, followed by
`Metric.isOpen_iff` for the open neighbourhood of `y` it gives.

The same compactness gives a margin for families of maps. Let `G t` be maps from a topological
space to a metric space, with `(t, v) ↦ G t v` continuous at `(t₀, v)` for `v` in a compact `K`,
and let `c` avoid the image `G t₀ '' K`. Then that image keeps a distance `δ > 0` from `c`, and by
Tau Ceti's `IsCompact.tendstoUniformlyOn_of_continuousAt` the maps `G t` for `t` near `t₀` stay
within `δ / 3` of `G t₀` on all of `K`. This is the step of a degree argument that keeps the
values of a perturbed map on the boundary of a domain away from a point.

## Main results

* `IsCompact.exists_prod_ball_subset`: `K ×ˢ {y} ⊆ U` gives `K ×ˢ ball y ε ⊆ U`.
* `IsCompact.exists_pos_le_dist_and_eventually_dist_lt`: the margin `δ` of `G t₀ '' K` from `c`,
  with `G t` uniformly within `δ / 3` of `G t₀` on `K` for `t` near `t₀`.

## References

* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, Lemma 26.8 (the tube lemma)
-/

public section

open Filter Set Metric Topology

variable {X Y : Type*}

namespace IsCompact

/-- **Tube lemma with a ball on the right.** An open set of `X × Y` containing `K ×ˢ {y}`, for
a compact `K`, contains `K ×ˢ ball y ε` for some `ε > 0`. -/
theorem exists_prod_ball_subset [TopologicalSpace X] [PseudoMetricSpace Y] {K : Set X}
    (hK : IsCompact K) {y : Y} {U : Set (X × Y)} (hU : IsOpen U) (hKU : K ×ˢ {y} ⊆ U) :
    ∃ ε > 0, K ×ˢ ball y ε ⊆ U := by
  obtain ⟨u, v, -, hv, hKu, hyv, huv⟩ := generalized_tube_lemma hK isCompact_singleton hU hKU
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv y (hyv rfl)
  exact ⟨ε, hε, (prod_mono hKu hεv).trans huv⟩

/-- **A margin for a family of maps near a compact set.** Let `G : P → X → Y`, with `Y` a metric
space, be such that `(t, v) ↦ G t v` is continuous at `(t₀, v)` for every `v` in a compact set
`K`, and let `c ∉ G t₀ '' K`. Then there is `δ > 0` with `δ ≤ dist (G t₀ v) c` for all `v ∈ K`,
and such that for `t` near `t₀`, `dist (G t v) (G t₀ v) < δ / 3` for all `v ∈ K`. -/
theorem exists_pos_le_dist_and_eventually_dist_lt {P : Type*} [TopologicalSpace P]
    [TopologicalSpace X] [MetricSpace Y] {K : Set X} (hK : IsCompact K) {G : P → X → Y} {t₀ : P}
    (hG : ∀ v ∈ K, ContinuousAt (fun p : P × X ↦ G p.1 p.2) (t₀, v)) {c : Y}
    (hc : c ∉ G t₀ '' K) :
    ∃ δ > 0, (∀ v ∈ K, δ ≤ dist (G t₀ v) c) ∧
      ∀ᶠ t in 𝓝 t₀, ∀ v ∈ K, dist (G t v) (G t₀ v) < δ / 3 := by
  have hG₀ : ContinuousOn (G t₀) K := fun v hv ↦
    ((hG v hv).comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl)
      |>.continuousWithinAt
  obtain ⟨δ, hδ, hδK⟩ := hK.exists_forall_le'
    (continuous_dist.comp_continuousOn (hG₀.prodMk continuousOn_const))
    fun v hv ↦ dist_pos.2 fun h ↦ hc ⟨v, hv, h⟩
  refine ⟨δ, hδ, hδK, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 (hK.tendstoUniformlyOn_of_continuousAt hG) _
    (by positivity : 0 < δ / 3)] with t ht v hv
  rw [dist_comm]
  exact ht v hv

end IsCompact

end
