/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# The tube lemma with a metric ball

For a compact set `K` of a topological space and a point `y` of a pseudometric space, an open set
of the product that contains `K ×ˢ {y}` contains `K ×ˢ ball y ε` for some `ε > 0`. This is
Mathlib's `generalized_tube_lemma` for `K` and the singleton `{y}`, followed by
`Metric.isOpen_iff` for the open neighbourhood of `y` it gives.

A map `G : P × X → E` into a pseudometric space that is continuous at every point of `{t₀} ×ˢ K`,
for a compact `K`, is uniformly close on `K` to `G (t₀, ·)` for parameters `t` near `t₀`: this is
Mathlib's `IsCompact.eventually_forall_of_forall_eventually` applied to the continuity of
`p ↦ dist (G p) (G (t₀, p.2))`.

## Main results

* `IsCompact.exists_prod_ball_subset`: `K ×ˢ {y} ⊆ U` gives `K ×ˢ ball y ε ⊆ U`.
* `IsCompact.eventually_forall_dist_lt`: `dist (G (t, y)) (G (t₀, y)) < ε` on `K` for `t` near
  `t₀`.

## References

* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, Lemma 26.8 (the tube lemma)
-/

public section

open Set Metric Filter Topology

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

/-- **Uniform closeness on a compact set for nearby parameters.** Let `G : P × X → Y` be
continuous at `(t₀, y)` for every `y` in a compact set `K`. For every `ε > 0`, the maps
`G (t, ·)` for `t` near `t₀` are within `ε` of `G (t₀, ·)` at every point of `K`. -/
theorem eventually_forall_dist_lt {P : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [PseudoMetricSpace Y] {K : Set X} (hK : IsCompact K) {G : P × X → Y} {t₀ : P}
    (hG : ∀ y ∈ K, ContinuousAt G (t₀, y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 t₀, ∀ y ∈ K, dist (G (t, y)) (G (t₀, y)) < ε := by
  refine hK.eventually_forall_of_forall_eventually fun y hy ↦ ?_
  have h₀ : ContinuousAt (fun p : P × X ↦ G (t₀, p.2)) (t₀, y) :=
    (hG y hy).comp_of_eq (continuousAt_const.prodMk continuousAt_snd) rfl
  exact ((hG y hy).dist h₀) (Iio_mem_nhds (by simpa using hε))

end IsCompact

end
