/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice

/-!
# Flowing down between level slices of an unstable manifold

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold `M`, `p` a critical
point of `f`, and `d ≤ c < f p` levels with no critical value of `f` in `[d, c]`. Each point of
`W^u(p) ∩ {f = c}` lies on a trajectory from `p` to a critical point below `d`, along which `f`
strictly decreases, so its orbit crosses the level `d` exactly once. We show that sending it to
that crossing, the level point `TauCeti.IsAdaptedPseudoGradient.levelPoint`, is a continuous
bijection from `W^u(p) ∩ {f = c}` onto `W^u(p) ∩ {f = d}`.

## Main results

* `exists_mem_unstableSet_inter_stableSet_lt_of_forall_notMem_Icc`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: a point of `W^u(p)` on the level `c` lies on a trajectory
  from `p` to a critical point below `d`.
* `TauCeti.IsAdaptedPseudoGradient.bijOn_levelPoint_unstableSet_inter_level`: the level point on
  `d` is a bijection from `W^u(p) ∩ {f = c}` onto `W^u(p) ∩ {f = d}`.
* `TauCeti.IsAdaptedPseudoGradient.continuousOn_levelPoint_unstableSet_inter_level`: it is
  continuous on `W^u(p) ∩ {f = c}`, by `TauCeti.IsAdaptedPseudoGradient.tendsto_levelPoint`.
* `TauCeti.IsAdaptedPseudoGradient.levelPoint_mem_stableSet_iff` and
  `TauCeti.IsAdaptedPseudoGradient.levelPoint_levelPoint`: taking a level point keeps a point in
  its stable set, and on a trajectory a second level point forgets the first.
* `TauCeti.IsAdaptedPseudoGradient.bijOn_levelPoint_unstableSet_inter_stableSet_inter_level`:
  for points `a`, `b`, the level point is a bijection between the slices of
  `W^u(a) ∩ W^s(b)` on any two levels strictly between `f b` and `f a`. This generalizes Tau
  Ceti's `TauCeti.IsAdaptedPseudoGradient.bijOn_levelPoint_midpoint`, from the middle level to
  any level, and its proof is that of Tau Ceti's lemma, through
  `Flow.bijOn_flow_levelCrossingTime`.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §3.
-/

public section

open Function Set
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {p : M} {c d : ℝ}

/-- A point of `W^u(p)` on a level `c < f p` lies on a trajectory from `p` to a different
critical point `b`, and if no critical value of `f` lies in `[d, c]` then `f b < d`. -/
theorem exists_mem_unstableSet_inter_stableSet_lt_of_forall_notMem_Icc (hcp : c < f p)
    (hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc d c) {x : M}
    (hx : x ∈ hX.flow.unstableSet p) (hxc : f x = c) :
    ∃ b, p ≠ b ∧ x ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet b ∧ f b < d := by
  obtain ⟨b, hpb, hxb⟩ := hX.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet hx
    (ne_of_apply_ne f (by rw [hxc]; exact hcp.ne))
  have hbx := (hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpb hxb).1
  have hb := hgap b (mem_criticalPoints_iff_mfderiv_eq_zero.2
    (hX.mfderiv_eq_zero_of_mem_stableSet hxb.2))
  exact ⟨b, hpb, hxb, lt_of_not_ge fun hdb ↦ hb ⟨hdb, hxc ▸ hbx.le⟩⟩

/-- **Flowing down between level slices of an unstable manifold.** Let `d ≤ c < f p` be levels
such that no critical value of `f` lies in `[d, c]`. Then the level point on the level `d` is a
bijection from the slice `W^u(p) ∩ {f = c}` onto the slice `W^u(p) ∩ {f = d}`. -/
theorem bijOn_levelPoint_unstableSet_inter_level (hdc : d ≤ c) (hcp : c < f p)
    (hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc d c) :
    BijOn (hX.levelPoint d) (hX.flow.unstableSet p ∩ {x | f x = c})
      (hX.flow.unstableSet p ∩ {x | f x = d}) := by
  have hdp : d < f p := hdc.trans_lt hcp
  refine ⟨fun x ⟨hx, hxc⟩ ↦ ?_, fun x ⟨hx, hxc⟩ y ⟨hy, hyc⟩ hxy ↦ ?_, fun z ⟨hz, hzd⟩ ↦ ?_⟩
  · obtain ⟨b, -, hxb, hbd⟩ :=
      hX.exists_mem_unstableSet_inter_stableSet_lt_of_forall_notMem_Icc hcp hgap hx hxc
    obtain ⟨t, ht, -⟩ := hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hxb hbd hdp
    exact ⟨(hX.levelPoint_mem_unstableSet_iff d).2 hx, hX.apply_levelPoint ⟨t, ht⟩⟩
  · obtain ⟨b, hpb, hxb, hbd⟩ :=
      hX.exists_mem_unstableSet_inter_stableSet_lt_of_forall_notMem_Icc hcp hgap hx hxc
    obtain ⟨b', hpb', hyb', hb'd⟩ :=
      hX.exists_mem_unstableSet_inter_stableSet_lt_of_forall_notMem_Icc hcp hgap hy hyc
    obtain ⟨t, ht, -⟩ := hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hxb hbd hdp
    obtain ⟨s, hs, -⟩ := hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hyb' hb'd hdp
    rw [hX.levelPoint_eq hpb hxb ht, hX.levelPoint_eq hpb' hyb' hs] at hxy
    exact hX.eq_of_flow_eq_of_value_eq hpb hxb hxy (hxc.trans hyc.symm)
  · -- The point of the orbit of `z` on the level `c` flows down to `z`.
    obtain ⟨b, hpb, hzb, -⟩ := hX.exists_mem_unstableSet_inter_stableSet_lt_of_forall_notMem_Icc
      hdp (fun q hq hqd ↦ hgap q hq ⟨hqd.1, hqd.2.trans hdc⟩) hz hzd
    obtain ⟨t, ht⟩ := hX.exists_upperLevelPoint_eq_flow c z
    have hfc : f (hX.upperLevelPoint c z) = c := by
      rw [hX.apply_upperLevelPoint_eq_max hz hcp, hzd, max_eq_right hdc]
    refine ⟨hX.upperLevelPoint c z, ⟨ht ▸ (Flow.apply_mem_unstableSet_iff _ _).2 hz, hfc⟩, ?_⟩
    rw [ht, hX.levelPoint_flow hpb hzb ⟨0, by rw [Flow.map_zero_apply, hzd]⟩,
      hX.levelPoint_eq_self hpb hzb hzd]

/-- **Flowing down from a level slice of an unstable manifold is continuous.** Let `d ≤ c < f p`
be levels such that no critical value of `f` lies in `[d, c]`. Then the level point on the level
`d` is continuous on the slice `W^u(p) ∩ {f = c}`. -/
theorem continuousOn_levelPoint_unstableSet_inter_level (hdc : d ≤ c) (hcp : c < f p)
    (hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc d c) :
    ContinuousOn (hX.levelPoint d) (hX.flow.unstableSet p ∩ {x | f x = c}) := by
  intro x ⟨hx, hxc⟩
  obtain ⟨b, -, hxb, hbd⟩ :=
    hX.exists_mem_unstableSet_inter_stableSet_lt_of_forall_notMem_Icc hcp hgap hx hxc
  refine hX.tendsto_levelPoint hxb hbd (hdc.trans_lt hcp) nhdsWithin_le_nhds
    (eventually_nhdsWithin_of_forall fun y ⟨hy, hyc⟩ ↦ ?_)
  obtain ⟨b', -, hyb', hb'd⟩ :=
    hX.exists_mem_unstableSet_inter_stableSet_lt_of_forall_notMem_Icc hcp hgap hy hyc
  exact (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hyb' hb'd
    (hdc.trans_lt hcp)).exists

/-- A point lies in the stable set of `q` exactly when its level point does. -/
theorem levelPoint_mem_stableSet_iff (c : ℝ) {x q : M} :
    hX.levelPoint c x ∈ hX.flow.stableSet q ↔ x ∈ hX.flow.stableSet q := by
  rw [levelPoint_def]
  exact Flow.apply_mem_stableSet_iff _ _

/-- On a trajectory from a point `a` to a point `b`, the level point on `c` of the
level point on `c'` is the level point on `c`, for a level `f b < c < f a`. -/
theorem levelPoint_levelPoint {a b x : M}
    (hx : x ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) {c : ℝ} (hbc : f b < c)
    (hca : c < f a) (c' : ℝ) :
    hX.levelPoint c (hX.levelPoint c' x) = hX.levelPoint c x := by
  rw [hX.levelPoint_def c' x]
  exact hX.levelPoint_flow (ne_of_apply_ne f (hbc.trans hca).ne') hx
    (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hx hbc hca).exists _

/-- **The level point is a bijection between any two slices of the trajectories.** Let `a`, `b` be
points and `f b < c < f a`, `f b < c' < f a`. The level point on `c` is a bijection from
the slice `W^u(a) ∩ W^s(b) ∩ {f = c'}` onto the slice `W^u(a) ∩ W^s(b) ∩ {f = c}`. -/
theorem bijOn_levelPoint_unstableSet_inter_stableSet_inter_level {a b : M} {c c' : ℝ}
    (hbc : f b < c) (hca : c < f a) (hbc' : f b < c') (hc'a : c' < f a) :
    BijOn (hX.levelPoint c)
      ((hX.flow.unstableSet a ∩ hX.flow.stableSet b) ∩ {z | f z = c'})
      ((hX.flow.unstableSet a ∩ hX.flow.stableSet b) ∩ {z | f z = c}) :=
  Flow.bijOn_flow_levelCrossingTime (hX.flow.isInvariant_unstableSet_inter_stableSet a b)
    (fun _ hy ↦ hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet
      (ne_of_apply_ne f (hbc.trans hca).ne') hy)
    (fun _ hy ↦ (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy hbc'
      hc'a).exists)
    (fun _ hy ↦ (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy hbc
      hca).exists) |>.congr fun z _ ↦ (hX.levelPoint_def c z).symm

end IsAdaptedPseudoGradient

end TauCeti

end
