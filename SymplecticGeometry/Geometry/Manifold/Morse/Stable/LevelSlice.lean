/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.Morse.Stable.LevelSlice
import SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.LevelProjection
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.Flow
import SymplecticGeometry.Geometry.Manifold.RegularValue.CriticalSet

/-!
# Flowing down between level slices of an unstable manifold

Let `X` be a pseudo-gradient adapted to `f` on a compact boundaryless manifold `M`, `p` a critical
point of `f`, and `d ≤ c < f p` levels with no critical value of `f` in `[d, c]`. Each point of
`W^u(p) ∩ {f = c}` lies on a trajectory from `p` to a critical point below `d`, along which `f`
strictly decreases, so its orbit crosses the level `d` exactly once. We show that sending it to
that crossing, the level point `TauCeti.IsAdaptedPseudoGradient.levelPoint`, is a continuous
bijection from `W^u(p) ∩ {f = c}` onto `W^u(p) ∩ {f = d}`.

Near a point `x` of a trajectory from `a` to `b`, with `f b < d < f a`, the level point on `d`
is as regular as `f` is at the crossing point. The orbits of the points near `x` cross each level
at most once, since `x` is regular and so are the points near it (they are not rest points;
see `TauCeti.IsAdaptedPseudoGradient.eventually_subsingleton_setOfPred_apply_flow_eq`), and
they all cross `d`, near the crossing of the orbit of `x`. There `df (X) < 0`, as the crossing
point lies on the same trajectory. So the library's results on the map to a level,
`TauCeti.contMDiffAt_flow_levelCrossingTime` and `TauCeti.ker_mfderiv_flow_levelCrossingTime`
(`Flow/LevelCrossing.lean`), apply to the flow of `X`: the level point is `C^n` at `x`, and the
kernel of its derivative is the line through `X x`. As `f` composed with the level point is
constant near `x`, that derivative takes values in the kernel of `df` at the crossing point.
For a `C^n` function `f`, the library's `Flow.levelSliceDiffeomorph` then makes the level point a
`C^n` diffeomorphism between any two smoothly embedded slices of `W^u(a) ∩ W^s(b)` on levels
strictly between `f b` and `f a`.

## Main results

* `exists_mem_unstableSet_inter_stableSet_lt_of_forall_notMem_Icc`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: a point of `W^u(p)` on the level `c` lies on a trajectory
  from `p` to a critical point below `d`.
* `unstableSet_inter_level_subset_setOfPred_exists_apply_flow_eq`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: the orbit of each point of `W^u(p) ∩ {f = c}` meets the
  level `d`.
* `TauCeti.IsAdaptedPseudoGradient.bijOn_levelPoint_unstableSet_inter_level`: the level point on
  `d` is a bijection from `W^u(p) ∩ {f = c}` onto `W^u(p) ∩ {f = d}`.
* `TauCeti.IsAdaptedPseudoGradient.continuousOn_levelPoint_unstableSet_inter_level`: the level
  point on `d` is continuous on `W^u(p) ∩ {f = c}`, by
  `TauCeti.IsAdaptedPseudoGradient.continuousOn_levelPoint`, as `d` is a regular value.
* `TauCeti.IsAdaptedPseudoGradient.continuousOn_levelCrossingTime_unstableSet_inter_level`: the
  time at which the orbit crosses `d` is continuous on `W^u(p) ∩ {f = c}`, by
  `TauCeti.IsAdaptedPseudoGradient.continuousOn_levelCrossingTime`, as `d` is a regular value.
* `TauCeti.IsAdaptedPseudoGradient.levelCrossingTime_nonneg_of_mem_unstableSet_inter_level`: that
  time is nonnegative on `W^u(p) ∩ {f = c}`.
* `TauCeti.IsAdaptedPseudoGradient.levelPoint_mem_stableSet_iff` and
  `TauCeti.IsAdaptedPseudoGradient.levelPoint_levelPoint`: taking a level point keeps a point in
  its stable set, and on a trajectory a second level point forgets the first.
* `TauCeti.IsAdaptedPseudoGradient.bijOn_levelPoint_unstableSet_inter_stableSet_inter_level`:
  for points `a`, `b`, the level point is a bijection between the slices of
  `W^u(a) ∩ W^s(b)` on any two levels strictly between `f b` and `f a`. This generalizes Tau
  Ceti's `TauCeti.IsAdaptedPseudoGradient.bijOn_levelPoint_midpoint`, from the middle level to
  any level, and its proof is that of Tau Ceti's lemma, through
  `Flow.bijOn_flow_levelCrossingTime`.
* `TauCeti.IsAdaptedPseudoGradient.eventually_exists_apply_flow_eq`: the orbits of the points
  near a connecting trajectory cross its intermediate levels.
* `TauCeti.IsAdaptedPseudoGradient.contMDiffAt_levelPoint`: the level point is `C^n` near a
  connecting trajectory where `f` is `C^n` at the crossing point.
* `TauCeti.IsAdaptedPseudoGradient.ker_mfderiv_levelPoint`: the kernel of its derivative there is
  the line through `X`.
* `TauCeti.IsAdaptedPseudoGradient.mfderiv_levelPoint_apply`: that derivative is the derivative
  of the flow at the crossing time plus the derivative of the crossing time times `X`.
* `TauCeti.IsAdaptedPseudoGradient.range_mfderiv_levelPoint_le_ker`: its derivative takes values
  in the kernel of `df` at the crossing point.
* `TauCeti.IsAdaptedPseudoGradient.levelSliceDiffeomorph`: the level point is a `C^n`
  diffeomorphism between two smoothly embedded level slices of `W^u(a) ∩ W^s(b)`.

## References

* J. Milnor, *Lectures on the h-cobordism theorem*, Princeton University Press, 1965, §3.
-/

public section

open Filter Function Set Topology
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

/-- Let `d ≤ c < f p` be levels such that no critical value of `f` lies in `[d, c]`. The orbit of
each point of the slice `W^u(p) ∩ {f = c}` meets the level `d`. -/
theorem unstableSet_inter_level_subset_setOfPred_exists_apply_flow_eq (hdc : d ≤ c)
    (hcp : c < f p) (hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc d c) :
    hX.flow.unstableSet p ∩ {x | f x = c} ⊆ {x | ∃ t, f (hX.flow t x) = d} := by
  intro x ⟨hx, hxc⟩
  obtain ⟨b, -, hxb, hbd⟩ :=
    hX.exists_mem_unstableSet_inter_stableSet_lt_of_forall_notMem_Icc hcp hgap hx hxc
  exact (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hxb hbd
    (hdc.trans_lt hcp)).exists

/-- **Flowing down between level slices of an unstable manifold.** Let `d ≤ c < f p` be levels
such that no critical value of `f` lies in `[d, c]`. Then the level point on the level `d` is a
bijection from the slice `W^u(p) ∩ {f = c}` onto the slice `W^u(p) ∩ {f = d}`. -/
theorem bijOn_levelPoint_unstableSet_inter_level (hdc : d ≤ c) (hcp : c < f p)
    (hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc d c) :
    BijOn (hX.levelPoint d) (hX.flow.unstableSet p ∩ {x | f x = c})
      (hX.flow.unstableSet p ∩ {x | f x = d}) := by
  have hdp : d < f p := hdc.trans_lt hcp
  refine ⟨fun x ⟨hx, hxc⟩ ↦ ?_, fun x ⟨hx, hxc⟩ y ⟨hy, hyc⟩ hxy ↦ ?_, fun z ⟨hz, hzd⟩ ↦ ?_⟩
  · exact ⟨(hX.levelPoint_mem_unstableSet_iff d).2 hx, hX.apply_levelPoint
      (hX.unstableSet_inter_level_subset_setOfPred_exists_apply_flow_eq hdc hcp hgap ⟨hx, hxc⟩)⟩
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
    ContinuousOn (hX.levelPoint d) (hX.flow.unstableSet p ∩ {x | f x = c}) :=
  (hX.continuousOn_levelPoint (isRegularValue_of_forall_notMem hgap ⟨le_rfl, hdc⟩)).mono
    (hX.unstableSet_inter_level_subset_setOfPred_exists_apply_flow_eq hdc hcp hgap)

/-- **The crossing time between level slices of an unstable manifold is continuous.** Let
`d ≤ c < f p` be levels such that no critical value of `f` lies in `[d, c]`. Then the time at which
the orbit of a point of `W^u(p) ∩ {f = c}` crosses the level `d` is continuous on that slice. -/
theorem continuousOn_levelCrossingTime_unstableSet_inter_level (hdc : d ≤ c) (hcp : c < f p)
    (hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc d c) :
    ContinuousOn (Flow.levelCrossingTime hX.flow f d) (hX.flow.unstableSet p ∩ {x | f x = c}) :=
  (hX.continuousOn_levelCrossingTime (isRegularValue_of_forall_notMem hgap ⟨le_rfl, hdc⟩)).mono
    (hX.unstableSet_inter_level_subset_setOfPred_exists_apply_flow_eq hdc hcp hgap)

/-- **The crossing time between level slices of an unstable manifold is nonnegative.** Let
`d ≤ c < f p` be levels such that no critical value of `f` lies in `[d, c]`. Then the orbit of a
point of `W^u(p) ∩ {f = c}` crosses the level `d` at a nonnegative time. -/
theorem levelCrossingTime_nonneg_of_mem_unstableSet_inter_level (hdc : d ≤ c) (hcp : c < f p)
    (hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc d c) {x : M}
    (hx : x ∈ hX.flow.unstableSet p ∩ {x | f x = c}) :
    0 ≤ Flow.levelCrossingTime hX.flow f d x := by
  obtain ⟨b, hpb, hxb, -⟩ :=
    hX.exists_mem_unstableSet_inter_stableSet_lt_of_forall_notMem_Icc hcp hgap hx.1 hx.2
  have hanti := hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet hpb hxb
  have hex := hX.unstableSet_inter_level_subset_setOfPred_exists_apply_flow_eq hdc hcp hgap hx
  refine not_lt.1 fun hneg ↦ ?_
  rw [Flow.levelCrossingTime_lt_iff hanti hex, Flow.map_zero_apply, hx.2] at hneg
  exact hneg.not_ge hdc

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

/-! ### Smoothness of the level point near a connecting trajectory -/

/-- **Orbits near a connecting trajectory cross its intermediate levels.** If `x` lies on a
trajectory from `a` to `b` and `f b < c < f a`, then the orbit of every point near `x` meets the
level `{f = c}`. -/
theorem eventually_exists_apply_flow_eq {a b x : M}
    (hx : x ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) (hbc : f b < c) (hca : c < f a) :
    ∀ᶠ y in 𝓝 x, ∃ t, f (hX.flow t y) = c := by
  have hab : a ≠ b := by rintro rfl; exact (hbc.trans hca).false
  obtain ⟨T, hT, -⟩ := hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hx hbc hca
  have hz := hX.flow.isInvariant_unstableSet_inter_stableSet a b T hx
  have hlim : Tendsto (hX.flow T) (𝓝 x) (𝓝 (hX.flow T x)) :=
    (hX.contMDiff_flow_apply T).continuous.continuousAt
  filter_upwards [hlim.eventually (hX.eventually_exists_mem_Icc_apply_flow_eq hab hz one_pos)]
    with y ⟨σ, _, hσ⟩
  exact ⟨σ + T, by rw [Flow.map_add, hσ, hT]⟩

/-- **`X` crosses the levels of a connecting trajectory downwards.** If `x` lies on a trajectory
from `a` to `b` and `f b < c < f a`, then `df (X) < 0` at the level point of `x` on `c`. -/
theorem mvfderiv_levelPoint_apply_lt_zero {a b x : M}
    (hx : x ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) (hbc : f b < c) (hca : c < f a) :
    mvfderiv 𝓘(ℝ, E) f (hX.levelPoint c x) (X (hX.levelPoint c x)) < 0 := by
  have hab : a ≠ b := by rintro rfl; exact (hbc.trans hca).false
  exact hX.mvfderiv_apply_lt_zero _ (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hab
    (hX.mapsTo_levelPoint hab hbc hca hx).1)

/-- **The level point is smooth near a connecting trajectory.** Let `x` lie on a trajectory from
`a` to `b`, and `f b < d < f a`. If `f` is `C^n` (`1 ≤ n`) at the point where the orbit of `x`
crosses the level `d`, then the level point `hX.levelPoint d` is `C^n` at `x`. -/
theorem contMDiffAt_levelPoint {a b x : M}
    (hx : x ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) (hbd : f b < d) (hda : d < f a)
    {n : ℕ∞} (hn : 1 ≤ n) (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) n f (hX.levelPoint d x)) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n (hX.levelPoint d) x := by
  have : IsManifold 𝓘(ℝ, E) n M := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hab : a ≠ b := by rintro rfl; exact (hbd.trans hda).false
  have hgv := (hX.mvfderiv_levelPoint_apply_lt_zero hx hbd hda).ne
  rw [hX.levelPoint_def] at hf hgv
  rw [funext (hX.levelPoint_def d)]
  exact contMDiffAt_flow_levelCrossingTime hn (hX.contMDiff.of_le (by exact_mod_cast le_top))
    hX.isCompleteVectorField hX.flowOf_eq_flow (hX.eventually_subsingleton_setOfPred_apply_flow_eq
      (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hab hx) d)
    (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hx hbd hda).exists hf hgv

/-- **The kernel of the derivative of the level point is the line of `X`.** Let `x` lie on a
trajectory from `a` to `b`, and `f b < d < f a`. If `f` is `C¹` at the point where the orbit of
`x` crosses the level `d`, then the derivative of `hX.levelPoint d` at `x` has kernel the line
spanned by `X x`. -/
theorem ker_mfderiv_levelPoint {a b x : M}
    (hx : x ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) (hbd : f b < d) (hda : d < f a)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 f (hX.levelPoint d x)) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.levelPoint d) x).ker = ℝ ∙ X x := by
  have hab : a ≠ b := by rintro rfl; exact (hbd.trans hda).false
  have hgv := (hX.mvfderiv_levelPoint_apply_lt_zero hx hbd hda).ne
  rw [hX.levelPoint_def] at hf hgv
  rw [funext (hX.levelPoint_def d)]
  exact ker_mfderiv_flow_levelCrossingTime (hX.contMDiff.of_le (by exact_mod_cast le_top))
    hX.isCompleteVectorField hX.flowOf_eq_flow (hX.eventually_subsingleton_setOfPred_apply_flow_eq
      (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hab hx) d)
    (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hx hbd hda).exists hf hgv

/-- **The derivative of the level point.** Let `x` lie on a trajectory from `a` to `b`, and
`f b < d < f a`, with `f` `C¹` at the point where the orbit of `x` crosses the level `d`. Write
`τ` for the crossing time `Flow.levelCrossingTime hX.flow f d`. Then the derivative at `x` of the
level point `z ↦ Φ_{τ z} z` sends `u` to `dτ u • X + DΦ_{τ x} u`, with `X` taken at `Φ_{τ x} x`, the
level point of `x`. -/
theorem mfderiv_levelPoint_apply {a b x : M}
    (hx : x ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) (hbd : f b < d) (hda : d < f a)
    (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 f (hX.levelPoint d x)) (u : TangentSpace 𝓘(ℝ, E) x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.levelPoint d) x u =
      mvfderiv 𝓘(ℝ, E) (Flow.levelCrossingTime hX.flow f d) x u •
          X (hX.flow (Flow.levelCrossingTime hX.flow f d x) x) +
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flow (Flow.levelCrossingTime hX.flow f d x)) x u := by
  have hab : a ≠ b := by rintro rfl; exact (hbd.trans hda).false
  have hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    hX.contMDiff.of_le (by exact_mod_cast le_top)
  have hgv := (hX.mvfderiv_levelPoint_apply_lt_zero hx hbd hda).ne
  rw [hX.levelPoint_def] at hf hgv
  have hτ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 (Flow.levelCrossingTime hX.flow f d) x :=
    contMDiffAt_levelCrossingTime le_rfl hv hX.isCompleteVectorField hX.flowOf_eq_flow
      (hX.eventually_subsingleton_setOfPred_apply_flow_eq
        (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet hab hx) d)
      (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hx hbd hda).exists hf hgv
  have h := mfderiv_flowOf_comp_prodMk_apply hv (hτ.mdifferentiableAt one_ne_zero)
    mdifferentiableAt_id (hX.isCompleteVectorField.mem_flowDomain _ x) u
  rw [hX.flowOf_eq_flow, mfderiv_id, ContinuousLinearMap.id_apply] at h
  rw [funext (hX.levelPoint_def d)]
  exact h

/-- **The derivative of the level point is tangent to the level.** Let `x` lie on a trajectory
from `a` to `b`, and `f b < d < f a`. Near `x` the level point takes values in the level `d`, so
its derivative at `x` takes values in the kernel of the derivative of `f` at
`hX.levelPoint d x`. -/
theorem range_mfderiv_levelPoint_le_ker {a b x : M}
    (hx : x ∈ hX.flow.unstableSet a ∩ hX.flow.stableSet b) (hbd : f b < d) (hda : d < f a) :
    LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.levelPoint d) x).toLinearMap ≤
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (hX.levelPoint d x)).ker :=
  range_mfderiv_le_ker_mfderiv_of_eventually_eq
    ((hX.eventually_exists_apply_flow_eq hx hbd hda).mono fun _ hy ↦ hX.apply_levelPoint hy)

/-! ### The flow between two level slices of a connecting set -/

section LevelSliceDiffeomorph

variable {F F' G G' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] [TopologicalSpace G] [TopologicalSpace G'] {J : ModelWithCorners ℝ F G}
  {J' : ModelWithCorners ℝ F' G'} {n : ℕ∞} {a b : M} {c' : ℝ}

/-- **The flow between two level slices of a connecting set is a diffeomorphism.** Let `f` be
`C^n`, `1 ≤ n`, and `c`, `c'` two values strictly between `f b` and `f a`. Give the level slices
`W^u(a) ∩ W^s(b) ∩ {f = c}` and `W^u(a) ∩ W^s(b) ∩ {f = c'}` any manifold structures for which
their inclusions into `M` are `C^n` smooth embeddings. Then the level point on `c'` is a `C^n`
diffeomorphism from the first slice onto the second
(`TauCeti.IsAdaptedPseudoGradient.coe_levelSliceDiffeomorph_apply`), whose inverse is the level
point on `c` (`TauCeti.IsAdaptedPseudoGradient.levelSliceDiffeomorph_symm`). It is
`Flow.levelSliceDiffeomorph` for the flow of `X`, so its underlying homeomorphism is Tau Ceti's
`Flow.levelSliceHomeomorph` (`TauCeti.IsAdaptedPseudoGradient.toHomeomorph_levelSliceDiffeomorph`),
with the smoothness of the level point from
`TauCeti.IsAdaptedPseudoGradient.contMDiffAt_levelPoint`. -/
noncomputable def levelSliceDiffeomorph (hn : 1 ≤ n) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n f)
    (hc : f b < c ∧ c < f a) (hc' : f b < c' ∧ c' < f a)
    [ChartedSpace G ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c})]
    [ChartedSpace G' ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c'})]
    (hι : Manifold.IsSmoothEmbedding J 𝓘(ℝ, E) n
      (Subtype.val : ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}) → M))
    (hι' : Manifold.IsSmoothEmbedding J' 𝓘(ℝ, E) n
      (Subtype.val : ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c'}) → M)) :
    ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}) ≃ₘ^n⟮J, J'⟯
      ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c'}) :=
  Flow.levelSliceDiffeomorph (hX.flow.isInvariant_unstableSet_inter_stableSet a b)
    (hf.continuous.continuousOn)
    (fun _ hy ↦ hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet
      (ne_of_apply_ne f (hc.1.trans hc.2).ne') hy)
    (fun _ hy ↦ (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy hc.1 hc.2).exists)
    (fun _ hy ↦ (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy hc'.1
      hc'.2).exists) hι hι'
    (fun _ hy ↦ (hX.contMDiffAt_levelPoint hy.1 hc'.1 hc'.2 hn (hf _)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (hX.levelPoint_def c' z).symm))
    (fun _ hy ↦ (hX.contMDiffAt_levelPoint hy.1 hc.1 hc.2 hn (hf _)).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ (hX.levelPoint_def c z).symm))

variable (hn : 1 ≤ n) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n f) (hc : f b < c ∧ c < f a)
  (hc' : f b < c' ∧ c' < f a)
  [ChartedSpace G ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c})]
  [ChartedSpace G' ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c'})]
  (hι : Manifold.IsSmoothEmbedding J 𝓘(ℝ, E) n
    (Subtype.val : ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c}) → M))
  (hι' : Manifold.IsSmoothEmbedding J' 𝓘(ℝ, E) n
    (Subtype.val : ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c'}) → M))

/-- The flow diffeomorphism between level slices of a connecting set sends a point of the slice
at `c` to its level point on `c'`. -/
@[simp]
theorem coe_levelSliceDiffeomorph_apply
    (y : ↥(hX.flow.unstableSet a ∩ hX.flow.stableSet b ∩ {x | f x = c})) :
    (hX.levelSliceDiffeomorph hn hf hc hc' hι hι' y : M) = hX.levelPoint c' y := by
  rw [levelSliceDiffeomorph, Flow.coe_levelSliceDiffeomorph_apply, levelPoint_def]

/-- The homeomorphism underlying the flow diffeomorphism between level slices of a connecting set
is Tau Ceti's `Flow.levelSliceHomeomorph` for the flow of `X`. -/
theorem toHomeomorph_levelSliceDiffeomorph :
    (hX.levelSliceDiffeomorph hn hf hc hc' hι hι').toHomeomorph =
      Flow.levelSliceHomeomorph (hX.flow.isInvariant_unstableSet_inter_stableSet a b)
        hf.continuous.continuousOn
        (fun _ hy ↦ hX.strictAnti_flow_of_mem_unstableSet_inter_stableSet
          (ne_of_apply_ne f (hc.1.trans hc.2).ne') hy)
        (fun _ hy ↦
          (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy hc.1 hc.2).exists)
        (fun _ hy ↦
          (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet hy hc'.1 hc'.2).exists) := by
  rw [levelSliceDiffeomorph, Flow.toHomeomorph_levelSliceDiffeomorph]

/-- The inverse of the flow diffeomorphism from the level slice at `c` of a connecting set to the
one at `c'` is the flow diffeomorphism from the slice at `c'` to the one at `c`. -/
@[simp]
theorem levelSliceDiffeomorph_symm :
    (hX.levelSliceDiffeomorph hn hf hc hc' hι hι').symm =
      hX.levelSliceDiffeomorph hn hf hc' hc hι' hι := by
  rw [levelSliceDiffeomorph, levelSliceDiffeomorph, Flow.levelSliceDiffeomorph_symm]

end LevelSliceDiffeomorph

end IsAdaptedPseudoGradient

end TauCeti

end
