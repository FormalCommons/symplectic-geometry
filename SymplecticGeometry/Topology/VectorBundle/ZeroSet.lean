/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import TauCeti.Topology.VectorBundle.Trivialization
import SymplecticGeometry.Topology.FiberBundle.Basic
import SymplecticGeometry.Topology.MetricSpace.Tube

/-!
# Zero sets of continuous sections

For a topological vector bundle `E → B` and a map `b : M → B`, a section of `E` along `b` that
is continuous and nonzero at a point is nonzero near it, so the set of points where a continuous
section vanishes is closed in `M`. In a local trivialization the section becomes a map into the
model fibre, continuous where the section is, and it vanishes exactly where that map does.

The argument adapts the closedness step in the proof of Tau Ceti's
`TauCeti.finite_sectionZero_of_contMDiff`, and the reading in a trivialization of Tau Ceti's
`TauCeti.isOpen_zeroSectionCompl` (stated there over `ℝ`).

## Main results

* `VectorBundle.eventually_ne_zero`: a section along a map that is continuous and nonzero at a
  point is nonzero near it;
* `VectorBundle.isClosed_setOfPred_eq_zero`: the zero set of a continuous section along a map is
  closed;
* `VectorBundle.compactSpace_setOfPred_eq_zero`: so it is compact when the source of the map is.
* `VectorBundle.exists_pos_forall_dist_lt_ne_zero`: a section along a map on `X × Y`, with `Y`
  a pseudometric space, that is continuous and nonzero at the points of `K ×ˢ {y}` for a compact
  `K` is nonzero on `K ×ˢ ball y ε` for some `ε > 0`, by the tube lemma
  `IsCompact.exists_prod_ball_subset`.

## References

* J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, Lemma 26.8 (the tube lemma)
-/

public section

open Bundle Topology

namespace VectorBundle

variable {𝕜 M B F : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace M] [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E]

variable (𝕜) in
include 𝕜 in
/-- A section of a topological vector bundle along a map `b : M → B` that is continuous at `x`
and does not vanish at `x` does not vanish near `x`. -/
theorem eventually_ne_zero {b : M → B} {s : ∀ y, E (b y)} {x : M}
    (hs : ContinuousAt (fun y ↦ (⟨b y, s y⟩ : TotalSpace F E)) x) (hx : s x ≠ 0) :
    ∀ᶠ y in 𝓝 x, s y ≠ 0 := by
  let e := trivializationAt F E (b x)
  have hxe : b x ∈ e.baseSet := mem_baseSet_trivializationAt F E (b x)
  -- In the trivialization at `b x` the section becomes a map into `F`, continuous at `x`, that
  -- vanishes exactly where the section does.
  have hc : ContinuousAt (fun y ↦ (e ⟨b y, s y⟩).2) x :=
    (e.continuousOn.continuousAt (e.open_source.mem_nhds (e.mem_source.2 hxe))).snd.comp hs
  have hb : ContinuousAt b x := (FiberBundle.continuous_proj F E).continuousAt.comp hs
  filter_upwards [hc.eventually_ne ((e.snd_apply_ne_zero_iff 𝕜 hxe).2 hx),
    hb.eventually_mem_baseSet_trivializationAt F E] with y hy hye
  exact (e.snd_apply_ne_zero_iff 𝕜 hye).1 hy

variable (𝕜) in
include 𝕜 in
/-- The zero set of a continuous section of a topological vector bundle along a map
`b : M → B` is closed in `M`. -/
theorem isClosed_setOfPred_eq_zero {b : M → B} {s : ∀ y, E (b y)}
    (hs : Continuous fun y ↦ (⟨b y, s y⟩ : TotalSpace F E)) : IsClosed {x | s x = 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  exact fun x hx ↦ eventually_ne_zero 𝕜 hs.continuousAt hx

variable (𝕜) in
include 𝕜 in
/-- The zero set of a continuous section of a topological vector bundle along a map
`b : M → B`, with `M` compact, is a compact space. -/
theorem compactSpace_setOfPred_eq_zero [CompactSpace M] {b : M → B} {s : ∀ y, E (b y)}
    (hs : Continuous fun y ↦ (⟨b y, s y⟩ : TotalSpace F E)) : CompactSpace {x | s x = 0} :=
  (isClosed_setOfPred_eq_zero 𝕜 hs).isClosedEmbedding_subtypeVal.compactSpace

variable (𝕜) in
include 𝕜 in
/-- **A section that is nonzero along a compact slice is nonzero on a tube around it.** Let `s`
be a section of a topological vector bundle along a map `b : X × Y → B`, with `Y` a
pseudometric space, `K ⊆ X` compact and `y : Y`. If `s` is continuous and nonzero at every point
of `K ×ˢ {y}`, then there is `ε > 0` with `s (x, y') ≠ 0` for all `x ∈ K` and `dist y' y < ε`. -/
theorem exists_pos_forall_dist_lt_ne_zero {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {b : X × Y → B} {s : ∀ p, E (b p)} {K : Set X} (hK : IsCompact K)
    {y : Y} (hs : ∀ x ∈ K, ContinuousAt (fun p ↦ (⟨b p, s p⟩ : TotalSpace F E)) (x, y))
    (h : ∀ x ∈ K, s (x, y) ≠ 0) :
    ∃ ε > 0, ∀ x ∈ K, ∀ y', dist y' y < ε → s (x, y') ≠ 0 := by
  obtain ⟨ε, hε, hεU⟩ := hK.exists_prod_ball_subset (y := y) (U := interior {p | s p ≠ 0})
    isOpen_interior fun p ⟨hp, hpy⟩ ↦ by
      obtain ⟨x, y'⟩ := p
      obtain rfl : y' = y := hpy
      exact mem_interior_iff_mem_nhds.2 (eventually_ne_zero 𝕜 (hs x hp) (h x hp))
  exact ⟨ε, hε, fun x hx y' hy' ↦ interior_subset (hεU ⟨hx, Metric.mem_ball.2 hy'⟩)⟩

end VectorBundle

end
