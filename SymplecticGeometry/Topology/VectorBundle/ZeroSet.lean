/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.VectorBundle.Basic
import TauCeti.Topology.VectorBundle.Trivialization
import SymplecticGeometry.Topology.FiberBundle.Basic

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
* `VectorBundle.isProperMap_fst_comp_coe_setOfPred_eq_zero`: for a continuous family `s t` of
  sections over a compact base `B`, the projection `(t, x) ↦ t` from the zero set of the family
  in `T × B` is proper.
* `VectorBundle.eventually_forall_ne_zero`: a section along a map on `X × Y` that is continuous
  and nonzero at the points of `K ×ˢ {y}`, for a compact `K`, is nonzero at `(x, y')` for all
  `x ∈ K` and every `y'` near `y`.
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
/-- **The parameter is proper on the zero set of a family over a compact base.** Let
`s : T → Π x, E x` be a family of sections of a topological vector bundle over a compact base
`B`, continuous as a map `T × B → TotalSpace F E`. Then `(t, x) ↦ t` is a proper map on the
zero set `{(t, x) | s t x = 0}` of the family in `T × B`. -/
theorem isProperMap_fst_comp_coe_setOfPred_eq_zero {T : Type*} [TopologicalSpace T]
    [CompactSpace B] {s : T → ∀ x, E x}
    (hs : Continuous fun p : T × B ↦ TotalSpace.mk' F p.2 (s p.1 p.2)) :
    IsProperMap fun z : ↥{p : T × B | s p.1 p.2 = 0} ↦ (z : T × B).1 :=
  isProperMap_fst_of_compactSpace.comp (isClosed_setOfPred_eq_zero 𝕜 (b := Prod.snd)
    (s := fun p : T × B ↦ s p.1 p.2) hs).isClosedEmbedding_subtypeVal.isProperMap

variable (𝕜) in
include 𝕜 in
/-- **A section that is nonzero along a compact slice is nonzero on a tube around it.** Let `s`
be a section of a topological vector bundle along a map `b : X × Y → B`, `K ⊆ X` compact and
`y : Y`. If `s` is continuous and nonzero at every point of `K ×ˢ {y}`, then for every `y'` near
`y`, `s (x, y') ≠ 0` for all `x ∈ K`. -/
theorem eventually_forall_ne_zero {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {b : X × Y → B} {s : ∀ p, E (b p)} {K : Set X} (hK : IsCompact K) {y : Y}
    (hs : ∀ x ∈ K, ContinuousAt (fun p ↦ (⟨b p, s p⟩ : TotalSpace F E)) (x, y))
    (h : ∀ x ∈ K, s (x, y) ≠ 0) :
    ∀ᶠ y' in 𝓝 y, ∀ x ∈ K, s (x, y') ≠ 0 :=
  hK.eventually_forall_of_forall_eventually (P := fun y' x ↦ s (x, y') ≠ 0) fun x hx ↦
    continuous_swap.continuousAt.tendsto.eventually (eventually_ne_zero 𝕜 (hs x hx) (h x hx))

end VectorBundle

end
