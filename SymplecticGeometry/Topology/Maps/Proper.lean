/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.Topology.Maps.Proper.CompactlyGenerated

/-!
# Proper maps into orders, and closed images of half-lines

This file collects facts about proper maps and maps tending to infinity. A continuous map that
agrees with a proper map outside a compact set is proper (`IsProperMap.congr_cocompact`).

## Sublevel sets of proper maps bounded below

A proper map `f` into an order in which closed intervals are compact, such as `ℝ`, has compact
sublevel sets `f ⁻¹' Iic c` once its range is bounded below
(`IsProperMap.isCompact_preimage_Iic`): such a sublevel set is the preimage of a closed interval.
This is the step that makes a proper function bounded below an exhaustion function, as in Tau
Ceti's `TauCeti.IsMorse.finite_criticalPoints_inter_preimage_Iic`, from whose proof it is taken.
It follows that a continuous function into a linear order that lies above a proper function
bounded below is proper (`IsProperMap.of_le`), and so is its composition with a continuous map
that tends to infinity at infinity (`IsProperMap.comp_of_tendsto_atTop`), or, on the sublevel
set `f ⁻¹' Iio c`, with a map continuous on `Iio c` that tends to infinity at `c` from the left
(`IsProperMap.comp_of_tendsto_nhdsLT`); and that a proper map
bounded below on a nonempty space attains its minimum (`IsProperMap.exists_isMinOn_of_bddBelow`).
The pointwise minimum of two proper maps into a linear order is proper (`IsProperMap.min`), with
no bound below and no compact intervals needed: where the minimum lies in a compact set `K`, one
of the two maps does.

## Closed images of half-lines

A map `f` from a linear order with compact closed intervals into a Hausdorff compactly coherent
space, continuous on `[a, ∞)` and tending to the cocompact filter at `+∞`, maps `[a, ∞)` onto a
closed set (`Filter.Tendsto.isClosed_image_Ici`). The proof uses Tau Ceti's
`IsClosed.image_of_isCompact_inter_preimage`.

## Compact bands around a moving level

A jointly continuous family `F t` that agrees with a proper `f : X → ℝ` outside a compact set, for
`t` in a compact set `T`, has compact bands `{(t, x) | t ∈ T, |F t x - d t| ≤ r}` around a moving
level `d` (`IsProperMap.isCompact_setOf_abs_sub_le`).
-/

public section

open Set

variable {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]

/-- A continuous map into a Hausdorff space that agrees with a proper map outside a compact set is
proper. -/
theorem IsProperMap.congr_cocompact [T2Space α] {f g : X → α} (hf : IsProperMap f)
    (hg : Continuous g) (hfg : g =ᶠ[Filter.cocompact X] f) : IsProperMap g := by
  rw [isProperMap_iff_ultrafilter] at hf ⊢
  refine ⟨hg, fun {𝒰 y} hy ↦ ?_⟩
  obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 hfg
  -- An ultrafilter that contains `K` converges, since `K` is compact; one that contains `Kᶜ`
  -- does, since `g = f` there and `f` is proper.
  by_cases hKU : K ∈ 𝒰
  · obtain ⟨x, -, hx⟩ := hK.ultrafilter_le_nhds 𝒰 (Filter.le_principal_iff.2 hKU)
    exact ⟨x, tendsto_nhds_unique ((hg.tendsto x).comp hx) hy, hx⟩
  · have hc : Kᶜ ∈ 𝒰 := Ultrafilter.compl_mem_iff_notMem.2 hKU
    obtain ⟨x, -, hx⟩ := hf.2 (hy.congr' (Filter.eventually_of_mem hc fun z hz ↦ hKs hz))
    exact ⟨x, tendsto_nhds_unique ((hg.tendsto x).comp hx) hy, hx⟩

/-- The pointwise minimum of two proper maps into a linear order with a closed order topology is
proper. -/
theorem IsProperMap.min [LinearOrder α] [OrderClosedTopology α] [CompactlyCoherentSpace α]
    {f g : X → α} (hf : IsProperMap f) (hg : IsProperMap g) :
    IsProperMap fun x ↦ min (f x) (g x) := by
  -- Inside this proof `min` names this theorem, so the function is written with `Min.min`.
  have hc : Continuous fun x ↦ Min.min (f x) (g x) := hf.continuous.min hg.continuous
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK ↦ ?_⟩
  refine ((hf.isCompact_preimage hK).union (hg.isCompact_preimage hK))
    |>.of_isClosed_subset (hK.isClosed.preimage hc) fun x hx ↦ ?_
  rcases min_choice (f x) (g x) with he | he
  · exact Or.inl (by simpa [mem_preimage, he] using hx)
  · exact Or.inr (by simpa [mem_preimage, he] using hx)

section Preorder

variable [Preorder α] [CompactIccSpace α] {f : X → α}

/-- A proper map whose range is bounded below has compact sublevel sets. -/
theorem IsProperMap.isCompact_preimage_Iic (hp : IsProperMap f) (hbdd : BddBelow (range f))
    (c : α) : IsCompact (f ⁻¹' Iic c) := by
  obtain ⟨a, ha⟩ := hbdd
  have hsub : f ⁻¹' Iic c = f ⁻¹' Icc a c := by
    ext y
    simp [ha (mem_range_self y)]
  rw [hsub]
  exact hp.isCompact_preimage isCompact_Icc

end Preorder

section LinearOrder

variable [LinearOrder α] [ClosedIicTopology α] [CompactIccSpace α]

/-- A proper map into a linear order with compact closed intervals, from a nonempty space, whose
range is bounded below attains its minimum. -/
theorem IsProperMap.exists_isMinOn_of_bddBelow [Nonempty X] {f : X → α} (hp : IsProperMap f)
    (hbdd : BddBelow (range f)) : ∃ x, IsMinOn f univ x := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨x, hx⟩ := hp.continuous.exists_forall_le' x₀ <|
    Filter.mem_of_superset (hp.isCompact_preimage_Iic hbdd (f x₀)).compl_mem_cocompact
      fun y hy ↦ (not_le.1 hy).le
  exact ⟨x, isMinOn_univ_iff.2 hx⟩

end LinearOrder

variable [LinearOrder α] [OrderTopology α] [CompactIccSpace α]

/-- A continuous function into a linear order with compact closed intervals that lies above a
proper function bounded below is proper. -/
theorem IsProperMap.of_le [CompactlyCoherentSpace α] {f g : X → α} (hf : IsProperMap f)
    (hbdd : BddBelow (range f)) (hg : Continuous g) (hfg : ∀ x, f x ≤ g x) : IsProperMap g := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨hg, fun K hK ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨k, -⟩
  · simp
  have : Nonempty α := ⟨k⟩
  obtain ⟨b, hb⟩ := hK.bddAbove
  exact (hf.isCompact_preimage_Iic hbdd b).of_isClosed_subset (hK.isClosed.preimage hg)
    fun x hx ↦ (hfg x).trans (hb hx)

omit [OrderTopology α] in
/-- A proper map `f` into a linear order with compact closed intervals, whose range is bounded
below, stays proper after composition with a continuous `h` into a linear order that tends to
infinity at infinity: `h ∘ f` is proper. No monotonicity of `h` is needed. -/
theorem IsProperMap.comp_of_tendsto_atTop {β : Type*} [TopologicalSpace β] [LinearOrder β]
    [OrderClosedTopology β] [NoMaxOrder β] [CompactlyCoherentSpace β] {f : X → α} {h : α → β}
    (hf : IsProperMap f) (hbdd : BddBelow (range f)) (hh : Continuous h)
    (hht : Filter.Tendsto h Filter.atTop Filter.atTop) : IsProperMap (h ∘ f) := by
  refine isProperMap_iff_isCompact_preimage.2 ⟨hh.comp hf.continuous, fun K hK ↦ ?_⟩
  rcases isEmpty_or_nonempty α with hα | hα
  · -- Then `X` is empty too, and so is every preimage.
    have : IsEmpty X := ⟨fun x ↦ hα.false (f x)⟩
    exact Set.Finite.isCompact (Set.toFinite _)
  rcases K.eq_empty_or_nonempty with rfl | ⟨k, -⟩
  · simp
  have : Nonempty β := ⟨k⟩
  obtain ⟨b, hb⟩ := hK.bddAbove
  -- `h > b` from some `y₀` on, so `h ∘ f` lands in `K ⊆ Iic b` only where `f < y₀`.
  obtain ⟨y₀, hy₀⟩ := Filter.eventually_atTop.1 (hht.eventually_gt_atTop b)
  exact (hf.isCompact_preimage_Iic hbdd y₀).of_isClosed_subset
    (hK.isClosed.preimage (hh.comp hf.continuous))
    fun x hx ↦ le_of_not_ge fun hx' ↦ (hy₀ _ hx').not_ge (hb hx)

/-- Let `f` be a proper map into a linear order with compact closed intervals, whose range is
bounded below, and let `h` be continuous on `Iio c` and tend to infinity at `c` from the left.
Then `x ↦ h (f x)`, on the sublevel set `f ⁻¹' Iio c`, is proper. -/
theorem IsProperMap.comp_of_tendsto_nhdsLT {β : Type*} [TopologicalSpace β] [LinearOrder β]
    [OrderClosedTopology β] [NoMaxOrder β] [CompactlyCoherentSpace β] {f : X → α} {h : α → β}
    {c : α} (hf : IsProperMap f) (hbdd : BddBelow (range f)) (hh : ContinuousOn h (Iio c))
    (hht : Filter.Tendsto h (nhdsWithin c (Iio c)) Filter.atTop) :
    IsProperMap fun x : f ⁻¹' Iio c ↦ h (f x) := by
  have hc : Continuous fun x : f ⁻¹' Iio c ↦ h (f x) :=
    hh.comp_continuous (hf.continuous.comp continuous_subtypeVal) fun x ↦ x.property
  refine isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK ↦ ?_⟩
  by_cases hc₀ : ∃ c₀, c₀ < c
  swap
  · -- `c` is the least element, so the sublevel set is empty.
    have : IsEmpty (f ⁻¹' Iio c) := ⟨fun x ↦ hc₀ ⟨f x, x.property⟩⟩
    exact Set.Finite.isCompact (Set.toFinite _)
  obtain ⟨c₀, hc₀⟩ := hc₀
  rcases K.eq_empty_or_nonempty with rfl | ⟨k, -⟩
  · simp
  have : Nonempty β := ⟨k⟩
  obtain ⟨b, hb⟩ := hK.bddAbove
  -- `h > b` on some `(c', c)`, so `h ∘ f` lands in `K ⊆ Iic b` only where `f ≤ c'`.
  obtain ⟨c', hc'c, hc'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hc₀).1
    (hht.eventually_gt_atTop b)
  have hcpt : IsCompact (((↑) : f ⁻¹' Iio c → X) ⁻¹' (f ⁻¹' Iic c')) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff fun x hx ↦
      ⟨⟨x, lt_of_le_of_lt hx hc'c⟩, rfl⟩).2 (hf.isCompact_preimage_Iic hbdd c')
  exact hcpt.of_isClosed_subset (hK.isClosed.preimage hc) fun x hx ↦
    le_of_not_gt fun hx' ↦ (hc' ⟨hx', x.property⟩).not_ge (hb hx)

/-- A map `f` from a linear order with compact closed intervals into a Hausdorff compactly
coherent space, continuous on the half-line `[a, ∞)` and tending to the cocompact filter at `+∞`,
maps `[a, ∞)` onto a closed set. -/
theorem Filter.Tendsto.isClosed_image_Ici [T2Space X] [CompactlyCoherentSpace X] {f : α → X}
    (h : Filter.Tendsto f Filter.atTop (Filter.cocompact X)) (a : α)
    (hf : ContinuousOn f (Ici a)) : IsClosed (f '' Ici a) := by
  have : Nonempty α := ⟨a⟩
  refine isClosed_Ici.image_of_isCompact_inter_preimage hf subset_rfl fun K hK ↦ ?_
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 (h hK.compl_mem_cocompact)
  exact isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Ici hK.isClosed)
    fun t ht ↦ ⟨ht.1, le_of_not_gt fun hTt ↦ hT t hTt.le ht.2⟩


/-! ### Compact bands around a moving level -/

/-- **Compact bands around a moving level.** Let `f : X → ℝ` be proper, and let `F : Y → X → ℝ`
be jointly continuous, with `F t = f` outside a compact set `K` for every `t` in a compact set
`T`. For a continuous `d : Y → ℝ` and any `r : ℝ`, the set of `(t, x)` with `t ∈ T` and
`|F t x - d t| ≤ r` is compact. -/
theorem IsProperMap.isCompact_setOf_abs_sub_le {Y : Type*} [TopologicalSpace Y] {f : X → ℝ}
    (hf : IsProperMap f) {F : Y → X → ℝ} (hF : Continuous fun p : Y × X ↦ F p.1 p.2)
    {T : Set Y} (hT : IsCompact T) {K : Set X} (hK : IsCompact K)
    (hFK : ∀ t ∈ T, EqOn (F t) f Kᶜ) {d : Y → ℝ} (hd : Continuous d) (r : ℝ) :
    IsCompact {p : Y × X | p.1 ∈ T ∧ |F p.1 p.2 - d p.1| ≤ r} := by
  obtain ⟨R, hR⟩ := hT.exists_bound_of_continuousOn hd.continuousOn
  -- Over `T`, the band lies in `T × (K ∪ f ⁻¹' [-(R + r), R + r])`, and it is closed there.
  have hS := hT.prod (hK.union (hf.isCompact_preimage (isCompact_Icc (a := -(R + r))
    (b := R + r))))
  have hC : IsClosed {p : Y × X | |F p.1 p.2 - d p.1| ≤ r} :=
    isClosed_le (continuous_abs.comp (hF.sub (hd.comp continuous_fst))) continuous_const
  convert hS.inter_right hC using 1
  ext ⟨t, x⟩
  refine ⟨fun ⟨ht, hx⟩ ↦ ⟨⟨ht, ?_⟩, hx⟩, fun ⟨⟨ht, _⟩, hx⟩ ↦ ⟨ht, hx⟩⟩
  by_cases hxK : x ∈ K
  · exact Or.inl hxK
  refine Or.inr ?_
  have h1 := hR t ht
  rw [Real.norm_eq_abs] at h1
  simp only [hFK t ht hxK] at hx
  simp only [mem_preimage, mem_Icc]
  constructor <;> linarith [abs_le.1 hx, abs_le.1 h1]

end
