/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Compactness.CompactlyCoherentSpace
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Group.Real
import TauCeti.Topology.Maps.Proper.CompactlyGenerated
import SymplecticGeometry.Topology.Maps.Closed
public import TauCeti.Topology.Maps.Proper.LocallyCompact

/-!
# Proper maps into orders, and closed images of half-lines

This file collects facts about proper maps and maps tending to infinity. A continuous map that
agrees with a proper map outside a compact set is proper (`IsProperMap.congr_cocompact`). The
image of a Hausdorff space under a proper surjection is Hausdorff (`IsProperMap.t2Space`), by
`IsClosedMap.t2Space`.

## Sublevel sets of proper maps bounded below

A proper map `f` into an order in which closed intervals are compact, such as `ℝ`, has compact
sublevel sets `f ⁻¹' Iic c` once its range is bounded below, by Tau Ceti's
`IsProperMap.isCompact_preimage_Iic`. So such a map tends to infinity at infinity
(`IsProperMap.tendsto_cocompact_atTop`), and attains its minimum on a nonempty space
(`IsProperMap.exists_isMinOn_of_bddBelow`).

Conversely, a continuous map into a linear order with a closed order topology is proper as soon
as all its sublevel sets are compact (`isProperMap_of_isCompact_preimage_Iic`): an ultrafilter
along which the map converges contains one of them. With no maximal element in the order, it is
enough that the map tends to infinity at infinity (`isProperMap_of_tendsto_cocompact_atTop`).
Neither needs the target to be compactly coherent. It follows that a continuous function into a
linear order that lies above a proper function bounded below is proper (`IsProperMap.of_le`),
and so is its composition with a continuous map that tends to infinity at infinity
(`IsProperMap.comp_of_tendsto_atTop`), or, on the sublevel set `f ⁻¹' Iio c`, with a map
continuous on `Iio c` that tends to infinity at `c` from the left
(`IsProperMap.comp_of_tendsto_nhdsLT`).
The separated sum `(x, y) ↦ f x + g y` of two proper maps bounded below, into an ordered additive
group with compact closed intervals, is proper on the product (`IsProperMap.comp_fst_add_comp_snd`),
as its sublevel sets lie in products of sublevel sets of `f` and `g`.
The pointwise minimum of two proper maps into a linear order is proper (`IsProperMap.min`), with
no bound below, no compact intervals and no compact coherence needed: along an ultrafilter, the
minimum eventually agrees with one of the two maps.

## Closed images of half-lines

A map `f` from a linear order with compact closed intervals into a Hausdorff compactly coherent
space, continuous on `[a, ∞)` and tending to the cocompact filter at `+∞`, maps `[a, ∞)` onto a
closed set (`Filter.Tendsto.isClosed_image_Ici`). The proof uses Tau Ceti's
`IsClosed.image_of_isCompact_inter_preimage`.

## Compact bands around a moving level

A jointly continuous family `F t` that agrees with a proper `f : X → ℝ` outside a compact set, for
`t` in a compact set `T`, has compact bands `{(t, x) | t ∈ T, |F t x - d t| ≤ r}` around a moving
level `d` (`IsProperMap.isCompact_setOfPred_abs_sub_le`).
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

/-- The image of a Hausdorff space under a proper surjection is Hausdorff. -/
theorem IsProperMap.t2Space [T2Space X] {f : X → α} (hf : IsProperMap f)
    (hs : Function.Surjective f) : T2Space α :=
  hf.isClosedMap.t2Space hs fun _ ↦ hf.isCompact_preimage isCompact_singleton

/-- The pointwise minimum of two proper maps into a linear order with a closed order topology is
proper. -/
theorem IsProperMap.min [LinearOrder α] [OrderClosedTopology α] {f g : X → α}
    (hf : IsProperMap f) (hg : IsProperMap g) : IsProperMap fun x ↦ min (f x) (g x) := by
  refine isProperMap_iff_ultrafilter_of_t2.2 ⟨hf.continuous.min hg.continuous, fun 𝒰 y hy ↦ ?_⟩
  -- Along `𝒰`, the minimum is eventually `f` or eventually `g`, and that map is proper.
  rcases 𝒰.em fun x ↦ f x ≤ g x with h | h
  · exact (isProperMap_iff_ultrafilter_of_t2.1 hf).2
      (hy.congr' (h.mono fun x hx ↦ min_eq_left hx))
  · exact (isProperMap_iff_ultrafilter_of_t2.1 hg).2
      (hy.congr' (h.mono fun x hx ↦ min_eq_right (le_of_not_ge hx)))

section OrderClosedTopology

variable [LinearOrder α] [OrderClosedTopology α]

/-- A continuous map into a linear order with a closed order topology whose sublevel sets
`g ⁻¹' Iic b` are all compact is proper. -/
theorem isProperMap_of_isCompact_preimage_Iic {g : X → α} (hg : Continuous g)
    (h : ∀ b, IsCompact (g ⁻¹' Iic b)) : IsProperMap g := by
  refine isProperMap_iff_ultrafilter_of_t2.2 ⟨hg, fun 𝒰 y hy ↦ ?_⟩
  -- Near `y` the map `g` is bounded above, so `𝒰` contains a compact sublevel set.
  obtain ⟨b, hb⟩ := hy.isBoundedUnder_le
  obtain ⟨x, -, hx⟩ := (h b).ultrafilter_le_nhds 𝒰 (Filter.le_principal_iff.2 hb)
  exact ⟨x, hx⟩

/-- A continuous map into a linear order with a closed order topology and no maximal element that
tends to infinity at infinity is proper. -/
theorem isProperMap_of_tendsto_cocompact_atTop [NoMaxOrder α] {g : X → α} (hg : Continuous g)
    (ht : Filter.Tendsto g (Filter.cocompact X) Filter.atTop) : IsProperMap g :=
  isProperMap_of_isCompact_preimage_Iic hg fun b ↦ by
    obtain ⟨K, hK, hKs⟩ := Filter.mem_cocompact.1 (ht.eventually_gt_atTop b)
    exact hK.of_isClosed_subset (isClosed_Iic.preimage hg) fun x hx ↦
      by_contra fun hxK ↦ (hKs hxK).not_ge hx

end OrderClosedTopology

section Preorder

variable [Preorder α] [CompactIccSpace α] {f : X → α}

end Preorder

variable [LinearOrder α] [CompactIccSpace α]

/-- A proper map into a linear order with compact closed intervals whose range is bounded below
tends to infinity at infinity. -/
theorem IsProperMap.tendsto_cocompact_atTop {f : X → α} (hf : IsProperMap f)
    (hbdd : BddBelow (range f)) : Filter.Tendsto f (Filter.cocompact X) Filter.atTop :=
  Filter.tendsto_atTop.2 fun c ↦ Filter.mem_of_superset
    (hf.isCompact_preimage_Iic hbdd c).compl_mem_cocompact fun _ hx ↦ (not_le.1 hx).le

/-- A proper map into a linear order with compact closed intervals, from a nonempty space, whose
range is bounded below attains its minimum. -/
theorem IsProperMap.exists_isMinOn_of_bddBelow [ClosedIicTopology α] [Nonempty X] {f : X → α}
    (hp : IsProperMap f) (hbdd : BddBelow (range f)) : ∃ x, IsMinOn f univ x := by
  obtain ⟨x, hx⟩ := hp.continuous.exists_forall_le (hp.tendsto_cocompact_atTop hbdd)
  exact ⟨x, isMinOn_univ_iff.2 hx⟩

/-- A continuous function into a linear order with compact closed intervals that lies above a
proper function bounded below is proper. -/
theorem IsProperMap.of_le [OrderClosedTopology α] {f g : X → α} (hf : IsProperMap f)
    (hbdd : BddBelow (range f)) (hg : Continuous g) (hfg : ∀ x, f x ≤ g x) : IsProperMap g :=
  isProperMap_of_isCompact_preimage_Iic hg fun b ↦
    (hf.isCompact_preimage_Iic hbdd b).of_isClosed_subset (isClosed_Iic.preimage hg)
      fun x hx ↦ (hfg x).trans hx

/-- The separated sum `(x, y) ↦ f x + g y` of two proper maps into an ordered additive group with
compact closed intervals, both with range bounded below, is proper on `X × Y`. -/
theorem IsProperMap.comp_fst_add_comp_snd [OrderClosedTopology α] [AddCommGroup α]
    [IsOrderedAddMonoid α] [ContinuousAdd α] {Y : Type*} [TopologicalSpace Y] {f : X → α}
    {g : Y → α} (hf : IsProperMap f) (hfb : BddBelow (range f)) (hg : IsProperMap g)
    (hgb : BddBelow (range g)) : IsProperMap (f ∘ Prod.fst + g ∘ Prod.snd) := by
  obtain ⟨a, ha⟩ := hfb
  obtain ⟨b, hb⟩ := hgb
  -- The sublevel set `{f x + g y ≤ c}` lies in `{f ≤ c - b} × {g ≤ c - a}`.
  refine isProperMap_of_isCompact_preimage_Iic
    ((hf.continuous.comp continuous_fst).add (hg.continuous.comp continuous_snd)) fun c ↦
    ((hf.isCompact_preimage_Iic ⟨a, ha⟩ (c - b)).prod
      (hg.isCompact_preimage_Iic ⟨b, hb⟩ (c - a))).of_isClosed_subset
      (isClosed_Iic.preimage ((hf.continuous.comp continuous_fst).add
        (hg.continuous.comp continuous_snd))) fun p hp ↦ ?_
  have hp' : f p.1 + g p.2 ≤ c := hp
  exact ⟨le_sub_iff_add_le.2 ((add_le_add le_rfl (hb ⟨p.2, rfl⟩)).trans hp'),
    le_sub_iff_add_le'.2 ((add_le_add (ha ⟨p.1, rfl⟩) le_rfl).trans hp')⟩

/-- A proper map `f` into a linear order with compact closed intervals, whose range is bounded
below, stays proper after composition with a continuous `h` into a linear order that tends to
infinity at infinity: `h ∘ f` is proper. No monotonicity of `h` is needed. -/
theorem IsProperMap.comp_of_tendsto_atTop {β : Type*} [TopologicalSpace β] [LinearOrder β]
    [OrderClosedTopology β] [NoMaxOrder β] {f : X → α} {h : α → β}
    (hf : IsProperMap f) (hbdd : BddBelow (range f)) (hh : Continuous h)
    (hht : Filter.Tendsto h Filter.atTop Filter.atTop) : IsProperMap (h ∘ f) :=
  isProperMap_of_tendsto_cocompact_atTop (hh.comp hf.continuous)
    (hht.comp (hf.tendsto_cocompact_atTop hbdd))

/-- Let `f` be a proper map into a linear order with compact closed intervals, whose range is
bounded below, and let `h` be continuous on `Iio c` and tend to infinity at `c` from the left.
Then `x ↦ h (f x)`, on the sublevel set `f ⁻¹' Iio c`, is proper. -/
theorem IsProperMap.comp_of_tendsto_nhdsLT [OrderTopology α] {β : Type*} [TopologicalSpace β]
    [LinearOrder β] [OrderClosedTopology β] [NoMaxOrder β] {f : X → α} {h : α → β}
    {c : α} (hf : IsProperMap f) (hbdd : BddBelow (range f)) (hh : ContinuousOn h (Iio c))
    (hht : Filter.Tendsto h (nhdsWithin c (Iio c)) Filter.atTop) :
    IsProperMap fun x : f ⁻¹' Iio c ↦ h (f x) := by
  refine isProperMap_of_tendsto_cocompact_atTop
    (hh.comp_continuous (hf.continuous.comp continuous_subtypeVal) fun x ↦ x.property)
    (hht.comp ?_)
  -- On the sublevel set, `f` tends to `c` from the left at infinity: for `a < c`, the part of
  -- the sublevel set where `f ≤ a` is compact.
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦
    Filter.Eventually.of_forall fun x ↦ x.property.trans ha⟩,
    Filter.Eventually.of_forall fun x ↦ x.property⟩
  have hcpt : IsCompact (((↑) : f ⁻¹' Iio c → X) ⁻¹' (f ⁻¹' Iic a)) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage_iff fun x hx ↦
      ⟨⟨x, lt_of_le_of_lt hx ha⟩, rfl⟩).2 (hf.isCompact_preimage_Iic hbdd a)
  exact Filter.mem_of_superset hcpt.compl_mem_cocompact fun _ hx ↦ not_le.1 hx

/-- A map `f` from a linear order with compact closed intervals into a Hausdorff compactly
coherent space, continuous on the half-line `[a, ∞)` and tending to the cocompact filter at `+∞`,
maps `[a, ∞)` onto a closed set. -/
theorem Filter.Tendsto.isClosed_image_Ici [ClosedIciTopology α] [T2Space X]
    [CompactlyCoherentSpace X] {f : α → X}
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
theorem IsProperMap.isCompact_setOfPred_abs_sub_le {Y : Type*} [TopologicalSpace Y] {f : X → ℝ}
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
