/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import TauCeti.Topology.Homeomorph.SetCongr
public import TauCeti.Topology.Homeomorph.CompactQuotient

/-!
# A family of strictly increasing maps as a homeomorphism onto the region under its graph

Let `F : α × X → β` be continuous on `Icc a b ×ˢ Q`, with `Q` a compact set of a Hausdorff space
`X`, such that for each `p ∈ Q` the map `τ ↦ F (τ, p)` is strictly increasing on `Icc a b` and
takes the value `c` at `a`. Then `(τ, p) ↦ (F (τ, p), p)` maps `Icc a b ×ˢ Q` homeomorphically
onto the region `{y | y.2 ∈ Q ∧ y.1 ∈ Icc c (F (b, y.2))}` between the constant `c` and the graph
of `F (b, ·)` over `Q`. This region is compact, and, when `a < b`, it is a neighbourhood of
`(c, p)` within `Ici c ×ˢ Q` for each `p ∈ Q`.

The map is a bijection by the intermediate value theorem (`intermediate_value_Icc`) in each
fibre, and a homeomorphism since its domain is compact and its target Hausdorff (Tau Ceti's
`IsCompact.imageHomeomorph`).

## Main results

* `SymplecticGeometry.injOn_prodMk_snd_prod`: `x ↦ (F x, x.2)` is injective on `s ×ˢ Q` if
  `F` is injective in each fibre.
* `SymplecticGeometry.image_prodMk_snd_Icc_prod_eq`: the image of `Icc a b ×ˢ Q` under
  `x ↦ (F x, x.2)` is the region under the graph of `F (b, ·)`.
* `SymplecticGeometry.fiberwiseStrictMonoHomeomorph`: the homeomorphism of `Icc a b ×ˢ Q` onto
  that region, with `SymplecticGeometry.coe_fiberwiseStrictMonoHomeomorph_apply`.
* `SymplecticGeometry.isCompact_setOf_snd_mem_and_fst_mem_Icc`: the region is compact.
* `SymplecticGeometry.setOf_snd_mem_and_fst_mem_Icc_mem_nhdsWithin`: the region is a
  neighbourhood of `(c, p)` within `Ici c ×ˢ Q`.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry

variable {α β X : Type*} {F : α × X → β} {Q : Set X}

/-- If `τ ↦ F (τ, p)` is injective on `s` for each `p ∈ Q`, then `x ↦ (F x, x.2)` is injective on
`s ×ˢ Q`. -/
theorem injOn_prodMk_snd_prod {s : Set α} (hF : ∀ p ∈ Q, InjOn (fun τ ↦ F (τ, p)) s) :
    InjOn (fun x ↦ (F x, x.2)) (s ×ˢ Q) := by
  rintro ⟨τ, p⟩ ⟨hτ, hp⟩ ⟨σ, q⟩ ⟨hσ, -⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h, rfl⟩ := h
  exact Prod.ext (hF p hp hτ hσ h) rfl

section LinearOrder

variable [LinearOrder α] [TopologicalSpace α] [LinearOrder β] [TopologicalSpace β]
  [OrderClosedTopology β] [TopologicalSpace X] {a b : α} {c : β}

/-- The region `{y | y.2 ∈ Q ∧ y.1 ∈ Icc c (F (b, y.2))}` under the graph of `F (b, ·)` is a
neighbourhood of `(c, p)` within `Ici c ×ˢ Q`, for `p ∈ Q`, if `a < b`, `F` is continuous on
`Icc a b ×ˢ Q`, and `τ ↦ F (τ, p)` is strictly increasing on `Icc a b` with value `c` at `a`. -/
theorem setOf_snd_mem_and_fst_mem_Icc_mem_nhdsWithin (hab : a < b)
    (hF : ContinuousOn F (Icc a b ×ˢ Q)) {p : X} (hp : p ∈ Q) (hFa : F (a, p) = c)
    (hmono : StrictMonoOn (fun τ ↦ F (τ, p)) (Icc a b)) :
    {y : β × X | y.2 ∈ Q ∧ y.1 ∈ Icc c (F (b, y.2))} ∈ 𝓝[Ici c ×ˢ Q] (c, p) := by
  have hlt : c < F (b, p) :=
    hFa ▸ hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab
  have hb : Tendsto (fun y : β × X ↦ F (b, y.2)) (𝓝[Ici c ×ˢ Q] (c, p)) (𝓝 (F (b, p))) :=
    ContinuousWithinAt.comp (hF (b, p) ⟨right_mem_Icc.2 hab.le, hp⟩)
      (continuousWithinAt_const.prodMk continuousWithinAt_snd)
      (fun y hy ↦ ⟨right_mem_Icc.2 hab.le, hy.2⟩)
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_nhdsWithin_of_tendsto_nhds (continuous_fst.tendsto (c, p))).eventually_lt hb hlt]
    with y hy hy'
  exact ⟨hy.2, hy.1, hy'.le⟩

end LinearOrder

variable [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]
  [DenselyOrdered α] [LinearOrder β] [TopologicalSpace β] [OrderClosedTopology β] {a b : α}
  {c : β}

/-- If `τ ↦ F (τ, p)` is continuous and monotone on `Icc a b`, with value `c` at `a`, for each
`p ∈ Q`, then `x ↦ (F x, x.2)` maps `Icc a b ×ˢ Q` onto the region
`{y | y.2 ∈ Q ∧ y.1 ∈ Icc c (F (b, y.2))}` under the graph of `F (b, ·)`. -/
theorem image_prodMk_snd_Icc_prod_eq (hab : a ≤ b)
    (hF : ∀ p ∈ Q, ContinuousOn (fun τ ↦ F (τ, p)) (Icc a b)) (hFa : ∀ p ∈ Q, F (a, p) = c)
    (hmono : ∀ p ∈ Q, MonotoneOn (fun τ ↦ F (τ, p)) (Icc a b)) :
    (fun x ↦ (F x, x.2)) '' (Icc a b ×ˢ Q) = {y | y.2 ∈ Q ∧ y.1 ∈ Icc c (F (b, y.2))} := by
  ext ⟨s, p⟩
  constructor
  · rintro ⟨⟨τ, q⟩, ⟨hτ, hq⟩, h⟩
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hq, ?_, hmono q hq hτ (right_mem_Icc.2 hab) hτ.2⟩
    rw [← hFa q hq]
    exact hmono q hq (left_mem_Icc.2 hab) hτ hτ.1
  · rintro ⟨hp, hs⟩
    rw [← hFa p hp] at hs
    obtain ⟨τ, hτ, rfl⟩ := intermediate_value_Icc hab (hF p hp) hs
    exact ⟨(τ, p), ⟨hτ, hp⟩, rfl⟩

variable [TopologicalSpace X]

/-- The region `{y | y.2 ∈ Q ∧ y.1 ∈ Icc c (F (b, y.2))}` under the graph of `F (b, ·)` over a
compact set `Q` is compact, if `F` is continuous on `Icc a b ×ˢ Q` and, for each `p ∈ Q`,
`τ ↦ F (τ, p)` is monotone on `Icc a b` with value `c` at `a`. -/
theorem isCompact_setOf_snd_mem_and_fst_mem_Icc (hQ : IsCompact Q) (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b ×ˢ Q)) (hFa : ∀ p ∈ Q, F (a, p) = c)
    (hmono : ∀ p ∈ Q, MonotoneOn (fun τ ↦ F (τ, p)) (Icc a b)) :
    IsCompact {y : β × X | y.2 ∈ Q ∧ y.1 ∈ Icc c (F (b, y.2))} := by
  rw [← image_prodMk_snd_Icc_prod_eq hab
    (fun p hp ↦ hF.uncurry_right (f := Function.curry F) p hp) hFa hmono]
  exact (isCompact_Icc.prod hQ).image_of_continuousOn (hF.prodMk continuousOn_snd)

variable [T2Space X]

/-- For `F` continuous on `Icc a b ×ˢ Q`, with `Q` compact, such that `τ ↦ F (τ, p)` is strictly
increasing on `Icc a b` with value `c` at `a` for each `p ∈ Q`, the homeomorphism
`(τ, p) ↦ (F (τ, p), p)` of `Icc a b ×ˢ Q` onto the region
`{y | y.2 ∈ Q ∧ y.1 ∈ Icc c (F (b, y.2))}` under the graph of `F (b, ·)`. -/
noncomputable def fiberwiseStrictMonoHomeomorph (hQ : IsCompact Q) (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b ×ˢ Q)) (hFa : ∀ p ∈ Q, F (a, p) = c)
    (hmono : ∀ p ∈ Q, StrictMonoOn (fun τ ↦ F (τ, p)) (Icc a b)) :
    (Icc a b ×ˢ Q : Set (α × X)) ≃ₜ {y : β × X | y.2 ∈ Q ∧ y.1 ∈ Icc c (F (b, y.2))} :=
  ((IsCompact.prod isCompact_Icc hQ).imageHomeomorph (hF.prodMk continuousOn_snd)
      (injOn_prodMk_snd_prod fun p hp ↦ (hmono p hp).injOn)).trans
    (Homeomorph.setCongr (image_prodMk_snd_Icc_prod_eq hab
      (fun p hp ↦ hF.uncurry_right (f := Function.curry F) p hp)
      hFa fun p hp ↦ (hmono p hp).monotoneOn))

/-- `fiberwiseStrictMonoHomeomorph` sends `x = (τ, p)` to `(F (τ, p), p)`. -/
@[simp]
theorem coe_fiberwiseStrictMonoHomeomorph_apply (hQ : IsCompact Q) (hab : a ≤ b)
    (hF : ContinuousOn F (Icc a b ×ˢ Q)) (hFa : ∀ p ∈ Q, F (a, p) = c)
    (hmono : ∀ p ∈ Q, StrictMonoOn (fun τ ↦ F (τ, p)) (Icc a b)) (x : Icc a b ×ˢ Q) :
    (fiberwiseStrictMonoHomeomorph hQ hab hF hFa hmono x : β × X) = (F x, (x : α × X).2) := by
  rw [fiberwiseStrictMonoHomeomorph, Homeomorph.trans_apply, Homeomorph.setCongr_apply,
    IsCompact.imageHomeomorph_apply]

end SymplecticGeometry

end
