/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.Sets.Opens
import Mathlib.Tactic.Linarith
/-!
# Neighbourhoods of a sublevel above a compact band

Let `𝕜` be a linearly ordered field with the order topology, such as `ℝ`, let `f : X → 𝕜` be
continuous, and let the band `f⁻¹[a, b]`, `a < b`, be compact. A neighbourhood of the sublevel
`{f ≤ a}` then contains a larger sublevel `{f ≤ a + ε}` for some `ε > 0`, which may be taken with
`ε ≤ b - a` (`exists_pos_sublevel_subset_of_isCompact_preimage_Icc`). Nothing is assumed of `X`
or of the sublevels themselves, which need not be compact; this is what distinguishes it from Tau
Ceti's `TauCeti.exists_pos_sublevel_subset_of_isCompact_of_mem_nhdsSet`, whose argument through
`IsCompact.exists_forall_le'` it follows.

If a continuous `f` is at least `c` on the frontier of a set `W`, then `f = c` on the frontier of
`W ∩ {f < c}` (`frontier_inter_setOf_lt_subset`). If a function `ρ` to a preorder is at least
`c` on the frontier of a set `Ω`, then every point of `closure Ω` with `ρ ≤ b`, `b < c`, lies in
`Ω` (`closure_inter_preimage_Iic_subset`); this needs no continuity. Its argument is the core of
Tau Ceti's `TauCeti.exists_isCompact_inter_preimage_Ici_subset_subset`, without the proper metric
space and the boundedness that lemma assumes.

Let `f` be continuous on a locally compact regular space, with `{f ≤ c}` compact inside an open
set `D`. Then every compact `K ⊆ D` lies, together with `{f < c}`, in an open set with compact
closure inside `D` whose frontier lies in `{f ≥ c}`
(`exists_isOpen_preimage_Iio_union_subset`): the union of `{f < c}` with a neighbourhood of `K`
of compact closure in `D`, which Mathlib's `exists_open_between_and_isCompact_closure` gives.
When only `{f ≤ b}` is compact and `D` contains `{f ≤ a}`, `a < b`, the first result gives, on any
space, a level `c ∈ (a, b)` with `{f ≤ c}` compact and inside `D`
(`exists_mem_Ioo_preimage_Iic_subset`), at which the previous one applies.

If `g = f` on `{f ≤ a}` and `g` takes no value in `T ⊆ Iic a` where `f > a`, then
`g ⁻¹' T = f ⁻¹' T` (`preimage_eq_of_eqOn_preimage_Iic`); its order dual is
`preimage_eq_of_eqOn_preimage_Ici`. This is how a function changed only above a level keeps the
sublevels below it.

The open sublevel `{f < c}` of a continuous `f`, as an element of `TopologicalSpace.Opens`, is
`Continuous.sublevelOpens`; it is monotone in `c` (`Continuous.sublevelOpens_mono`).
-/

public section

open Set Topology

/-- If the band `f⁻¹[a, b]`, `a < b`, of a continuous function to a linearly ordered field is
compact, then every neighbourhood of the sublevel `{f ≤ a}` contains a sublevel `{f ≤ a + ε}` for
some `ε` with `0 < ε ≤ b - a`. -/
theorem exists_pos_sublevel_subset_of_isCompact_preimage_Icc {X : Type*} [TopologicalSpace X]
    {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜]
    [OrderTopology 𝕜] {f : X → 𝕜} {a b : 𝕜} {U : Set X} (hf : Continuous f)
    (hab : a < b) (hcompact : IsCompact (f ⁻¹' Icc a b)) (hU : U ∈ 𝓝ˢ {x | f x ≤ a}) :
    ∃ ε > 0, ε ≤ b - a ∧ {x | f x ≤ a + ε} ⊆ U := by
  have hsub : {x | f x ≤ a} ⊆ interior U := subset_interior_iff_mem_nhdsSet.2 hU
  -- On the compact part of the band outside `interior U`, `f` is bounded below by some `c > a`.
  obtain ⟨c, hac, hc⟩ := (hcompact.diff isOpen_interior).exists_forall_le' hf.continuousOn
    fun x hx ↦ lt_of_not_ge fun h ↦ hx.2 (hsub h)
  refine ⟨min (b - a) ((c - a) / 2), lt_min (by linarith) (by linarith),
    min_le_left _ _, fun x hx ↦ interior_subset ?_⟩
  have hx' : f x ≤ a + min (b - a) ((c - a) / 2) := hx
  by_contra hxU
  rcases le_or_gt (f x) a with hxa | hxa
  · exact hxU (hsub hxa)
  have := hc x ⟨⟨hxa.le, by linarith [min_le_left (b - a) ((c - a) / 2)]⟩, hxU⟩
  linarith [min_le_right (b - a) ((c - a) / 2)]

/-- If a continuous function `ρ` is at least `c` on the frontier of `W`, then it equals `c` on the
frontier of `W ∩ {ρ < c}`. -/
theorem frontier_inter_setOf_lt_subset {X α : Type*} [TopologicalSpace X] [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] {W : Set X} {ρ : X → α} {c : α}
    (hρ : Continuous ρ) (h : ∀ x ∈ frontier W, c ≤ ρ x) :
    frontier (W ∩ {x | ρ x < c}) ⊆ {x | ρ x = c} := by
  intro x hx
  obtain ⟨hx, hx'⟩ | ⟨-, hx'⟩ := frontier_inter_subset W {x | ρ x < c} hx
  · exact le_antisymm (closure_lt_subset_le hρ continuous_const hx') (h x hx)
  · exact frontier_lt_subset_eq hρ continuous_const hx'

/-- If `c ≤ ρ` on the frontier of `Ω` and `b < c`, then the points of `closure Ω` where `ρ ≤ b`
lie in `Ω`. -/
theorem closure_inter_preimage_Iic_subset {X α : Type*} [TopologicalSpace X] [Preorder α]
    {Ω : Set X} {ρ : X → α} {b c : α} (hbc : b < c) (hfr : ∀ x ∈ frontier Ω, c ≤ ρ x) :
    closure Ω ∩ ρ ⁻¹' Iic b ⊆ Ω := fun x ⟨hxc, hxρ⟩ ↦ by_contra fun hxΩ ↦
  (hbc.trans_le (hfr x ⟨hxc, fun hxi ↦ hxΩ (interior_subset hxi)⟩)).not_ge hxρ

/-- Let `f : X → α` be a continuous map from a locally compact regular space to a linear order
with the order-closed topology, with `{f ≤ c}` compact and contained in an open set `D`, and let
`K ⊆ D` be compact. Then there is an open `D'` with compact closure inside `D` that contains
`{f < c}` and `K`, and whose frontier lies in `{f ≥ c}`. -/
theorem exists_isOpen_preimage_Iio_union_subset {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [RegularSpace X] {α : Type*} [LinearOrder α] [TopologicalSpace α]
    [OrderClosedTopology α] {f : X → α} {c : α} {D K : Set X}
    (hf : Continuous f) (hc : IsCompact (f ⁻¹' Iic c)) (hD : IsOpen D) (hcD : f ⁻¹' Iic c ⊆ D)
    (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ D', IsOpen D' ∧ IsCompact (closure D') ∧ closure D' ⊆ D ∧ f ⁻¹' Iio c ∪ K ⊆ D' ∧
      frontier D' ⊆ f ⁻¹' Ici c := by
  obtain ⟨W, hW, hKW, hWD, hWc⟩ := exists_open_between_and_isCompact_closure hK hD hKD
  have hcl : closure (f ⁻¹' Iio c) ⊆ f ⁻¹' Iic c :=
    closure_minimal (preimage_mono Iio_subset_Iic_self) (isClosed_Iic.preimage hf)
  refine ⟨f ⁻¹' Iio c ∪ W, (isOpen_Iio.preimage hf).union hW, ?_, ?_,
    union_subset_union_right _ hKW, fun x hx ↦ ?_⟩
  · rw [closure_union]
    exact (hc.of_isClosed_subset isClosed_closure hcl).union hWc
  · rw [closure_union]
    exact union_subset (hcl.trans hcD) hWD
  · have hx' : x ∉ f ⁻¹' Iio c ∪ W :=
      (((isOpen_Iio.preimage hf).union hW).frontier_eq ▸ hx).2
    exact not_lt.1 fun h ↦ hx' (Or.inl h)

/-- Let `f : X → 𝕜` be a continuous map to a linearly ordered field with the order topology, with
`{f ≤ b}` compact, and let `D` be an open neighbourhood of `{f ≤ a}`, `a < b`. Then there is
`c ∈ (a, b)` with `{f ≤ c} ⊆ D` and `{f ≤ c}` compact. -/
theorem exists_mem_Ioo_preimage_Iic_subset {X : Type*} [TopologicalSpace X] {𝕜 : Type*} [Field 𝕜]
    [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {f : X → 𝕜}
    {a b : 𝕜} {D : Set X} (hf : Continuous f) (hab : a < b) (hb : IsCompact (f ⁻¹' Iic b))
    (hD : IsOpen D) (haD : f ⁻¹' Iic a ⊆ D) :
    ∃ c ∈ Ioo a b, f ⁻¹' Iic c ⊆ D ∧ IsCompact (f ⁻¹' Iic c) := by
  obtain ⟨ε, hε, hεb, hεD⟩ := exists_pos_sublevel_subset_of_isCompact_preimage_Icc hf hab
    (hb.of_isClosed_subset (isClosed_Icc.preimage hf) fun x hx ↦ hx.2) (hD.mem_nhdsSet.2 haD)
  have hc : a + ε / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  refine ⟨a + ε / 2, hc, fun x (hx : f x ≤ _) ↦ hεD (show f x ≤ a + ε by linarith),
    hb.of_isClosed_subset (isClosed_Iic.preimage hf) (preimage_mono (Iic_subset_Iic.2 hc.2.le))⟩

/-- Let `g` agree with `f` on the sublevel `{f ≤ a}`, and take no value in `T ⊆ Iic a` where
`f > a`. Then `g` and `f` have the same preimage of `T`. For instance, if `g > a` wherever
`f > a`, then `g` and `f` have the same sets `{· ≤ v}` and `{· < v}` for every `v ≤ a`. -/
theorem preimage_eq_of_eqOn_preimage_Iic {X α : Type*} [LinearOrder α] {f g : X → α} {a : α}
    {T : Set α} (hT : T ⊆ Iic a) (heq : EqOn g f (f ⁻¹' Iic a))
    (hlt : ∀ x, a < f x → g x ∉ T) : g ⁻¹' T = f ⁻¹' T := by
  ext x
  rcases le_or_gt (f x) a with h | h
  · rw [mem_preimage, mem_preimage, heq h]
  · exact iff_of_false (hlt x h) fun hx ↦ h.not_ge (hT hx)

/-- Let `g` agree with `f` on the superlevel `{f ≥ a}`, and take no value in `T ⊆ Ici a` where
`f < a`. Then `g` and `f` have the same preimage of `T`. This is the order dual of
`preimage_eq_of_eqOn_preimage_Iic`. -/
theorem preimage_eq_of_eqOn_preimage_Ici {X α : Type*} [LinearOrder α] {f g : X → α} {a : α}
    {T : Set α} (hT : T ⊆ Ici a) (heq : EqOn g f (f ⁻¹' Ici a))
    (hlt : ∀ x, f x < a → g x ∉ T) : g ⁻¹' T = f ⁻¹' T :=
  preimage_eq_of_eqOn_preimage_Iic (α := αᵒᵈ) (f := OrderDual.toDual ∘ f)
    (g := OrderDual.toDual ∘ g) (T := OrderDual.ofDual ⁻¹' T) hT heq hlt

/-- The open sublevel `{f < c}` of a continuous function `f` to a linear order with the
order-closed topology. -/
def Continuous.sublevelOpens {X α : Type*} [TopologicalSpace X] [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] {f : X → α} (hf : Continuous f) (c : α) :
    TopologicalSpace.Opens X :=
  ⟨f ⁻¹' Iio c, isOpen_Iio.preimage hf⟩

@[simp]
theorem Continuous.coe_sublevelOpens {X α : Type*} [TopologicalSpace X] [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] {f : X → α} (hf : Continuous f) (c : α) :
    (hf.sublevelOpens c : Set X) = f ⁻¹' Iio c :=
  (rfl)

@[simp]
theorem Continuous.mem_sublevelOpens {X α : Type*} [TopologicalSpace X] [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] {f : X → α} (hf : Continuous f) {c : α}
    {x : X} : x ∈ hf.sublevelOpens c ↔ f x < c :=
  Iff.rfl

/-- The open sublevel `{f < c}` grows with the level `c`. -/
theorem Continuous.sublevelOpens_mono {X α : Type*} [TopologicalSpace X] [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] {f : X → α} (hf : Continuous f) :
    Monotone hf.sublevelOpens :=
  fun _ _ hcd _ hx ↦ hf.mem_sublevelOpens.2 ((hf.mem_sublevelOpens.1 hx).trans_le hcd)

end
