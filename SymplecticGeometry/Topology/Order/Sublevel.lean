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
public import TauCeti.Topology.Order.Sublevel
import Mathlib.Tactic.Linarith
import SymplecticGeometry.Topology.ContinuousMap.Basic
/-!
# Sublevel sets of continuous functions

Let `𝕜` be a linearly ordered field with the order topology, such as `ℝ`, let `f : X → 𝕜` be
continuous, and let the band `f⁻¹[a, b]`, `a < b`, be compact. A neighbourhood of the sublevel
`{f ≤ a}` then contains a larger sublevel `{f ≤ a + ε}` for some `ε > 0`, which may be taken with
`ε ≤ b - a` (`exists_pos_sublevel_subset_of_isCompact_preimage_Icc`). Nothing is assumed of `X`
or of the sublevels themselves, which need not be compact; this is what distinguishes it from Tau
Ceti's `TauCeti.exists_pos_sublevel_subset_of_isCompact_of_mem_nhdsSet`, whose argument through
`IsCompact.exists_forall_le'` it follows.

If a continuous `f` is at least `c` on the frontier of a set `W`, then `f = c` on the frontier of
`W ∩ {f < c}` (`frontier_inter_setOfPred_lt_subset`). If a function `ρ` to a preorder is at least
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

If, near a point `y`, a set `V` is cut out by finitely many inequalities `g i ≤ c` between
functions continuous at `y`, and every `g i y < c`, then `y` is an interior point of `V`
(`mem_interior_of_inter_eq_setOf_forall_le`). If, on an open set `U`, a set `V` is the sublevel
`{g ≤ c}` of a function continuous on `U` with no local maximum on the level `{g = c}`, then on
`U` the interior of `V` is `{g < c}` and, for `V` closed, its frontier is `{g = c}`
(`inter_interior_eq_of_inter_eq_preimage_Iic`, `inter_frontier_eq_of_inter_eq_preimage_Iic`).
These are local forms of Tau Ceti's `TauCeti.interior_setOfPred_le_eq_iff` and
`TauCeti.frontier_setOfPred_le_eq_iff`.

The open sublevel `{f < c}` of a continuous `f`, as an element of `TopologicalSpace.Opens`, is
`Continuous.sublevelOpens`; it is monotone in `c` (`Continuous.sublevelOpens_mono`), and a
neighbourhood of each point and each set where `f < c` (`Continuous.sublevelOpens_mem_nhds`,
`Continuous.sublevelOpens_mem_nhdsSet`).

For a continuous `g : M → α` to a linear order with the order-closed topology, such as `ℝ`,
`Continuous.sublevelBoundary` is the set of points of `{g ≤ c}` outside the image of `{g < c}`,
that is, those with `g x = c` (`Continuous.mem_sublevelBoundary_iff_eq`); they lie in `{g ≥ c}`
(`Continuous.mem_preimage_Ici_of_mem_sublevelBoundary`). The inclusion of `{g < c}` into
`{g ≤ c}` is an open embedding (`Continuous.isOpenEmbedding_inclusion_preimage_Iio`), and
`{g ≤ c}` is compact when `M` is (`Continuous.compactSpace_setOfPred_le`).

On ambient spaces, Tau Ceti's inclusion of sublevel pairs `TauCeti.sublevelPairInclusion`, after
a map of pairs `φ`, does not move points of `X`
(`TauCeti.coe_comp_sublevelPairInclusion_fst_apply`).
`simp` proves this through `ContinuousMap.inclusion_apply`; the lemma is kept for rewriting.
On subspaces, that inclusion is Tau Ceti's inclusion of sublevels `TauCeti.sublevelInclusion`
(`TauCeti.sublevelPairInclusion_snd`).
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
theorem frontier_inter_setOfPred_lt_subset {X α : Type*} [TopologicalSpace X] [LinearOrder α]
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

/-- If, in a neighbourhood `U` of `y`, the set `V` is cut out by finitely many inequalities
`g i ≤ c` between functions continuous at `y`, and `g i y < c` for every `i`, then `y` is an
interior point of `V`. -/
theorem mem_interior_of_inter_eq_setOf_forall_le {X α ι : Type*} [TopologicalSpace X]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] [Finite ι] {U V : Set X}
    {g : ι → X → α} {c : α} (hUV : U ∩ V = U ∩ {y | ∀ i, g i y ≤ c}) {y : X} (hU : U ∈ 𝓝 y)
    (hg : ∀ i, ContinuousAt (g i) y) (hy : ∀ i, g i y < c) : y ∈ interior V := by
  rw [mem_interior_iff_mem_nhds]
  have hlt : ∀ᶠ z in 𝓝 y, ∀ i, g i z < c :=
    Filter.eventually_all.2 fun i ↦ (hg i).eventually (isOpen_Iio.mem_nhds (hy i))
  filter_upwards [hU, hlt] with z hzU hz
  have : z ∈ U ∩ V := hUV ▸ ⟨hzU, fun i ↦ (hz i).le⟩
  exact this.2

/-- If, on an open set `U`, the set `V` is the sublevel `{g ≤ c}` of a function `g` continuous on
`U` with no local maximum on the level `{g = c}` in `U`, then on `U` the interior of `V` is the
strict sublevel `{g < c}`. -/
theorem inter_interior_eq_of_inter_eq_preimage_Iic {X α : Type*} [TopologicalSpace X]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] {U V : Set X} {g : X → α}
    {c : α} (hU : IsOpen U) (hg : ContinuousOn g U)
    (hmax : ∀ y ∈ U, g y = c → ¬ IsLocalMax g y) (hUV : U ∩ V = U ∩ g ⁻¹' Iic c) :
    U ∩ interior V = U ∩ g ⁻¹' Iio c := by
  have key : ∀ z ∈ U, z ∈ V ↔ g z ≤ c := fun z hz ↦ by
    simpa [hz] using congrArg (z ∈ ·) hUV
  ext y
  refine ⟨fun ⟨hyU, hyV⟩ ↦ ⟨hyU, ?_⟩, fun ⟨hyU, hy⟩ ↦ ⟨hyU, ?_⟩⟩
  · have hle : g y ≤ c := (key y hyU).1 (interior_subset hyV)
    refine lt_of_le_of_ne hle fun hc ↦ hmax y hyU hc ?_
    filter_upwards [mem_interior_iff_mem_nhds.1 hyV, hU.mem_nhds hyU] with z hzV hzU
    rw [hc]
    exact (key z hzU).1 hzV
  · exact mem_interior_of_inter_eq_setOf_forall_le (ι := Unit) (g := fun _ ↦ g)
      (by simpa [Set.ext_iff] using hUV) (hU.mem_nhds hyU)
      (fun _ ↦ hg.continuousAt (hU.mem_nhds hyU)) fun _ ↦ hy

/-- If, on an open set `U`, a closed set `V` is the sublevel `{g ≤ c}` of a function `g`
continuous on `U` with no local maximum on the level `{g = c}` in `U`, then on `U` the frontier
of `V` is the level `{g = c}`. -/
theorem inter_frontier_eq_of_inter_eq_preimage_Iic {X α : Type*} [TopologicalSpace X]
    [LinearOrder α] [TopologicalSpace α] [OrderClosedTopology α] {U V : Set X} {g : X → α}
    {c : α} (hV : IsClosed V) (hU : IsOpen U) (hg : ContinuousOn g U)
    (hmax : ∀ y ∈ U, g y = c → ¬ IsLocalMax g y) (hUV : U ∩ V = U ∩ g ⁻¹' Iic c) :
    U ∩ frontier V = U ∩ g ⁻¹' {c} := by
  have hint := inter_interior_eq_of_inter_eq_preimage_Iic hU hg hmax hUV
  rw [hV.frontier_eq]
  ext y
  have h₁ := congrArg (y ∈ ·) hUV
  have h₂ := congrArg (y ∈ ·) hint
  simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Iio, eq_iff_iff] at h₁ h₂
  simp only [mem_inter_iff, Set.mem_sdiff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨hyU, hyV, hyi⟩
    exact ⟨hyU, le_antisymm ((h₁.1 ⟨hyU, hyV⟩).2) (not_lt.1 fun h ↦ hyi (h₂.2 ⟨hyU, h⟩).2)⟩
  · rintro ⟨hyU, hy⟩
    exact ⟨hyU, (h₁.2 ⟨hyU, hy.le⟩).2, fun hyi ↦ (h₂.1 ⟨hyU, hyi⟩).2.ne hy⟩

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

/-- The open sublevel `{f < c}` is a neighbourhood of each point where `f < c`. -/
theorem Continuous.sublevelOpens_mem_nhds {X α : Type*} [TopologicalSpace X] [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] {f : X → α} (hf : Continuous f) {c : α}
    {x : X} (hx : f x < c) : (hf.sublevelOpens c : Set X) ∈ 𝓝 x :=
  (hf.sublevelOpens c).isOpen.mem_nhds (hf.mem_sublevelOpens.2 hx)

/-- The open sublevel `{f < c}` is a neighbourhood of each set on which `f < c`. -/
theorem Continuous.sublevelOpens_mem_nhdsSet {X α : Type*} [TopologicalSpace X] [LinearOrder α]
    [TopologicalSpace α] [OrderClosedTopology α] {f : X → α} (hf : Continuous f) {c : α}
    {s : Set X} (hs : ∀ x ∈ s, f x < c) : (hf.sublevelOpens c : Set X) ∈ 𝓝ˢ s :=
  (hf.sublevelOpens c).isOpen.mem_nhdsSet.2 fun x hx ↦ hf.mem_sublevelOpens.2 (hs x hx)

namespace Continuous

variable {M α : Type*} [TopologicalSpace M] [LinearOrder α] [TopologicalSpace α]
  [OrderClosedTopology α] {g : M → α}

/-- For a continuous `g : M → α`, the set of points of the sublevel set `{g ≤ c}` outside the
image of the open sublevel `{g < c}`; these are the points with `g x = c`
(`Continuous.mem_sublevelBoundary_iff_eq`). For `α = ℝ`, when `c` is a regular value of a smooth
`g`, this is the boundary of `{g ≤ c}`. For other `g` it need not be the frontier of `{g ≤ c}`:
for `g` constant at `c` it is all of `M`. -/
noncomputable abbrev sublevelBoundary (hg : Continuous g) (c : α) : Set {x | g x ≤ c} :=
  (range (inclusion (s := (hg.sublevelOpens c : Set M)) (t := {x | g x ≤ c})
    fun _ hx ↦ (hg.mem_sublevelOpens.1 hx).le))ᶜ

/-- A point `x` of `{g ≤ c}` lies on the boundary `hg.sublevelBoundary c` if and only if
`c ≤ g x`. -/
theorem mem_sublevelBoundary_iff (hg : Continuous g) {c : α} {x : {x | g x ≤ c}} :
    x ∈ hg.sublevelBoundary c ↔ c ≤ g x := by
  simp [Subtype.ext_iff]

/-- A point `x` of `{g ≤ c}` lies in `hg.sublevelBoundary c` if and only if `g x = c`. -/
theorem mem_sublevelBoundary_iff_eq (hg : Continuous g) {c : α} {x : {x | g x ≤ c}} :
    x ∈ hg.sublevelBoundary c ↔ g x = c :=
  hg.mem_sublevelBoundary_iff.trans ⟨x.property.out.antisymm, ge_of_eq⟩

/-- The inclusion of the open set `{g < c}` into `{g ≤ c}` is an open embedding. -/
theorem isOpenEmbedding_inclusion_preimage_Iio (hg : Continuous g) (c : α) :
    IsOpenEmbedding (inclusion (s := (hg.sublevelOpens c : Set M)) (t := {x | g x ≤ c})
      fun _ hx ↦ (hg.mem_sublevelOpens.1 hx).le) :=
  IsOpenEmbedding.inclusion _ ((hg.sublevelOpens c).isOpen.preimage continuous_subtypeVal)

/-- On a compact space, the sublevel set `{g ≤ c}` of a continuous `g` is compact. -/
theorem compactSpace_setOfPred_le [CompactSpace M] (hg : Continuous g) (c : α) :
    CompactSpace {x | g x ≤ c} :=
  isCompact_iff_compactSpace.1 (isClosed_le hg continuous_const).isCompact

/-- A point of `hg.sublevelBoundary c` lies in `{g ≥ c}`. -/
theorem mem_preimage_Ici_of_mem_sublevelBoundary (hg : Continuous g) {c : α}
    {x : {x | g x ≤ c}} (hx : x ∈ hg.sublevelBoundary c) : (x : M) ∈ g ⁻¹' Ici c :=
  mem_preimage.2 (mem_Ici.2 (hg.mem_sublevelBoundary_iff.1 hx))

end Continuous

namespace TauCeti

open CategoryTheory

variable {X : Type*} [TopologicalSpace X] {β : Type*} [Preorder β] (f : X → β) {a b a' b' : β}
  (hab : a ≤ b) (ha'b' : a' ≤ b') (haa' : a ≤ a') (hbb' : b ≤ b')

/-- On ambient spaces, a map of pairs `φ` into `({f ≤ b}, {f ≤ a})` followed by the inclusion into
`({f ≤ b'}, {f ≤ a'})` sends each point to the point of `X` that `φ` sends it to. -/
theorem coe_comp_sublevelPairInclusion_fst_apply {P : TopPair} (φ : P ⟶ sublevelPair f hab)
    (x : P.fst) :
    (TopPair.Hom.fst (φ ≫ sublevelPairInclusion f hab ha'b' haa' hbb') x).val =
      (TopPair.Hom.fst φ x).val := by
  simp

/-- On subspaces, the inclusion of sublevel pairs `({f ≤ b}, {f ≤ a}) ⟶ ({f ≤ b'}, {f ≤ a'})` is
the inclusion of the sublevel `{f ≤ a}` into the sublevel `{f ≤ a'}`. -/
@[simp]
theorem sublevelPairInclusion_snd :
    TopPair.Hom.snd (sublevelPairInclusion f hab ha'b' haa' hbb') =
      TopCat.ofHom (sublevelInclusion f a a' haa') := by
  rw [sublevelPairInclusion_eq_ofInclusionMap]
  ext y
  refine Subtype.ext ((TopPair.ofInclusionMap_snd_apply _ _ y).trans ?_)
  rw [TopCat.ofHom_apply, coe_sublevelInclusion_apply]
  simp

end TauCeti

end
