/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Chart

/-!
# The thickening in a chart as an open part of the zero set in the model

Let `B` be a manifold over a model `IB : ModelWithCorners ℝ EB HB`, `V → B` a vector bundle with
model fibre `F`, `s` a section of `V` and `J` a finite set of indices of the atlas of `s`. In the
extended chart `φ` of `B` at `b₀` and the trivialization of `V` at `b₀`, this file shows that the
thickening in a chart is an open subset of the zero set of
`f_J = SectionThickeningIndex.thickenedSectionInChart s J b₀` in `range IB ×ˢ univ`, and lifts a
chart of that zero set to a chart of the thickening `X_J`. Inside an open subset `W` of
`range IB ×ˢ univ`, such as all of it for a boundaryless model, that zero set agrees with the whole
zero set of `f_J`; for the half-space `𝓡∂ (d + 1)` it is the zero set of `f_J` in the
half-space `{(y, v) | 0 ≤ y₀}` (`SectionThickeningIndex.zeroSetInChart_eq_halfSpace`, in
`SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Transversality`). The charts of the atlas of
`s` over the interior and over the boundary of `B` are built this way.

## Main declarations

* `SectionThickeningIndex.zeroSetInChart`: the zero set of `f_J` in `range IB ×ˢ univ`.
* `SectionThickeningIndex.zeroSetInChart_inter_eq_of_subset_range`: inside a subset `W` of
  `range IB ×ˢ univ`, it agrees with the whole zero set of `f_J`.
* `SectionThickeningIndex.thickeningInChart_subset_zeroSetInChart`: the thickening in a chart
  lies in it.
* `SectionThickeningIndex.isOpenEmbedding_inclusion_thickeningInChart`: it is an open subset of
  that zero set.
* `SectionThickeningIndex.liftZeroSetChart`: a chart of the zero set of `f_J` in `range IB ×ˢ univ`,
  restricted to the thickening in a chart and carried to `X_J` by
  `OpenPartialHomeomorph.liftOpenEmbedding` along the inverse of
  `SectionThickeningIndex.thickeningChart`; `SectionThickeningIndex.mem_liftZeroSetChart_source`
  puts a point in its source.
* `SectionThickeningIndex.snd_liftZeroSetChart_eq_kuranishiSdiff`: when the second component of
  the chart of the zero set is the projection `(y, v) ↦ v_(J \ I)`, that of its lift is the extra
  obstruction `s_(J \ I)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Proposition 5.3.4.
-/

public section

open Set Function Topology Bundle

namespace SymplecticGeometry

namespace SectionThickeningIndex

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] {s : (b : B) → V b}
  {J : Finset (SectionThickeningIndex IB F V)}

variable (s J) in
/-- The zero set of `f_J = SectionThickeningIndex.thickenedSectionInChart s J b₀` in
`range IB ×ˢ univ`: the points `(y, v)` of `EB × E_J` with `y` in the range of the model `IB` at
which `f_J` vanishes. -/
def zeroSetInChart (b₀ : B) : Set (EB × ((α : J) → Obstruction α.val)) :=
  {p | p.1 ∈ range IB ∧ thickenedSectionInChart s J b₀ p = 0}

/-- A point `(y, v)` lies in the zero set of `f_J` in `range IB ×ˢ univ` when `y ∈ range IB` and
`f_J (y, v) = 0`. -/
@[simp]
theorem mem_zeroSetInChart {b₀ : B} {p : EB × ((α : J) → Obstruction α.val)} :
    p ∈ zeroSetInChart s J b₀ ↔ p.1 ∈ range IB ∧ thickenedSectionInChart s J b₀ p = 0 :=
  Iff.rfl

variable (s J) in
/-- Inside a subset `W` of `range IB ×ˢ univ`, the zero set of `f_J` in `range IB ×ˢ univ` agrees
with the whole zero set of `f_J`. For a boundaryless model, `W` may be everything. -/
theorem zeroSetInChart_inter_eq_of_subset_range (b₀ : B)
    {W : Set (EB × ((α : J) → Obstruction α.val))} (hW : W ⊆ range IB ×ˢ univ) :
    zeroSetInChart s J b₀ ∩ W = {p | thickenedSectionInChart s J b₀ p = 0} ∩ W := by
  ext p
  simp only [mem_inter_iff, mem_zeroSetInChart, mem_ofPred_eq]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨(hW h.2).1, h.1⟩, h.2⟩⟩

/-- The thickening in a chart lies in the zero set of `f_J` in `range IB ×ˢ univ`, since the target
of an extended chart of `B` lies in the range of `IB`. -/
theorem thickeningInChart_subset_zeroSetInChart (b₀ : B) :
    thickeningInChart s J b₀ ⊆ zeroSetInChart s J b₀ := by
  intro p hp
  obtain ⟨hp1, -, -, hp0⟩ := mem_thickeningInChart.1 hp
  exact mem_zeroSetInChart.2 ⟨extChartAt_target_subset_range b₀ hp1, hp0⟩

/-- The thickening in a chart is an open subset of any set `Z` between it and the zero set of `f_J`
in `range IB ×ˢ univ`: on that zero set it is cut out by the open conditions `y ∈ φ.target` and
`φ⁻¹ y ∈ e.baseSet ∩ ⋂_(α ∈ J) U_α`. For `Z` the zero set itself, `hT` is
`SectionThickeningIndex.thickeningInChart_subset_zeroSetInChart`. -/
theorem isOpenEmbedding_inclusion_thickeningInChart {b₀ : B}
    {Z : Set (EB × ((α : J) → Obstruction α.val))} (hT : thickeningInChart s J b₀ ⊆ Z)
    (hZ : Z ⊆ zeroSetInChart s J b₀) :
    IsOpenEmbedding (inclusion hT) := by
  set W : Set B := (trivializationAt F V b₀).baseSet ∩ {b | ∀ α : J, b ∈ α.val.domain}
  have hW : IsOpen W := (trivializationAt F V b₀).open_baseSet.inter <| by
    convert isOpen_iInter_of_finite fun α : J ↦ α.val.isOpen_domain using 1
    ext
    simp
  have hO := (chartAt HB b₀).isOpen_inter_preimage_symm hW
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  rw [range_inclusion]
  convert hO.preimage (IB.continuous_symm.comp
    (continuous_fst.comp continuous_subtypeVal)) using 1
  ext ⟨p, hpZ⟩
  obtain ⟨hp, hpf⟩ := mem_zeroSetInChart.1 (hZ hpZ)
  simp only [mem_ofPred_eq, mem_thickeningInChart, mem_preimage, comp_apply, mem_inter_iff, W,
    extChartAt_target, extChartAt_coe_symm, hp, hpf, and_true]

variable [VectorBundle ℝ F V] {M : Type*} [TopologicalSpace M] [Nonempty M]

variable (s J) in
/-- The lift of a chart `e₀` of a set `Z` between the thickening in a chart and the zero set of
`f_J` in `range IB ×ˢ univ` to a chart of the thickening `X_J`: the restriction of `e₀` to the
thickening in a chart, composed with `thickeningChart`, that is, lifted along the inverse of
`thickeningChart`. Its source is the set of points of `X_J` over `φ.source ∩ e.baseSet` whose image
in the chart lies in the source of `e₀` (`SectionThickeningIndex.liftZeroSetChart_source`), and on
it the lift reads `e₀` through `thickeningChart`
(`SectionThickeningIndex.liftZeroSetChart_thickeningChart_symm`). The set `Z` may be the zero set
of `f_J` in `range IB ×ˢ univ` itself, on which the implicit function theorems give charts:
through its half-space form `SectionThickeningIndex.zeroSetInChart_eq_halfSpace`, or through its
agreement with the whole zero set of `f_J` inside an open subset of `range IB ×ˢ univ`
(`SectionThickeningIndex.zeroSetInChart_inter_eq_of_subset_range`). -/
noncomputable def liftZeroSetChart (b₀ : B) [Nonempty (thickeningInChart s J b₀)]
    {Z : Set (EB × ((α : J) → Obstruction α.val))} (hT : thickeningInChart s J b₀ ⊆ Z)
    (hZ : Z ⊆ zeroSetInChart s J b₀) (e₀ : OpenPartialHomeomorph Z M) :
    OpenPartialHomeomorph (thickening s J) M :=
  (((isOpenEmbedding_inclusion_thickeningInChart hT hZ).toOpenPartialHomeomorph _).trans
    e₀).liftOpenEmbedding (isOpenEmbedding_thickeningChart_symm s J b₀)

variable (b₀ : B) [Nonempty (thickeningInChart s J b₀)]
  {Z : Set (EB × ((α : J) → Obstruction α.val))} (hT : thickeningInChart s J b₀ ⊆ Z)
  (hZ : Z ⊆ zeroSetInChart s J b₀) (e₀ : OpenPartialHomeomorph Z M)

/-- The source of `liftZeroSetChart s J b₀ hT hZ e₀` is the image, under the inverse of
`thickeningChart`, of the points of the thickening in a chart that lie in the source of `e₀`. -/
theorem liftZeroSetChart_source :
    (liftZeroSetChart s J b₀ hT hZ e₀).source =
      (fun q ↦ ((thickeningChart s J b₀).symm q : thickening s J)) ''
        (inclusion hT ⁻¹' e₀.source) := by
  rw [liftZeroSetChart, OpenPartialHomeomorph.liftOpenEmbedding_source,
    OpenPartialHomeomorph.trans_source, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply, univ_inter]

/-- A point `x` of `X_J` over `φ.source ∩ e.baseSet` lies in the source of
`liftZeroSetChart s J b₀ hT hZ e₀` when its coordinates `(φ x.1, x.2)` lie in the source of
`e₀`. -/
theorem mem_liftZeroSetChart_source {x : thickening s J}
    (hx : x ∈ thickeningChartSource s J b₀)
    (he : (⟨(extChartAt IB b₀ x.val.1, x.val.2), hT (mapsTo_thickeningChartSource b₀ hx)⟩ : Z) ∈
      e₀.source) :
    x ∈ (liftZeroSetChart s J b₀ hT hZ e₀).source := by
  rw [liftZeroSetChart_source]
  refine ⟨thickeningChart s J b₀ ⟨x, hx⟩, ?_, ?_⟩
  · rw [mem_preimage]
    convert he using 1
    exact Subtype.ext ((coe_inclusion _ _).trans (coe_thickeningChart_apply b₀ _))
  · exact congrArg Subtype.val (Homeomorph.symm_apply_apply _ _)

/-- At the point of `X_J` with coordinates `q`, the lift `liftZeroSetChart s J b₀ hT hZ e₀` takes
the value of `e₀` at `q`. -/
@[simp]
theorem liftZeroSetChart_thickeningChart_symm (q : thickeningInChart s J b₀) :
    liftZeroSetChart s J b₀ hT hZ e₀ ((thickeningChart s J b₀).symm q : thickening s J) =
      e₀ (inclusion hT q) := by
  rw [liftZeroSetChart, OpenPartialHomeomorph.liftOpenEmbedding_apply,
    OpenPartialHomeomorph.coe_trans, IsOpenEmbedding.toOpenPartialHomeomorph_apply, comp_apply]

/-- Let `I` be a finite set of indices. If the second component of a chart `e₀` of `Z` with values
in `G × E_(J \ I)` is, on its source, the projection `(y, v) ↦ v_(J \ I)` (Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData.sdiffL`), then the second component of its lift
`liftZeroSetChart s J b₀ hT hZ e₀` is, on its source, the extra obstruction `s_(J \ I)`. -/
theorem snd_liftZeroSetChart_eq_kuranishiSdiff [DecidableEq (SectionThickeningIndex IB F V)]
    {I : Finset (SectionThickeningIndex IB F V)} {G : Type*} [TopologicalSpace G] [Nonempty G]
    (e₀ : OpenPartialHomeomorph Z (G × ((α : ↥(J \ I)) → Obstruction α.val)))
    (he₀ : ∀ q ∈ e₀.source, (e₀ q).2 =
      TauCeti.ImplicitAtlas.ThickeningData.sdiffL (V := EB) (E := fun α ↦ Obstruction α) I J q)
    {y : thickening s J} (hy : y ∈ (liftZeroSetChart s J b₀ hT hZ e₀).source) :
    (liftZeroSetChart s J b₀ hT hZ e₀ y).2 = TauCeti.kuranishiSdiff (kuranishi s) I J y := by
  rw [liftZeroSetChart_source] at hy
  obtain ⟨q, hq, rfl⟩ := hy
  rw [liftZeroSetChart_thickeningChart_symm, he₀ _ hq, coe_inclusion]
  funext α
  simp [TauCeti.kuranishiSdiff_apply, kuranishi_apply]

end SectionThickeningIndex

end SymplecticGeometry

end
