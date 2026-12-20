/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.Chart
public import SymplecticGeometry.Geometry.Manifold.Boundary.Model
import SymplecticGeometry.Geometry.Manifold.Boundary.Charts

/-!
# The thickening in a chart as an open part of a zero set in the half-space

Let `B` be a manifold modelled on the half-space `𝓡∂ (d + 1)`, `V → B` a vector bundle with
model fibre `F`, `s` a section of `V` and `J` a finite set of indices of the atlas of `s`. In the
extended chart `φ` of `B` at `b₀` and the trivialization of `V` at `b₀`, this file shows that the
thickening in a chart is an open subset of the zero set of
`f_J = SectionThickeningIndex.thickenedSectionInChart s J b₀` in the half-space
`{(y, v) | 0 ≤ y₀}`, and lifts a chart of that zero set to a chart of the thickening `X_J`. The
charts of the atlas of `s` over the interior and over the boundary of `B` are both built this way.

## Main declarations

* `SectionThickeningIndex.zeroSetHalfSpaceInChart`: the zero set of `f_J` in the half-space.
* `SectionThickeningIndex.thickeningInChart_subset_zeroSet_halfSpace`: the thickening in a chart
  lies in it.
* `SectionThickeningIndex.isOpenEmbedding_inclusion_thickeningInChart`: it is an open subset of
  that zero set.
* `SectionThickeningIndex.liftHalfSpaceChart`: a chart of the zero set of `f_J` in the half-space,
  restricted to the thickening in a chart and carried to `X_J` by
  `OpenPartialHomeomorph.liftOpenEmbedding` along the inverse of
  `SectionThickeningIndex.thickeningChart`; `SectionThickeningIndex.mem_liftHalfSpaceChart_source`
  puts a point in its source.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Proposition 5.3.4.
-/

public section

open Set Function Topology Bundle
open scoped Manifold

namespace SymplecticGeometry

namespace SectionThickeningIndex

variable {d : ℕ} {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (d + 1)) B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] {s : (b : B) → V b}
  {J : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)}

variable (s J) in
/-- The zero set of `f_J = SectionThickeningIndex.thickenedSectionInChart s J b₀` in the
half-space `{(y, v) | 0 ≤ y₀}` of `ℝ^(d + 1) × E_J`. It is reducible, so that a chart of this
set in the unfolded form that `ContDiffOn.exists_openPartialHomeomorph_zeroSet_halfSpace` gives
can be passed to `SectionThickeningIndex.liftHalfSpaceChart` and its lemmas as it is, also
under `rw`. -/
abbrev zeroSetHalfSpaceInChart (b₀ : B) :
    Set (EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val)) :=
  {p | 0 ≤ euclideanHalfSpaceProdFunctional d _ p ∧ thickenedSectionInChart s J b₀ p = 0}

/-- A point `(y, v)` lies in the zero set of `f_J` in the half-space when `0 ≤ y₀` and
`f_J (y, v) = 0`. -/
theorem mem_zeroSetHalfSpaceInChart {b₀ : B}
    {p : EuclideanSpace ℝ (Fin (d + 1)) × ((α : J) → Obstruction α.val)} :
    p ∈ zeroSetHalfSpaceInChart s J b₀ ↔ 0 ≤ p.1 0 ∧ thickenedSectionInChart s J b₀ p = 0 := by
  rw [mem_ofPred_eq, euclideanHalfSpaceProdFunctional_apply]

/-- The thickening in a chart lies in the zero set of `f_J` in the half-space `{(y, v) | 0 ≤ y₀}`,
since the target of an extended chart of `B` lies in the range `{y | 0 ≤ y₀}` of `𝓡∂ (d + 1)`. -/
theorem thickeningInChart_subset_zeroSet_halfSpace (b₀ : B) :
    thickeningInChart s J b₀ ⊆ zeroSetHalfSpaceInChart s J b₀ := by
  intro p hp
  obtain ⟨hp1, -, -, hp0⟩ := mem_thickeningInChart.1 hp
  exact mem_zeroSetHalfSpaceInChart.2
    ⟨by simpa using TauCeti.extChartAt_target_subset_halfSpace b₀ hp1, hp0⟩

variable (s J) in
/-- The thickening in a chart is an open subset of the zero set of `f_J` in the half-space
`{(y, v) | 0 ≤ y₀}`: on that zero set it is cut out by the open conditions `y ∈ φ.target` and
`φ⁻¹ y ∈ e.baseSet ∩ ⋂_(α ∈ J) U_α`. -/
theorem isOpenEmbedding_inclusion_thickeningInChart (b₀ : B) :
    IsOpenEmbedding
      (inclusion (thickeningInChart_subset_zeroSet_halfSpace (s := s) (J := J) b₀)) := by
  set W : Set B := (trivializationAt F V b₀).baseSet ∩ {b | ∀ α : J, b ∈ α.val.domain}
  have hW : IsOpen W := (trivializationAt F V b₀).open_baseSet.inter <| by
    convert isOpen_iInter_of_finite fun α : J ↦ α.val.isOpen_domain using 1
    ext
    simp
  have hO := (chartAt (EuclideanHalfSpace (d + 1)) b₀).isOpen_inter_preimage_symm hW
  refine ⟨IsEmbedding.inclusion _, ?_⟩
  rw [range_inclusion]
  convert hO.preimage ((𝓡∂ (d + 1)).continuous_symm.comp
    (continuous_fst.comp continuous_subtypeVal)) using 1
  ext ⟨p, hp0, hpf⟩
  have hp : p.1 ∈ range (𝓡∂ (d + 1)) := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simpa using hp0
  simp only [mem_ofPred_eq, mem_thickeningInChart, mem_preimage, comp_apply, mem_inter_iff, W,
    extChartAt_target, extChartAt_coe_symm, mem_preimage, hp, and_true]
  tauto

variable [VectorBundle ℝ F V] {M : Type*} [TopologicalSpace M] [Nonempty M]

variable (s J) in
/-- The lift of a chart `e₀` of the zero set of `f_J` in the half-space `{(y, v) | 0 ≤ y₀}` to a
chart of the thickening `X_J`: the restriction of `e₀` to the thickening in a chart, composed with
`thickeningChart`, that is, lifted along the inverse of `thickeningChart`. Its source is the set of
points of `X_J` over `φ.source ∩ e.baseSet` whose image in the chart lies in the source of `e₀`
(`SectionThickeningIndex.liftHalfSpaceChart_source`), and on it the lift reads `e₀` through
`thickeningChart` (`SectionThickeningIndex.liftHalfSpaceChart_thickeningChart_symm`). -/
noncomputable def liftHalfSpaceChart (b₀ : B) [Nonempty (thickeningInChart s J b₀)]
    (e₀ : OpenPartialHomeomorph (zeroSetHalfSpaceInChart s J b₀) M) :
    OpenPartialHomeomorph (thickening s J) M :=
  (((isOpenEmbedding_inclusion_thickeningInChart s J b₀).toOpenPartialHomeomorph _).trans
    e₀).liftOpenEmbedding (isOpenEmbedding_thickeningChart_symm s J b₀)

variable (b₀ : B) [Nonempty (thickeningInChart s J b₀)]
  (e₀ : OpenPartialHomeomorph (zeroSetHalfSpaceInChart s J b₀) M)

/-- The source of `liftHalfSpaceChart s J b₀ e₀` is the image, under the inverse of
`thickeningChart`, of the points of the thickening in a chart that lie in the source of `e₀`. -/
theorem liftHalfSpaceChart_source :
    (liftHalfSpaceChart s J b₀ e₀).source =
      (fun q ↦ ((thickeningChart s J b₀).symm q : thickening s J)) ''
        (inclusion (thickeningInChart_subset_zeroSet_halfSpace b₀) ⁻¹' e₀.source) := by
  rw [liftHalfSpaceChart, OpenPartialHomeomorph.liftOpenEmbedding_source,
    OpenPartialHomeomorph.trans_source, IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_apply, univ_inter]

/-- A point `x` of `X_J` over `φ.source ∩ e.baseSet` lies in the source of
`liftHalfSpaceChart s J b₀ e₀` when its coordinates `(φ x.1, x.2)` lie in the source of `e₀`. -/
theorem mem_liftHalfSpaceChart_source {x : thickening s J}
    (hx : x ∈ thickeningChartSource s J b₀)
    (he : (⟨(extChartAt (𝓡∂ (d + 1)) b₀ x.val.1, x.val.2),
      thickeningInChart_subset_zeroSet_halfSpace b₀ (mapsTo_thickeningChartSource b₀ hx)⟩ :
        zeroSetHalfSpaceInChart s J b₀) ∈ e₀.source) :
    x ∈ (liftHalfSpaceChart s J b₀ e₀).source := by
  rw [liftHalfSpaceChart_source]
  refine ⟨thickeningChart s J b₀ ⟨x, hx⟩, ?_, ?_⟩
  · rw [mem_preimage]
    convert he using 1
    exact Subtype.ext ((coe_inclusion _ _).trans (coe_thickeningChart_apply b₀ _))
  · exact congrArg Subtype.val (Homeomorph.symm_apply_apply _ _)

/-- At the point of `X_J` with coordinates `q`, the lift `liftHalfSpaceChart s J b₀ e₀` takes the
value of `e₀` at `q`. -/
@[simp]
theorem liftHalfSpaceChart_thickeningChart_symm (q : thickeningInChart s J b₀) :
    liftHalfSpaceChart s J b₀ e₀ ((thickeningChart s J b₀).symm q : thickening s J) =
      e₀ (inclusion (thickeningInChart_subset_zeroSet_halfSpace b₀) q) := by
  rw [liftHalfSpaceChart, OpenPartialHomeomorph.liftOpenEmbedding_apply,
    OpenPartialHomeomorph.coe_trans, IsOpenEmbedding.toOpenPartialHomeomorph_apply, comp_apply]

end SectionThickeningIndex

end SymplecticGeometry

end
