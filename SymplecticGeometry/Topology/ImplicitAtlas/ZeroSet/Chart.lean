/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.ZeroSet.RegLocus

/-!
# The thickened section in a chart and a trivialization

Let `B` be a manifold over a model `IB : ModelWithCorners ℝ EB HB`, `V → B` a vector bundle with
model fibre `F`, `s` a section of `V` and `I` a finite set of indices of the atlas of `s`. Fix a
point `b₀` of `B`, the extended chart `φ = extChartAt IB b₀` and the trivialization
`e = trivializationAt F V b₀`. This file reads the thickened section `s_I` and the thickening
`X_I` in these coordinates, so that the implicit function theorems on vector spaces apply to them.

## Main declarations

* `SectionThickeningIndex.thickenedSectionInChart s I b₀`: the map
  `f_I(y, v) = (e ⟨φ⁻¹ y, s_I (φ⁻¹ y, v)⟩).2` from `EB × ∏_(α ∈ I) ℝ^{n_α}` to `F`.
* `SectionThickeningIndex.contDiffWithinAt_thickenedSectionInChart`: `f_I` is `Cⁿ` within
  `range IB ×ˢ univ` at every point `(y, v)` with `y ∈ φ.target`, `φ⁻¹ y ∈ e.baseSet` and
  `φ⁻¹ y ∈ U_α` for every `α ∈ I`, where `s` is `Cⁿ` at `φ⁻¹ y`.
* `SectionThickeningIndex.thickeningInChart s I b₀`: the zero set of `f_I` over the points `y`
  of `φ.target` with `φ⁻¹ y ∈ e.baseSet ∩ ⋂_(α ∈ I) U_α`.
* `SectionThickeningIndex.thickeningChartSource s I b₀`: the open set of points of `X_I` over
  `φ.source ∩ e.baseSet` (`SectionThickeningIndex.isOpen_thickeningChartSource`).
* `SectionThickeningIndex.thickeningChart s I b₀`: the homeomorphism `(b, v) ↦ (φ b, v)` from
  `thickeningChartSource s I b₀` onto `thickeningInChart s I b₀`; its inverse, followed by the
  inclusion, is an open embedding into `X_I`
  (`SectionThickeningIndex.isOpenEmbedding_thickeningChart_symm`) whose range is
  `thickeningChartSource s I b₀`, so that a chart of `thickeningInChart s I b₀` lifts to one of
  `X_I` by `OpenPartialHomeomorph.liftOpenEmbedding`.
* `SectionThickeningIndex.surjective_sectionLinearization_iff_fderiv_thickenedSectionInChart`:
  at a point `x = (b, v)` of `X_I` over `φ.source ∩ e.baseSet` with `b` an interior point of `B`,
  where `s` is differentiable, the linearization of `s_I` is onto exactly when
  `fderiv ℝ f_I (φ b, v)` is onto `F`, for a model `IB` of any kind.
* `SectionThickeningIndex.mem_regLocus_iff_surjective_fderiv_thickenedSectionInChart`: for `B`
  modelled on the half-space, the same point is regular exactly when `fderiv ℝ f_I (φ b, v)` is
  onto `F`.

This is the reduction, in the proof of Pardon's Proposition 5.3.4, of the atlas of a section to
that of a map on an open subset of a vector space, which is Tau Ceti's
`TauCeti.ImplicitAtlas.ThickeningData`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Proposition 5.3.4.
-/

public section

open Set Function Topology Bundle
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace SectionThickeningIndex

variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : B → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [∀ b, TopologicalSpace (V b)] [FiberBundle F V] [VectorBundle ℝ F V] {s : (b : B) → V b}
  {I : Finset (SectionThickeningIndex IB F V)}

/-! ### The thickened section in a chart -/

variable (s I) in
/-- The **thickened section in a chart and a trivialization**: for the extended chart
`φ = extChartAt IB b₀` of `B` and the trivialization `e = trivializationAt F V b₀` of `V`, the map
`f_I(y, v) = (e ⟨φ⁻¹ y, s_I (φ⁻¹ y, v)⟩).2` from `EB × ∏_(α ∈ I) ℝ^{n_α}` to `F`. -/
noncomputable def thickenedSectionInChart (b₀ : B) (q : EB × ((α : I) → Obstruction α.val)) : F :=
  (trivializationAt F V b₀ ⟨(extChartAt IB b₀).symm q.1,
    thickenedSection s I ((extChartAt IB b₀).symm q.1, q.2)⟩).2

omit [VectorBundle ℝ F V] in
/-- The value of `f_I` at `(y, v)` is the fibre coordinate of `s_I (φ⁻¹ y, v)`. -/
theorem thickenedSectionInChart_apply (b₀ : B) (q : EB × ((α : I) → Obstruction α.val)) :
    thickenedSectionInChart s I b₀ q = (trivializationAt F V b₀ ⟨(extChartAt IB b₀).symm q.1,
      thickenedSection s I ((extChartAt IB b₀).symm q.1, q.2)⟩).2 :=
  (rfl)

omit [VectorBundle ℝ F V] in
/-- The map `f_I` is the fibre coordinate `p ↦ (e ⟨p.1, s_I p⟩).2` of the thickened section in
`e`, composed with `(y, v) ↦ (φ⁻¹ y, v)`. -/
theorem thickenedSectionInChart_eq_comp (b₀ : B) :
    thickenedSectionInChart s I b₀ =
      (fun p ↦ (trivializationAt F V b₀ ⟨p.1, thickenedSection s I p⟩).2) ∘
        fun q : EB × ((α : I) → Obstruction α.val) ↦ ((extChartAt IB b₀).symm q.1, q.2) :=
  funext (thickenedSectionInChart_apply b₀)

/-- Over the base set of the trivialization, `f_I` vanishes at `(y, v)` exactly when the thickened
section vanishes at `(φ⁻¹ y, v)`. -/
theorem thickenedSectionInChart_eq_zero_iff {b₀ : B} {q : EB × ((α : I) → Obstruction α.val)}
    (he : (extChartAt IB b₀).symm q.1 ∈ (trivializationAt F V b₀).baseSet) :
    thickenedSectionInChart s I b₀ q = 0 ↔
      thickenedSection s I ((extChartAt IB b₀).symm q.1, q.2) = 0 := by
  rw [thickenedSectionInChart_apply]
  exact (trivializationAt F V b₀).snd_apply_eq_zero_iff ℝ he

/-- **The thickened section in a chart is `Cⁿ`.** Let `B` be a `Cⁿ` manifold and `V` a `Cⁿ` vector
bundle, for some `n ≤ ∞`. At a point `(y, v)` with `y ∈ φ.target`, `φ⁻¹ y` in the base set of the
trivialization and in `U_α` for every `α ∈ I`, if `s` is `Cⁿ` at `φ⁻¹ y` then `f_I` is `Cⁿ` within
`range IB ×ˢ univ` at `(y, v)`. -/
theorem contDiffWithinAt_thickenedSectionInChart {n : WithTop ℕ∞} (hn : n ≤ ∞)
    [IsManifold IB n B] [ContMDiffVectorBundle n F V IB] {b₀ : B}
    {q : EB × ((α : I) → Obstruction α.val)} (hq : q.1 ∈ (extChartAt IB b₀).target)
    (he : (extChartAt IB b₀).symm q.1 ∈ (trivializationAt F V b₀).baseSet)
    (hb : ∀ α : I, (extChartAt IB b₀).symm q.1 ∈ α.val.domain)
    (hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n (fun b' ↦ TotalSpace.mk' F b' (s b'))
      ((extChartAt IB b₀).symm q.1)) :
    ContDiffWithinAt ℝ n (thickenedSectionInChart s I b₀) (range IB ×ˢ univ) q := by
  have hg := contMDiffAt_trivialization_thickenedSection (I := I) hn (trivializationAt F V b₀)
    (p := ((extChartAt IB b₀).symm q.1, q.2)) he hb hs
  have hφ : ContMDiffWithinAt 𝓘(ℝ, EB × ((α : I) → Obstruction α.val))
      (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) n
      (fun q : EB × ((α : I) → Obstruction α.val) ↦ ((extChartAt IB b₀).symm q.1, q.2))
      (range IB ×ˢ univ) q :=
    ((contMDiffWithinAt_extChartAt_symm_range b₀ hq).comp q
      ((ContinuousLinearMap.fst ℝ EB _).contMDiff q).contMDiffWithinAt
      fun _ hy ↦ (mem_prod.1 hy).1).prodMk
      ((ContinuousLinearMap.snd ℝ EB _).contMDiff q).contMDiffWithinAt
  rw [thickenedSectionInChart_eq_comp, ← contMDiffWithinAt_iff_contDiffWithinAt]
  exact hg.comp_contMDiffWithinAt q hφ

/-! ### The thickening in a chart -/

variable (s I) in
/-- The **thickening in a chart**: the points `(y, v)` of `EB × ∏_(α ∈ I) ℝ^{n_α}` with
`y ∈ φ.target`, `φ⁻¹ y` in the base set of `e = trivializationAt F V b₀` and in `U_α` for every
`α ∈ I`, at which `f_I` vanishes. -/
def thickeningInChart (b₀ : B) : Set (EB × ((α : I) → Obstruction α.val)) :=
  {q | q.1 ∈ (extChartAt IB b₀).target ∧
    (extChartAt IB b₀).symm q.1 ∈ (trivializationAt F V b₀).baseSet ∧
    (∀ α : I, (extChartAt IB b₀).symm q.1 ∈ α.val.domain) ∧ thickenedSectionInChart s I b₀ q = 0}

omit [VectorBundle ℝ F V] in
/-- A point `(y, v)` lies in the thickening in a chart when `y ∈ φ.target`, `φ⁻¹ y` lies in the
base set of the trivialization and in every `U_α`, and `f_I` vanishes at `(y, v)`. -/
@[simp]
theorem mem_thickeningInChart {b₀ : B} {q : EB × ((α : I) → Obstruction α.val)} :
    q ∈ thickeningInChart s I b₀ ↔ q.1 ∈ (extChartAt IB b₀).target ∧
      (extChartAt IB b₀).symm q.1 ∈ (trivializationAt F V b₀).baseSet ∧
      (∀ α : I, (extChartAt IB b₀).symm q.1 ∈ α.val.domain) ∧
      thickenedSectionInChart s I b₀ q = 0 :=
  Iff.rfl

variable (s I) in
/-- The points of the thickening `X_I` whose base point lies in the source of the extended chart
`extChartAt IB b₀` and in the base set of the trivialization `trivializationAt F V b₀`. -/
def thickeningChartSource (b₀ : B) : Set (thickening s I) :=
  {x | x.val.1 ∈ (extChartAt IB b₀).source ∧ x.val.1 ∈ (trivializationAt F V b₀).baseSet}

omit [VectorBundle ℝ F V] in
/-- A point of `X_I` lies in `thickeningChartSource s I b₀` when its base point lies in the source
of the chart and in the base set of the trivialization. -/
@[simp]
theorem mem_thickeningChartSource {b₀ : B} {x : thickening s I} :
    x ∈ thickeningChartSource s I b₀ ↔
      x.val.1 ∈ (extChartAt IB b₀).source ∧ x.val.1 ∈ (trivializationAt F V b₀).baseSet :=
  Iff.rfl

omit [VectorBundle ℝ F V] in
variable (s I) in
/-- The points of `X_I` over `φ.source ∩ e.baseSet` form an open subset of `X_I`. -/
theorem isOpen_thickeningChartSource (b₀ : B) : IsOpen (thickeningChartSource s I b₀) :=
  (((isOpen_extChartAt_source (I := IB) b₀).inter (trivializationAt F V b₀).open_baseSet).preimage
    (continuous_fst.comp continuous_subtypeVal :
      Continuous fun x : thickening s I ↦ x.val.1) :)

/-- The map `(b, v) ↦ (φ b, v)` takes the points of `X_I` over `φ.source ∩ e.baseSet` into the
thickening in a chart. -/
theorem mapsTo_thickeningChartSource (b₀ : B) :
    MapsTo (fun x : thickening s I ↦ (extChartAt IB b₀ x.val.1, x.val.2))
      (thickeningChartSource s I b₀) (thickeningInChart s I b₀) := by
  intro x hx
  rw [mem_thickeningChartSource] at hx
  have hφ := (extChartAt IB b₀).left_inv hx.1
  have hx' := mem_thickening.1 x.property
  have hbe : (extChartAt IB b₀).symm (extChartAt IB b₀ x.val.1) ∈
      (trivializationAt F V b₀).baseSet := by rw [hφ]; exact hx.2
  refine mem_thickeningInChart.2
    ⟨(extChartAt IB b₀).map_source hx.1, hbe, fun α ↦ by rw [hφ]; exact hx'.1 α, ?_⟩
  rw [thickenedSectionInChart_eq_zero_iff hbe]
  dsimp only
  rw [hφ]
  exact hx'.2

/-- For a point `(y, v)` of the thickening in a chart, `(φ⁻¹ y, v)` is a point of `X_I`. -/
theorem mk_extChartAt_symm_mem_thickening {b₀ : B} {q : EB × ((α : I) → Obstruction α.val)}
    (hq : q ∈ thickeningInChart s I b₀) :
    ((extChartAt IB b₀).symm q.1, q.2) ∈ thickening s I := by
  obtain ⟨-, he, hb, h0⟩ := mem_thickeningInChart.1 hq
  exact mem_thickening.2 ⟨hb, (thickenedSectionInChart_eq_zero_iff he).1 h0⟩

variable (s I) in
/-- **The thickening in a chart and a trivialization.** The homeomorphism `(b, v) ↦ (φ b, v)`
from the points of `X_I` over `φ.source ∩ e.baseSet` onto the thickening in a chart, the zero set
of `f_I` over the points `y ∈ φ.target` with `φ⁻¹ y ∈ e.baseSet ∩ ⋂_(α ∈ I) U_α`. -/
noncomputable def thickeningChart (b₀ : B) :
    thickeningChartSource s I b₀ ≃ₜ thickeningInChart s I b₀ where
  toFun x := ⟨(extChartAt IB b₀ x.val.val.1, x.val.val.2),
    mapsTo_thickeningChartSource b₀ x.property⟩
  invFun q := ⟨⟨((extChartAt IB b₀).symm q.val.1, q.val.2),
      mk_extChartAt_symm_mem_thickening q.property⟩,
    mem_thickeningChartSource.2
      ⟨(extChartAt IB b₀).map_target (mem_thickeningInChart.1 q.property).1,
        (mem_thickeningInChart.1 q.property).2.1⟩⟩
  left_inv x := by
    ext
    · exact (extChartAt IB b₀).left_inv (mem_thickeningChartSource.1 x.property).1
    · rfl
  right_inv q := by
    ext
    · exact (extChartAt IB b₀).right_inv (mem_thickeningInChart.1 q.property).1
    · rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (continuousOn_extChartAt b₀).comp_continuous
        (continuous_fst.comp (continuous_subtypeVal.comp continuous_subtypeVal))
        fun x ↦ (mem_thickeningChartSource.1 x.property).1
    · fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
    · exact (continuousOn_extChartAt_symm b₀).comp_continuous
        (continuous_fst.comp continuous_subtypeVal)
        fun q ↦ (mem_thickeningInChart.1 q.property).1
    · fun_prop

@[simp]
theorem coe_thickeningChart_apply (b₀ : B) (x : thickeningChartSource s I b₀) :
    (thickeningChart s I b₀ x : EB × ((α : I) → Obstruction α.val)) =
      (extChartAt IB b₀ x.val.val.1, x.val.val.2) :=
  (rfl)

@[simp]
theorem coe_coe_thickeningChart_symm_apply (b₀ : B) (q : thickeningInChart s I b₀) :
    ((thickeningChart s I b₀).symm q : B × ((α : I) → Obstruction α.val)) =
      ((extChartAt IB b₀).symm q.val.1, q.val.2) :=
  (rfl)

variable (s I) in
/-- The inverse of `thickeningChart`, followed by the inclusion into `X_I`, is an open
embedding. -/
theorem isOpenEmbedding_thickeningChart_symm (b₀ : B) :
    IsOpenEmbedding (fun q : thickeningInChart s I b₀ ↦
      ((thickeningChart s I b₀).symm q : thickening s I)) :=
  (isOpen_thickeningChartSource s I b₀).isOpenEmbedding_subtypeVal.comp
    (thickeningChart s I b₀).symm.isOpenEmbedding

variable (s I) in
/-- The range of the open embedding `isOpenEmbedding_thickeningChart_symm` is the set of points of
`X_I` over `φ.source ∩ e.baseSet`. -/
theorem range_thickeningChart_symm (b₀ : B) :
    range (fun q : thickeningInChart s I b₀ ↦
      ((thickeningChart s I b₀).symm q : thickening s I)) = thickeningChartSource s I b₀ := by
  rw [range_comp' Subtype.val, (thickeningChart s I b₀).symm.surjective.range_eq, image_univ,
    Subtype.range_coe]

/-! ### Regularity at interior points in a chart -/

/-- **Transversality in a chart at an interior point.** Let `B` be a `C¹` manifold and `V` a `C¹`
vector bundle, and let `x = (b, v)` be a point of `X_I` with `b` an interior point of `B` in the
source of `φ = extChartAt IB b₀` and in the base set of `e = trivializationAt F V b₀`, at which `s`
is differentiable. Then the linearization of `s_I` at `x` is onto `V b` exactly when the derivative
of `f_I` at `(φ b, v)` is onto `F`. -/
theorem surjective_sectionLinearization_iff_fderiv_thickenedSectionInChart
    [IsManifold IB 1 B] [ContMDiffVectorBundle 1 F V IB] {b₀ : B} (x : thickening s I)
    (hφ : x.val.1 ∈ (extChartAt IB b₀).source)
    (he : x.val.1 ∈ (trivializationAt F V b₀).baseSet) (hint : IB.IsInteriorPoint x.val.1)
    (hs : MDifferentiableAt IB (IB.prod 𝓘(ℝ, F)) (fun b' ↦ TotalSpace.mk' F b' (s b'))
      x.val.1) :
    Surjective (TauCeti.sectionLinearization (F := F)
      (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) Prod.fst (thickenedSection s I) x.val) ↔
      Surjective (fderiv ℝ (thickenedSectionInChart s I b₀)
        (extChartAt IB b₀ x.val.1, x.val.2)) := by
  obtain ⟨⟨b, v⟩, hx⟩ := x
  obtain ⟨hb, hx0⟩ := mem_thickening.1 hx
  dsimp only at hφ he hint hs hb ⊢
  have hg := mdifferentiableAt_trivialization_thickenedSection (I := I)
    (trivializationAt F V b₀) (p := (b, v)) he hb hs
  rw [TauCeti.surjective_sectionLinearization_iff continuousAt_fst he hg hx0]
  -- Since `b` is an interior point, the range of `IB` is a neighbourhood of `φ b` (in the chart
  -- at `b₀`, not the one at `b`), so the inverse chart has invertible derivative at `φ b`.
  -- Mathlib defines `extChartAt IB b₀` as `(chartAt HB b₀).extend IB`, the form used below.
  have hrange : range IB ∈ 𝓝 (extChartAt IB b₀ b) :=
    mem_interior_iff_mem_nhds.1 ((chartAt HB b₀).interior_extend_target_subset_interior_range
      ((IB.isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas HB b₀)
        (by simpa only [extChartAt_source] using hφ)).1 hint))
  have hψ' :
      (mfderiv 𝓘(ℝ, EB) IB (extChartAt IB b₀).symm (extChartAt IB b₀ b)).IsInvertible := by
    rw [← mfderivWithin_of_mem_nhds hrange]
    exact isInvertible_mfderivWithin_extChartAt_symm ((extChartAt IB b₀).map_source hφ)
  have hψ := mdifferentiableAt_of_isInvertible_mfderiv hψ'
  have hfst := (ContinuousLinearMap.fst ℝ EB ((α : I) → Obstruction α.val)).mdifferentiableAt
    (x := (extChartAt IB b₀ b, v))
  have hsnd := (ContinuousLinearMap.snd ℝ EB ((α : I) → Obstruction α.val)).mdifferentiableAt
    (x := (extChartAt IB b₀ b, v))
  have hψq := hψ.comp (extChartAt IB b₀ b, v) hfst
  have hP : MDifferentiableAt 𝓘(ℝ, EB × ((α : I) → Obstruction α.val))
      (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      (fun q : EB × ((α : I) → Obstruction α.val) ↦ ((extChartAt IB b₀).symm q.1, q.2))
      (extChartAt IB b₀ b, v) :=
    hψq.prodMk hsnd
  -- The chain rule for `f_I = g ∘ P`, with `g` the fibre coordinate of `s_I` in `e` and
  -- `P (y, v) = (φ⁻¹ y, v)`, whose derivative at `(φ b, v)` is onto.
  have key := mvfderiv_comp_of_eq hg hP (Prod.ext ((extChartAt IB b₀).left_inv hφ) rfl)
  rw [← thickenedSectionInChart_eq_comp, mvfderiv_eq_fderiv] at key
  have hPs : Surjective (mfderiv 𝓘(ℝ, EB × ((α : I) → Obstruction α.val))
      (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val))
      (fun q : EB × ((α : I) → Obstruction α.val) ↦ ((extChartAt IB b₀).symm q.1, q.2))
      (extChartAt IB b₀ b, v)) := by
    have hD := hψq.mfderiv_prod hsnd
    rw [mfderiv_comp_of_eq hψ hfst rfl, ContinuousLinearMap.mfderiv_eq,
      ContinuousLinearMap.mfderiv_eq] at hD
    simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_def] at hD
    rw [hD]
    intro w
    obtain ⟨u, hu⟩ := hψ'.surjective w.1
    exact ⟨(u, w.2), Prod.ext hu rfl⟩
  have hbv : (((extChartAt IB b₀).symm (extChartAt IB b₀ b), v) :
      B × ((α : I) → Obstruction α.val)) = (b, v) :=
    Prod.ext ((extChartAt IB b₀).left_inv hφ) rfl
  rw [← hbv]
  have h1 := congrArg DFunLike.coe key
  rw [ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe] at h1
  rw [← Surjective.of_comp_iff _ hPs, ← h1,
    Surjective.of_comp_iff _ (NormedSpace.fromTangentSpace _).surjective]

/-- **Regularity in a chart at an interior point.** Let `B` be a `C¹` manifold modelled on the
half-space `𝓡∂ (d + 1)` and `V` a `C¹` vector bundle, and let `x = (b, v)` be a point of `X_I` with
`b` an interior point of `B` in the source of `φ = extChartAt (𝓡∂ (d + 1)) b₀` and in the base set
of `e = trivializationAt F V b₀`, at which `s` is differentiable. Then `x` is a regular point of
`X_I` exactly when the derivative of `f_I` at `(φ b, v)` is onto `F`; the condition of
`regLocus` over the boundary of `B` does not apply, since `b` is not a boundary point. -/
theorem mem_regLocus_iff_surjective_fderiv_thickenedSectionInChart {d : ℕ}
    {B : Type*} [TopologicalSpace B] [ChartedSpace (EuclideanHalfSpace (d + 1)) B]
    [IsManifold (𝓡∂ (d + 1)) 1 B] {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] [∀ b, TopologicalSpace (V b)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V (𝓡∂ (d + 1))]
    {s : (b : B) → V b} {I : Finset (SectionThickeningIndex (𝓡∂ (d + 1)) F V)} {b₀ : B}
    (x : thickening s I) (hφ : x.val.1 ∈ (extChartAt (𝓡∂ (d + 1)) b₀).source)
    (he : x.val.1 ∈ (trivializationAt F V b₀).baseSet)
    (hint : (𝓡∂ (d + 1)).IsInteriorPoint x.val.1)
    (hs : MDifferentiableAt (𝓡∂ (d + 1)) ((𝓡∂ (d + 1)).prod 𝓘(ℝ, F))
      (fun b' ↦ TotalSpace.mk' F b' (s b')) x.val.1) :
    x ∈ regLocus s I ↔ Surjective (fderiv ℝ (thickenedSectionInChart s I b₀)
      (extChartAt (𝓡∂ (d + 1)) b₀ x.val.1, x.val.2)) := by
  rw [mem_regLocus, ← surjective_sectionLinearization_iff_fderiv_thickenedSectionInChart
    x hφ he hint hs]
  -- `h` says that `b` lies in `(𝓡∂ (d + 1)).boundary B`, which is the set of boundary points.
  exact and_iff_left fun h ↦
    ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint h).elim

end SectionThickeningIndex

end SymplecticGeometry

end
