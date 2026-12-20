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

* `SectionThickeningIndex.contMDiffAt_trivialization_thickenedSection`: in any trivialization `e`
  of the atlas of `V` whose base set contains `b`, the fibre coordinate of `s_I` is `Cⁿ` at
  `(b, v)` when `s` is `Cⁿ` at `b` and `b ∈ U_α` for every `α ∈ I`.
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

/-! ### The thickened section in a trivialization -/

/-- If `s` is `Cⁿ` at `b`, for some `n ≤ ∞`, and `b ∈ U_α` for every `α ∈ I`, then in every
trivialization `e` of the atlas of the `Cⁿ` vector bundle `V` whose base set contains `b`, the fibre
coordinate of the thickened section is `Cⁿ` at every point `(b, v)`. -/
theorem contMDiffAt_trivialization_thickenedSection {n : WithTop ℕ∞} (hn : n ≤ ∞)
    [ContMDiffVectorBundle n F V IB] (e : Trivialization F (π F V)) [MemTrivializationAtlas e]
    {p : B × ((α : I) → Obstruction α.val)} (he : p.1 ∈ e.baseSet)
    (hb : ∀ α : I, p.1 ∈ α.val.domain)
    (hs : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) n (fun b' ↦ TotalSpace.mk' F b' (s b')) p.1) :
    ContMDiffAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) 𝓘(ℝ, F) n
      (fun q ↦ (e ⟨q.1, thickenedSection s I q⟩).2) p := by
  have h : ContMDiffAt (IB.prod 𝓘(ℝ, (α : I) → Obstruction α.val)) (IB.prod 𝓘(ℝ, F)) n
      (fun q : B × ((α : I) → Obstruction α.val) ↦ TotalSpace.mk' F q.1 (thickenedSection s I q))
      p :=
    contMDiffAt_totalSpace_iff.2
      ⟨contMDiffAt_fst, contMDiffAt_trivializationAt_thickenedSection hn hb hs⟩
  exact ((e.contMDiffAt_iff (e.mem_source.2 he)).1 h).2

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

/-- Over the base set of the trivialization, `f_I` vanishes at `(y, v)` exactly when the thickened
section vanishes at `(φ⁻¹ y, v)`. -/
theorem thickenedSectionInChart_eq_zero_iff {b₀ : B} {q : EB × ((α : I) → Obstruction α.val)}
    (he : (extChartAt IB b₀).symm q.1 ∈ (trivializationAt F V b₀).baseSet) :
    thickenedSectionInChart s I b₀ q = 0 ↔
      thickenedSection s I ((extChartAt IB b₀).symm q.1, q.2) = 0 := by
  rw [thickenedSectionInChart_apply,
    ← (trivializationAt F V b₀).linearEquivAt_apply (R := ℝ) _ he, map_eq_zero_iff _
      ((trivializationAt F V b₀).linearEquivAt ℝ _ he).injective]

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
  have heq : thickenedSectionInChart s I b₀ =
      (fun p ↦ (trivializationAt F V b₀ ⟨p.1, thickenedSection s I p⟩).2) ∘
        fun q : EB × ((α : I) → Obstruction α.val) ↦ ((extChartAt IB b₀).symm q.1, q.2) :=
    funext (thickenedSectionInChart_apply b₀)
  rw [heq, ← contMDiffWithinAt_iff_contDiffWithinAt]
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

end SectionThickeningIndex

end SymplecticGeometry

end
