/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.WeakSolution
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.SliceChart
import SymplecticGeometry.Geometry.Symplectic.StableMap.NormalizationLift
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition

/-!
# Regularity of the slices of the map read in a chart along a fibre transport

For a datum `α` of a finite set `A` of thickening data, a partial diffeomorphism `σ` from
`B × ℂ` to the smooth locus of the family of the chart of `α`, over the base, and a map `lift`
from a manifold `C` to that smooth locus, consider the map
`f (x, z) := x.chartRead α (σ.fiberTransport (x.presentation α).b (lift z))`
on the product of the presented maps over `A`, with their graph topology
(`Thickening/Presented.lean`), with `C`, and the fibre coordinate
`ψ z := (σ.symm (lift z)).2`. `Thickening/ChartRead.lean` proves that `f` is continuous
(`PresentedMap.continuousAt_chartRead_fiberTransport`); this file proves that its slices
`f (x, ·)` are differentiable, with derivatives continuous in `(x, z)`: the `C¹` regularity
along the chart in the proof of [Pardon2016], Theorem 9.2.10, which the library proves through
fibre charts in place of the route of [Pardon2016], Proposition B.11.5. All the declarations
below are in the namespace `SymplecticGeometry.StableMap`.

* `PresentedMap.chartRead_fiberTransport`: `f (x, z)` is the first coordinate of the graph
  coordinates `W_x (ψ z)` along `σ`, for every `x` and `z`;
* `PresentedMap.extChartAt_chartRead_fiberTransport`: so, read in the extended chart of `M` at
  `y₀`, it is the second component of the graph coordinates in charts of `x`
  (`PresentedMap.graphCoordInCharts`) at `ψ z`.
* In the namespace `PresentedMap`,
  `eventually_mdifferentiableAt_chartRead_fiberTransport_of_eventually_mdifferentiableAt`: when
  `((x₀.presentation α).b, ψ z₀)` lies in the source of `σ` and `ψ` is differentiable near `z₀`, the
  slices `f (x, ·)` are differentiable at `z` for every `(x, z)` near `(x₀, z₀)`: the hypothesis
  `hd` of `SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`. Near
  `(x₀, ψ z₀)` the graph coordinates in charts are smooth
  (`PresentedMap.exists_isOpen_eventually_forall_graphCoordInCharts`, with the charts of
  `PresentedMap.exists_fibreCharts_graphCoordInCharts`), and the graph coordinates are jointly
  continuous (`PresentedMap.continuousAt_graphCoord_of_mem_source`), so `f (x, ·)` stays in the
  chart of `M`.
* `PresentedMap.eventually_mdifferentiableAt_chartRead_fiberTransport`: the same for the lift
  `α.val.chart.normalizationLift (x₀.presentation α).b ∘ (x₀.presentation α).φ` on the normalization
  of `x₀` itself, on an open set `Z` off the flag points that it maps into the image of `σ`, where
  `ψ` is smooth, hence differentiable, by
  `SymplecticGeometry.CurveChart.contMDiffAt_snd_symm_normalizationLift_comp`.

The derivatives of the slices are then continuous at `(x₀, z₀)` in the tangent coordinates, the
hypothesis `hc` of the continuation lemma, when `Jfam` is the frozen family of a smooth family,
`σ` has a box as source, `ψ` is `C¹` and `M` is pseudo-metrizable; the following theorems give
`hd` and `hc` together.

* In the namespace `PresentedMap`,
  `eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport_of_contMDiffOn`:
  for a general `lift`. By
  `SymplecticGeometry.continuousAt_inTangentCoordinates_slice_of_continuousAt_fderiv` it is
  enough that the derivatives of the slices of `f` read in charts are continuous. In the chart of
  `M` at `f (x₀, z₀)` the slice `f (x, ·)` is the second component of `G x ∘ ψ`, with `G x` the
  graph coordinates in charts, so its derivative is given by the chain rule, and
  `(x, w) ↦ fderiv (G x) w` is continuous by
  `PresentedMap.continuousAt_fderiv_graphCoordInCharts`.
* `PresentedMap.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport`:
  the same for the lift of the normalization of `x₀` itself, where `ψ` is smooth since the lift
  is (`SymplecticGeometry.CurveChart.contMDiffAt_normalizationLift`).

Transversality of the slices then passes to the maps that are read:

* `PresentedMap.range_mfderiv_u_eq_range_mfderiv_chartRead_fiberTransport`: for the lift of the
  normalization of a presented map `x₀`, a presented map `x` and points `z` of the normalization of
  `x` and `z'` of that of `x₀`, off the flag points, such that `x` assigns to `z` the transport of
  the lift of `z'`, the differential of `x.u` at `z` has the same range as that of the slice
  `f (x, ·)` at `z'`. Near `z`, the map `x.u` is the map read in the chart at `x` along `σ` over
  `(x.presentation α).b`, after the fibre coordinate of `x` (`PresentedMap.chartRead_eq_of_mem`),
  and `f (x, ·)` is the same map after the fibre coordinate of `x₀`; both fibre coordinates are
  local diffeomorphisms off the flag points
  (`SymplecticGeometry.CurveChart.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp`), so they do
  not change the range (Tau Ceti's `IsLocalDiffeomorphAt.range_mfderiv_comp`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Theorem 9.2.10 and Proposition B.11.5.
-/

public noncomputable section

open scoped Manifold ContDiff Topology
open TauCeti TauCeti.NodalGluing

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type}
  {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

namespace PresentedMap

/-- **The map read in the chart along a fibre transport is a graph coordinate**: transporting a
point `y` to the fibre over `(x.presentation α).b` by `σ` and reading `x` there gives the first
coordinate of the graph coordinates of `x` along `σ` at `(σ.symm y).2`. -/
theorem chartRead_fiberTransport (α : A)
    (σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞)
    (x : PresentedMap Jfam β A) (y : α.val.chart.Y) :
    x.chartRead α (σ.fiberTransport (x.presentation α).b y) =
        (x.graphCoord α σ (σ.symm y).2).1 := by
  rw [PartialDiffeomorph.fiberTransport_def, fst_graphCoord]

/-- **The map read in the chart along a fibre transport, in a chart of `M`**: in the extended
chart of `M` at `y₀`, the map read in the chart of `α` at the transport of `y` is the second
component of the graph coordinates in charts of `x` along `σ` at `(σ.symm y).2`, for any maps
`R` reading the coordinates of the data. -/
theorem extChartAt_chartRead_fiberTransport (α : A)
    (σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞)
    (R : (γ : A) → γ.val.chart.X → ℂ) (y₀ : M) (x : PresentedMap Jfam β A)
    (y : α.val.chart.Y) :
    extChartAt I y₀ (x.chartRead α (σ.fiberTransport (x.presentation α).b y)) =
      (x.graphCoordInCharts α σ R y₀ (σ.symm y).2).2 := by
  rw [chartRead_fiberTransport, graphCoordInCharts_apply]

section Slices

variable [TopologicalSpace P] [FiniteDimensional ℝ F]

/-- **The slices of the map read in the chart along a fibre transport are differentiable**, for any
lift. Let `σ` be a partial diffeomorphism from `B × ℂ` to the smooth locus of the family of the
chart of `α`, over the base, and let `lift` be a map from a manifold `C` to that smooth locus. Write
`ψ z = (σ.symm (lift z)).2`, and suppose that `((x₀.presentation α).b, ψ z₀)` lies in the source of
`σ` and that `ψ` is differentiable at every point near `z₀`. Then for every `(x, z)` near
`(x₀, z₀)`, the map `z' ↦ x.chartRead α (σ.fiberTransport (x.presentation α).b (lift z'))` is
differentiable at `z`. -/
theorem
    eventually_mdifferentiableAt_chartRead_fiberTransport_of_eventually_mdifferentiableAt
    (α : A) {x₀ : PresentedMap Jfam β A}
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C] [ChartedSpace H' C]
    {lift : C → α.val.chart.Y} {z₀ : C}
    (hz₀ : ((x₀.presentation α).b, (σ.symm (lift z₀)).2) ∈ σ.source)
    (hψ : ∀ᶠ z in 𝓝 z₀, MDifferentiableAt I' 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (lift z)).2) z) :
    ∀ᶠ q in 𝓝 (x₀, z₀), MDifferentiableAt I' I (fun z ↦ q.1.chartRead α
      (σ.fiberTransport (q.1.presentation α).b (lift z))) q.2 := by
  -- Charts for the graph coordinates in charts at `(x₀, ψ z₀)`, with `σ` at `α`.
  obtain ⟨τ, R, b₀, y₀, rfl, hτ, hR, hγ, hb, hu⟩ :=
    exists_fibreCharts_graphCoordInCharts α x₀ σ hσ hz₀
  obtain ⟨U, hU, hwU, hev, -⟩ :=
    exists_isOpen_eventually_forall_graphCoordInCharts hτ hR hz₀ hγ hb hu
  set ψ : C → ℂ := fun z ↦ ((τ α).symm (lift z)).2
  -- The graph coordinates are jointly continuous over the source of `τ α`.
  have hW : ∀ {x : PresentedMap Jfam β A} {z : C}, ((x.presentation α).b, ψ z) ∈ (τ α).source →
      ContinuousAt ψ z → ContinuousAt (fun q : PresentedMap Jfam β A × C ↦
        q.1.graphCoord α (τ α) (ψ q.2)) (x, z) := fun hcz hψz ↦
    ContinuousAt.comp (g := fun p : PresentedMap Jfam β A × ℂ ↦ p.1.graphCoord α (τ α) p.2)
      (continuousAt_graphCoord_of_mem_source α hσ hcz)
      (f := fun q : PresentedMap Jfam β A × C ↦ (q.1, ψ q.2))
      (continuousAt_fst.prodMk (hψz.comp_of_eq continuousAt_snd rfl))
  have hψ₀ : ContinuousAt ψ z₀ := hψ.self_of_nhds.continuousAt
  -- Near `(x₀, z₀)`, the first coordinate stays in the chart of `M` at `y₀`.
  have hsrc : ∀ᶠ q in 𝓝 (x₀, z₀),
      (q.1.graphCoord α (τ α) (ψ q.2)).1 ∈ (chartAt H y₀).source :=
    (continuous_fst.continuousAt.comp (hW hz₀ hψ₀)).preimage_mem_nhds
      ((chartAt H y₀).open_source.mem_nhds (by rwa [← extChartAt_source I]))
  have hσ' : ∀ᶠ q in 𝓝 (x₀, z₀), ((q.1.presentation α).b, ψ q.2) ∈ (τ α).source :=
    (((continuous_b α).continuousAt.comp continuousAt_fst).prodMk
      (hψ₀.comp_of_eq continuousAt_snd rfl)).preimage_mem_nhds
      ((τ α).open_source.mem_nhds hz₀)
  have hz' : ∀ᶠ q in 𝓝 (x₀, z₀), ψ q.2 ∈ U ∧ MDifferentiableAt I' 𝓘(ℝ, ℂ) ψ q.2 :=
    continuousAt_snd.eventually (p := fun z ↦ ψ z ∈ U ∧ MDifferentiableAt I' 𝓘(ℝ, ℂ) ψ z)
      ((hψ₀.eventually_mem (hU.mem_nhds hwU)).and hψ)
  filter_upwards [continuousAt_fst.eventually hev, hsrc, hσ', hz'] with q hq hqs hqσ hqz
  obtain ⟨hqU, hψq⟩ := hqz
  have hf : (fun z ↦ q.1.chartRead α ((τ α).fiberTransport (q.1.presentation α).b (lift z))) =
      fun z ↦ (q.1.graphCoord α (τ α) (ψ z)).1 :=
    funext fun z ↦ chartRead_fiberTransport α (τ α) q.1 (lift z)
  have hfc : extChartAt I y₀ ∘ (fun z ↦ q.1.chartRead α
      ((τ α).fiberTransport (q.1.presentation α).b (lift z))) =
      Prod.snd ∘ q.1.graphCoordInCharts α (τ α) R y₀ ∘ ψ :=
    funext fun z ↦ extChartAt_chartRead_fiberTransport α (τ α) R y₀ q.1 (lift z)
  refine (mdifferentiableAt_iff_target_of_mem_source (y := y₀)
    (by rw [chartRead_fiberTransport]; exact hqs)).2 ⟨?_, ?_⟩
  · rw [hf]
    exact (continuous_fst.continuousAt.comp (hW hqσ hψq.continuousAt)).comp
      (f := fun z : C ↦ (q.1, z)) (Continuous.prodMk_right q.1).continuousAt
  · rw [hfc]
    exact MDifferentiableAt.comp (f := ψ) q.2 (differentiable_snd.differentiableAt.comp (ψ q.2)
      ((hq _ hqU).1.1.differentiableAt (by simp))).mdifferentiableAt hψq

/-- **The slices of the map read in the chart along a fibre transport are differentiable.** Let `x₀`
be a presented map, `σ` a partial diffeomorphism from `B × ℂ` to the smooth locus of the family of
the chart of `α`, over the base, and `Z` an open set of the normalization of `x₀` such that, for
`z ∈ Z`, `(x₀.presentation α).φ z` is not a flag point and its lift
`α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z)` lies in the target
of `σ`. Then for every `z₀ ∈ Z` and every `(x, z)` near `(x₀, z₀)`, the map
`z' ↦ x.chartRead α (σ.fiberTransport (x.presentation α).b (lift z'))`, with `lift` that lift, is
differentiable at `z`. -/
theorem eventually_mdifferentiableAt_chartRead_fiberTransport
    (α : A) (x₀ : PresentedMap Jfam β A)
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {Z : Set (Σ i, x₀.curve.X i)} (hZ : IsOpen Z)
    (hZf : ∀ z ∈ Z, (x₀.presentation α).φ z ∉ flagPointSet
        (α.val.chart.fibre (x₀.presentation α).b).data)
    (hZσ : ∀ z ∈ Z, α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z) ∈
        σ.target)
    {z₀ : Σ i, x₀.curve.X i} (hz₀ : z₀ ∈ Z) :
    ∀ᶠ q in 𝓝 (x₀, z₀), MDifferentiableAt 𝓘(ℝ, ℂ) I (fun z ↦ q.1.chartRead α
      (σ.fiberTransport (q.1.presentation α).b
          (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z)))) q.2 :=
  eventually_mdifferentiableAt_chartRead_fiberTransport_of_eventually_mdifferentiableAt α hσ
    (α.val.chart.apply_mk_snd_symm_normalizationLift hσ (hZf z₀ hz₀) (hZσ z₀ hz₀)).1
    (Filter.mem_of_superset (hZ.mem_nhds hz₀) fun z hz ↦
      (CurveChart.contMDiffAt_snd_symm_normalizationLift_comp (hZf z hz)
        (hZσ z hz)).mdifferentiableAt (by simp))

end Slices

section Derivative

variable [TopologicalSpace P] {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [IsManifold IP ∞ P]
  [FiniteDimensional ℝ F] [I.Boundaryless] [TopologicalSpace.PseudoMetrizableSpace M]

/-- **The map read in the chart along a fibre transport has continuous slice derivatives**, for any
lift. Let `Jfam` be the frozen family of a smooth family of almost complex structures over a
manifold `P`, and let `σ` be a partial diffeomorphism from `B × ℂ` to the smooth locus of the family
of the chart of `α`, over the base, with source a box `V ×ˢ D` whose first factor contains
`(x₀.presentation α).b`. Let `lift` be a map from a manifold `C` to that smooth locus, continuous on
an open set `Z` that it maps into the target of `σ`, with fibre coordinate `z ↦ (σ.symm (lift z)).2`
of class `C¹` on `Z`, and let `z₀ ∈ Z` be an interior point. Then the family
`f (x, z) = x.chartRead α (σ.fiberTransport (x.presentation α).b (lift z))` has slices `f (x, ·)`
differentiable at `z` for every `(x, z)` near `(x₀, z₀)`, and the differentials of the slices, read
in the tangent coordinates at `(x₀, z₀)` and `f (x₀, z₀)`, are continuous at `(x₀, z₀)`: the
hypotheses `hd` and `hc` of
`SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`. -/
theorem
    eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport_of_contMDiffOn
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
    (α : A) {x₀ : PresentedMap Jfam β A}
    {V : Set α.val.chart.B} {D : Set ℂ}
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hV : IsOpen V) (hx₀ : (x₀.presentation α).b ∈ V) (hs : σ.source = V ×ˢ D)
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C] [ChartedSpace H' C]
    [IsManifold I' 1 C] {Z : Set C} (hZ : IsOpen Z) {lift : C → α.val.chart.Y}
    (hlift : ContinuousOn lift Z) (hZσ : Set.MapsTo lift Z σ.target)
    (hψ : ContMDiffOn I' 𝓘(ℝ, ℂ) 1 (fun z ↦ (σ.symm (lift z)).2) Z) {z₀ : C} (hz₀ : z₀ ∈ Z)
    (hz₀' : I'.IsInteriorPoint z₀) :
    (∀ᶠ q in 𝓝 (x₀, z₀), MDifferentiableAt I' I (fun z ↦ q.1.chartRead α
      (σ.fiberTransport (q.1.presentation α).b (lift z))) q.2) ∧
    ContinuousAt (fun q ↦ inTangentCoordinates I' I Prod.snd
      (fun q : PresentedMap Jfam β A × C ↦ q.1.chartRead α
        (σ.fiberTransport (q.1.presentation α).b (lift q.2)))
      (fun q ↦ mfderiv I' I (fun z ↦ q.1.chartRead α
        (σ.fiberTransport (q.1.presentation α).b (lift z))) q.2) (x₀, z₀) q) (x₀, z₀) := by
  set ψ : C → ℂ := fun z ↦ (σ.symm (lift z)).2
  have hw : ((x₀.presentation α).b, ψ z₀) ∈ σ.source := by
    have h := σ.map_target (hZσ hz₀)
    rw [hs] at h ⊢
    exact ⟨hx₀, h.2⟩
  have hψd : ∀ᶠ z in 𝓝 z₀, MDifferentiableAt I' 𝓘(ℝ, ℂ) ψ z :=
    Filter.mem_of_superset (hZ.mem_nhds hz₀) fun z hz ↦
      ((hψ z hz).contMDiffAt (hZ.mem_nhds hz)).mdifferentiableAt one_ne_zero
  have hd :=
    eventually_mdifferentiableAt_chartRead_fiberTransport_of_eventually_mdifferentiableAt α hσ hw
      hψd
  refine ⟨hd, ?_⟩
  obtain ⟨hf, -⟩ := continuousAt_chartRead_fiberTransport α hV hx₀ hs hσ hZ hlift hZσ hz₀
  refine continuousAt_inTangentCoordinates_slice_of_continuousAt_fderiv hf hd hz₀' ?_
  -- Charts for the graph coordinates in charts at `(x₀, ψ z₀)`, with `σ` at `α`, read in the
  -- chart of `M` at `f (x₀, z₀)`.
  obtain ⟨τ, R, b₀, -, rfl, hτ, hR, hγ, hb, -⟩ :=
    exists_fibreCharts_graphCoordInCharts α x₀ σ hσ hw
  set y₀ := x₀.chartRead α ((τ α).fiberTransport (x₀.presentation α).b (lift z₀))
  have hu : (x₀.graphCoord α (τ α) (ψ z₀)).1 ∈ (extChartAt I y₀).source := by
    rw [← chartRead_fiberTransport]
    exact mem_extChartAt_source y₀
  set G := (fun x : PresentedMap Jfam β A ↦ x.graphCoordInCharts α (τ α) R y₀)
  set u₀ := extChartAt I' z₀ z₀
  set ψ' : E' → ℂ := ψ ∘ (extChartAt I' z₀).symm
  have hψ'u₀ : ψ' u₀ = ψ z₀ := by simp [ψ', u₀]
  -- The fibre coordinate read in the chart at `z₀` is `C¹` at `u₀`.
  have hψ'1 : ContDiffAt ℝ 1 ψ' u₀ := by
    have h := contMDiffAt_iff.1 ((hψ z₀ hz₀).contMDiffAt (hZ.mem_nhds hz₀))
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
    exact h.2.contDiffAt (range_mem_nhds_isInteriorPoint hz₀')
  obtain ⟨U, hU, hwU, hev, -⟩ :=
    exists_isOpen_eventually_forall_graphCoordInCharts hτ hR hw hγ hb hu
  -- Near `(x₀, u₀)`, the derivative of the slice is given by the chain rule.
  have hchain : ∀ᶠ q in 𝓝 (x₀, u₀),
      (ContinuousLinearMap.snd ℝ _ _).comp ((fderiv ℝ (G q.1) (ψ' q.2)).comp (fderiv ℝ ψ' q.2)) =
        fderiv ℝ (fun u ↦ extChartAt I y₀ (q.1.chartRead α
          ((τ α).fiberTransport (q.1.presentation α).b (lift ((extChartAt I' z₀).symm u)))))
              q.2 := by
    filter_upwards [continuousAt_fst.eventually hev,
      continuousAt_snd.eventually (hψ'1.continuousAt.eventually_mem
        (hU.mem_nhds (hψ'u₀ ▸ hwU))),
      continuousAt_snd.eventually ((hψ'1.eventually (by simp)).mono fun u h ↦
        h.differentiableAt one_ne_zero)] with q hq hqU hqd
    have hfe : (fun u ↦ extChartAt I y₀ (q.1.chartRead α
        ((τ α).fiberTransport (q.1.presentation α).b (lift ((extChartAt I' z₀).symm u))))) =
        fun u ↦ (G q.1 (ψ' u)).2 :=
      funext fun u ↦ extChartAt_chartRead_fiberTransport α (τ α) R y₀ q.1 _
    rw [hfe]
    exact (hasFDerivAt_snd.comp _ (((hq _ hqU).1.1.differentiableAt (by simp)).hasFDerivAt.comp _
      hqd.hasFDerivAt)).fderiv.symm
  refine ContinuousAt.congr ?_ hchain
  refine continuousAt_const.clm_comp (ContinuousAt.clm_comp ?_
    (((hψ'1.fderiv_right (m := 0) (by norm_num)).continuousAt).comp
      (f := fun q : PresentedMap Jfam β A × E' ↦ q.2) (x := (x₀, u₀)) continuousAt_snd))
  -- The derivatives of the graph coordinates in charts are jointly continuous.
  exact ContinuousAt.comp_of_eq (g := fun p : PresentedMap Jfam β A × ℂ ↦ fderiv ℝ (G p.1) p.2)
    (continuousAt_fderiv_graphCoordInCharts hJ hτ hR hw hγ hb hu)
    (continuousAt_fst.prodMk (hψ'1.continuousAt.comp
      (f := fun q : PresentedMap Jfam β A × E' ↦ q.2) (x := (x₀, u₀)) continuousAt_snd))
    (Prod.ext rfl hψ'u₀)

open scoped TauCeti.ComplexManifold in
/-- **The map read in the chart along a fibre transport has continuous slice derivatives.** Let
`Jfam` be the frozen family of a smooth family of almost complex structures over a manifold `P`, let
`x₀` be a presented map, and let `σ` be a partial diffeomorphism from `B × ℂ` to the smooth locus of
the family of the chart of `α`, over the base, with source a box `V ×ˢ D` such that
`(x₀.presentation α).b ∈ V`. Let `Z` be an open set of the normalization of `x₀` such that, for
`z ∈ Z`, `(x₀.presentation α).φ z` is not a flag point and its lift
`α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z)` lies in the target
of `σ`. Then for every `z₀ ∈ Z` the family
`f (x, z) = x.chartRead α (σ.fiberTransport (x.presentation α).b (lift z))`, with `lift` that lift,
has slices `f (x, ·)` differentiable at `z` for every `(x, z)` near `(x₀, z₀)`, whose differentials,
read in the tangent coordinates at `(x₀, z₀)` and `f (x₀, z₀)`, are continuous at `(x₀, z₀)`. -/
theorem eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
    (α : A) (x₀ : PresentedMap Jfam β A) {V : Set α.val.chart.B} {D : Set ℂ}
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hV : IsOpen V) (hb₀ : (x₀.presentation α).b ∈ V) (hs : σ.source = V ×ˢ D)
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {Z : Set (Σ i, x₀.curve.X i)} (hZ : IsOpen Z)
    (hZf : ∀ z ∈ Z, (x₀.presentation α).φ z ∉ flagPointSet
        (α.val.chart.fibre (x₀.presentation α).b).data)
    (hZσ : ∀ z ∈ Z, α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z) ∈
        σ.target)
    {z₀ : Σ i, x₀.curve.X i} (hz₀ : z₀ ∈ Z) :
    (∀ᶠ q in 𝓝 (x₀, z₀), MDifferentiableAt 𝓘(ℝ, ℂ) I (fun z ↦ q.1.chartRead α
      (σ.fiberTransport (q.1.presentation α).b
          (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z)))) q.2) ∧
    ContinuousAt (fun q ↦ inTangentCoordinates 𝓘(ℝ, ℂ) I Prod.snd
      (fun q : PresentedMap Jfam β A × (Σ i, x₀.curve.X i) ↦ q.1.chartRead α
        (σ.fiberTransport (q.1.presentation α).b
            (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ q.2))))
      (fun q ↦ mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ q.1.chartRead α
        (σ.fiberTransport (q.1.presentation α).b
          (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z)))) q.2)
              (x₀, z₀) q) (x₀, z₀) := by
  refine
    eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport_of_contMDiffOn
      hJ α hV hb₀ hs hσ hZ
      ((α.val.chart.continuousOn_normalizationLift (x₀.presentation α).b).comp
        (x₀.presentation α).φ.contMDiff_real.continuous.continuousOn hZf) hZσ (fun z hz ↦ ?_) hz₀
      BoundarylessManifold.isInteriorPoint
  -- The fibre coordinate of the lift is smooth off the flag points.
  exact ((CurveChart.contMDiffAt_snd_symm_normalizationLift_comp (hZf z hz)
    (hZσ z hz)).of_le (by simp)).contMDiffWithinAt

end Derivative

/-- **A presented map and the slice of the map read in the chart have differentials with the same
range.** Let `x₀` and `x` be presented maps, and `σ` a partial diffeomorphism from `B × ℂ` to the
smooth locus of the family of the chart of `α`, over the base. Let `z'` be a point of the
normalization of `x₀` such that `(x₀.presentation α).φ z'` is not a flag point and its lift `y` lies
in the target of `σ`, with `((x.presentation α).b, (σ.symm y).2)` in the source of `σ`, and let `z`
be a point of the normalization of `x` such that `(x.presentation α).φ z` is not a flag point and
`(x.presentation α).chartPoint z` is the image of `σ.fiberTransport (x.presentation α).b y`. Then
the differential of `x.u` at `z` and that of the slice
`w ↦ x.chartRead α (σ.fiberTransport (x.presentation α).b (lift w))` at `z'`, with `lift` the lift
of the normalization of `x₀`, have the same range. -/
theorem range_mfderiv_u_eq_range_mfderiv_chartRead_fiberTransport {α : A}
    (x : PresentedMap Jfam β A) {x₀ : PresentedMap Jfam β A}
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {z' : Σ i, x₀.curve.X i}
    (hz' : (x₀.presentation α).φ z' ∉ flagPointSet (α.val.chart.fibre (x₀.presentation α).b).data)
    (hz'σ : α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z') ∈
        σ.target)
    (hb : ((x.presentation α).b,
        (σ.symm (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z'))).2)
            ∈ σ.source)
    {z : Σ i, x.curve.X i}
        (hz : (x.presentation α).φ z ∉ flagPointSet (α.val.chart.fibre (x.presentation α).b).data)
    (h : (x.presentation α).chartPoint z = α.val.chart.family.incl
      (σ.fiberTransport (x.presentation α).b
          (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ z')))) :
    (mfderiv 𝓘(ℝ, ℂ) I x.u z).range =
      (mfderiv 𝓘(ℝ, ℂ) I (fun w ↦ x.chartRead α (σ.fiberTransport (x.presentation α).b
        (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ w))))
            z').range := by
  -- The map read in the chart at `x` along `σ` over `(x.presentation α).b`, and the two fibre
  -- coordinates.
  set F : ℂ → M := fun t ↦ x.chartRead α (σ ((x.presentation α).b, t)) with hF
  set ψ : (Σ i, x.curve.X i) → ℂ :=
    fun w ↦ (σ.symm (α.val.chart.normalizationLift (x.presentation α).b ((x.presentation α).φ w))).2
        with hψ
  set ψ₀ : (Σ i, x₀.curve.X i) → ℂ :=
    fun w ↦ (σ.symm
        (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ w))).2
  -- The lift of `(x.presentation α).φ z` is the point of `σ` over `(x.presentation α).b` at `ψ₀
  -- z'`.
  have hLz : α.val.chart.normalizationLift (x.presentation α).b ((x.presentation α).φ z) = σ
      ((x.presentation α).b, ψ₀ z') := by
    apply α.val.chart.family.isOpenEmbedding_incl.injective
    rw [α.val.chart.incl_normalizationLift (x.presentation α).b hz,
        ← (x.presentation α).chartPoint_apply, h, σ.fiberTransport_def]
  have hzσ : α.val.chart.normalizationLift (x.presentation α).b ((x.presentation α).φ z) ∈
      σ.target :=
    hLz ▸ σ.map_source hb
  have hψz : ψ z = ψ₀ z' := by
    rw [hψ]
    dsimp only
    rw [hLz]
    have hb' : ((x.presentation α).b, ψ₀ z') ∈ σ.source := hb
    rw [PartialDiffeomorph.symm_toPartialEquiv, σ.left_inv hb']
  -- Near `z`, the map of `x` is `F ∘ ψ`, and the slice is `F ∘ ψ₀`.
  have hu : x.u =ᶠ[𝓝 z] F ∘ ψ := by
    filter_upwards [CurveChart.eventually_notMem_flagPointSet_and_normalizationLift_mem_target
      hz hzσ] with w hw
    obtain ⟨-, hy⟩ := α.val.chart.apply_mk_snd_symm_normalizationLift hσ hw.1 hw.2
    rw [Function.comp_apply, hF, hψ]
    dsimp only
    rw [hy]
    refine (chartRead_eq_of_mem (q := (x.u w, fun γ ↦ (x.presentation γ).chartPoint w)) _ α
      (x.mk_mem_chartImage w) ?_).symm
    dsimp only
    rw [(x.presentation α).chartPoint_apply, α.val.chart.incl_normalizationLift (x.presentation α).b
        hw.1]
  have hf : (fun w ↦ x.chartRead α (σ.fiberTransport (x.presentation α).b
      (α.val.chart.normalizationLift (x₀.presentation α).b ((x₀.presentation α).φ w)))) = F ∘ ψ₀ :=
    funext fun w ↦ by rw [σ.fiberTransport_def]; rfl
  have hψl : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ z :=
    CurveChart.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp hσ (x.presentation α).φ hz hzσ
  have hψ₀l : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₀ z' :=
    CurveChart.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp hσ (x₀.presentation α).φ hz'
        hz'σ
  have e₁ : (mfderiv 𝓘(ℝ, ℂ) I x.u z).range = (mfderiv 𝓘(ℝ, ℂ) I (F ∘ ψ) z).range := by
    -- Mathlib's congruence theorem inserts `tangentSpaceCast` from `(F ∘ ψ) z` to `x.u z`; the
    -- two points agree, and the cast at one point is the identity.
    rw [hu.mfderiv_eq, hu.eq_of_nhds, show (tangentSpaceCast I ((F ∘ ψ) z) ((F ∘ ψ) z) :
        TangentSpace I ((F ∘ ψ) z) →L[ℝ] TangentSpace I ((F ∘ ψ) z)).comp
          (mfderiv 𝓘(ℝ, ℂ) I (F ∘ ψ) z) = mfderiv 𝓘(ℝ, ℂ) I (F ∘ ψ) z from
      ContinuousLinearMap.ext fun v ↦ TauCeti.tangentSpaceCast_self _]
  have e₂ := hψl.range_mfderiv_comp (g := F) (I' := I) (by simp)
  have e₃ := hψ₀l.range_mfderiv_comp (g := F) (I' := I) (by simp)
  rw [hψz] at e₂
  rw [hf]
  exact e₁.trans (e₂.trans e₃.symm)

end PresentedMap

end StableMap

end SymplecticGeometry

end
