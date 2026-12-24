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
`f (c, z) := (c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α) (lift z))`
on the product of the thickened space of `A` with `C`, and the fibre coordinate
`ψ z := (σ.symm (lift z)).2`. `Thickening/ChartRead.lean` proves that `f` is continuous
(`PresentedMap.continuousAt_chartRead_fiberTransport`); this file proves that its slices
`f (c, ·)` are differentiable, with derivatives continuous in `(c, z)`: the `C¹` regularity
along the chart in the proof of [Pardon2016], Theorem 9.2.10, which the library proves through
fibre charts in place of the route of [Pardon2016], Proposition B.11.5.

* `SymplecticGeometry.StableMap.thickened.chartRead_fiberTransport`: `f (c, z)` is the first
  coordinate of the graph coordinates `W_c (ψ z)` along `σ`, for every `c` and `z`;
* `SymplecticGeometry.StableMap.thickened.extChartAt_chartRead_fiberTransport`: so, read in the
  extended chart of `M` at `y₀`, it is the second component of the graph coordinates in charts
  of `c.toPresented A` (`PresentedMap.graphCoordInCharts`) at `ψ z`.
* `SymplecticGeometry.StableMap.thickened.eventually_mdifferentiableAt_chartRead_fiberTransport`:
  when `((c₀.toPresented A).b α, ψ z₀)` lies in the source of `σ` and `ψ` is differentiable
  near `z₀`, the slices `f (c, ·)` are differentiable at `z` for every `(c, z)` near `(c₀, z₀)`: the
  hypothesis `hd` of `SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`.
  Near `(c₀, ψ z₀)` the graph coordinates in charts are smooth
  (`PresentedMap.exists_isOpen_eventually_forall_graphCoordInCharts`, with the charts of
  `PresentedMap.exists_fibreCharts_graphCoordInCharts`, at `c₀.toPresented A`), and the graph
  coordinates are jointly continuous (`PresentedMap.continuousAt_graphCoord_of_mem_source`), so
  `f (c, ·)` stays in the chart of `M`.
* `SymplecticGeometry.StableMap.thickened.eventually_mdifferentiableAt_chartRead_fiberTransport_mk`:
  the same for the lift `α.val.chart.normalizationLift (x₀.b α) ∘ x₀.φ α` on the normalization of
  a representative `x₀` of `c₀`, on an open set `Z` off the flag points that it maps into the
  image of `σ`, where `ψ` is smooth, hence differentiable, by
  `SymplecticGeometry.CurveChart.contMDiffAt_snd_symm_normalizationLift_comp`.

The derivatives of the slices are then continuous at `(c₀, z₀)` in the tangent coordinates, the
hypothesis `hc` of the continuation lemma, when `Jfam` is the frozen family of a smooth family,
`σ` has a box as source, `ψ` is `C¹` and `M` is pseudo-metrizable; the
theorems below, in the namespace `SymplecticGeometry.StableMap`, give `hd` and `hc` together.

* `thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport`:
  for a general `lift`. By
  `SymplecticGeometry.continuousAt_inTangentCoordinates_slice_of_continuousAt_fderiv` it is
  enough that the derivatives of the slices of `f` read in charts are continuous. In the chart of
  `M` at `f (c₀, z₀)` the slice `f (c, ·)` is the second component of `G c ∘ ψ`, with `G c` the
  graph coordinates in charts, so its derivative is given by the chain rule, and
  `(c, w) ↦ fderiv (G c) w` is continuous by
  `thickened.continuousAt_fderiv_graphCoordInCharts`.
* `thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport_mk`:
  the same for the lift of the normalization of a representative `x₀` of `c₀`, where `ψ` is
  smooth since the lift is (`SymplecticGeometry.CurveChart.contMDiffAt_normalizationLift`).

Transversality of the slices then passes to the representatives of the points of the thickened
space:

* `ThickenedMap.range_mfderiv_u_eq_range_mfderiv_chartRead_fiberTransport`: for the lift of the
  normalization of a representative `x₀`, a thickened map `x` of class `c` and points `z` of the
  normalization of `x` and `z'` of that of `x₀`, off the flag points, such that `x` assigns to
  `z` the transport of the lift of `z'`, the differential of `x.u` at `z` has the same range as
  that of the slice `f (c, ·)` at `z'`. Near `z`, the map `x.u` is the map read in the chart at
  `c` along `σ` over `x.b α`, after the fibre coordinate of `x`
  (`PresentedMap.chartRead_eq_of_mem`), and
  `f (c, ·)` is the same map after the fibre coordinate of `x₀`; both fibre coordinates are local
  diffeomorphisms off the flag points
  (`SymplecticGeometry.CurveChart.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp`),
  so they do not change the range (Tau Ceti's `IsLocalDiffeomorphAt.range_mfderiv_comp`).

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

/-- **The map read in the chart along a fibre transport is a graph coordinate**: transporting a
point `y` to the fibre over `(c.toPresented A).b α` by `σ` and reading `c` there gives the
first coordinate of the graph coordinates of `c` along `σ` at `(σ.symm y).2`. -/
theorem thickened.chartRead_fiberTransport (α : A)
    (σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞)
    (c : thickened Jfam g n β A) (y : α.val.chart.Y) :
    (c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α) y) =
      ((c.toPresented A).graphCoord α σ (σ.symm y).2).1 := by
  rw [PartialDiffeomorph.fiberTransport_def, PresentedMap.fst_graphCoord]

/-- **The map read in the chart along a fibre transport, in a chart of `M`**: in the extended
chart of `M` at `y₀`, the map read in the chart of `α` at the transport of `y` is the second
component of the graph coordinates in charts of `c` along `σ` at `(σ.symm y).2`, for any maps
`R` reading the coordinates of the data. -/
theorem thickened.extChartAt_chartRead_fiberTransport (α : A)
    (σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞)
    (R : (γ : A) → γ.val.chart.X → ℂ) (y₀ : M) (c : thickened Jfam g n β A)
    (y : α.val.chart.Y) :
    extChartAt I y₀ ((c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α) y)) =
      ((c.toPresented A).graphCoordInCharts α σ R y₀ (σ.symm y).2).2 := by
  rw [thickened.chartRead_fiberTransport, PresentedMap.graphCoordInCharts_apply]

section Slices

variable [TopologicalSpace P] [FiniteDimensional ℝ F]

/-- **The slices of the map read in the chart along a fibre transport are differentiable.** Let
`σ` be a partial diffeomorphism from `B × ℂ` to the smooth locus of the family of the chart of
`α`, over the base, and let `lift` be a map from a manifold `C` to that smooth locus. Write
`ψ z = (σ.symm (lift z)).2`, and suppose that `((c₀.toPresented A).b α, ψ z₀)` lies in the
source of `σ` and that `ψ` is differentiable at every point near `z₀`. Then for every `(c, z)` near
`(c₀, z₀)`, the map
`z' ↦ (c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α) (lift z'))` is
differentiable at `z`. -/
theorem thickened.eventually_mdifferentiableAt_chartRead_fiberTransport
    (α : A) {c₀ : thickened Jfam g n β A}
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C] [ChartedSpace H' C]
    {lift : C → α.val.chart.Y} {z₀ : C}
    (hz₀ : ((c₀.toPresented A).b α, (σ.symm (lift z₀)).2) ∈ σ.source)
    (hψ : ∀ᶠ z in 𝓝 z₀, MDifferentiableAt I' 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (lift z)).2) z) :
    ∀ᶠ q in 𝓝 (c₀, z₀), MDifferentiableAt I' I (fun z ↦ (q.1.toPresented A).chartRead α
      (σ.fiberTransport ((q.1.toPresented A).b α) (lift z))) q.2 := by
  -- Charts for the graph coordinates in charts at `(c₀, ψ z₀)`, with `σ` at `α`.
  obtain ⟨τ, R, b₀, y₀, rfl, hτ, hR, hγ, hb, hu⟩ :=
    PresentedMap.exists_fibreCharts_graphCoordInCharts α (c₀.toPresented A) σ hσ hz₀
  obtain ⟨U, hU, hwU, hev, -⟩ :=
    PresentedMap.exists_isOpen_eventually_forall_graphCoordInCharts hτ hR hz₀ hγ hb hu
  replace hev := ((thickened.continuous_toPresented (Finset.ne_empty_of_mem α.property)).tendsto
    c₀).eventually hev
  set ψ : C → ℂ := fun z ↦ ((τ α).symm (lift z)).2
  -- The graph coordinates are jointly continuous over the source of `τ α`.
  have hW : ∀ {c : thickened Jfam g n β A} {z : C},
      ((c.toPresented A).b α, ψ z) ∈ (τ α).source →
      ContinuousAt ψ z → ContinuousAt (fun q : thickened Jfam g n β A × C ↦
        (q.1.toPresented A).graphCoord α (τ α) (ψ q.2)) (c, z) := fun hcz hψz ↦
    ContinuousAt.comp (g := fun p : PresentedMap Jfam β A × ℂ ↦ p.1.graphCoord α (τ α) p.2)
      (PresentedMap.continuousAt_graphCoord_of_mem_source α hσ hcz)
      (f := fun q : thickened Jfam g n β A × C ↦ (q.1.toPresented A, ψ q.2))
      (((thickened.continuous_toPresented (Finset.ne_empty_of_mem α.property)).continuousAt.comp
        continuousAt_fst).prodMk (hψz.comp_of_eq continuousAt_snd rfl))
  have hψ₀ : ContinuousAt ψ z₀ := hψ.self_of_nhds.continuousAt
  -- Near `(c₀, z₀)`, the first coordinate stays in the chart of `M` at `y₀`.
  have hsrc : ∀ᶠ q in 𝓝 (c₀, z₀),
      ((q.1.toPresented A).graphCoord α (τ α) (ψ q.2)).1 ∈ (chartAt H y₀).source :=
    (continuous_fst.continuousAt.comp (hW hz₀ hψ₀)).preimage_mem_nhds
      ((chartAt H y₀).open_source.mem_nhds (by rwa [← extChartAt_source I]))
  have hσ' : ∀ᶠ q in 𝓝 (c₀, z₀), ((q.1.toPresented A).b α, ψ q.2) ∈ (τ α).source :=
    (((thickened.continuous_b_toPresented α).continuousAt.comp continuousAt_fst).prodMk
      (hψ₀.comp_of_eq continuousAt_snd rfl)).preimage_mem_nhds
      ((τ α).open_source.mem_nhds hz₀)
  have hz' : ∀ᶠ q in 𝓝 (c₀, z₀), ψ q.2 ∈ U ∧ MDifferentiableAt I' 𝓘(ℝ, ℂ) ψ q.2 :=
    continuousAt_snd.eventually (p := fun z ↦ ψ z ∈ U ∧ MDifferentiableAt I' 𝓘(ℝ, ℂ) ψ z)
      ((hψ₀.eventually_mem (hU.mem_nhds hwU)).and hψ)
  filter_upwards [continuousAt_fst.eventually hev, hsrc, hσ', hz'] with q hq hqs hqσ hqz
  obtain ⟨hqU, hψq⟩ := hqz
  have hf : (fun z ↦ (q.1.toPresented A).chartRead α
      ((τ α).fiberTransport ((q.1.toPresented A).b α) (lift z))) =
      fun z ↦ ((q.1.toPresented A).graphCoord α (τ α) (ψ z)).1 :=
    funext fun z ↦ thickened.chartRead_fiberTransport α (τ α) q.1 (lift z)
  have hfc : extChartAt I y₀ ∘ (fun z ↦ (q.1.toPresented A).chartRead α
      ((τ α).fiberTransport ((q.1.toPresented A).b α) (lift z))) =
      Prod.snd ∘ (q.1.toPresented A).graphCoordInCharts α (τ α) R y₀ ∘ ψ :=
    funext fun z ↦ thickened.extChartAt_chartRead_fiberTransport α (τ α) R y₀ q.1 (lift z)
  refine (mdifferentiableAt_iff_target_of_mem_source (y := y₀)
    (by rw [thickened.chartRead_fiberTransport]; exact hqs)).2 ⟨?_, ?_⟩
  · rw [hf]
    exact (continuous_fst.continuousAt.comp (hW hqσ hψq.continuousAt)).comp
      (f := fun z : C ↦ (q.1, z)) (Continuous.prodMk_right q.1).continuousAt
  · rw [hfc]
    exact MDifferentiableAt.comp (f := ψ) q.2 (differentiable_snd.differentiableAt.comp (ψ q.2)
      ((hq _ hqU).1.1.differentiableAt (by simp))).mdifferentiableAt hψq

/-- **The slices of the map read in the chart along a fibre transport are differentiable**, for
the lift of the normalization of a representative. Let `x₀` be a thickened map,
`σ` a partial diffeomorphism from `B × ℂ` to the smooth locus of the family of the chart of `α`,
over the base, and `Z` an open set of the normalization of `x₀` such that, for `z ∈ Z`, `x₀.φ α z`
is not a flag point and its lift `α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)` lies in the
target of `σ`. Then for every `z₀ ∈ Z` and every `(c, z)` near `(c₀, z₀)`, where `c₀` is the class
of `x₀`, the map
`z' ↦ (c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α) (lift z'))` is
differentiable at `z`. -/
theorem thickened.eventually_mdifferentiableAt_chartRead_fiberTransport_mk
    (α : A) (x₀ : ThickenedMap Jfam β A)
    (hx₀ : Finite (CategoryTheory.Aut x₀))
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {Z : Set (Σ i, x₀.curve.X i)} (hZ : IsOpen Z)
    (hZf : ∀ z ∈ Z, x₀.φ α z ∉ flagPointSet (α.val.chart.fibre (x₀.b α)).data)
    (hZσ : ∀ z ∈ Z, α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z) ∈ σ.target)
    {z₀ : Σ i, x₀.curve.X i} (hz₀ : z₀ ∈ Z) :
    ∀ᶠ q in 𝓝 (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀, z₀),
      MDifferentiableAt 𝓘(ℝ, ℂ) I (fun z ↦ (thickened.toPresented A q.1).chartRead α
        (σ.fiberTransport ((thickened.toPresented A q.1).b α)
          (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)))) q.2 := by
  refine thickened.eventually_mdifferentiableAt_chartRead_fiberTransport α hσ ?_
    (Filter.mem_of_superset (hZ.mem_nhds hz₀) fun z hz ↦
      (CurveChart.contMDiffAt_snd_symm_normalizationLift_comp (hZf z hz)
        (hZσ z hz)).mdifferentiableAt (by simp))
  rw [thickened.b_toPresented_mk]
  exact (α.val.chart.apply_mk_snd_symm_normalizationLift hσ (hZf z₀ hz₀) (hZσ z₀ hz₀)).1

end Slices

section Derivative

variable [TopologicalSpace P] {EP HP : Type} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [ChartedSpace HP P] [IsManifold IP ∞ P]
  [FiniteDimensional ℝ F] [I.Boundaryless] [TopologicalSpace.PseudoMetrizableSpace M]

/-- **The map read in the chart along a fibre transport has continuous slice derivatives.** Let
`Jfam` be the frozen family of a smooth family of almost complex structures over a manifold
`P`, and let `σ` be a partial diffeomorphism from `B × ℂ` to the smooth locus of the family of
the chart of `α`, over the base, with source a box `V ×ˢ D` whose first factor contains
`(c₀.toPresented A).b α`. Let `lift` be a map from a manifold `C` to that smooth locus,
continuous on an open set `Z` that it maps into the target of `σ`, with fibre coordinate
`z ↦ (σ.symm (lift z)).2` of class `C¹` on `Z`, and let `z₀ ∈ Z` be an interior point. Then the
family
`f (c, z) = (c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α) (lift z))` has
slices `f (c, ·)` differentiable at `z` for every `(c, z)` near `(c₀, z₀)`, and the differentials of
the slices, read in the tangent coordinates at `(c₀, z₀)` and `f (c₀, z₀)`, are continuous at
`(c₀, z₀)`: the hypotheses `hd` and `hc` of
`SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`. -/
theorem thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
    (α : A) {c₀ : thickened Jfam g n β A}
    {V : Set α.val.chart.B} {D : Set ℂ}
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hV : IsOpen V) (hc₀ : (c₀.toPresented A).b α ∈ V) (hs : σ.source = V ×ˢ D)
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C] [ChartedSpace H' C]
    [IsManifold I' 1 C] {Z : Set C} (hZ : IsOpen Z) {lift : C → α.val.chart.Y}
    (hlift : ContinuousOn lift Z) (hZσ : Set.MapsTo lift Z σ.target)
    (hψ : ContMDiffOn I' 𝓘(ℝ, ℂ) 1 (fun z ↦ (σ.symm (lift z)).2) Z) {z₀ : C} (hz₀ : z₀ ∈ Z)
    (hz₀' : I'.IsInteriorPoint z₀) :
    (∀ᶠ q in 𝓝 (c₀, z₀), MDifferentiableAt I' I (fun z ↦ (q.1.toPresented A).chartRead α
      (σ.fiberTransport ((q.1.toPresented A).b α) (lift z))) q.2) ∧
    ContinuousAt (fun q ↦ inTangentCoordinates I' I Prod.snd
      (fun q : thickened Jfam g n β A × C ↦ (q.1.toPresented A).chartRead α
        (σ.fiberTransport ((q.1.toPresented A).b α) (lift q.2)))
      (fun q ↦ mfderiv I' I (fun z ↦ (q.1.toPresented A).chartRead α
        (σ.fiberTransport ((q.1.toPresented A).b α) (lift z))) q.2) (c₀, z₀) q) (c₀, z₀) := by
  set ψ : C → ℂ := fun z ↦ (σ.symm (lift z)).2
  have hw : ((c₀.toPresented A).b α, ψ z₀) ∈ σ.source := by
    have h := σ.map_target (hZσ hz₀)
    rw [hs] at h ⊢
    exact ⟨hc₀, h.2⟩
  have hψd : ∀ᶠ z in 𝓝 z₀, MDifferentiableAt I' 𝓘(ℝ, ℂ) ψ z :=
    Filter.mem_of_superset (hZ.mem_nhds hz₀) fun z hz ↦
      ((hψ z hz).contMDiffAt (hZ.mem_nhds hz)).mdifferentiableAt one_ne_zero
  have hd := thickened.eventually_mdifferentiableAt_chartRead_fiberTransport α hσ hw hψd
  refine ⟨hd, ?_⟩
  obtain ⟨hf, -⟩ :=
    PresentedMap.continuousAt_chartRead_fiberTransport α hV hc₀ hs hσ hZ hlift hZσ hz₀
  replace hf := hf.comp (x := (c₀, z₀)) (((thickened.continuous_toPresented
    (Finset.ne_empty_of_mem α.property)).prodMap continuous_id).continuousAt)
  refine continuousAt_inTangentCoordinates_slice_of_continuousAt_fderiv hf hd hz₀' ?_
  -- Charts for the graph coordinates in charts at `(c₀, ψ z₀)`, with `σ` at `α`, read in the
  -- chart of `M` at `f (c₀, z₀)`.
  obtain ⟨τ, R, b₀, -, rfl, hτ, hR, hγ, hb, -⟩ :=
    PresentedMap.exists_fibreCharts_graphCoordInCharts α (c₀.toPresented A) σ hσ hw
  set y₀ := (c₀.toPresented A).chartRead α
    ((τ α).fiberTransport ((c₀.toPresented A).b α) (lift z₀))
  have hu : ((c₀.toPresented A).graphCoord α (τ α) (ψ z₀)).1 ∈ (extChartAt I y₀).source := by
    rw [← thickened.chartRead_fiberTransport]
    exact mem_extChartAt_source y₀
  set G := (fun c : thickened Jfam g n β A ↦ (c.toPresented A).graphCoordInCharts α (τ α) R y₀)
  set u₀ := extChartAt I' z₀ z₀
  set ψ' : E' → ℂ := ψ ∘ (extChartAt I' z₀).symm
  have hψ'u₀ : ψ' u₀ = ψ z₀ := by simp [ψ', u₀]
  -- The fibre coordinate read in the chart at `z₀` is `C¹` at `u₀`.
  have hψ'1 : ContDiffAt ℝ 1 ψ' u₀ := by
    have h := contMDiffAt_iff.1 ((hψ z₀ hz₀).contMDiffAt (hZ.mem_nhds hz₀))
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
    exact h.2.contDiffAt (range_mem_nhds_isInteriorPoint hz₀')
  obtain ⟨U, hU, hwU, hev, -⟩ :=
    PresentedMap.exists_isOpen_eventually_forall_graphCoordInCharts hτ hR hw hγ hb hu
  replace hev := ((thickened.continuous_toPresented (Finset.ne_empty_of_mem α.property)).tendsto
    c₀).eventually hev
  -- Near `(c₀, u₀)`, the derivative of the slice is given by the chain rule.
  have hchain : ∀ᶠ q in 𝓝 (c₀, u₀),
      (ContinuousLinearMap.snd ℝ _ _).comp ((fderiv ℝ (G q.1) (ψ' q.2)).comp (fderiv ℝ ψ' q.2)) =
        fderiv ℝ (fun u ↦ extChartAt I y₀ ((q.1.toPresented A).chartRead α
          ((τ α).fiberTransport ((q.1.toPresented A).b α)
            (lift ((extChartAt I' z₀).symm u))))) q.2 := by
    filter_upwards [continuousAt_fst.eventually hev,
      continuousAt_snd.eventually (hψ'1.continuousAt.eventually_mem
        (hU.mem_nhds (hψ'u₀ ▸ hwU))),
      continuousAt_snd.eventually ((hψ'1.eventually (by simp)).mono fun u h ↦
        h.differentiableAt one_ne_zero)] with q hq hqU hqd
    have hfe : (fun u ↦ extChartAt I y₀ ((q.1.toPresented A).chartRead α
        ((τ α).fiberTransport ((q.1.toPresented A).b α)
          (lift ((extChartAt I' z₀).symm u))))) = fun u ↦ (G q.1 (ψ' u)).2 :=
      funext fun u ↦ thickened.extChartAt_chartRead_fiberTransport α (τ α) R y₀ q.1 _
    rw [hfe]
    exact (hasFDerivAt_snd.comp _ (((hq _ hqU).1.1.differentiableAt (by simp)).hasFDerivAt.comp _
      hqd.hasFDerivAt)).fderiv.symm
  refine ContinuousAt.congr ?_ hchain
  refine continuousAt_const.clm_comp (ContinuousAt.clm_comp ?_
    (((hψ'1.fderiv_right (m := 0) (by norm_num)).continuousAt).comp
      (f := fun q : thickened Jfam g n β A × E' ↦ q.2) (x := (c₀, u₀)) continuousAt_snd))
  -- The derivatives of the graph coordinates in charts are jointly continuous.
  exact ContinuousAt.comp_of_eq (g := fun p : thickened Jfam g n β A × ℂ ↦ fderiv ℝ (G p.1) p.2)
    (thickened.continuousAt_fderiv_graphCoordInCharts hJ hτ hR hw hγ hb hu)
    (continuousAt_fst.prodMk (hψ'1.continuousAt.comp
      (f := fun q : thickened Jfam g n β A × E' ↦ q.2) (x := (c₀, u₀)) continuousAt_snd))
    (Prod.ext rfl hψ'u₀)

open scoped TauCeti.ComplexManifold in
/-- **The map read in the chart along a fibre transport has continuous slice derivatives**, for
the lift of the normalization of a representative. Let `Jfam` be the frozen family of a smooth
family of almost complex structures over a manifold `P`, let `x₀` be a
thickened map, and let `σ` be a partial diffeomorphism from
`B × ℂ` to the smooth locus of the family of the chart of `α`, over the base, with source a box
`V ×ˢ D` such that `x₀.b α ∈ V`. Let `Z` be an open set of the normalization of `x₀` such
that, for `z ∈ Z`, `x₀.φ α z` is not a flag point and its lift
`α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)` lies in the target of `σ`. Then for every
`z₀ ∈ Z`, with `c₀` the class of `x₀`, the family
`f (c, z) = (c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α) (lift z))`
has slices `f (c, ·)` differentiable at `z` for every `(c, z)` near `(c₀, z₀)`, whose
differentials, read in the tangent coordinates at `(c₀, z₀)` and `f (c₀, z₀)`, are continuous at
`(c₀, z₀)`. -/
theorem thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport_mk
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M IP P ⊤, K.freezeSmooth = Jfam)
    (α : A) (x₀ : ThickenedMap Jfam β A)
    (hx₀ : Finite (CategoryTheory.Aut x₀)) {V : Set α.val.chart.B} {D : Set ℂ}
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hV : IsOpen V) (hb₀ : x₀.b α ∈ V) (hs : σ.source = V ×ˢ D)
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {Z : Set (Σ i, x₀.curve.X i)} (hZ : IsOpen Z)
    (hZf : ∀ z ∈ Z, x₀.φ α z ∉ flagPointSet (α.val.chart.fibre (x₀.b α)).data)
    (hZσ : ∀ z ∈ Z, α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z) ∈ σ.target)
    {z₀ : Σ i, x₀.curve.X i} (hz₀ : z₀ ∈ Z) :
    (∀ᶠ q in 𝓝 (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀, z₀),
      MDifferentiableAt 𝓘(ℝ, ℂ) I (fun z ↦ (thickened.toPresented A q.1).chartRead α
        (σ.fiberTransport ((thickened.toPresented A q.1).b α)
          (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)))) q.2) ∧
    ContinuousAt (fun q ↦ inTangentCoordinates 𝓘(ℝ, ℂ) I Prod.snd
      (fun q : thickened Jfam g n β A × (Σ i, x₀.curve.X i) ↦ (q.1.toPresented A).chartRead α
        (σ.fiberTransport ((thickened.toPresented A q.1).b α)
          (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α q.2))))
      (fun q ↦ mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ (thickened.toPresented A q.1).chartRead α
        (σ.fiberTransport ((thickened.toPresented A q.1).b α)
          (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)))) q.2)
      (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀, z₀) q)
      (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀, z₀) := by
  refine thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport
    hJ α hV (by rwa [thickened.b_toPresented_mk]) hs hσ hZ
    ((α.val.chart.continuousOn_normalizationLift (x₀.b α)).comp
      (x₀.φ α).contMDiff_real.continuous.continuousOn hZf) hZσ (fun z hz ↦ ?_) hz₀
    BoundarylessManifold.isInteriorPoint
  -- The fibre coordinate of the lift is smooth off the flag points.
  exact ((CurveChart.contMDiffAt_snd_symm_normalizationLift_comp (hZf z hz)
    (hZσ z hz)).of_le (by simp)).contMDiffWithinAt

end Derivative

/-- **A representative and the slice of the map read in the chart have differentials with the same
range.** Let `x₀` and `x` be thickened maps, `c` the class
of `x`, and `σ` a partial diffeomorphism from `B × ℂ` to the smooth locus of the family of the
chart of `α`, over the base. Let `z'` be a point of the normalization of `x₀` such that
`x₀.φ α z'` is not a flag point and its lift `y` lies in the target of `σ`, with
`(x.b α, (σ.symm y).2)` in the source of `σ`, and let `z` be a point of the normalization of `x`
such that `x.φ α z` is not a flag point and `x.chartPoint α z` is the image of
`σ.fiberTransport (x.b α) y`. Then the differential of `x.u` at `z` and that of the slice
`w ↦ (c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α) (lift w))` at `z'`,
with `lift` the lift of the normalization of `x₀`, have the same range. -/
theorem ThickenedMap.range_mfderiv_u_eq_range_mfderiv_chartRead_fiberTransport {α : A}
    (x : ThickenedMap Jfam β A) {x₀ : ThickenedMap Jfam β A}
    (hx : Finite (CategoryTheory.Aut x))
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {z' : Σ i, x₀.curve.X i}
    (hz' : x₀.φ α z' ∉ flagPointSet (α.val.chart.fibre (x₀.b α)).data)
    (hz'σ : α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z') ∈ σ.target)
    (hb : (x.b α, (σ.symm (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z'))).2) ∈ σ.source)
    {z : Σ i, x.curve.X i} (hz : x.φ α z ∉ flagPointSet (α.val.chart.fibre (x.b α)).data)
    (h : x.chartPoint α z = α.val.chart.family.incl
      (σ.fiberTransport (x.b α) (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z')))) :
    (mfderiv 𝓘(ℝ, ℂ) I x.u z).range =
      (mfderiv 𝓘(ℝ, ℂ) I (fun w ↦
        (thickened.toPresented A (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)).chartRead α
        (σ.fiberTransport
          ((thickened.toPresented A (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)).b α)
          (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α w)))) z').range := by
  set c : thickened Jfam g n β A := CategoryTheory.ObjectProperty.IsoClasses.mk x hx
  -- The map read in the chart at `c` along `σ` over `x.b α`, and the two fibre coordinates.
  set F : ℂ → M := fun t ↦ (c.toPresented A).chartRead α (σ (x.b α, t)) with hF
  set ψ : (Σ i, x.curve.X i) → ℂ :=
    fun w ↦ (σ.symm (α.val.chart.normalizationLift (x.b α) (x.φ α w))).2 with hψ
  set ψ₀ : (Σ i, x₀.curve.X i) → ℂ :=
    fun w ↦ (σ.symm (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α w))).2
  -- The lift of `x.φ α z` is the point of `σ` over `x.b α` at `ψ₀ z'`.
  have hLz : α.val.chart.normalizationLift (x.b α) (x.φ α z) = σ (x.b α, ψ₀ z') := by
    apply α.val.chart.family.isOpenEmbedding_incl.injective
    rw [α.val.chart.incl_normalizationLift (x.b α) hz, ← x.chartPoint_def, h,
      σ.fiberTransport_def]
  have hzσ : α.val.chart.normalizationLift (x.b α) (x.φ α z) ∈ σ.target :=
    hLz ▸ σ.map_source hb
  have hψz : ψ z = ψ₀ z' := by
    rw [hψ]
    dsimp only
    rw [hLz]
    have hb' : (x.b α, ψ₀ z') ∈ σ.source := hb
    rw [PartialDiffeomorph.symm_toPartialEquiv, σ.left_inv hb']
  -- Near `z`, the map of `x` is `F ∘ ψ`, and the slice is `F ∘ ψ₀`.
  have hu : x.u =ᶠ[𝓝 z] F ∘ ψ := by
    filter_upwards [CurveChart.eventually_notMem_flagPointSet_and_normalizationLift_mem_target
      hz hzσ] with w hw
    obtain ⟨-, hy⟩ := α.val.chart.apply_mk_snd_symm_normalizationLift hσ hw.1 hw.2
    rw [Function.comp_apply, hF, hψ]
    dsimp only
    rw [hy]
    refine (PresentedMap.chartRead_eq_of_mem (q := (x.u w, fun γ ↦ x.chartPoint γ w)) _ α
      ?_ ?_).symm
    · rw [thickened.chartImage_toPresented_mk]
      exact x.mk_mem_chartImage w
    dsimp only
    rw [x.chartPoint_def, α.val.chart.incl_normalizationLift (x.b α) hw.1]
  have hf : (fun w ↦ (c.toPresented A).chartRead α (σ.fiberTransport ((c.toPresented A).b α)
      (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α w)))) = F ∘ ψ₀ :=
    funext fun w ↦ by rw [thickened.b_toPresented_mk, σ.fiberTransport_def]; rfl
  have hψl : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ z :=
    CurveChart.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp hσ (x.φ α) hz hzσ
  have hψ₀l : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ₀ z' :=
    CurveChart.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp hσ (x₀.φ α) hz' hz'σ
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

end StableMap

end SymplecticGeometry

end
