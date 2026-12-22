/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.FibreRegularity

/-!
# Differentiability of the slices of the map read in a chart along a fibre transport

For a datum `α` of a finite set `A` of thickening data, a partial diffeomorphism `σ` from
`B × ℂ` to the smooth locus of the family of the chart of `α`, over the base, and a map `lift`
from a manifold `C` to that smooth locus, consider the map
`f (c, z) := thickened.chartRead A α c (σ.fiberTransport (thickened.chartBase A α c) (lift z))`
on the product of the thickened space of `A` with `C`, and the fibre coordinate
`ψ z := (σ.symm (lift z)).2`. `Thickening/ChartRead.lean` proves that `f` is continuous
(`thickened.continuousAt_chartRead_fiberTransport`); this file proves that its slices
`f (c, ·)` are differentiable, as a step of the `C¹` regularity along the chart in the proof
of [Pardon2016], Theorem 9.2.10, which the library proves through fibre charts in place of the
route of [Pardon2016], Proposition B.11.5.

* `SymplecticGeometry.StableMap.thickened.chartRead_fiberTransport`: `f (c, z)` is the first
  coordinate of the graph coordinates `W_c (ψ z)` along `σ`, for every `c` and `z`;
* `SymplecticGeometry.StableMap.thickened.extChartAt_chartRead_fiberTransport`: so, read in the
  extended chart of `M` at `y₀`, it is the second component of the graph coordinates in charts
  (`thickened.graphCoordInCharts`) at `ψ z`.
* `SymplecticGeometry.StableMap.thickened.eventually_mdifferentiableAt_chartRead_fiberTransport`:
  when the charts of all the data have unfoldings, `(thickened.chartBase A α c₀, ψ z₀)` lies in
  the source of `σ` and `ψ` is differentiable near `z₀`, the slices `f (c, ·)` are
  differentiable at `z` for every `(c, z)` near `(c₀, z₀)`: the hypothesis `hd` of
  `SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`. Near
  `(c₀, ψ z₀)` the graph coordinates in charts are smooth
  (`thickened.exists_isOpen_eventually_forall_graphCoordInCharts`, with the charts of
  `thickened.exists_fibreCharts_graphCoordInCharts`), and the graph coordinates are jointly
  continuous (`thickened.continuousAt_graphCoord`), so `f (c, ·)` stays in the chart of `M`.
* `SymplecticGeometry.StableMap.thickened.eventually_mdifferentiableAt_chartRead_fiberTransport_mk`:
  the same for the lift `α.val.chart.normalizationLift (x₀.b α) ∘ x₀.φ α` on the normalization of
  a representative `x₀` of `c₀`, on an open set `Z` off the flag points that it maps into the
  image of `σ`, where `ψ` is differentiable by
  `SymplecticGeometry.CurveChart.mdifferentiableAt_snd_symm_normalizationLift_comp`.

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
point `y` to the fibre over `thickened.chartBase A α c` by `σ` and reading `c` there gives the
first coordinate of the graph coordinates of `c` along `σ` at `(σ.symm y).2`. -/
theorem thickened.chartRead_fiberTransport (α : A)
    (σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞)
    (c : thickened Jfam g n β A) (y : α.val.chart.Y) :
    thickened.chartRead A α c (σ.fiberTransport (thickened.chartBase A α c) y) =
      (thickened.graphCoord A α σ c (σ.symm y).2).1 := by
  rw [PartialDiffeomorph.fiberTransport_def, thickened.fst_graphCoord]

/-- **The map read in the chart along a fibre transport, in a chart of `M`**: in the extended
chart of `M` at `y₀`, the map read in the chart of `α` at the transport of `y` is the second
component of the graph coordinates in charts of `c` along `σ` at `(σ.symm y).2`, for any maps
`R` reading the coordinates of the data. -/
theorem thickened.extChartAt_chartRead_fiberTransport (α : A)
    (σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞)
    (R : (γ : A) → γ.val.chart.X → ℂ) (y₀ : M) (c : thickened Jfam g n β A)
    (y : α.val.chart.Y) :
    extChartAt I y₀ (thickened.chartRead A α c (σ.fiberTransport (thickened.chartBase A α c) y)) =
      (thickened.graphCoordInCharts A α σ R y₀ c (σ.symm y).2).2 := by
  rw [thickened.chartRead_fiberTransport, thickened.graphCoordInCharts_apply]

variable [TopologicalSpace P] [FiniteDimensional ℝ F]

/-- **The slices of the map read in the chart along a fibre transport are differentiable.** Let
the charts of all the data of `A` have unfoldings, let `σ` be a partial diffeomorphism from
`B × ℂ` to the smooth locus of the family of the chart of `α`, over the base, and let `lift` be a
map from a manifold `C` to that smooth locus. Write `ψ z = (σ.symm (lift z)).2`, and suppose that
`(thickened.chartBase A α c₀, ψ z₀)` lies in the source of `σ` and that `ψ` is differentiable at
every point near `z₀`. Then for every `(c, z)` near `(c₀, z₀)`, the map
`z' ↦ thickened.chartRead A α c (σ.fiberTransport (thickened.chartBase A α c) (lift z'))` is
differentiable at `z`. -/
theorem thickened.eventually_mdifferentiableAt_chartRead_fiberTransport
    (hA : ∀ γ : A, γ.val.chart.HasUnfoldings) (α : A) {c₀ : thickened Jfam g n β A}
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C] [ChartedSpace H' C]
    {lift : C → α.val.chart.Y} {z₀ : C}
    (hz₀ : (thickened.chartBase A α c₀, (σ.symm (lift z₀)).2) ∈ σ.source)
    (hψ : ∀ᶠ z in 𝓝 z₀, MDifferentiableAt I' 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (lift z)).2) z) :
    ∀ᶠ q in 𝓝 (c₀, z₀), MDifferentiableAt I' I (fun z ↦ thickened.chartRead A α q.1
      (σ.fiberTransport (thickened.chartBase A α q.1) (lift z))) q.2 := by
  -- Charts for the graph coordinates in charts at `(c₀, ψ z₀)`, with `σ` at `α`.
  obtain ⟨τ, R, b₀, y₀, rfl, hτ, hR, hγ, hb, hu⟩ :=
    thickened.exists_fibreCharts_graphCoordInCharts α c₀ σ hσ hz₀
  obtain ⟨U, hU, hwU, hev, -⟩ :=
    thickened.exists_isOpen_eventually_forall_graphCoordInCharts hA hτ hR hz₀ hγ hb hu
  set ψ : C → ℂ := fun z ↦ ((τ α).symm (lift z)).2
  -- A box in the source of `τ α`, on which the graph coordinates are jointly continuous.
  obtain ⟨V, D, hV, hD, hbV, hwD, hVD⟩ := isOpen_prod_iff.mp (τ α).open_source _ _ hz₀
  have hσc : ContinuousOn (τ α) (V ×ˢ D) := (τ α).contMDiffOn.continuousOn.mono hVD
  have hσV : ∀ q ∈ V ×ˢ D,
      α.val.chart.family.proj (α.val.chart.family.incl (τ α q)) = q.1 :=
    fun q hq ↦ hσ q (hVD hq)
  have hW : ∀ {c : thickened Jfam g n β A} {z : C}, thickened.chartBase A α c ∈ V → ψ z ∈ D →
      ContinuousAt ψ z → ContinuousAt (fun q : thickened Jfam g n β A × C ↦
        thickened.graphCoord A α (τ α) q.1 (ψ q.2)) (c, z) := fun hc hz hψz ↦
    ContinuousAt.comp (g := fun p : thickened Jfam g n β A × ℂ ↦
        thickened.graphCoord A α (τ α) p.1 p.2)
      (thickened.continuousAt_graphCoord α hV hD hσc hσV hc hz)
      (f := fun q : thickened Jfam g n β A × C ↦ (q.1, ψ q.2))
      (continuousAt_fst.prodMk (hψz.comp_of_eq continuousAt_snd rfl))
  have hψ₀ : ContinuousAt ψ z₀ := hψ.self_of_nhds.continuousAt
  -- Near `(c₀, z₀)`, the first coordinate stays in the chart of `M` at `y₀`.
  have hsrc : ∀ᶠ q in 𝓝 (c₀, z₀),
      (thickened.graphCoord A α (τ α) q.1 (ψ q.2)).1 ∈ (chartAt H y₀).source :=
    (continuous_fst.continuousAt.comp (hW hbV hwD hψ₀)).preimage_mem_nhds
      ((chartAt H y₀).open_source.mem_nhds (by rwa [← extChartAt_source I]))
  have hV' : ∀ᶠ q in 𝓝 (c₀, z₀), thickened.chartBase A α q.1 ∈ V :=
    continuousAt_fst.eventually
      ((thickened.continuous_chartBase α).continuousAt.eventually_mem (hV.mem_nhds hbV))
  have hz' : ∀ᶠ q in 𝓝 (c₀, z₀), ψ q.2 ∈ U ∩ D ∧
      MDifferentiableAt I' 𝓘(ℝ, ℂ) ψ q.2 :=
    continuousAt_snd.eventually (p := fun z ↦ ψ z ∈ U ∩ D ∧ MDifferentiableAt I' 𝓘(ℝ, ℂ) ψ z)
      ((hψ₀.eventually_mem ((hU.inter hD).mem_nhds ⟨hwU, hwD⟩)).and hψ)
  filter_upwards [continuousAt_fst.eventually hev, hsrc, hV', hz'] with q hq hqs hqV hqz
  obtain ⟨⟨hqU, hqD⟩, hψq⟩ := hqz
  have hf : (fun z ↦ thickened.chartRead A α q.1
      ((τ α).fiberTransport (thickened.chartBase A α q.1) (lift z))) =
      fun z ↦ (thickened.graphCoord A α (τ α) q.1 (ψ z)).1 :=
    funext fun z ↦ thickened.chartRead_fiberTransport α (τ α) q.1 (lift z)
  have hfc : extChartAt I y₀ ∘ (fun z ↦ thickened.chartRead A α q.1
      ((τ α).fiberTransport (thickened.chartBase A α q.1) (lift z))) =
      Prod.snd ∘ thickened.graphCoordInCharts A α (τ α) R y₀ q.1 ∘ ψ :=
    funext fun z ↦ thickened.extChartAt_chartRead_fiberTransport α (τ α) R y₀ q.1 (lift z)
  refine (mdifferentiableAt_iff_target_of_mem_source (y := y₀)
    (by rw [thickened.chartRead_fiberTransport]; exact hqs)).2 ⟨?_, ?_⟩
  · rw [hf]
    exact (continuous_fst.continuousAt.comp (hW hqV hqD hψq.continuousAt)).comp
      (f := fun z : C ↦ (q.1, z)) (Continuous.prodMk_right q.1).continuousAt
  · rw [hfc]
    exact MDifferentiableAt.comp (f := ψ) q.2 (differentiable_snd.differentiableAt.comp (ψ q.2)
      ((hq _ hqU).1.1.differentiableAt (by simp))).mdifferentiableAt hψq

/-- **The slices of the map read in the chart along a fibre transport are differentiable**, for
the lift of the normalization of a representative. Let the charts of all the data of `A` have
unfoldings, let `x₀` be a thickened map, `σ` a partial diffeomorphism from `B × ℂ` to the smooth
locus of the family of the chart of `α`, over the base, and `Z` an open set of the normalization
of `x₀` such that, for `z ∈ Z`, `x₀.φ α z` is not a flag point and its lift
`α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)` lies in the target of `σ`. Then for every
`z₀ ∈ Z` and every `(c, z)` near `(c₀, z₀)`, where `c₀` is the class of `x₀`, the map
`z' ↦ thickened.chartRead A α c (σ.fiberTransport (thickened.chartBase A α c) (lift z'))` is
differentiable at `z`. -/
theorem thickened.eventually_mdifferentiableAt_chartRead_fiberTransport_mk
    (hA : ∀ γ : A, γ.val.chart.HasUnfoldings) (α : A) (x₀ : ThickenedMap Jfam β A)
    (hx₀ : Finite (CategoryTheory.Aut x₀))
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {Z : Set (Σ i, x₀.curve.X i)} (hZ : IsOpen Z)
    (hZf : ∀ z ∈ Z, x₀.φ α z ∉ flagPointSet (α.val.chart.fibre (x₀.b α)).data)
    (hZσ : ∀ z ∈ Z, α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z) ∈ σ.target)
    {z₀ : Σ i, x₀.curve.X i} (hz₀ : z₀ ∈ Z) :
    ∀ᶠ q in 𝓝 (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀, z₀),
      MDifferentiableAt 𝓘(ℝ, ℂ) I (fun z ↦ thickened.chartRead A α q.1
        (σ.fiberTransport (thickened.chartBase A α q.1)
          (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)))) q.2 := by
  refine thickened.eventually_mdifferentiableAt_chartRead_fiberTransport hA α hσ ?_
    (Filter.mem_of_superset (hZ.mem_nhds hz₀) fun z hz ↦
      CurveChart.mdifferentiableAt_snd_symm_normalizationLift_comp (hZf z hz) (hZσ z hz))
  have hy := hZσ z₀ hz₀
  have h1 : (x₀.b α, (σ.symm (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z₀))).2) =
      σ.symm (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z₀)) :=
    Prod.ext ((PartialDiffeomorph.fst_symm_apply
      (f := fun y ↦ α.val.chart.family.proj (α.val.chart.family.incl y)) hσ hy).trans
      (α.val.chart.proj_incl_normalizationLift _ (hZf z₀ hz₀))).symm rfl
  rw [thickened.chartBase_mk, h1]
  exact σ.map_target hy

end StableMap

end SymplecticGeometry

end
