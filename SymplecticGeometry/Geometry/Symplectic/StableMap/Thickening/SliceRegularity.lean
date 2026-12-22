/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.WeakSolution
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.SliceChart

/-!
# Regularity of the slices of the map read in a chart along a fibre transport

For a datum `α` of a finite set `A` of thickening data, a partial diffeomorphism `σ` from
`B × ℂ` to the smooth locus of the family of the chart of `α`, over the base, and a map `lift`
from a manifold `C` to that smooth locus, consider the map
`f (c, z) := thickened.chartRead A α c (σ.fiberTransport (thickened.chartBase A α c) (lift z))`
on the product of the thickened space of `A` with `C`, and the fibre coordinate
`ψ z := (σ.symm (lift z)).2`. `Thickening/ChartRead.lean` proves that `f` is continuous
(`thickened.continuousAt_chartRead_fiberTransport`); this file proves that its slices
`f (c, ·)` are differentiable, with derivatives continuous in `(c, z)`: the `C¹` regularity
along the chart in the proof of [Pardon2016], Theorem 9.2.10, which the library proves through
fibre charts in place of the route of [Pardon2016], Proposition B.11.5.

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

The derivatives of the slices are then continuous at `(c₀, z₀)` in the tangent coordinates, the
hypothesis `hc` of the continuation lemma, when `Jfam` is the frozen family of a smooth family,
`σ` has a box as source, `ψ` is `C¹` and `M` and the charts are pseudo-metrizable; the
theorems below, in the namespace `SymplecticGeometry.StableMap`, give `hd` and `hc` together.

* `thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport`:
  for a general `lift`. By
  `SymplecticGeometry.continuousAt_inTangentCoordinates_slice_of_continuousAt_fderiv` it is
  enough that the derivatives of the slices of `f` read in charts are continuous. In the chart of
  `M` at `f (c₀, z₀)` the slice `f (c, ·)` is the second component of `G c ∘ ψ`, with `G c` the
  graph coordinates in charts, so its derivative is given by the chain rule. Since the thickened
  space is first countable (`SymplecticGeometry.StableMap.firstCountableTopology_thickened`), it
  is enough to check the continuity of `(c, w) ↦ fderiv (G c) w` along sequences, where it follows
  from the convergence in `C¹` of
  `thickened.exists_isOpen_tendstoUniformlyOn_fderiv_graphCoordInCharts` and Mathlib's
  `TendstoUniformlyOn.tendsto_comp`.
* `thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport_mk`:
  the same for the lift of the normalization of a representative `x₀` of `c₀`, where `ψ` is
  smooth since the chart of `α` has an unfolding at `x₀.b α`
  (`SymplecticGeometry.CurveChart.Unfolding.contMDiffAt_normalizationLift`).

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

section Slices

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
  rw [thickened.chartBase_mk]
  exact (α.val.chart.apply_mk_snd_symm_normalizationLift hσ (hZf z₀ hz₀) (hZσ z₀ hz₀)).1

end Slices

section Derivative

variable [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ F] [I.Boundaryless]
  [TopologicalSpace.PseudoMetrizableSpace M]
  [∀ γ : A, TopologicalSpace.PseudoMetrizableSpace γ.val.chart.X]

/-- **The map read in the chart along a fibre transport has continuous slice derivatives.** Let
`Jfam` be the frozen family of a smooth family of almost complex structures, let the charts of
all the data of `A` have unfoldings, and let `σ` be a partial diffeomorphism from `B × ℂ` to the
smooth locus of the family of the chart of `α`, over the base, with source a box `V ×ˢ D` whose
first factor contains `thickened.chartBase A α c₀`. Let `lift` be a map from a manifold `C` to
that smooth locus, continuous on an open set `Z` that it maps into the target of `σ`, with fibre
coordinate `z ↦ (σ.symm (lift z)).2` of class `C¹` on `Z`, and let `z₀ ∈ Z` be an interior point.
Then the family
`f (c, z) = thickened.chartRead A α c (σ.fiberTransport (thickened.chartBase A α c) (lift z))`
has slices `f (c, ·)` differentiable at `z` for every `(c, z)` near `(c₀, z₀)`, and the
differentials of the slices, read in the tangent coordinates at `(c₀, z₀)` and `f (c₀, z₀)`, are
continuous at `(c₀, z₀)`: the hypotheses `hd` and `hc` of
`SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`. -/
theorem thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (hA : ∀ γ : A, γ.val.chart.HasUnfoldings) (α : A) {c₀ : thickened Jfam g n β A}
    {V : Set α.val.chart.B} {D : Set ℂ}
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hV : IsOpen V) (hc₀ : thickened.chartBase A α c₀ ∈ V) (hs : σ.source = V ×ˢ D)
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {C : Type*} [TopologicalSpace C] [ChartedSpace H' C]
    [IsManifold I' 1 C] {Z : Set C} (hZ : IsOpen Z) {lift : C → α.val.chart.Y}
    (hlift : ContinuousOn lift Z) (hZσ : Set.MapsTo lift Z σ.target)
    (hψ : ContMDiffOn I' 𝓘(ℝ, ℂ) 1 (fun z ↦ (σ.symm (lift z)).2) Z) {z₀ : C} (hz₀ : z₀ ∈ Z)
    (hz₀' : I'.IsInteriorPoint z₀) :
    (∀ᶠ q in 𝓝 (c₀, z₀), MDifferentiableAt I' I (fun z ↦ thickened.chartRead A α q.1
      (σ.fiberTransport (thickened.chartBase A α q.1) (lift z))) q.2) ∧
    ContinuousAt (fun q ↦ inTangentCoordinates I' I Prod.snd
      (fun q : thickened Jfam g n β A × C ↦ thickened.chartRead A α q.1
        (σ.fiberTransport (thickened.chartBase A α q.1) (lift q.2)))
      (fun q ↦ mfderiv I' I (fun z ↦ thickened.chartRead A α q.1
        (σ.fiberTransport (thickened.chartBase A α q.1) (lift z))) q.2) (c₀, z₀) q) (c₀, z₀) := by
  set ψ : C → ℂ := fun z ↦ (σ.symm (lift z)).2
  have hw : (thickened.chartBase A α c₀, ψ z₀) ∈ σ.source := by
    have h := σ.map_target (hZσ hz₀)
    rw [hs] at h ⊢
    exact ⟨hc₀, h.2⟩
  have hψd : ∀ᶠ z in 𝓝 z₀, MDifferentiableAt I' 𝓘(ℝ, ℂ) ψ z :=
    Filter.mem_of_superset (hZ.mem_nhds hz₀) fun z hz ↦
      ((hψ z hz).contMDiffAt (hZ.mem_nhds hz)).mdifferentiableAt one_ne_zero
  have hd := thickened.eventually_mdifferentiableAt_chartRead_fiberTransport hA α hσ hw hψd
  refine ⟨hd, ?_⟩
  obtain ⟨hf, -⟩ := thickened.continuousAt_chartRead_fiberTransport α hV hc₀ hs hσ hZ hlift hZσ hz₀
  refine continuousAt_inTangentCoordinates_slice_of_continuousAt_fderiv hf hd hz₀' ?_
  -- Charts for the graph coordinates in charts at `(c₀, ψ z₀)`, with `σ` at `α`, read in the
  -- chart of `M` at `f (c₀, z₀)`.
  obtain ⟨τ, R, b₀, -, rfl, hτ, hR, hγ, hb, -⟩ :=
    thickened.exists_fibreCharts_graphCoordInCharts α c₀ σ hσ hw
  set y₀ := thickened.chartRead A α c₀
    ((τ α).fiberTransport (thickened.chartBase A α c₀) (lift z₀))
  have hu : (thickened.graphCoord A α (τ α) c₀ (ψ z₀)).1 ∈ (extChartAt I y₀).source := by
    rw [← thickened.chartRead_fiberTransport]
    exact mem_extChartAt_source y₀
  set G := thickened.graphCoordInCharts A α (τ α) R y₀
  set u₀ := extChartAt I' z₀ z₀
  set ψ' : E' → ℂ := ψ ∘ (extChartAt I' z₀).symm
  have hψ'u₀ : ψ' u₀ = ψ z₀ := by simp [ψ', u₀]
  -- The fibre coordinate read in the chart at `z₀` is `C¹` at `u₀`.
  have hψ'1 : ContDiffAt ℝ 1 ψ' u₀ := by
    have h := contMDiffAt_iff.1 ((hψ z₀ hz₀).contMDiffAt (hZ.mem_nhds hz₀))
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
    exact h.2.contDiffAt (range_mem_nhds_isInteriorPoint hz₀')
  obtain ⟨U, hU, hwU, hev, -⟩ :=
    thickened.exists_isOpen_eventually_forall_graphCoordInCharts hA hτ hR hw hγ hb hu
  -- Near `(c₀, u₀)`, the derivative of the slice is given by the chain rule.
  have hchain : ∀ᶠ q in 𝓝 (c₀, u₀),
      (ContinuousLinearMap.snd ℝ _ _).comp ((fderiv ℝ (G q.1) (ψ' q.2)).comp (fderiv ℝ ψ' q.2)) =
        fderiv ℝ (fun u ↦ extChartAt I y₀ (thickened.chartRead A α q.1
          ((τ α).fiberTransport (thickened.chartBase A α q.1)
            (lift ((extChartAt I' z₀).symm u))))) q.2 := by
    filter_upwards [continuousAt_fst.eventually hev,
      continuousAt_snd.eventually (hψ'1.continuousAt.eventually_mem
        (hU.mem_nhds (hψ'u₀ ▸ hwU))),
      continuousAt_snd.eventually ((hψ'1.eventually (by simp)).mono fun u h ↦
        h.differentiableAt one_ne_zero)] with q hq hqU hqd
    have hfe : (fun u ↦ extChartAt I y₀ (thickened.chartRead A α q.1
        ((τ α).fiberTransport (thickened.chartBase A α q.1)
          (lift ((extChartAt I' z₀).symm u))))) = fun u ↦ (G q.1 (ψ' u)).2 :=
      funext fun u ↦ thickened.extChartAt_chartRead_fiberTransport α (τ α) R y₀ q.1 _
    rw [hfe]
    exact (hasFDerivAt_snd.comp _ (((hq _ hqU).1.1.differentiableAt (by simp)).hasFDerivAt.comp _
      hqd.hasFDerivAt)).fderiv.symm
  refine ContinuousAt.congr ?_ hchain
  refine continuousAt_const.clm_comp (ContinuousAt.clm_comp ?_
    (((hψ'1.fderiv_right (m := 0) (by norm_num)).continuousAt).comp
      (f := fun q : thickened Jfam g n β A × E' ↦ q.2) (x := (c₀, u₀)) continuousAt_snd))
  -- The derivatives of the graph coordinates converge along every sequence `(c k, u k)`.
  have := firstCountableTopology_thickened (Jfam := Jfam) (g := g) (n := n) (β := β)
    (Finset.ne_empty_of_mem α.property)
  rw [ContinuousAt, tendsto_nhds_iff_seq_tendsto]
  intro x hx
  obtain ⟨U', hU', hwU', hC1, -, hD⟩ :=
    thickened.exists_isOpen_tendstoUniformlyOn_fderiv_graphCoordInCharts hJ hA hτ hR hw hγ hb hu
      ((continuous_fst.tendsto _).comp hx)
  have hψx : Filter.Tendsto (fun k ↦ ψ' (x k).2) Filter.atTop (𝓝[U'] (ψ z₀)) := by
    have h := (hψ'u₀ ▸ hψ'1.continuousAt.tendsto).comp ((continuous_snd.tendsto _).comp hx)
    exact tendsto_nhdsWithin_iff.2 ⟨h, h.eventually_mem (hU'.mem_nhds hwU')⟩
  have hlim := hD.tendsto_comp
    ((hC1.continuousOn_fderiv_of_isOpen hU' le_rfl).continuousWithinAt hwU') hψx
  dsimp only
  rw [hψ'u₀]
  exact hlim

open scoped TauCeti.ComplexManifold in
/-- **The map read in the chart along a fibre transport has continuous slice derivatives**, for
the lift of the normalization of a representative. Let `Jfam` be the frozen family of a smooth
family of almost complex structures, let the charts of all the data of `A` have unfoldings, let
`x₀` be a thickened map, and let `σ` be a partial diffeomorphism from `B × ℂ` to the smooth locus
of the family of the chart of `α`, over the base, with source a box `V ×ˢ D` such that
`x₀.b α ∈ V`. Let `Z` be an open set of the normalization of `x₀` such that, for `z ∈ Z`,
`x₀.φ α z` is not a flag point and its lift `α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)`
lies in the target of `σ`. Then for every `z₀ ∈ Z`, with `c₀` the class of `x₀`, the family
`f (c, z) = thickened.chartRead A α c (σ.fiberTransport (thickened.chartBase A α c) (lift z))`
has slices `f (c, ·)` differentiable at `z` for every `(c, z)` near `(c₀, z₀)`, whose
differentials, read in the tangent coordinates at `(c₀, z₀)` and `f (c₀, z₀)`, are continuous at
`(c₀, z₀)`. -/
theorem thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport_mk
    (hJ : ∃ K : ContMDiffAlmostComplexStructureFamily I M 𝓘(ℝ, P) P ⊤, K.freezeSmooth = Jfam)
    (hA : ∀ γ : A, γ.val.chart.HasUnfoldings) (α : A) (x₀ : ThickenedMap Jfam β A)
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
      MDifferentiableAt 𝓘(ℝ, ℂ) I (fun z ↦ thickened.chartRead A α q.1
        (σ.fiberTransport (thickened.chartBase A α q.1)
          (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)))) q.2) ∧
    ContinuousAt (fun q ↦ inTangentCoordinates 𝓘(ℝ, ℂ) I Prod.snd
      (fun q : thickened Jfam g n β A × (Σ i, x₀.curve.X i) ↦ thickened.chartRead A α q.1
        (σ.fiberTransport (thickened.chartBase A α q.1)
          (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α q.2))))
      (fun q ↦ mfderiv 𝓘(ℝ, ℂ) I (fun z ↦ thickened.chartRead A α q.1
        (σ.fiberTransport (thickened.chartBase A α q.1)
          (α.val.chart.normalizationLift (x₀.b α) (x₀.φ α z)))) q.2)
      (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀, z₀) q)
      (CategoryTheory.ObjectProperty.IsoClasses.mk x₀ hx₀, z₀) := by
  refine thickened.eventually_mdifferentiableAt_and_continuousAt_mfderiv_chartRead_fiberTransport
    hJ hA α hV (by rwa [thickened.chartBase_mk]) hs hσ hZ
    ((α.val.chart.continuousOn_normalizationLift (x₀.b α)).comp
      (x₀.φ α).contMDiff_real.continuous.continuousOn hZf) hZσ (fun z hz ↦ ?_) hz₀
    BoundarylessManifold.isInteriorPoint
  -- The fibre coordinate of the lift is smooth off the flag points, by the unfoldings.
  have hL := ((hA α).unfolding (x₀.b α)).contMDiffAt_normalizationLift (hZf z hz)
  exact ((contMDiffAt_snd.comp z ((σ.symm.contMDiffAt (by simpa using hZσ z hz)).comp z
    (hL.comp z ((x₀.φ α).contMDiff_real z)))).of_le (by simp)).contMDiffWithinAt

end Derivative

end StableMap

end SymplecticGeometry

end
