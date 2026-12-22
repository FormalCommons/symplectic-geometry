/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.ChartRead
public import SymplecticGeometry.Geometry.Symplectic.StableMap.NormalizationLift
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.SkewStructure
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import SymplecticGeometry.Geometry.Symplectic.Floer.Chart
import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Extension
import SymplecticGeometry.Topology.UniformSpace.HeineCantor

/-!
# Graph coordinates along a fibre chart

For a datum `α` of a nonempty finite set `A` of thickening data, a point `c` of the thickened space
of `A` and a point `y` of the smooth locus of the family of the chart of `α` over
`thickened.chartBase A α c`, the image of `c` in the charts has exactly one point,
`thickened.graphPoint A α c y` of `Thickening/ChartRead.lean`, whose `α`-coordinate is the image
of `y` in the total space. This file studies how that point moves with `c` along a fibre chart,
as a step of the `C¹` regularity along the chart in the proof of [Pardon2016], Theorem 9.2.10,
which the library proves through fibre charts in place of the route of [Pardon2016],
Proposition B.11.5.

* `SymplecticGeometry.StableMap.thickened.snd_graphPoint_mem_smoothLocus`: over the base, no
  `γ`-coordinate of `graphPoint A α c y` is a node (from
  `ThickenedMap.chartPoint_mem_smoothLocus_iff`).
* `SymplecticGeometry.StableMap.thickened.graphCoord A α σ c w`: the graph coordinates `W_c w`
  along a fibre chart `σ : B × ℂ → Y` of the family of `α`, such as
  `NodalCurveFamily.exists_fibreChart` gives: the point `graphPoint A α c (σ (b, w))` with
  `b = chartBase A α c`. Its first coordinate is the map `u` read in the chart, and its
  `γ`-coordinates are the points `v_γ w` of the charts of the other data. Over the base, these lie
  in the smooth locus of the family of `γ` (`thickened.snd_graphCoord_mem_smoothLocus`), where a
  fibre chart of that family reads them in `ℂ`. Where `σ (b, w)` lies over `b`, the
  `α`-coordinate is that point itself, which `σ` reads as `w` (`thickened.snd_graphCoord_self`).

For the topology of the thickened space, from `thickened.continuousAt_graphPoint`:

* `SymplecticGeometry.StableMap.thickened.continuousAt_graphCoord`: `(c, w) ↦ W_c w` is jointly
  continuous where `chartBase A α c` and `w` lie in the box of `σ`, and
  `SymplecticGeometry.StableMap.thickened.continuousAt_graphCoord_of_mem_source`: the same where
  `(chartBase A α c, w)` lies in the source of a partial diffeomorphism `σ` over the base.
* `SymplecticGeometry.StableMap.thickened.eventually_forall_graphCoord_mem` and
  `SymplecticGeometry.StableMap.thickened.tendstoUniformlyOn_graphCoord`: on a compact set `K` of
  the box, the maps `W_c` stay in any open set that contains `W_{c₀} '' K` for `c` near `c₀`, and
  every reading `Φ ∘ W_c`, by a map `Φ` into a uniform space continuous on such an open set,
  converges uniformly on `K` as `c → c₀`. With `Φ` a chart of `M` on the first coordinate, or a
  map continuous on the smooth locus of the family of `γ` on the `γ`-coordinate
  (`thickened.tendstoUniformlyOn_snd_graphCoord`, which uses
  `thickened.snd_graphCoord_mem_smoothLocus`), this is the local uniform convergence of
  all the components of `W_c`; along a sequence `c k → c₀` it follows by composition with the
  sequence.

The `γ`-coordinates are holomorphic, since the isomorphism `x.φ γ` of a representative is. For a
chart `c` of stable curves, an isomorphism `φ` from a marked curve to the fibre of `c` over
`b` and a partial diffeomorphism `σ` from `B × ℂ` to the smooth locus over the base, let
`ψ z = (σ.symm (c.normalizationLift b (φ z))).2`; with `c = γ.val.chart`, `b = x.b γ` and
`φ = x.φ γ` this is `v_γ` read on the normalization of `x`. Where `φ z` is not a flag point and
its lift lies in the target of `σ`, `ψ` is real differentiable at `z`, with differential that of
the lift read in `σ` after that of `φ`
(`SymplecticGeometry.CurveChart.mdifferentiableAt_snd_symm_normalizationLift_comp` and
`SymplecticGeometry.CurveChart.mfderiv_snd_symm_normalizationLift_comp`, in
`StableMap/NormalizationLift.lean`), and:

* `SymplecticGeometry.CurveChart.isComplexLinear_mfderiv_snd_symm_normalizationLift_comp`: the
  differential of `ψ` is complex linear, from multiplication by `i` to the fibre structure read
  in `σ` at `(b, ψ z)`, which `SymplecticGeometry.StableMap.fibreStructureInCharts` takes on the
  `γ`-component;
* `SymplecticGeometry.CurveChart.coe_verticalDeriv_mfderiv_eq_verticalDerivInChart`: the vertical
  differential of the lift after `dφ` is that of `σ` at `(b, ψ z)` after `dψ`, and
  `SymplecticGeometry.CurveChart.pullback_eq_relativeFormInChart_comp`: hence the pullback of a
  relative form along `φ` is the form read in `σ` after `dψ`, which is how the perturbation term
  of the thickened equation is read in fibre charts.

These follow from the same statements for the lift alone, in `StableMap/NormalizationLift.lean`,
and the complex linearity of the differential of `φ`
(`TauCeti.NodalGluing.Iso.realMFDeriv_I_smul`).

The thickened equation, read in these coordinates, starts from its form as complex linearity,
`SymplecticGeometry.StableMap.ThickenedMap.isComplexLinear_mfderiv_add_sum_pullback` of
`StableMap/Thickening.lean`: `du` plus the sum of the pullbacks of the perturbations is complex
linear, from multiplication by `i` to `J_p` at `x.u z`. For fibre charts `σ γ` of all the data,
points `b₀ γ` of their bases and a point `y₀` of `M`, the coordinates have names:

* `SymplecticGeometry.StableMap.ThickenedMap.fibreCoordinates x σ`: the map `v = (v_γ)_γ`, whose
  `γ`-component is `ψ` above for `c = γ.val.chart`, `b = x.b γ` and `φ = x.φ γ`;
* `SymplecticGeometry.StableMap.ThickenedMap.uInChart x y₀`: the map `u' = extChartAt I y₀ ∘ x.u`;
* `SymplecticGeometry.StableMap.ThickenedMap.chartParameter x b₀`: the parameter `q` of the skew
  structure in charts made of the coordinates of the `x.b γ` in the charts at the `b₀ γ`, the
  vectors `x.e` and the parameter `x.p`.

Then:

* `SymplecticGeometry.StableMap.ThickenedMap.isComplexLinear_mvfderiv_add_perturbationInCharts`:
  `du' + λ ∘ dv` is complex linear, from multiplication by `i` to `J_p` read in the chart at
  `y₀` (`TauCeti.Floer.almostComplexInChartAt`), where `λ` is the perturbation term read in
  these charts at `q` (`SymplecticGeometry.StableMap.perturbationInCharts`). The pullbacks
  become `λ ∘ dv` by `CurveChart.pullback_eq_relativeFormInChart_comp`. The tangent coordinates
  of the chart at `y₀` are the derivative of `extChartAt I y₀` (`mvfderiv_extChartAt_comp`), and
  they carry `J_p` to its reading in the chart
  (`TauCeti.Floer.isComplexLinear_continuousLinearMapAt_almostComplexInChartAt`).

Together these say that the pair `(v, u')` is holomorphic for the skew structure of the data:

* `SymplecticGeometry.StableMap.ThickenedMap.mdifferentiableAt_prodMk_inCharts`: `z ↦ (v z, u' z)`
  is real differentiable at such a point `z`, as `v` and `u'` are
  (`SymplecticGeometry.StableMap.ThickenedMap.mdifferentiableAt_fibreCoordinates` and
  `SymplecticGeometry.StableMap.ThickenedMap.mdifferentiableAt_uInChart`);
* `SymplecticGeometry.StableMap.ThickenedMap.isComplexLinear_mvfderiv_skewStructureInCharts`: its
  differential is complex linear, from multiplication by `i` to
  `SymplecticGeometry.StableMap.skewStructureInCharts` at the parameter `q` and the point
  `(v z, u' z)`. Complex linearity into the skew structure
  splits into the two statements above
  (`SymplecticGeometry.StableMap.isComplexLinear_skewStructure_iff`). This is Gromov's graph
  construction ([McDuffSalamon2012], Section 8.1), with the coordinates `v` of the curve in the
  place of the identity of a Riemann surface.

The graph coordinates themselves are then holomorphic on the disc of `σ α`. Read them in charts
by maps `R γ` on the total spaces of the families that are the fibre coordinates of the `σ γ` on
their targets, and by the chart of `M` at `y₀`
(`SymplecticGeometry.StableMap.thickened.graphCoordInCharts`). On the normalization of a
representative `x` of `c`, `ψ_α z = ((σ α).symm (normalizationLift (x.b α) (x.φ α z))).2` is a
local diffeomorphism where the chart of `α` has an unfolding at `x.b α`
(`CurveChart.Unfolding.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp`), and:

* `SymplecticGeometry.StableMap.thickened.graphCoordInCharts_comp_eventuallyEq`: near such a
  point `z`, the graph coordinates in charts after `ψ_α` are `(v, u')`, by
  `thickened.graphPoint_mk`; so near `ψ_α z` they are `(v, u')` after the local inverse of `ψ_α`
  (`SymplecticGeometry.StableMap.thickened.graphCoordInCharts_eventuallyEq_comp_localInverse`).
* `SymplecticGeometry.StableMap.thickened.differentiableAt_graphCoordInCharts` and
  `SymplecticGeometry.StableMap.thickened.isComplexLinear_fderiv_graphCoordInCharts`: the graph
  coordinates in charts are real differentiable at `ψ_α z`, and their differential there is
  complex linear from the fibre structure read in `σ α` to the skew structure of the data at
  their value. The differential of the local inverse is the inverse of that of `ψ_α`, hence
  complex linear from the fibre structure to multiplication by `i`
  (`TauCeti.IsComplexLinear.symm`); composed with the differential of `(v, u')`, no
  inhomogeneous term is left.

Where the charts of all the data have unfoldings, `v` is smooth as well
(`SymplecticGeometry.StableMap.ThickenedMap.contMDiffAt_fibreCoordinates`, and
`SymplecticGeometry.StableMap.ThickenedMap.contMDiffAt_uInChart` for `u'`), and so on a whole
neighbourhood:

* `SymplecticGeometry.StableMap.thickened.contDiffAt_graphCoordInCharts`: the graph coordinates in
  charts are smooth at `ψ_α z`;
* `thickened.eventually_contDiffAt_and_isComplexLinear_fderiv_graphCoordInCharts_mk`:
  near `ψ_α z` they are smooth with complex linear differential, since the hypotheses at `z` hold
  near `z` and every nearby point is `ψ_α` of a point near `z`.

For the thickened space itself, `SymplecticGeometry.StableMap.thickened.chartParameter A b₀ c` is
made of the points `thickened.chartBase A γ c` read in charts, the Kuranishi maps and the
parameter of `c`, so it is `x.chartParameter b₀` for any representative `x` of `c`. It is
continuous where the points `thickened.chartBase A γ c` lie in the charts at the `b₀ γ`
(`SymplecticGeometry.StableMap.thickened.continuousOn_chartParameter`).
`SymplecticGeometry.StableMap.thickened.exists_eq_snd_symm_normalizationLift` finds, for a point
`w` of the fibre chart whose graph coordinates lie in the fibre charts and the chart of `M`, a
point `z` of the normalization of any representative with `w = ψ_α z` where the hypotheses
above hold, so that
`thickened.eventually_contDiffAt_and_isComplexLinear_fderiv_graphCoordInCharts`
states the result in terms of `c` alone.

The same hypotheses at one point `(c₀, w₀)` give them on a whole product of neighbourhoods,
when the charts of all the data have unfoldings everywhere:

* `SymplecticGeometry.StableMap.thickened.graphCoordInCharts_mem_chartsSource`: under these
  hypotheses at `(c, w)`, the parameter in charts of `c` and the value at `w` of the graph
  coordinates in charts lie in `SymplecticGeometry.StableMap.chartsSource`, where the skew
  structure in charts is defined;
* `SymplecticGeometry.StableMap.thickened.exists_isOpen_eventually_forall_graphCoordInCharts`:
  there is one open set `U ∋ w₀` such that, for every `c` near `c₀`, the graph coordinates of `c`
  in charts are smooth and holomorphic at every point of `U` with values as above, and they
  converge to those of `c₀` uniformly on every compact subset of `U`. A closed disc around `w₀`
  on which the hypotheses hold at `c₀` keeps them for `c` near `c₀`
  (`thickened.eventually_forall_graphCoord_mem`), and the uniform convergence is
  `SymplecticGeometry.StableMap.thickened.tendstoUniformlyOn_graphCoordInCharts`, the case of
  `thickened.tendstoUniformlyOn_graphCoord` for the reading in charts, which is continuous on the
  open set where the hypotheses hold
  (`SymplecticGeometry.NodalCurveFamily.continuousOn_image_target_of_forall_eq_snd_symm`).
* `SymplecticGeometry.StableMap.thickened.exists_fibreCharts_graphCoordInCharts`: the charts
  that this needs at `(c₀, w₀)` exist for any fibre chart `σα` of the family of `α` whose source
  holds `(thickened.chartBase A α c₀, w₀)`: a fibre chart (`NodalCurveFamily.exists_fibreChart`)
  around each `γ`-coordinate of `W_{c₀} w₀`, which lies in the smooth locus, with `σα` at `α`;
  its fibre coordinate extended from the smooth locus (`Function.extend`) as `R γ`; and the
  charts at `thickened.chartBase A γ c₀` and at the first coordinate.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 8.1, for the graph construction, due to Gromov.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Theorem 9.2.10 and Proposition B.11.5.
-/

public noncomputable section

open scoped Manifold ContDiff Topology
open TauCeti

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type}
  {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

/-- **No coordinate of the point over `y` is a node**: for `y` in the fibre over
`thickened.chartBase A α c`, the `γ`-coordinate of the point over `y` lies in the smooth locus of
the family of the chart of `γ`, for every datum `γ` of `A`. For a representative, that point comes
from a point of the normalization whose `α`-coordinate is not a node, hence which is not a flag
point (`ThickenedMap.chartPoint_mem_smoothLocus_iff`). -/
theorem thickened.snd_graphPoint_mem_smoothLocus (α : A) {c : thickened Jfam g n β A}
    {y : α.val.chart.Y}
    (hy : α.val.chart.family.proj (α.val.chart.family.incl y) = thickened.chartBase A α c)
    (γ : A) : (thickened.graphPoint A α c y).2 γ ∈ γ.val.chart.family.smoothLocus := by
  have hmem := thickened.graphPoint_mem α hy
  have hα := thickened.snd_graphPoint_self α hy
  induction c using CategoryTheory.ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [graph_mk] at hmem
  obtain ⟨z, hz⟩ := x.mem_chartImage_iff.mp hmem
  rw [← hz] at hα ⊢
  dsimp only at hα ⊢
  exact (x.chartPoint_mem_smoothLocus_iff γ z).mpr
    ((x.chartPoint_mem_smoothLocus_iff α z).mp
      (α.val.chart.family.mem_smoothLocus_iff.mpr ⟨y, hα.symm⟩))

variable (A) in
/-- **The graph coordinates along a fibre chart.** For a map `σ : B × ℂ → Y` to the smooth locus
of the family of the chart of a datum `α`, such as a fibre chart of
`NodalCurveFamily.exists_fibreChart`, the graph coordinates `W_c w` of a point `c` of the
thickened space at `w ∈ ℂ` are the point of the image of `c` in the charts over
`σ (thickened.chartBase A α c, w)`. Its first coordinate is the map read in the chart
(`thickened.fst_graphCoord`); its `γ`-coordinates are the points of the charts of the other data
over that point; where `σ (thickened.chartBase A α c, w)` lies over `thickened.chartBase A α c`,
its `α`-coordinate is that point itself (`thickened.snd_graphCoord_self`). -/
def thickened.graphCoord (α : A) (σ : α.val.chart.B × ℂ → α.val.chart.Y)
    (c : thickened Jfam g n β A) (w : ℂ) : M × ((γ : A) → γ.val.chart.X) :=
  thickened.graphPoint A α c (σ (thickened.chartBase A α c, w))

theorem thickened.graphCoord_def (α : A) (σ : α.val.chart.B × ℂ → α.val.chart.Y)
    (c : thickened Jfam g n β A) (w : ℂ) :
    thickened.graphCoord A α σ c w =
      thickened.graphPoint A α c (σ (thickened.chartBase A α c, w)) :=
  (rfl)

/-- The first coordinate of the graph coordinates is the map read in the chart, through `σ`. -/
@[simp]
theorem thickened.fst_graphCoord (α : A) (σ : α.val.chart.B × ℂ → α.val.chart.Y)
    (c : thickened Jfam g n β A) (w : ℂ) :
    (thickened.graphCoord A α σ c w).1 =
      thickened.chartRead A α c (σ (thickened.chartBase A α c, w)) := by
  rw [graphCoord_def, fst_graphPoint]

/-- The graph coordinates lie in the image in the charts where `σ` lies over the base. -/
theorem thickened.graphCoord_mem (α : A) {σ : α.val.chart.B × ℂ → α.val.chart.Y}
    {c : thickened Jfam g n β A} {w : ℂ}
    (hσ : α.val.chart.family.proj (α.val.chart.family.incl (σ (thickened.chartBase A α c, w))) =
      thickened.chartBase A α c) :
    thickened.graphCoord A α σ c w ∈ (graph Jfam β A c).2.1 := by
  rw [graphCoord_def]
  exact thickened.graphPoint_mem α hσ

/-- **The `α`-coordinate of the graph coordinates is the point itself**: where `σ` lies over the
base, the `α`-coordinate of `W_c w` is `σ (thickened.chartBase A α c, w)`, which the inverse of a
fibre chart `σ` reads as `w`. -/
theorem thickened.snd_graphCoord_self (α : A) {σ : α.val.chart.B × ℂ → α.val.chart.Y}
    {c : thickened Jfam g n β A} {w : ℂ}
    (hσ : α.val.chart.family.proj (α.val.chart.family.incl (σ (thickened.chartBase A α c, w))) =
      thickened.chartBase A α c) :
    (thickened.graphCoord A α σ c w).2 α =
      α.val.chart.family.incl (σ (thickened.chartBase A α c, w)) := by
  rw [graphCoord_def]
  exact thickened.snd_graphPoint_self α hσ

/-- **No coordinate of the graph coordinates is a node**: where `σ` lies over the base, the
`γ`-coordinate `v_γ w` of `W_c w` lies in the smooth locus of the family of the chart of `γ`, for
every datum `γ` of `A`, so that a fibre chart of that family can read it. -/
theorem thickened.snd_graphCoord_mem_smoothLocus (α : A) {σ : α.val.chart.B × ℂ → α.val.chart.Y}
    {c : thickened Jfam g n β A} {w : ℂ}
    (hσ : α.val.chart.family.proj (α.val.chart.family.incl (σ (thickened.chartBase A α c, w))) =
      thickened.chartBase A α c) (γ : A) :
    (thickened.graphCoord A α σ c w).2 γ ∈ γ.val.chart.family.smoothLocus := by
  rw [graphCoord_def]
  exact thickened.snd_graphPoint_mem_smoothLocus α hσ γ

section Continuity

/-! ### Continuity and uniform convergence -/

variable [TopologicalSpace P]

/-- **The graph coordinates are jointly continuous.** Let `σ : B × ℂ → Y` be continuous on a box
`V ×ˢ D` of open sets and lie over the base there, as a fibre chart of
`NodalCurveFamily.exists_fibreChart` does. Then `(c, w) ↦ thickened.graphCoord A α σ c w` is
continuous at every `(c, w)` with `thickened.chartBase A α c ∈ V` and `w ∈ D`. -/
theorem thickened.continuousAt_graphCoord (α : A) {V : Set α.val.chart.B} {D : Set ℂ}
    (hV : IsOpen V) (hD : IsOpen D) {σ : α.val.chart.B × ℂ → α.val.chart.Y}
    (hσc : ContinuousOn σ (V ×ˢ D))
    (hσ : ∀ q ∈ V ×ˢ D, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {c : thickened Jfam g n β A} {w : ℂ} (hc : thickened.chartBase A α c ∈ V) (hw : w ∈ D) :
    ContinuousAt (fun q : thickened Jfam g n β A × ℂ ↦ thickened.graphCoord A α σ q.1 q.2)
      (c, w) := by
  have hT : Continuous fun q : thickened Jfam g n β A × ℂ ↦ (thickened.chartBase A α q.1, q.2) :=
    ((thickened.continuous_chartBase α).comp continuous_fst).prodMk continuous_snd
  have hN : (fun q : thickened Jfam g n β A × ℂ ↦ (thickened.chartBase A α q.1, q.2)) ⁻¹'
      (V ×ˢ D) ∈ 𝓝 (c, w) :=
    hT.continuousAt.preimage_mem_nhds ((hV.prod hD).mem_nhds ⟨hc, hw⟩)
  simp_rw [graphCoord_def]
  refine thickened.continuousAt_graphPoint α continuousAt_fst
    ((hσc.continuousAt ((hV.prod hD).mem_nhds ⟨hc, hw⟩)).comp
      (f := fun q : thickened Jfam g n β A × ℂ ↦ (thickened.chartBase A α q.1, q.2))
      hT.continuousAt) ?_
  filter_upwards [hN] with q hq
  exact hσ _ hq

/-- **The graph coordinates are jointly continuous at a point of the source of a partial
diffeomorphism.** Let `σ` be a partial diffeomorphism from `B × ℂ` to the smooth locus of the
family of the chart of `α` that lies over the base on its source. Then
`(c, w) ↦ thickened.graphCoord A α σ c w` is continuous at every `(c, w)` such that
`(thickened.chartBase A α c, w)` lies in the source of `σ`. -/
theorem thickened.continuousAt_graphCoord_of_mem_source (α : A)
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {c : thickened Jfam g n β A} {w : ℂ} (hcw : (thickened.chartBase A α c, w) ∈ σ.source) :
    ContinuousAt (fun q : thickened Jfam g n β A × ℂ ↦ thickened.graphCoord A α σ q.1 q.2)
      (c, w) := by
  obtain ⟨V, D, hV, hD, hcV, hwD, hVD⟩ := isOpen_prod_iff.mp σ.open_source _ _ hcw
  exact thickened.continuousAt_graphCoord α hV hD (σ.contMDiffOn.continuousOn.mono hVD)
    (fun q hq ↦ hσ q (hVD hq)) hcV hwD

/-- **The graph coordinates stay close on compact sets.** With `σ` as in
`thickened.continuousAt_graphCoord`, let `K ⊆ D` be compact and `thickened.chartBase A α c₀ ∈ V`.
If `O` is an open set that contains `W_{c₀} w` for every `w ∈ K`, then `W_c w ∈ O` for every
`w ∈ K` and every `c` near `c₀`. -/
theorem thickened.eventually_forall_graphCoord_mem (α : A) {V : Set α.val.chart.B} {D : Set ℂ}
    (hV : IsOpen V) (hD : IsOpen D) {σ : α.val.chart.B × ℂ → α.val.chart.Y}
    (hσc : ContinuousOn σ (V ×ˢ D))
    (hσ : ∀ q ∈ V ×ˢ D, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {c₀ : thickened Jfam g n β A} (hc₀ : thickened.chartBase A α c₀ ∈ V) {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ D) {O : Set (M × ((γ : A) → γ.val.chart.X))} (hO : IsOpen O)
    (hKO : ∀ w ∈ K, thickened.graphCoord A α σ c₀ w ∈ O) :
    ∀ᶠ c in 𝓝 c₀, ∀ w ∈ K, thickened.graphCoord A α σ c w ∈ O :=
  hK.eventually_forall_of_forall_eventually fun w hw ↦
    (thickened.continuousAt_graphCoord α hV hD hσc hσ hc₀ (hKD hw)).eventually_mem
      (hO.mem_nhds (hKO w hw))

/-- **The graph coordinates converge uniformly on compact sets.** With `σ` as in
`thickened.continuousAt_graphCoord`, let `K ⊆ D` be compact and `thickened.chartBase A α c₀ ∈ V`,
and let `Φ` be a map from `M × ((γ : A) → γ.val.chart.X)` to a uniform space, continuous on an
open set `O` that contains `W_{c₀} w` for every `w ∈ K`. Then `Φ ∘ W_c` converges to
`Φ ∘ W_{c₀}` uniformly on `K` as `c` tends to `c₀`. To read a `γ`-coordinate in a fibre chart of
the family of `γ`, take for `O` the points whose `γ`-coordinate lies in its domain; every
`v_γ w` lies in the smooth locus (`thickened.snd_graphCoord_mem_smoothLocus`), and
`thickened.tendstoUniformlyOn_snd_graphCoord` treats a map continuous on all of it. -/
theorem thickened.tendstoUniformlyOn_graphCoord (α : A) {V : Set α.val.chart.B} {D : Set ℂ}
    (hV : IsOpen V) (hD : IsOpen D) {σ : α.val.chart.B × ℂ → α.val.chart.Y}
    (hσc : ContinuousOn σ (V ×ˢ D))
    (hσ : ∀ q ∈ V ×ˢ D, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {c₀ : thickened Jfam g n β A} (hc₀ : thickened.chartBase A α c₀ ∈ V) {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ D) {E : Type*} [UniformSpace E]
    {O : Set (M × ((γ : A) → γ.val.chart.X))} (hO : IsOpen O)
    {Φ : M × ((γ : A) → γ.val.chart.X) → E} (hΦ : ContinuousOn Φ O)
    (hKO : ∀ w ∈ K, thickened.graphCoord A α σ c₀ w ∈ O) :
    TendstoUniformlyOn (fun c w ↦ Φ (thickened.graphCoord A α σ c w))
      (fun w ↦ Φ (thickened.graphCoord A α σ c₀ w)) (𝓝 c₀) K := by
  let s : Set (thickened Jfam g n β A) := thickened.chartBase A α ⁻¹' V ∩
    {c | ∀ w ∈ K, thickened.graphCoord A α σ c w ∈ O}
  have hs : s ∈ 𝓝 c₀ :=
    Filter.inter_mem ((thickened.continuous_chartBase α).continuousAt.preimage_mem_nhds
      (hV.mem_nhds hc₀)) (thickened.eventually_forall_graphCoord_mem α hV hD hσc hσ hc₀ hK hKD
        hO hKO)
  have h := hK.tendstoUniformlyOn_nhdsWithin_of_continuousOn
    (f := fun c w ↦ Φ (thickened.graphCoord A α σ c w)) (s := s) ?_ (mem_of_mem_nhds hs)
  · rwa [nhdsWithin_eq_nhds.mpr hs] at h
  · rintro ⟨c, w⟩ ⟨hc, hw⟩
    exact ((hΦ.continuousAt (hO.mem_nhds (hc.2 w hw))).comp
      (f := fun q : thickened Jfam g n β A × ℂ ↦ thickened.graphCoord A α σ q.1 q.2)
      (thickened.continuousAt_graphCoord α hV hD hσc hσ hc.1 (hKD hw))).continuousWithinAt

/-- **The `γ`-coordinates of the graph coordinates converge uniformly on compact sets.** With
`σ`, `K` and `c₀` as in `thickened.tendstoUniformlyOn_graphCoord`, let `γ` be a datum of `A` and
`Φ` a map from the total space of the chart of `γ` to a uniform space, continuous on the smooth
locus of its family. Then `w ↦ Φ (v_γ w)`, read in `W_c`, converges to its value at `c₀`
uniformly on `K` as `c` tends to `c₀`. The hypothesis on the open set of
`thickened.tendstoUniformlyOn_graphCoord` holds by `thickened.snd_graphCoord_mem_smoothLocus`. -/
theorem thickened.tendstoUniformlyOn_snd_graphCoord (α : A) {V : Set α.val.chart.B}
    {D : Set ℂ} (hV : IsOpen V) (hD : IsOpen D) {σ : α.val.chart.B × ℂ → α.val.chart.Y}
    (hσc : ContinuousOn σ (V ×ˢ D))
    (hσ : ∀ q ∈ V ×ˢ D, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {c₀ : thickened Jfam g n β A} (hc₀ : thickened.chartBase A α c₀ ∈ V) {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ D) (γ : A) {E : Type*} [UniformSpace E]
    {Φ : γ.val.chart.X → E} (hΦ : ContinuousOn Φ γ.val.chart.family.smoothLocus) :
    TendstoUniformlyOn (fun c w ↦ Φ ((thickened.graphCoord A α σ c w).2 γ))
      (fun w ↦ Φ ((thickened.graphCoord A α σ c₀ w).2 γ)) (𝓝 c₀) K :=
  have hγ : Continuous fun q : M × ((γ : A) → γ.val.chart.X) ↦ q.2 γ :=
    (continuous_apply γ).comp continuous_snd
  thickened.tendstoUniformlyOn_graphCoord α hV hD hσc hσ hc₀ hK hKD
    (γ.val.chart.family.isOpen_smoothLocus.preimage hγ) (hΦ.comp hγ.continuousOn fun _ ↦ id)
    fun _ hw ↦ thickened.snd_graphCoord_mem_smoothLocus α (hσ _ ⟨hc₀, hKD hw⟩) γ

end Continuity

end StableMap

namespace CurveChart

/-! ### The coordinates of a curve in a fibre chart

For a chart `c` of stable curves, an isomorphism `φ` from a marked curve to the fibre over `b`,
and a partial diffeomorphism `σ` from `B × ℂ` to the smooth locus over the base, the coordinate
`z ↦ (σ.symm (c.normalizationLift b (φ z))).2` reads the curve in `σ`. For a thickened map `x`
and a datum `γ`, with `c = γ.val.chart`, `b = x.b γ` and `φ = x.φ γ`, it is the coordinate
`v_γ` of the graph coordinates. -/

open TauCeti.NodalGluing

variable {g n r : ℕ} {c : CurveChart g n r}
  {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
    (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.B × ℂ) c.Y ∞}
  {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace ℂ (X i)]
  {d : FlagPairData ι Flag X} {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
  {φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking} {z : Σ i, X i}

/-- **The hypotheses on the coordinate of a curve in a fibre chart are open**: if `φ z` is not a
flag point and its lift lies in the target of `σ`, the same holds at every point near `z`. -/
theorem eventually_notMem_flagPointSet_and_normalizationLift_mem_target
    (hz : φ z ∉ flagPointSet (c.fibre b).data) (hzσ : c.normalizationLift b (φ z) ∈ σ.target) :
    ∀ᶠ z' in 𝓝 z, φ z' ∉ flagPointSet (c.fibre b).data ∧
      c.normalizationLift b (φ z') ∈ σ.target := by
  exact ((c.isOpen_compl_flagPointSet_inter_preimage_normalizationLift b σ.open_target).preimage
    φ.continuous).eventually_mem ⟨hz, hzσ⟩

variable (hσ : ∀ q ∈ σ.source, c.family.proj (c.family.incl (σ q)) = q.1)
include hσ

/-- **The coordinate of a curve in a fibre chart is holomorphic**: where `φ z` is not a flag
point and its lift lies in the target of a partial diffeomorphism `σ` over the base, the
differential at `z` of `ψ z = (σ.symm (c.normalizationLift b (φ z))).2` is complex linear, from
multiplication by `i` to the fibre structure read in `σ` at `(b, ψ z)`. -/
theorem isComplexLinear_mfderiv_snd_symm_normalizationLift_comp
    (hz : φ z ∉ flagPointSet (c.fibre b).data) (hzσ : c.normalizationLift b (φ z) ∈ σ.target) :
    TauCeti.IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      (c.family.verticalStructureInChart σ b (σ.symm (c.normalizationLift b (φ z))).2).toLinearMap
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
        (fun z ↦ (σ.symm (c.normalizationLift b (φ z))).2) z).toLinearMap := by
  rw [mfderiv_snd_symm_normalizationLift_comp hz hzσ, ContinuousLinearMap.toLinearMap_comp]
  refine (isComplexLinear_mfderiv_snd_symm_normalizationLift hσ hz hzσ).comp
    (TauCeti.isComplexLinear_of_apply fun v ↦ ?_)
  have h := φ.toIso.realMFDeriv_I_smul z v
  rw [Iso.realMFDeriv_def, AuxiliaryIso.coe_toIso] at h
  exact h

/-- **The vertical differential of a curve in a fibre chart**: where `φ z` is not a flag point
and its lift lies in the target of a partial diffeomorphism `σ` over the base, the vertical
differential of the lift at `φ z` after the differential of `φ` is the vertical differential of
`σ` at `(b, ψ z)` after the differential of `ψ z = (σ.symm (c.normalizationLift b (φ z))).2`.
Both sides are read in the tangent space of the smooth locus, at the lift and at `σ (b, ψ z)`,
which are the same point (`CurveChart.apply_mk_snd_symm_normalizationLift`). -/
theorem coe_verticalDeriv_mfderiv_eq_verticalDerivInChart
    (hz : φ z ∉ flagPointSet (c.fibre b).data) (hzσ : c.normalizationLift b (φ z) ∈ σ.target)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    (c.verticalDeriv b (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v) :
        TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
          (c.normalizationLift b (φ z))) =
      (c.family.verticalDerivInChart σ (b, (σ.symm (c.normalizationLift b (φ z))).2)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z ↦ (σ.symm (c.normalizationLift b (φ z))).2) z v) :
        TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
          (σ (b, (σ.symm (c.normalizationLift b (φ z))).2))) := by
  rw [mfderiv_snd_symm_normalizationLift_comp hz hzσ, ContinuousLinearMap.comp_apply]
  exact coe_verticalDeriv_eq_verticalDerivInChart hσ hz hzσ _

/-- **The pullback of a relative form in a fibre chart**: where `φ z` is not a flag point and its
lift lies in the target of a partial diffeomorphism `σ` over the base, the pullback of a relative
form `η` along `φ` at `z` is `η` read in `σ` at `(b, ψ z)` after the differential of
`ψ z = (σ.symm (c.normalizationLift b (φ z))).2`. -/
theorem pullback_eq_relativeFormInChart_comp {F H : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] (η : c.family.RelativeForms I M)
    (u : (Σ i, X i) → M) (hz : φ z ∉ flagPointSet (c.fibre b).data)
    (hzσ : c.normalizationLift b (φ z) ∈ σ.target) :
    c.pullback η φ u z =
      c.family.relativeFormInChart I M σ (b, (σ.symm (c.normalizationLift b (φ z))).2) (u z) η ∘ₗ
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (fun z ↦ (σ.symm (c.normalizationLift b (φ z))).2) z).toLinearMap := by
  obtain ⟨hq, hy⟩ := c.apply_mk_snd_symm_normalizationLift hσ hz hzσ
  -- The values of `η` at the lift and at `σ (b, w)`, the same point, on equal vectors.
  have key : ∀ y (_ : σ (b, (σ.symm (c.normalizationLift b (φ z))).2) = y)
      (a : c.family.verticalSpace y)
      (a' : c.family.verticalSpace (σ (b, (σ.symm (c.normalizationLift b (φ z))).2))),
      (a : TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) y) =
        (a' : TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
          (σ (b, (σ.symm (c.normalizationLift b (φ z))).2))) →
      η (y, u z) a = η (σ (b, (σ.symm (c.normalizationLift b (φ z))).2), u z) a' := by
    rintro _ rfl a a' h
    rw [Subtype.ext h]
  ext v
  rw [pullback_apply]
  -- The right side is the composite applied to `v`, a vector of the tangent space at `z.2`, which
  -- is that at `z` only by definition, so `LinearMap.comp_apply` does not rewrite it.
  exact (key _ hy _ _ ((coe_verticalDeriv_mfderiv_eq_verticalDerivInChart hσ hz hzσ v).trans
    (congrArg Subtype.val (NodalCurveFamily.verticalDerivInChart_apply hσ hq _)))).trans
    (NodalCurveFamily.relativeFormInChart_apply hσ hq (u z) η _).symm

end CurveChart

namespace StableMap

namespace ThickenedMap

/-! ### The thickened equation in charts

The thickened equation of a thickened map `x` says that the antilinear part of `du` plus the sum
of the antilinear parts of the pullbacks of the perturbations vanishes. Since the antilinear part
is additive, this says that `du` plus the sum of the pullbacks is complex linear
(`ThickenedMap.isComplexLinear_mfderiv_add_sum_pullback`). Reading the
pullbacks in fibre charts `σ γ` (`CurveChart.pullback_eq_relativeFormInChart_comp`) and `M` in the
chart at `y₀`, it says that `du' + λ ∘ dv` is complex linear, where `u'` is `x.u` read in the
chart, `v = (v_γ)_γ` are the coordinates of the curve in the fibre charts and `λ` is the
perturbation term read in these charts (`SymplecticGeometry.StableMap.perturbationInCharts`). -/

open TauCeti.NodalGluing
open scoped TauCeti.ComplexManifold

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type}
  {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

/-- **The coordinates of the curve in fibre charts.** For a thickened map `x` and partial
diffeomorphisms `σ γ` from `B × ℂ` to the smooth loci of the chart families of the data `γ`, the
map `v` on the normalization of `x` whose `γ`-component at `z` is the `ℂ`-coordinate in `σ γ` of
the lift of `x.φ γ z` to the normalization of the fibre over `x.b γ`. -/
def fibreCoordinates (x : ThickenedMap Jfam β A)
    (σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞) :
    (Σ i, x.curve.X i) → A → ℂ :=
  fun z γ ↦ ((σ γ).symm (γ.val.chart.normalizationLift (x.b γ) (x.φ γ z))).2

theorem fibreCoordinates_def (x : ThickenedMap Jfam β A)
    (σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞) :
    x.fibreCoordinates σ =
      fun z γ ↦ ((σ γ).symm (γ.val.chart.normalizationLift (x.b γ) (x.φ γ z))).2 :=
  (rfl)

@[simp]
theorem fibreCoordinates_apply (x : ThickenedMap Jfam β A)
    (σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞)
    (z : Σ i, x.curve.X i) (γ : A) :
    x.fibreCoordinates σ z γ =
      ((σ γ).symm (γ.val.chart.normalizationLift (x.b γ) (x.φ γ z))).2 :=
  (rfl)

/-- **A thickened map read in a chart of `M`.** The map `u'` on the normalization of a thickened
map `x` that sends `z` to the image of `x.u z` in the extended chart of `M` at `y₀`. -/
def uInChart (x : ThickenedMap Jfam β A) (y₀ : M) : (Σ i, x.curve.X i) → F :=
  extChartAt I y₀ ∘ x.u

theorem uInChart_def (x : ThickenedMap Jfam β A) (y₀ : M) :
    x.uInChart y₀ = extChartAt I y₀ ∘ x.u :=
  (rfl)

@[simp]
theorem uInChart_apply (x : ThickenedMap Jfam β A) (y₀ : M) (z : Σ i, x.curve.X i) :
    x.uInChart y₀ z = extChartAt I y₀ (x.u z) :=
  (rfl)

/-- **The parameter of a thickened map in charts.** For a thickened map `x` and points `b₀ γ` of
the bases of the charts of the data `γ`, the parameter of the skew structure in charts given by
the coordinates of the points `x.b γ` in the extended charts at `b₀ γ`, the vectors `x.e` and
the parameter `x.p`. -/
def chartParameter (x : ThickenedMap Jfam β A) (b₀ : (γ : A) → γ.val.chart.B) :
    ChartParameter A P :=
  ((fun γ ↦ extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ) (x.b γ)), x.e, x.p)

theorem chartParameter_def (x : ThickenedMap Jfam β A) (b₀ : (γ : A) → γ.val.chart.B) :
    x.chartParameter b₀ =
      ((fun γ ↦ extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ) (x.b γ)), x.e, x.p) :=
  (rfl)

@[simp]
theorem fst_chartParameter_apply (x : ThickenedMap Jfam β A) (b₀ : (γ : A) → γ.val.chart.B)
    (γ : A) :
    (x.chartParameter b₀).1 γ = extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ) (x.b γ) :=
  (rfl)

@[simp]
theorem fst_snd_chartParameter (x : ThickenedMap Jfam β A) (b₀ : (γ : A) → γ.val.chart.B) :
    (x.chartParameter b₀).2.1 = x.e :=
  (rfl)

@[simp]
theorem snd_snd_chartParameter (x : ThickenedMap Jfam β A) (b₀ : (γ : A) → γ.val.chart.B) :
    (x.chartParameter b₀).2.2 = x.p :=
  (rfl)

/-- **The coordinates of the curve in fibre charts are differentiable.** Let `x` be a thickened
map, `σ γ` partial diffeomorphisms from `B × ℂ` to the smooth loci of the chart families of the
data `γ`, and `z` a point of the normalization such that, for every `γ`, `x.φ γ z` is not a
flag point and its lift lies in the target of `σ γ`. Then `x.fibreCoordinates σ` is real
differentiable at `z`. -/
theorem mdifferentiableAt_fibreCoordinates (x : ThickenedMap Jfam β A)
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    {z : Σ i, x.curve.X i}
    (hz : ∀ γ, x.φ γ z ∉ flagPointSet (γ.val.chart.fibre (x.b γ)).data)
    (hzσ : ∀ γ, γ.val.chart.normalizationLift (x.b γ) (x.φ γ z) ∈ (σ γ).target) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, A → ℂ) (x.fibreCoordinates σ) z :=
  mdifferentiableAt_pi_space.2 fun γ ↦
    CurveChart.mdifferentiableAt_snd_symm_normalizationLift_comp (hz γ) (hzσ γ)

/-- **A thickened map read in a chart of `M` is differentiable.** If `x.u z` lies in the source
of the extended chart at `y₀`, then `x.uInChart y₀` is real differentiable at `z`. -/
theorem mdifferentiableAt_uInChart (x : ThickenedMap Jfam β A) {y₀ : M}
    {z : Σ i, x.curve.X i} (hu : x.u z ∈ (extChartAt I y₀).source) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) (x.uInChart y₀) z :=
  (mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I])).comp z
    (x.contMDiff_u.mdifferentiableAt (by simp))

/-- **The thickened equation in fibre charts and a chart of `M`.** Let `x` be a thickened map,
`σ γ` partial diffeomorphisms from `B × ℂ` to the smooth loci of the chart families of the data
`γ` over the base, `b₀ γ` points of their bases and `y₀` a point of `M`. Let `z` be a point of
the normalization such that, for every `γ`, `x.φ γ z` is not a flag point, its lift lies in the
target of `σ γ` and `x.b γ` lies in the source of the extended chart at `b₀ γ`, and such that
`x.u z` lies in the source of the extended chart at `y₀`. Write `u' = x.uInChart y₀`,
`v = x.fibreCoordinates σ` and `q = x.chartParameter b₀`. Then
`du' z + perturbationInCharts σ b₀ y₀ q (v z, u' z) ∘ dv z` is complex linear, from
multiplication by `i` to `J_{x.p}` read in the chart at `y₀` at `u' z`. -/
theorem isComplexLinear_mvfderiv_add_perturbationInCharts
    [FiniteDimensional ℝ F] (x : ThickenedMap Jfam β A)
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ γ : A, ∀ q ∈ (σ γ).source,
      γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1)
    {b₀ : (γ : A) → γ.val.chart.B} {y₀ : M} {z : Σ i, x.curve.X i}
    (hz : ∀ γ, x.φ γ z ∉ flagPointSet (γ.val.chart.fibre (x.b γ)).data)
    (hzσ : ∀ γ, γ.val.chart.normalizationLift (x.b γ) (x.φ γ z) ∈ (σ γ).target)
    (hb : ∀ γ, x.b γ ∈ (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).source)
    (hu : x.u z ∈ (extChartAt I y₀).source) :
    IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      (Floer.almostComplexInChartAt I y₀ (fun p ↦ (Jfam p).almostComplexStructureAt)
        (x.p, x.uInChart y₀ z)).toLinearMap
      (mvfderiv 𝓘(ℝ, ℂ) (x.uInChart y₀) z +
        perturbationInCharts σ b₀ y₀ (x.chartParameter b₀)
          (x.fibreCoordinates σ z, x.uInChart y₀ z) ∘L
        mvfderiv 𝓘(ℝ, ℂ) (x.fibreCoordinates σ) z).toLinearMap := by
  set T := (trivializationAt F (TangentSpace I) y₀).continuousLinearMapAt ℝ (x.u z)
  have hv := x.mdifferentiableAt_fibreCoordinates hz hzσ
  -- The operator of the statement is `T` after `du` plus the sum of the pullbacks, and `T` carries
  -- `J_p` at `x.u z` to its reading in the chart at `y₀`.
  refine (congrArg (IsComplexLinear _ _) ?_).mpr
    ((Floer.isComplexLinear_continuousLinearMapAt_almostComplexInChartAt
      (J := fun p ↦ (Jfam p).almostComplexStructureAt) hu x.p).comp
      (x.isComplexLinear_mfderiv_add_sum_pullback z))
  ext w
  rw [ContinuousLinearMap.coe_coe, add_apply, uInChart_def,
    mvfderiv_extChartAt_comp (x.contMDiff_u.mdifferentiableAt (by simp)) hu,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, perturbationInCharts_apply]
  dsimp only
  -- The right side is applied to a vector of the tangent space at `z`, which is that at `z.2`
  -- only by definition, so `rw` does not apply `comp_apply`, `add_apply` and `sum_apply` there.
  refine Eq.trans ?_ (LinearMap.comp_apply (T : TangentSpace I (x.u z) →ₗ[ℝ] F) _ w).symm
  refine Eq.trans ?_ (congrArg T (LinearMap.add_apply _ _ w)).symm
  refine Eq.trans ?_ (congrArg (fun a ↦ T (_ + a)) (LinearMap.sum_apply _ _ w)).symm
  rw [map_add, map_sum, TauCeti.mfderiv_sigma x.u z.2, Function.comp_apply,
    PartialEquiv.left_inv _ hu]
  congr 1
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  rw [TauCeti.mvfderiv_apply_apply hv, fst_chartParameter_apply, PartialEquiv.left_inv _ (hb γ),
    fibreCoordinates_def,
    CurveChart.pullback_eq_relativeFormInChart_comp (hσ γ) _ _ (hz γ) (hzσ γ),
    mvfderiv_eq_mfderiv]
  -- The same: `LinearMap.comp_apply` does not rewrite the composite applied to `w`.
  rfl

/-- **The coordinates of a thickened map in charts are differentiable.** Let `x` be a thickened
map, `σ γ` partial diffeomorphisms from `B × ℂ` to the smooth loci of the chart families of
the data `γ`, `y₀` a point of `M`, and `z` a point of the normalization such that, for every `γ`,
`x.φ γ z` is not a flag point and its lift lies in the target of `σ γ`, and such that `x.u z`
lies in the source of the extended chart at `y₀`. Then `z ↦ (v z, u' z)` is real differentiable
at `z`, where `v = x.fibreCoordinates σ` and `u' = x.uInChart y₀`. -/
theorem mdifferentiableAt_prodMk_inCharts (x : ThickenedMap Jfam β A)
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    {y₀ : M} {z : Σ i, x.curve.X i}
    (hz : ∀ γ, x.φ γ z ∉ flagPointSet (γ.val.chart.fibre (x.b γ)).data)
    (hzσ : ∀ γ, γ.val.chart.normalizationLift (x.b γ) (x.φ γ z) ∈ (σ γ).target)
    (hu : x.u z ∈ (extChartAt I y₀).source) :
    MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, (A → ℂ) × F)
      (fun z ↦ (x.fibreCoordinates σ z, x.uInChart y₀ z)) z :=
  (x.mdifferentiableAt_fibreCoordinates hz hzσ).prodMk_space (x.mdifferentiableAt_uInChart hu)

/-- **The coordinates of the curve in fibre charts are smooth** where the charts have unfoldings:
with `σ` and `z` as in `ThickenedMap.mdifferentiableAt_fibreCoordinates`, the `σ γ` over the base,
and an unfolding of the chart of every datum `γ` at `x.b γ`, the map `x.fibreCoordinates σ` is
smooth at `z`. -/
theorem contMDiffAt_fibreCoordinates (x : ThickenedMap Jfam β A)
    (w : ∀ γ : A, γ.val.chart.Unfolding (x.b γ))
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ γ : A, ∀ q ∈ (σ γ).source,
      γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1)
    {z : Σ i, x.curve.X i}
    (hz : ∀ γ, x.φ γ z ∉ flagPointSet (γ.val.chart.fibre (x.b γ)).data)
    (hzσ : ∀ γ, γ.val.chart.normalizationLift (x.b γ) (x.φ γ z) ∈ (σ γ).target) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, A → ℂ) ∞ (x.fibreCoordinates σ) z :=
  contMDiffAt_pi_module_iff.2 fun γ ↦
    ((w γ).isLocalDiffeomorphAt_snd_symm_normalizationLift_comp (hσ γ) (x.φ γ) (hz γ)
      (hzσ γ)).contMDiffAt

/-- **A thickened map read in a chart of `M` is smooth.** If `x.u z` lies in the source of the
extended chart at `y₀`, then `x.uInChart y₀` is smooth at `z`. -/
theorem contMDiffAt_uInChart (x : ThickenedMap Jfam β A) {y₀ : M}
    {z : Σ i, x.curve.X i} (hu : x.u z ∈ (extChartAt I y₀).source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, F) ∞ (x.uInChart y₀) z :=
  (contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])).comp z (x.contMDiff_u z)

/-- **The coordinates of a thickened map in charts are holomorphic for the skew structure.** With
the notation and hypotheses of
`SymplecticGeometry.StableMap.ThickenedMap.isComplexLinear_mvfderiv_add_perturbationInCharts`,
the differential at `z` of `z ↦ (v z, u' z)` is complex linear, from multiplication by `i` to the
skew structure of the data read in charts
(`SymplecticGeometry.StableMap.skewStructureInCharts`) at the parameter `q` and the point
`(v z, u' z)`. This is the graph construction of Gromov, as in [McDuffSalamon2012], Section
8.1, for the coordinates of the curve in fibre charts in place of the identity of a Riemann
surface. -/
theorem isComplexLinear_mvfderiv_skewStructureInCharts
    [FiniteDimensional ℝ F] (x : ThickenedMap Jfam β A)
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ γ : A, ∀ q ∈ (σ γ).source,
      γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1)
    {b₀ : (γ : A) → γ.val.chart.B} {y₀ : M} {z : Σ i, x.curve.X i}
    (hz : ∀ γ, x.φ γ z ∉ flagPointSet (γ.val.chart.fibre (x.b γ)).data)
    (hzσ : ∀ γ, γ.val.chart.normalizationLift (x.b γ) (x.φ γ z) ∈ (σ γ).target)
    (hb : ∀ γ, x.b γ ∈ (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).source)
    (hu : x.u z ∈ (extChartAt I y₀).source) :
    IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      (skewStructureInCharts Jfam σ b₀ y₀ (x.chartParameter b₀)
        (x.fibreCoordinates σ z, x.uInChart y₀ z)).toLinearMap
      (mvfderiv 𝓘(ℝ, ℂ) (fun z ↦ (x.fibreCoordinates σ z, x.uInChart y₀ z)) z).toLinearMap := by
  have hv := x.mdifferentiableAt_fibreCoordinates hz hzσ
  have hu' := x.mdifferentiableAt_uInChart hu
  rw [skewStructureInCharts_def]
  refine (isComplexLinear_skewStructure_iff _).2 ⟨?_, ?_⟩
  · refine isComplexLinear_of_apply fun a ↦ funext fun γ ↦ ?_
    -- The `γ`-component of the derivative is the derivative of `ψ_γ`.
    have e : ∀ a, (mvfderiv 𝓘(ℝ, ℂ) (fun z ↦ (x.fibreCoordinates σ z, x.uInChart y₀ z)) z a).1 γ =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
          (fun z ↦ ((σ γ).symm (γ.val.chart.normalizationLift (x.b γ) (x.φ γ z))).2) z a :=
      fun a ↦ by
        rw [hv.mvfderiv_prodMk_apply hu']
        exact (mvfderiv_apply_apply hv a γ).trans (DFunLike.congr_fun (mvfderiv_eq_mfderiv _ z) a)
    refine (e _).trans ((CurveChart.isComplexLinear_mfderiv_snd_symm_normalizationLift_comp
      (hσ γ) (hz γ) (hzσ γ)).apply a |>.trans ?_)
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, fibreStructureInCharts_apply,
      fst_chartParameter_apply, PartialEquiv.left_inv _ (hb γ)]
    -- The point `(v z, u' z).1 γ` is `ψ_γ z` by `fibreCoordinates_apply`, but `rw` cannot rewrite
    -- it: the derivative beside it is typed by the tangent space at that point.
    exact congrArg _ (e a).symm
  · refine (congrArg (IsComplexLinear _ _) (LinearMap.ext fun a ↦ ?_)).mpr
      (x.isComplexLinear_mvfderiv_add_perturbationInCharts hσ hz hzσ hb hu)
    -- Both sides are the second component of the derivative plus the perturbation term after the
    -- first, applied to a vector of the tangent space at `z`, which is `ℂ` only by definition.
    exact congrArg (fun p ↦ p.2 + perturbationInCharts σ b₀ y₀ _ _ p.1)
      (hv.mvfderiv_prodMk_apply hu' a)

end ThickenedMap

/-! ### The graph coordinates in charts

For a thickened map `x` of the class `c`, a datum `α` and fibre charts `σ γ` of all the data,
the graph coordinates `W_c` along `σ α` are read in charts by a map `R γ` on the total space of
the family of `γ` that is the fibre coordinate of `σ γ` on its target, and by the extended chart
of `M` at `y₀` (`thickened.graphCoordInCharts`). On the normalization of `x`, the fibre
coordinate `ψ_α z = ((σ α).symm (normalizationLift (x.b α) (x.φ α z))).2` is a local
diffeomorphism where the chart of `α` has an unfolding at `x.b α`
(`CurveChart.Unfolding.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp`), and `W_c ∘ ψ_α`
read in charts is `(v, u')`, with `v = x.fibreCoordinates σ` and `u' = x.uInChart y₀`
(`thickened.graphCoordInCharts_comp_eventuallyEq`). So `W_c` read in charts is `(v, u')` after
the local inverse of `ψ_α`, and it is holomorphic, from the fibre structure read in `σ α` to the
skew structure of the data, since both `(v, u')` and the local inverse are. -/

section GraphCoordInCharts

open TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type}
  {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

variable (A) in
/-- **The graph coordinates read in charts.** For a map `σ : B × ℂ → Y` to the smooth locus of
the family of the chart of a datum `α`, maps `R γ` from the total spaces of the families of the
data `γ` to `ℂ` and a point `y₀` of `M`, the map that sends `w ∈ ℂ` to the graph coordinates
`W_c w` of `c` along `σ`, with each `γ`-coordinate read by `R γ` and the first coordinate read
in the extended chart of `M` at `y₀`. -/
def thickened.graphCoordInCharts (α : A) (σ : α.val.chart.B × ℂ → α.val.chart.Y)
    (R : (γ : A) → γ.val.chart.X → ℂ) (y₀ : M) (c : thickened Jfam g n β A) :
    ℂ → (A → ℂ) × F :=
  fun w ↦ ((fun γ ↦ R γ ((thickened.graphCoord A α σ c w).2 γ)),
    extChartAt I y₀ (thickened.graphCoord A α σ c w).1)

theorem thickened.graphCoordInCharts_def (α : A) (σ : α.val.chart.B × ℂ → α.val.chart.Y)
    (R : (γ : A) → γ.val.chart.X → ℂ) (y₀ : M) (c : thickened Jfam g n β A) :
    thickened.graphCoordInCharts A α σ R y₀ c =
      fun w ↦ ((fun γ ↦ R γ ((thickened.graphCoord A α σ c w).2 γ)),
        extChartAt I y₀ (thickened.graphCoord A α σ c w).1) :=
  (rfl)

@[simp]
theorem thickened.graphCoordInCharts_apply (α : A) (σ : α.val.chart.B × ℂ → α.val.chart.Y)
    (R : (γ : A) → γ.val.chart.X → ℂ) (y₀ : M) (c : thickened Jfam g n β A) (w : ℂ) :
    thickened.graphCoordInCharts A α σ R y₀ c w =
      ((fun γ ↦ R γ ((thickened.graphCoord A α σ c w).2 γ)),
        extChartAt I y₀ (thickened.graphCoord A α σ c w).1) :=
  (rfl)

/-- **The graph coordinates in charts along the fibre coordinate.** Let `x` be a thickened map,
`α` a datum, `σ γ` partial diffeomorphisms from `B × ℂ` to the smooth loci of the chart families
of the data `γ`, with `σ α` over the base, `R γ` maps on the total spaces of those families that
agree with `y ↦ ((σ γ).symm y).2` on the targets of the `σ γ`, and `z` a point of the
normalization such that, for every `γ`, `x.φ γ z` is not a flag point and its lift lies in the
target of `σ γ`. Then near `z`, the graph coordinates of the class `c` of `x` along `σ α` read in
charts (`thickened.graphCoordInCharts`), after
`ψ_α z' = ((σ α).symm (normalizationLift (x.b α) (x.φ α z'))).2`, are
`z' ↦ (x.fibreCoordinates σ z', x.uInChart y₀ z')`. -/
theorem thickened.graphCoordInCharts_comp_eventuallyEq (x : ThickenedMap Jfam β A)
    (hx : Finite (CategoryTheory.Aut x)) (α : A)
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ q ∈ (σ α).source, α.val.chart.family.proj (α.val.chart.family.incl (σ α q)) = q.1)
    {R : (γ : A) → γ.val.chart.X → ℂ}
    (hR : ∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2)
    (y₀ : M) {z : Σ i, x.curve.X i}
    (hz : ∀ γ, x.φ γ z ∉ flagPointSet (γ.val.chart.fibre (x.b γ)).data)
    (hzσ : ∀ γ, γ.val.chart.normalizationLift (x.b γ) (x.φ γ z) ∈ (σ γ).target) :
    (fun z' ↦ thickened.graphCoordInCharts A α (σ α) R y₀
        (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)
        ((σ α).symm (α.val.chart.normalizationLift (x.b α) (x.φ α z'))).2) =ᶠ[𝓝 z]
      fun z' ↦ (x.fibreCoordinates σ z', x.uInChart y₀ z') := by
  filter_upwards [Filter.eventually_all.2 fun γ ↦
    CurveChart.eventually_notMem_flagPointSet_and_normalizationLift_mem_target (hz γ) (hzσ γ)]
    with z' hz'
  obtain ⟨-, hy⟩ := α.val.chart.apply_mk_snd_symm_normalizationLift hσ (hz' α).1 (hz' α).2
  -- Near `z`, the point of `σ α` at `ψ_α z'` is the lift of `x.φ α z'`, which is the point of
  -- `z'` in the chart of `α`, so `W_c (ψ_α z')` is the point of the representative at `z'`.
  have hW : thickened.graphCoord A α (σ α) (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)
      ((σ α).symm (α.val.chart.normalizationLift (x.b α) (x.φ α z'))).2 =
        (x.u z', fun γ ↦ x.chartPoint γ z') := by
    rw [thickened.graphCoord_def, thickened.chartBase_mk, hy]
    refine thickened.graphPoint_mk α x hx ?_
    rw [x.chartPoint_def, α.val.chart.incl_normalizationLift (x.b α) (hz' α).1]
  rw [thickened.graphCoordInCharts_apply, hW, ThickenedMap.uInChart_apply]
  refine Prod.ext (funext fun γ ↦ ?_) rfl
  dsimp only
  rw [ThickenedMap.fibreCoordinates_apply, x.chartPoint_def,
    ← γ.val.chart.incl_normalizationLift (x.b γ) (hz' γ).1]
  exact hR γ _ (hz' γ).2

/-- **The graph coordinates in charts are `(v, u')` after the local inverse of `ψ_α`.** With the
notation and hypotheses of `thickened.graphCoordInCharts_comp_eventuallyEq`, if `ψ_α` is a local
diffeomorphism at `z` with local inverse `s`, then near `ψ_α z` the graph coordinates in charts
are `z' ↦ (x.fibreCoordinates σ z', x.uInChart y₀ z')` after `s`. -/
theorem thickened.graphCoordInCharts_eventuallyEq_comp_localInverse (x : ThickenedMap Jfam β A)
    (hx : Finite (CategoryTheory.Aut x)) (α : A)
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ q ∈ (σ α).source, α.val.chart.family.proj (α.val.chart.family.incl (σ α q)) = q.1)
    {R : (γ : A) → γ.val.chart.X → ℂ}
    (hR : ∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2)
    (y₀ : M) {z : Σ i, x.curve.X i}
    (hz : ∀ γ, x.φ γ z ∉ flagPointSet (γ.val.chart.fibre (x.b γ)).data)
    (hzσ : ∀ γ, γ.val.chart.normalizationLift (x.b γ) (x.φ γ z) ∈ (σ γ).target)
    (hψ : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z' ↦ ((σ α).symm (α.val.chart.normalizationLift (x.b α) (x.φ α z'))).2) z) :
    thickened.graphCoordInCharts A α (σ α) R y₀
        (CategoryTheory.ObjectProperty.IsoClasses.mk x hx) =ᶠ[𝓝
        ((σ α).symm (α.val.chart.normalizationLift (x.b α) (x.φ α z))).2]
      (fun z' ↦ (x.fibreCoordinates σ z', x.uInChart y₀ z')) ∘ hψ.localInverse := by
  filter_upwards [hψ.tendsto_localInverse.eventually
      (thickened.graphCoordInCharts_comp_eventuallyEq x hx α hσ hR y₀ hz hzσ),
    hψ.localInverse_open_source.mem_nhds hψ.localInverse_mem_source] with w h1 h2
  rw [Function.comp_apply, ← h1, hψ.localInverse_right_inv h2]

/-- **The graph coordinates in charts are differentiable.** Let `x` be a thickened map, `α` a
datum whose chart has an unfolding `w` at `x.b α`, and `σ`, `R`, `y₀` and `z` as in
`thickened.graphCoordInCharts_comp_eventuallyEq`, with `x.u z` in the source of the extended
chart at `y₀`. Then the graph coordinates of the class `c` of `x` along `σ α` read in charts
(`thickened.graphCoordInCharts`) are real differentiable at
`ψ_α z = ((σ α).symm (normalizationLift (x.b α) (x.φ α z))).2`. -/
theorem thickened.differentiableAt_graphCoordInCharts (x : ThickenedMap Jfam β A)
    (hx : Finite (CategoryTheory.Aut x)) {α : A} (w : α.val.chart.Unfolding (x.b α))
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ q ∈ (σ α).source, α.val.chart.family.proj (α.val.chart.family.incl (σ α q)) = q.1)
    {R : (γ : A) → γ.val.chart.X → ℂ}
    (hR : ∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2)
    {y₀ : M} {z : Σ i, x.curve.X i}
    (hz : ∀ γ, x.φ γ z ∉ flagPointSet (γ.val.chart.fibre (x.b γ)).data)
    (hzσ : ∀ γ, γ.val.chart.normalizationLift (x.b γ) (x.φ γ z) ∈ (σ γ).target)
    (hu : x.u z ∈ (extChartAt I y₀).source) :
    DifferentiableAt ℝ
      (thickened.graphCoordInCharts A α (σ α) R y₀
        (CategoryTheory.ObjectProperty.IsoClasses.mk x hx))
      ((σ α).symm (α.val.chart.normalizationLift (x.b α) (x.φ α z))).2 := by
  have hψ := w.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp hσ (x.φ α) (hz α) (hzσ α)
  have hH := x.mdifferentiableAt_prodMk_inCharts hz hzσ hu
  rw [← hψ.localInverse_left_inv hψ.localInverse_mem_target] at hH
  rw [← mdifferentiableAt_iff_differentiableAt,
    (thickened.graphCoordInCharts_eventuallyEq_comp_localInverse x hx α hσ hR y₀ hz hzσ
      hψ).mdifferentiableAt_iff]
  exact hH.comp _ (hψ.mdifferentiableAt_localInverse (by simp))

/-- **The graph coordinates in charts are holomorphic.** With the notation and hypotheses of
`thickened.differentiableAt_graphCoordInCharts`, where now the condition on `σ γ` holds for
every datum `γ`, let also `b₀ γ` be points of the bases of the charts of the data with `x.b γ`
in the source of the extended chart at `b₀ γ`. Then the differential at `ψ_α z` of the graph
coordinates read in charts (`thickened.graphCoordInCharts`) is complex linear, from the fibre
structure read in `σ α` at `(x.b α, ψ_α z)` to the skew structure of the data read in charts
(`SymplecticGeometry.StableMap.skewStructureInCharts`) at the parameter `x.chartParameter b₀`
and the value of the graph coordinates in charts at `ψ_α z`. -/
theorem thickened.isComplexLinear_fderiv_graphCoordInCharts [FiniteDimensional ℝ F]
    (x : ThickenedMap Jfam β A) (hx : Finite (CategoryTheory.Aut x)) {α : A}
    (w : α.val.chart.Unfolding (x.b α))
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ γ : A, ∀ q ∈ (σ γ).source,
      γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1)
    {R : (γ : A) → γ.val.chart.X → ℂ}
    (hR : ∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2)
    {b₀ : (γ : A) → γ.val.chart.B} {y₀ : M} {z : Σ i, x.curve.X i}
    (hz : ∀ γ, x.φ γ z ∉ flagPointSet (γ.val.chart.fibre (x.b γ)).data)
    (hzσ : ∀ γ, γ.val.chart.normalizationLift (x.b γ) (x.φ γ z) ∈ (σ γ).target)
    (hb : ∀ γ, x.b γ ∈ (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).source)
    (hu : x.u z ∈ (extChartAt I y₀).source) :
    IsComplexLinear
      (α.val.chart.family.verticalStructureInChart (σ α) (x.b α)
        ((σ α).symm (α.val.chart.normalizationLift (x.b α) (x.φ α z))).2).toLinearMap
      (skewStructureInCharts Jfam σ b₀ y₀ (x.chartParameter b₀)
        (thickened.graphCoordInCharts A α (σ α) R y₀
          (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)
          ((σ α).symm (α.val.chart.normalizationLift (x.b α) (x.φ α z))).2)).toLinearMap
      (fderiv ℝ (thickened.graphCoordInCharts A α (σ α) R y₀
          (CategoryTheory.ObjectProperty.IsoClasses.mk x hx))
        ((σ α).symm (α.val.chart.normalizationLift (x.b α) (x.φ α z))).2).toLinearMap := by
  have hψ := w.isLocalDiffeomorphAt_snd_symm_normalizationLift_comp (hσ α) (x.φ α) (hz α) (hzσ α)
  have hsz := hψ.localInverse_left_inv hψ.localInverse_mem_target
  have hH := x.mdifferentiableAt_prodMk_inCharts hz hzσ hu
  rw [← hsz] at hH
  have hE := thickened.graphCoordInCharts_eventuallyEq_comp_localInverse x hx α (hσ α) hR y₀ hz
    hzσ hψ
  -- The differential of `(v, u')` is complex linear from multiplication by `i` to the skew
  -- structure, and that of the local inverse, the inverse of the differential of `ψ_α`, from the
  -- fibre structure to multiplication by `i`.
  have hs := (CurveChart.isComplexLinear_mfderiv_snd_symm_normalizationLift_comp (hσ α) (hz α)
    (hzσ α)).symm (e := (hψ.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv)
  -- The inverse of the differential of `ψ_α` is the differential of the local inverse.
  have hinv : (hψ.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.symm.toLinearMap =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) hψ.localInverse
        ((σ α).symm (α.val.chart.normalizationLift (x.b α) (x.φ α z))).2).toLinearMap := by
    rw [← ContinuousLinearEquiv.toLinearEquiv_symm,
      ← ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap,
      IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_symm_coe]
  rw [hinv] at hs
  -- The differential of `(v, u')` at the image of `ψ_α z` by the local inverse, which is `z`.
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, (A → ℂ) × F)
      (fun z' ↦ (x.fibreCoordinates σ z', x.uInChart y₀ z'))
      (hψ.localInverse ((σ α).symm (α.val.chart.normalizationLift (x.b α) (x.φ α z))).2) =
        mvfderiv 𝓘(ℝ, ℂ) (fun z' ↦ (x.fibreCoordinates σ z', x.uInChart y₀ z')) z := by
    rw [hsz, mvfderiv_eq_mfderiv]
  rw [hE.eq_of_nhds, hE.fderiv_eq, Function.comp_apply, hsz]
  refine (congrArg (IsComplexLinear _ _) (LinearMap.ext fun a ↦ ?_)).mpr
    ((x.isComplexLinear_mvfderiv_skewStructureInCharts hσ hz hzσ hb hu).comp hs)
  rw [ContinuousLinearMap.coe_coe, TauCeti.fderiv_comp_apply_eq_mfderiv hH
    (hψ.mdifferentiableAt_localInverse (by simp)), hd]
  -- The left side applies `mvfderiv` as a continuous linear map, the right side as a linear map,
  -- to a vector of a tangent space, where `rw [ContinuousLinearMap.coe_coe]` does not apply.
  exact (LinearMap.comp_apply _ _ a).symm

/-- **The graph coordinates in charts are smooth.** Let `x` be a thickened map whose class is `c`,
`α` a datum, `w` unfoldings of the charts of all the data `γ` at the points `x.b γ`, such as
`CurveChart.HasUnfoldings.unfolding` gives, and `σ`, `R`, `y₀` and `z` as in
`thickened.differentiableAt_graphCoordInCharts`, where now the condition on `σ γ` holds for every
datum `γ`. Then the graph coordinates of `c` along `σ α` read in charts
(`thickened.graphCoordInCharts`) are smooth at
`ψ_α z = ((σ α).symm (normalizationLift (x.b α) (x.φ α z))).2`. -/
theorem thickened.contDiffAt_graphCoordInCharts (x : ThickenedMap Jfam β A)
    (hx : Finite (CategoryTheory.Aut x)) {α : A} (w : ∀ γ : A, γ.val.chart.Unfolding (x.b γ))
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ γ : A, ∀ q ∈ (σ γ).source,
      γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1)
    {R : (γ : A) → γ.val.chart.X → ℂ}
    (hR : ∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2)
    {y₀ : M} {z : Σ i, x.curve.X i}
    (hz : ∀ γ, x.φ γ z ∉ flagPointSet (γ.val.chart.fibre (x.b γ)).data)
    (hzσ : ∀ γ, γ.val.chart.normalizationLift (x.b γ) (x.φ γ z) ∈ (σ γ).target)
    (hu : x.u z ∈ (extChartAt I y₀).source) :
    ContDiffAt ℝ ∞
      (thickened.graphCoordInCharts A α (σ α) R y₀
        (CategoryTheory.ObjectProperty.IsoClasses.mk x hx))
      ((σ α).symm (α.val.chart.normalizationLift (x.b α) (x.φ α z))).2 := by
  have hψ := (w α).isLocalDiffeomorphAt_snd_symm_normalizationLift_comp (hσ α) (x.φ α) (hz α)
    (hzσ α)
  have hH : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, (A → ℂ) × F) ∞
      (fun z' ↦ (x.fibreCoordinates σ z', x.uInChart y₀ z')) z :=
    (x.contMDiffAt_fibreCoordinates w hσ hz hzσ).prodMk_space (x.contMDiffAt_uInChart hu)
  rw [← hψ.localInverse_left_inv hψ.localInverse_mem_target] at hH
  rw [← contMDiffAt_iff_contDiffAt,
    (thickened.graphCoordInCharts_eventuallyEq_comp_localInverse x hx α (hσ α) hR y₀ hz hzσ
      hψ).contMDiffAt_iff]
  exact hH.comp _ hψ.contMDiffAt_localInverse

/-- **The graph coordinates in charts are smooth and holomorphic near `ψ_α z`.** With the notation
and hypotheses of `thickened.contDiffAt_graphCoordInCharts` and of
`thickened.isComplexLinear_fderiv_graphCoordInCharts`, at every point `w'` near
`ψ_α z = ((σ α).symm (normalizationLift (x.b α) (x.φ α z))).2` the graph coordinates `G` of the
class `c` of `x` along `σ α` read in charts (`thickened.graphCoordInCharts`) are smooth, and their
differential at `w'` is complex linear, from the fibre structure read in `σ α` at `(x.b α, w')` to
the skew structure of the data read in charts (`SymplecticGeometry.StableMap.skewStructureInCharts`)
at the parameter `x.chartParameter b₀` and the point `G w'`. The point `w'` is `ψ_α z'`, with `z'`
its image under the local inverse of `ψ_α`, near `z`, where the hypotheses at `z` still hold. -/
theorem thickened.eventually_contDiffAt_and_isComplexLinear_fderiv_graphCoordInCharts_mk
    [FiniteDimensional ℝ F] (x : ThickenedMap Jfam β A) (hx : Finite (CategoryTheory.Aut x))
    {α : A} (w : ∀ γ : A, γ.val.chart.Unfolding (x.b γ))
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ γ : A, ∀ q ∈ (σ γ).source,
      γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1)
    {R : (γ : A) → γ.val.chart.X → ℂ}
    (hR : ∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2)
    {b₀ : (γ : A) → γ.val.chart.B} {y₀ : M} {z : Σ i, x.curve.X i}
    (hz : ∀ γ, x.φ γ z ∉ flagPointSet (γ.val.chart.fibre (x.b γ)).data)
    (hzσ : ∀ γ, γ.val.chart.normalizationLift (x.b γ) (x.φ γ z) ∈ (σ γ).target)
    (hb : ∀ γ, x.b γ ∈ (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).source)
    (hu : x.u z ∈ (extChartAt I y₀).source) :
    ∀ᶠ w' in 𝓝 ((σ α).symm (α.val.chart.normalizationLift (x.b α) (x.φ α z))).2,
      ContDiffAt ℝ ∞ (thickened.graphCoordInCharts A α (σ α) R y₀
        (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)) w' ∧
      IsComplexLinear (α.val.chart.family.verticalStructureInChart (σ α) (x.b α) w').toLinearMap
        (skewStructureInCharts Jfam σ b₀ y₀ (x.chartParameter b₀)
          (thickened.graphCoordInCharts A α (σ α) R y₀
            (CategoryTheory.ObjectProperty.IsoClasses.mk x hx) w')).toLinearMap
        (fderiv ℝ (thickened.graphCoordInCharts A α (σ α) R y₀
          (CategoryTheory.ObjectProperty.IsoClasses.mk x hx)) w').toLinearMap := by
  have hψ := (w α).isLocalDiffeomorphAt_snd_symm_normalizationLift_comp (hσ α) (x.φ α) (hz α)
    (hzσ α)
  -- The hypotheses at `z` hold near `z`.
  have hev : ∀ᶠ z' in 𝓝 z, (∀ γ, x.φ γ z' ∉ flagPointSet (γ.val.chart.fibre (x.b γ)).data ∧
      γ.val.chart.normalizationLift (x.b γ) (x.φ γ z') ∈ (σ γ).target) ∧
      x.u z' ∈ (extChartAt I y₀).source :=
    (Filter.eventually_all.2 fun γ ↦
      CurveChart.eventually_notMem_flagPointSet_and_normalizationLift_mem_target (hz γ)
        (hzσ γ)).and
      (x.contMDiff_u.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source y₀).mem_nhds hu))
  filter_upwards [hψ.tendsto_localInverse.eventually hev,
    hψ.localInverse_open_source.mem_nhds hψ.localInverse_mem_source] with w' ⟨h1, h2⟩ h3
  rw [← hψ.localInverse_right_inv h3]
  exact ⟨thickened.contDiffAt_graphCoordInCharts x hx w hσ hR (fun γ ↦ (h1 γ).1)
      (fun γ ↦ (h1 γ).2) h2,
    thickened.isComplexLinear_fderiv_graphCoordInCharts x hx (w α) hσ hR (fun γ ↦ (h1 γ).1)
      (fun γ ↦ (h1 γ).2) hb h2⟩

/-! ### The graph coordinates in charts at the level of the thickened space -/

variable (A) in
/-- **The parameter in charts of a point of the thickened space.** For points `b₀ γ` of the bases
of the charts of the data `γ`, the coordinates of the points `thickened.chartBase A γ c` in the
extended charts at `b₀ γ`, the values of the Kuranishi maps at `c` and the parameter of `c`. On a
class it is the parameter `x.chartParameter b₀` of any representative `x`
(`thickened.chartParameter_mk`). -/
def thickened.chartParameter (b₀ : (γ : A) → γ.val.chart.B) (c : thickened Jfam g n β A) :
    ChartParameter A P :=
  ((fun γ ↦ extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ) (thickened.chartBase A γ c)),
    (fun γ ↦ kuranishi A γ c), thickened.param A c)

theorem thickened.chartParameter_def (b₀ : (γ : A) → γ.val.chart.B)
    (c : thickened Jfam g n β A) :
    thickened.chartParameter A b₀ c =
      ((fun γ ↦ extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ) (thickened.chartBase A γ c)),
        (fun γ ↦ kuranishi A γ c), thickened.param A c) :=
  (rfl)

@[simp]
theorem thickened.chartParameter_mk (b₀ : (γ : A) → γ.val.chart.B) (x : ThickenedMap Jfam β A)
    (hx : Finite (CategoryTheory.Aut x)) :
    thickened.chartParameter A b₀ (CategoryTheory.ObjectProperty.IsoClasses.mk x hx) =
      x.chartParameter b₀ := by
  simp only [thickened.chartParameter_def, thickened.chartBase_mk, kuranishi_mk,
    thickened.param_mk, ThickenedMap.chartParameter_def]

/-- **The parameter in charts is continuous** on the points `c` of the thickened space of a set of
data that is not empty whose points `thickened.chartBase A γ c` lie in the sources of the extended
charts at the `b₀ γ`. -/
theorem thickened.continuousOn_chartParameter [TopologicalSpace P] (hA : A ≠ ∅)
    (b₀ : (γ : A) → γ.val.chart.B) :
    ContinuousOn (thickened.chartParameter (Jfam := Jfam) (β := β) A b₀)
      {c | ∀ γ, thickened.chartBase A γ c ∈
        (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).source} := by
  refine ContinuousOn.prodMk (continuousOn_pi.2 fun γ ↦ ?_)
    ((continuous_pi fun γ ↦ continuous_kuranishi γ).prodMk
      (thickened.continuous_param_of_ne_empty hA)).continuousOn
  exact (continuousOn_extChartAt (b₀ γ)).comp (thickened.continuous_chartBase γ).continuousOn
    fun _ hc ↦ hc γ

/-- **Every coordinate of the graph coordinates lies in a fibre chart.** If `(b, w)` lies in the
source of `σ α`, with `b = thickened.chartBase A α c`, and `σ α (b, w)` lies over `b`, then the
`α`-coordinate of the graph coordinates of `c` at `w` lies in the image of the target of `σ α`;
so if every other `γ`-coordinate lies in the image of the target of `σ γ`, all of them do. -/
theorem thickened.snd_graphCoord_mem_image_target {c : thickened Jfam g n β A} {α : A}
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    {w : ℂ} (hw : (thickened.chartBase A α c, w) ∈ (σ α).source)
    (hσ : α.val.chart.family.proj (α.val.chart.family.incl (σ α (thickened.chartBase A α c, w))) =
      thickened.chartBase A α c)
    (hγ : ∀ γ, γ ≠ α → (thickened.graphCoord A α (σ α) c w).2 γ ∈
      γ.val.chart.family.incl '' (σ γ).target) (γ : A) :
    (thickened.graphCoord A α (σ α) c w).2 γ ∈ γ.val.chart.family.incl '' (σ γ).target := by
  rcases eq_or_ne γ α with rfl | h
  · exact ⟨_, (σ γ).map_source hw, (thickened.snd_graphCoord_self γ hσ).symm⟩
  · exact hγ γ h

/-- **A point of the fibre chart is the fibre coordinate of a point of the curve.** Let `x` be a
thickened map of the class `c`, `α` a datum, `σ γ` partial diffeomorphisms from `B × ℂ` to the
smooth loci of the chart families of the data `γ`, with `σ α` over the base, `y₀` a point of `M`,
and `w ∈ ℂ` with `(thickened.chartBase A α c, w)` in the source of `σ α`, such that the
`γ`-coordinate of the graph coordinates `W_c w` lies in the image of the target of `σ γ` for
every other datum `γ`, and their first coordinate lies in the source of the extended chart of `M`
at `y₀`. Then `w = ψ_α z` for a point `z` of the normalization of `x` such that, for every `γ`,
`x.φ γ z` is not a flag point and its lift lies in the target of `σ γ`, and such that `x.u z`
lies in the source of the extended chart at `y₀`. -/
theorem thickened.exists_eq_snd_symm_normalizationLift {c : thickened Jfam g n β A}
    (x : ThickenedMap Jfam β A) (hx : Finite (CategoryTheory.Aut x))
    (hc : CategoryTheory.ObjectProperty.IsoClasses.mk x hx = c) {α : A}
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ q ∈ (σ α).source, α.val.chart.family.proj (α.val.chart.family.incl (σ α q)) = q.1)
    {y₀ : M} {w : ℂ} (hw : (thickened.chartBase A α c, w) ∈ (σ α).source)
    (hγ : ∀ γ, γ ≠ α → (thickened.graphCoord A α (σ α) c w).2 γ ∈
      γ.val.chart.family.incl '' (σ γ).target)
    (hu : (thickened.graphCoord A α (σ α) c w).1 ∈ (extChartAt I y₀).source) :
    ∃ z : Σ i, x.curve.X i,
      (∀ γ, x.φ γ z ∉ flagPointSet (γ.val.chart.fibre (x.b γ)).data) ∧
      (∀ γ, γ.val.chart.normalizationLift (x.b γ) (x.φ γ z) ∈ (σ γ).target) ∧
      x.u z ∈ (extChartAt I y₀).source ∧
      ((σ α).symm (α.val.chart.normalizationLift (x.b α) (x.φ α z))).2 = w := by
  subst hc
  have hy : α.val.chart.family.proj (α.val.chart.family.incl
      (σ α (thickened.chartBase A α (CategoryTheory.ObjectProperty.IsoClasses.mk x hx), w))) =
      thickened.chartBase A α (CategoryTheory.ObjectProperty.IsoClasses.mk x hx) :=
    hσ _ hw
  have hmem := thickened.graphCoord_mem α hy
  have hα := thickened.snd_graphCoord_self α hy
  have hγ' := thickened.snd_graphCoord_mem_image_target hw hy hγ
  rw [graph_mk] at hmem
  obtain ⟨z, hz⟩ := x.mem_chartImage_iff.mp hmem
  rw [← hz] at hα hγ' hu
  rw [thickened.chartBase_mk] at hα hw
  dsimp only at hα hγ' hu
  -- `z` is not a flag point, since its point in the chart of `α` is not a node.
  have hzf : z ∉ flagPointSet x.curve.data :=
    (x.chartPoint_mem_smoothLocus_iff α z).mp
      (α.val.chart.family.mem_smoothLocus_iff.mpr ⟨_, hα.symm⟩)
  have hzγ : ∀ γ, x.φ γ z ∉ flagPointSet (γ.val.chart.fibre (x.b γ)).data := fun γ ↦
    (AuxiliaryIso.apply_mem_flagPointSet_iff _ _).not.mpr hzf
  -- The lift of `x.φ γ z` is the point of the smooth locus over the point of `z` in the chart.
  have hL : ∀ γ, γ.val.chart.family.incl (γ.val.chart.normalizationLift (x.b γ) (x.φ γ z)) =
      x.chartPoint γ z := fun γ ↦ by
    rw [γ.val.chart.incl_normalizationLift (x.b γ) (hzγ γ), x.chartPoint_def]
  have hLα : α.val.chart.normalizationLift (x.b α) (x.φ α z) = σ α (x.b α, w) :=
    α.val.chart.family.isOpenEmbedding_incl.injective ((hL α).trans hα)
  refine ⟨z, hzγ, fun γ ↦ ?_, hu, ?_⟩
  · obtain ⟨y, hyt, hyz⟩ := hγ' γ
    rwa [γ.val.chart.family.isOpenEmbedding_incl.injective ((hL γ).trans hyz.symm)]
  · rw [hLα]
    exact congrArg Prod.snd ((σ α).left_inv hw)

/-- **The graph coordinates in charts are smooth and holomorphic near a point.** Let `c` be a point
of the thickened space such that the chart of every datum `γ` has an unfolding at
`thickened.chartBase A γ c`, `α` a datum, `σ γ` partial
diffeomorphisms from `B × ℂ` to the smooth loci of the chart families of the data `γ` over the
base, `R`, `b₀` and `y₀` as in `thickened.isComplexLinear_fderiv_graphCoordInCharts`, with
`thickened.chartBase A γ c` in the source of the extended chart at `b₀ γ` for every `γ`, and
`w ∈ ℂ` as in `thickened.exists_eq_snd_symm_normalizationLift`. Then at every point `w'` near `w`
the graph coordinates `G` of `c` along `σ α` read in charts (`thickened.graphCoordInCharts`) are
smooth, and their differential at `w'` is complex linear, from the fibre structure read in `σ α`
at `(thickened.chartBase A α c, w')` to the skew structure of the data read in charts
(`SymplecticGeometry.StableMap.skewStructureInCharts`) at the parameter
`thickened.chartParameter A b₀ c` and the point `G w'`. -/
theorem thickened.eventually_contDiffAt_and_isComplexLinear_fderiv_graphCoordInCharts
    [FiniteDimensional ℝ F] (c : thickened Jfam g n β A)
    (hA : ∀ γ : A, γ.val.chart.Unfolding (thickened.chartBase A γ c)) {α : A}
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ γ : A, ∀ q ∈ (σ γ).source,
      γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1)
    {R : (γ : A) → γ.val.chart.X → ℂ}
    (hR : ∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2)
    {b₀ : (γ : A) → γ.val.chart.B} {y₀ : M} {w : ℂ}
    (hw : (thickened.chartBase A α c, w) ∈ (σ α).source)
    (hγ : ∀ γ, γ ≠ α → (thickened.graphCoord A α (σ α) c w).2 γ ∈
      γ.val.chart.family.incl '' (σ γ).target)
    (hb : ∀ γ, thickened.chartBase A γ c ∈
      (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).source)
    (hu : (thickened.graphCoord A α (σ α) c w).1 ∈ (extChartAt I y₀).source) :
    ∀ᶠ w' in 𝓝 w,
      ContDiffAt ℝ ∞ (thickened.graphCoordInCharts A α (σ α) R y₀ c) w' ∧
      IsComplexLinear (α.val.chart.family.verticalStructureInChart (σ α)
          (thickened.chartBase A α c) w').toLinearMap
        (skewStructureInCharts Jfam σ b₀ y₀ (thickened.chartParameter A b₀ c)
          (thickened.graphCoordInCharts A α (σ α) R y₀ c w')).toLinearMap
        (fderiv ℝ (thickened.graphCoordInCharts A α (σ α) R y₀ c) w').toLinearMap := by
  induction c using CategoryTheory.ObjectProperty.IsoClasses.ind with | h x hx => ?_
  obtain ⟨z, hz, hzσ, hzu, rfl⟩ :=
    thickened.exists_eq_snd_symm_normalizationLift x hx rfl (hσ α) hw hγ hu
  simp only [thickened.chartBase_mk] at hb ⊢
  rw [thickened.chartParameter_mk]
  exact thickened.eventually_contDiffAt_and_isComplexLinear_fderiv_graphCoordInCharts_mk x hx
    (fun γ ↦ thickened.chartBase_mk γ x hx ▸ hA γ) hσ hR hz hzσ hb hzu

/-- **The graph coordinates in charts lie where the skew structure is read in charts.** With `c`,
`α`, `σ`, `R`, `b₀`, `y₀` and `w` as in
`thickened.eventually_contDiffAt_and_isComplexLinear_fderiv_graphCoordInCharts`, the parameter
`thickened.chartParameter A b₀ c` and the value at `w` of the graph coordinates of `c` along
`σ α` read in charts form a point of `chartsSource P σ b₀ y₀`. -/
theorem thickened.graphCoordInCharts_mem_chartsSource {c : thickened Jfam g n β A} {α : A}
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ γ : A, ∀ q ∈ (σ γ).source,
      γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1)
    {R : (γ : A) → γ.val.chart.X → ℂ}
    (hR : ∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2)
    {b₀ : (γ : A) → γ.val.chart.B} {y₀ : M} {w : ℂ}
    (hw : (thickened.chartBase A α c, w) ∈ (σ α).source)
    (hγ : ∀ γ, γ ≠ α → (thickened.graphCoord A α (σ α) c w).2 γ ∈
      γ.val.chart.family.incl '' (σ γ).target)
    (hb : ∀ γ, thickened.chartBase A γ c ∈
      (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).source)
    (hu : (thickened.graphCoord A α (σ α) c w).1 ∈ (extChartAt I y₀).source) :
    (thickened.chartParameter A b₀ c, thickened.graphCoordInCharts A α (σ α) R y₀ c w) ∈
      chartsSource P σ b₀ y₀ := by
  have hy := hσ α _ hw
  rw [mem_chartsSource_iff, thickened.chartParameter_def, thickened.graphCoordInCharts_apply]
  refine ⟨fun γ ↦ ⟨(extChartAt _ (b₀ γ)).map_source (hb γ), ?_⟩,
    (extChartAt I y₀).map_source hu⟩
  dsimp only
  rw [(extChartAt _ (b₀ γ)).left_inv (hb γ)]
  have hproj := thickened.proj_eq_chartBase_of_mem γ (thickened.graphCoord_mem α hy)
  obtain ⟨y, hyt, hyc⟩ := thickened.snd_graphCoord_mem_image_target hw hy hγ γ
  rw [← hyc, hR γ y hyt]
  rw [← hyc, ← (σ γ).right_inv hyt, hσ γ _ ((σ γ).map_target hyt)] at hproj
  rw [← hproj]
  exact (σ γ).map_target hyt

/-- **The graph coordinates in charts converge uniformly on compact sets.** With `σ α`, `V`, `D`,
`c₀` and `K` as in `thickened.tendstoUniformlyOn_graphCoord`, let `R γ` agree with
`y ↦ ((σ γ).symm y).2` on the target of `σ γ` for every datum `γ`, and let `O` be an open set of
points whose `γ`-coordinates lie in the images of the targets of the `σ γ` and whose first
coordinate lies in the source of the extended chart of `M` at `y₀`. If `O` contains `W_{c₀} w` for
every `w ∈ K`, then the graph coordinates of `c` along `σ α` read in charts
(`thickened.graphCoordInCharts`) converge to those of `c₀` uniformly on `K` as `c` tends to
`c₀`. -/
theorem thickened.tendstoUniformlyOn_graphCoordInCharts [TopologicalSpace P] {α : A}
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    {R : (γ : A) → γ.val.chart.X → ℂ}
    (hR : ∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2)
    {y₀ : M} {V : Set α.val.chart.B} {D : Set ℂ} (hV : IsOpen V) (hD : IsOpen D)
    (hσc : ContinuousOn (σ α) (V ×ˢ D))
    (hσ : ∀ q ∈ V ×ˢ D, α.val.chart.family.proj (α.val.chart.family.incl (σ α q)) = q.1)
    {c₀ : thickened Jfam g n β A} (hc₀ : thickened.chartBase A α c₀ ∈ V) {K : Set ℂ}
    (hK : IsCompact K) (hKD : K ⊆ D) {O : Set (M × ((γ : A) → γ.val.chart.X))} (hO : IsOpen O)
    (hOR : ∀ p ∈ O, (∀ γ, p.2 γ ∈ γ.val.chart.family.incl '' (σ γ).target) ∧
      p.1 ∈ (extChartAt I y₀).source)
    (hKO : ∀ w ∈ K, thickened.graphCoord A α (σ α) c₀ w ∈ O) :
    TendstoUniformlyOn (thickened.graphCoordInCharts A α (σ α) R y₀)
      (thickened.graphCoordInCharts A α (σ α) R y₀ c₀) (𝓝 c₀) K := by
  have hΦ : ContinuousOn (fun p : M × ((γ : A) → γ.val.chart.X) ↦
      ((fun γ ↦ R γ (p.2 γ)), extChartAt I y₀ p.1)) O :=
    (continuousOn_pi.2 fun γ ↦
      (γ.val.chart.family.continuousOn_image_target_of_forall_eq_snd_symm (hR γ)).comp
        ((continuous_apply γ).comp continuous_snd).continuousOn fun p hp ↦ (hOR p hp).1 γ).prodMk
      ((continuousOn_extChartAt y₀).comp continuous_fst.continuousOn fun p hp ↦ (hOR p hp).2)
  have hG : thickened.graphCoordInCharts A α (σ α) R y₀ =
      fun (c : thickened Jfam g n β A) w ↦
        ((fun γ ↦ R γ ((thickened.graphCoord A α (σ α) c w).2 γ)),
          extChartAt I y₀ (thickened.graphCoord A α (σ α) c w).1) :=
    funext fun c ↦ thickened.graphCoordInCharts_def α (σ α) R y₀ c
  rw [hG]
  exact thickened.tendstoUniformlyOn_graphCoord α hV hD hσc hσ hc₀ hK hKD hO hΦ hKO

/-- **The graph coordinates in charts near a point, uniformly in the point of the thickened
space.** Let the charts of all the data of `A` have unfoldings at every point of their bases, and
let `c₀`, `α`, `σ`, `R`, `b₀`, `y₀` and `w₀` satisfy at `(c₀, w₀)` the hypotheses of
`thickened.eventually_contDiffAt_and_isComplexLinear_fderiv_graphCoordInCharts`. Write
`G c = thickened.graphCoordInCharts A α (σ α) R y₀ c`. Then there is an open set `U ∋ w₀` such
that:

* for every `c` near `c₀` and every `w ∈ U`, `G c` is smooth at `w`, its differential at `w` is
  complex linear from the fibre structure read in `σ α` at `(thickened.chartBase A α c, w)` to the
  skew structure of the data read in charts at `thickened.chartParameter A b₀ c` and `G c w`, and
  the pair `(thickened.chartParameter A b₀ c, G c w)` lies in `chartsSource P σ b₀ y₀`;
* on every compact subset of `U`, `G c` converges uniformly to `G c₀` as `c` tends to `c₀`. -/
theorem thickened.exists_isOpen_eventually_forall_graphCoordInCharts [TopologicalSpace P]
    [FiniteDimensional ℝ F] {c₀ : thickened Jfam g n β A}
    (hA : ∀ γ : A, γ.val.chart.HasUnfoldings) {α : A}
    {σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞}
    (hσ : ∀ γ : A, ∀ q ∈ (σ γ).source,
      γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1)
    {R : (γ : A) → γ.val.chart.X → ℂ}
    (hR : ∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2)
    {b₀ : (γ : A) → γ.val.chart.B} {y₀ : M} {w₀ : ℂ}
    (hw : (thickened.chartBase A α c₀, w₀) ∈ (σ α).source)
    (hγ : ∀ γ, γ ≠ α → (thickened.graphCoord A α (σ α) c₀ w₀).2 γ ∈
      γ.val.chart.family.incl '' (σ γ).target)
    (hb : ∀ γ, thickened.chartBase A γ c₀ ∈
      (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).source)
    (hu : (thickened.graphCoord A α (σ α) c₀ w₀).1 ∈ (extChartAt I y₀).source) :
    ∃ U : Set ℂ, IsOpen U ∧ w₀ ∈ U ∧
      (∀ᶠ c in 𝓝 c₀, ∀ w ∈ U,
        (ContDiffAt ℝ ∞ (thickened.graphCoordInCharts A α (σ α) R y₀ c) w ∧
          IsComplexLinear (α.val.chart.family.verticalStructureInChart (σ α)
              (thickened.chartBase A α c) w).toLinearMap
            (skewStructureInCharts Jfam σ b₀ y₀ (thickened.chartParameter A b₀ c)
              (thickened.graphCoordInCharts A α (σ α) R y₀ c w)).toLinearMap
            (fderiv ℝ (thickened.graphCoordInCharts A α (σ α) R y₀ c) w).toLinearMap) ∧
        (thickened.chartParameter A b₀ c, thickened.graphCoordInCharts A α (σ α) R y₀ c w) ∈
          chartsSource P σ b₀ y₀) ∧
      ∀ K ⊆ U, IsCompact K →
        TendstoUniformlyOn (thickened.graphCoordInCharts A α (σ α) R y₀)
          (thickened.graphCoordInCharts A α (σ α) R y₀ c₀) (𝓝 c₀) K := by
  -- The points whose coordinates the fibre charts and the chart of `M` read form an open set.
  set O : Set (M × ((γ : A) → γ.val.chart.X)) :=
    (⋂ γ : A, (fun p ↦ p.2 γ) ⁻¹' (γ.val.chart.family.incl '' (σ γ).target)) ∩
      Prod.fst ⁻¹' (extChartAt I y₀).source with hO_def
  have hO : IsOpen O :=
    (isOpen_iInter_of_finite fun γ ↦
      (γ.val.chart.family.isOpenEmbedding_incl.isOpenMap _ (σ γ).open_target).preimage
        ((continuous_apply γ).comp continuous_snd)).inter
      ((isOpen_extChartAt_source y₀).preimage continuous_fst)
  have hmemO : ∀ {c : thickened Jfam g n β A} {w : ℂ},
      thickened.graphCoord A α (σ α) c w ∈ O ↔
        (∀ γ, (thickened.graphCoord A α (σ α) c w).2 γ ∈
          γ.val.chart.family.incl '' (σ γ).target) ∧
        (thickened.graphCoord A α (σ α) c w).1 ∈ (extChartAt I y₀).source := by
    simp [hO_def]
  -- A box in the source of `σ α`, on which the graph coordinates are jointly continuous.
  obtain ⟨V, D, hV, hD, hbV, hwD, hVD⟩ := isOpen_prod_iff.mp (σ α).open_source _ _ hw
  have hσc : ContinuousOn (σ α) (V ×ˢ D) := (σ α).contMDiffOn.continuousOn.mono hVD
  have hσV : ∀ q ∈ V ×ˢ D,
      α.val.chart.family.proj (α.val.chart.family.incl (σ α q)) = q.1 :=
    fun q hq ↦ hσ α q (hVD hq)
  -- At `c₀`, the graph coordinates lie in `O` on a closed disc around `w₀`.
  have h0 : thickened.graphCoord A α (σ α) c₀ w₀ ∈ O :=
    hmemO.2 ⟨thickened.snd_graphCoord_mem_image_target hw (hσ α _ hw) hγ, hu⟩
  have hN : {w | thickened.graphCoord A α (σ α) c₀ w ∈ O} ∈ 𝓝 w₀ :=
    ((thickened.continuousAt_graphCoord_of_mem_source α (hσ α) hw).comp
      (f := fun w : ℂ ↦ (c₀, w))
      (Continuous.prodMk_right c₀).continuousAt).preimage_mem_nhds (hO.mem_nhds h0)
  obtain ⟨r, hr0, hr⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (Filter.inter_mem hN (hD.mem_nhds hwD))
  -- For `c` near `c₀`, the same holds on that disc, and the bases lie in the charts.
  have hev := thickened.eventually_forall_graphCoord_mem α hV hD hσc hσV hbV
    (isCompact_closedBall w₀ r) (fun w hw ↦ (hr hw).2) hO (fun w hw ↦ (hr hw).1)
  have hV' : ∀ᶠ c in 𝓝 c₀, thickened.chartBase A α c ∈ V :=
    (thickened.continuous_chartBase α).continuousAt.eventually_mem (hV.mem_nhds hbV)
  have hb' : ∀ᶠ c in 𝓝 c₀, ∀ γ, thickened.chartBase A γ c ∈
      (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).source :=
    Filter.eventually_all.2 fun γ ↦
      (thickened.continuous_chartBase γ).continuousAt.eventually_mem
        ((isOpen_extChartAt_source _).mem_nhds (hb γ))
  refine ⟨Metric.ball w₀ r, Metric.isOpen_ball, Metric.mem_ball_self hr0, ?_,
    fun K hKU hK ↦ ?_⟩
  · filter_upwards [hev, hV', hb'] with c hcO hcV hcb w hwU
    have hwK := Metric.ball_subset_closedBall hwU
    have hwσ : (thickened.chartBase A α c, w) ∈ (σ α).source := hVD ⟨hcV, (hr hwK).2⟩
    obtain ⟨hcγ, hcu⟩ := hmemO.1 (hcO w hwK)
    exact ⟨(thickened.eventually_contDiffAt_and_isComplexLinear_fderiv_graphCoordInCharts c
        (fun γ ↦ (hA γ).unfolding _) hσ hR hwσ (fun γ _ ↦ hcγ γ) hcb hcu).self_of_nhds,
      thickened.graphCoordInCharts_mem_chartsSource hσ hR hwσ (fun γ _ ↦ hcγ γ) hcb hcu⟩
  · exact thickened.tendstoUniformlyOn_graphCoordInCharts hR hV hD hσc hσV hbV hK
      (fun w hw ↦ (hr (Metric.ball_subset_closedBall (hKU hw))).2) hO
      (fun p hp ↦ ⟨fun γ ↦ Set.mem_iInter.1 hp.1 γ, hp.2⟩)
      fun w hw ↦ (hr (Metric.ball_subset_closedBall (hKU hw))).1

/-- **Charts for the graph coordinates in charts at a point.** Let `σα` be a partial
diffeomorphism from `B × ℂ` to the smooth locus of the family of the chart of `α`, over the base,
such as a fibre chart of `NodalCurveFamily.exists_fibreChart`, and let
`(thickened.chartBase A α c₀, w₀)` lie in its source. Then there are partial diffeomorphisms
`σ γ` over the base for all data `γ`, with `σ α = σα`, maps `R γ` that read the fibre coordinate
of `σ γ` on the image of its target, points `b₀ γ` of the bases and a point `y₀` of `M` such
that, at `(c₀, w₀)`, the `γ`-coordinate of the graph coordinates lies in the image of the target
of `σ γ` for `γ ≠ α`, each `thickened.chartBase A γ c₀` lies in the chart at `b₀ γ`, and the
first coordinate lies in the chart at `y₀`: the hypotheses of
`thickened.exists_isOpen_eventually_forall_graphCoordInCharts` at `(c₀, w₀)`. -/
theorem thickened.exists_fibreCharts_graphCoordInCharts (α : A) (c₀ : thickened Jfam g n β A)
    (σα : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞)
    (hσα : ∀ q ∈ σα.source, α.val.chart.family.proj (α.val.chart.family.incl (σα q)) = q.1)
    {w₀ : ℂ} (hw : (thickened.chartBase A α c₀, w₀) ∈ σα.source) :
    ∃ (σ : (γ : A) → PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞)
      (R : (γ : A) → γ.val.chart.X → ℂ) (b₀ : (γ : A) → γ.val.chart.B) (y₀ : M),
      σ α = σα ∧
      (∀ γ : A, ∀ q ∈ (σ γ).source,
        γ.val.chart.family.proj (γ.val.chart.family.incl (σ γ q)) = q.1) ∧
      (∀ γ : A, ∀ y ∈ (σ γ).target, R γ (γ.val.chart.family.incl y) = ((σ γ).symm y).2) ∧
      (∀ γ, γ ≠ α → (thickened.graphCoord A α σα c₀ w₀).2 γ ∈
        γ.val.chart.family.incl '' (σ γ).target) ∧
      (∀ γ, thickened.chartBase A γ c₀ ∈
        (extChartAt 𝓘(ℝ, CurveChartModel g n γ.val.r) (b₀ γ)).source) ∧
      (thickened.graphCoord A α σα c₀ w₀).1 ∈ (extChartAt I y₀).source := by
  classical
  -- Every coordinate of the graph coordinates at `(c₀, w₀)` has a fibre chart around it.
  have hτ : ∀ γ : A, ∃ τ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n γ.val.r).prod 𝓘(ℝ, ℂ)) (γ.val.chart.B × ℂ) γ.val.chart.Y ∞,
      (∀ q ∈ τ.source, γ.val.chart.family.proj (γ.val.chart.family.incl (τ q)) = q.1) ∧
      (thickened.graphCoord A α σα c₀ w₀).2 γ ∈ γ.val.chart.family.incl '' τ.target := by
    intro γ
    obtain ⟨y, hy⟩ := γ.val.chart.family.mem_smoothLocus_iff.mp
      (thickened.snd_graphCoord_mem_smoothLocus α (hσα _ hw) γ)
    obtain ⟨-, -, τ, -, -, -, -, hyτ, hτ⟩ := γ.val.chart.family.exists_fibreChart y
    exact ⟨τ, hτ, y, hyτ, hy⟩
  choose τ hτσ hτγ using hτ
  -- Put `σα` in at `α`.
  have hσ_ne : ∀ γ, γ ≠ α → Function.update τ α σα γ = τ γ :=
    fun γ h ↦ Function.update_of_ne h σα τ
  refine ⟨Function.update τ α σα,
    fun γ ↦ Function.extend γ.val.chart.family.incl
      (fun y ↦ ((Function.update τ α σα γ).symm y).2) 0,
    fun γ ↦ thickened.chartBase A γ c₀, (thickened.graphCoord A α σα c₀ w₀).1,
    Function.update_self α σα τ, fun γ ↦ ?_, fun γ y _ ↦
      γ.val.chart.family.isOpenEmbedding_incl.injective.extend_apply _ _ y,
    fun γ h ↦ hσ_ne γ h ▸ hτγ γ, fun γ ↦ mem_extChartAt_source _, mem_extChartAt_source _⟩
  by_cases h : γ = α
  · subst h
    rw [Function.update_self]
    exact hσα
  · rw [hσ_ne γ h]
    exact hτσ γ

end GraphCoordInCharts

end StableMap

end SymplecticGeometry

end
