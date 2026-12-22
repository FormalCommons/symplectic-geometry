/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.UniformSpace.UniformConvergence
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.ChartRead
import SymplecticGeometry.Topology.UniformSpace.HeineCantor

/-!
# Graph coordinates along a fibre chart

For a datum `α` of a nonempty finite set `A` of thickening data, a point `c` of the thickened space
of `A` and a point `y` of the smooth locus of the family of the chart of `α` over
`thickened.chartBase A α c`, the image of `c` in the charts has exactly one point whose
`α`-coordinate is the image of `y` in the total space. This file names that point and studies how
it moves with `c`, as a step of the `C¹` regularity along the chart in the proof of
[Pardon2016], Theorem 9.2.10, which the library proves through fibre charts in place of the
route of [Pardon2016], Proposition B.11.5.

* `SymplecticGeometry.StableMap.thickened.graphPoint A α c y`: that point of
  `M × ((γ : A) → γ.val.chart.X)`. Its first coordinate is `thickened.chartRead A α c y`
  (`thickened.fst_graphPoint`), its `α`-coordinate is the image of `y`
  (`thickened.snd_graphPoint_self`), and it is the only point of the image in the charts with that
  `α`-coordinate (`thickened.graphPoint_eq_of_mem`, from
  `thickened.eq_of_mem_graph_of_snd_eq`). For a representative `x`, it is computed from a point of
  the normalization by `thickened.graphPoint_mk`. Over the base, no `γ`-coordinate is a node
  (`thickened.snd_graphPoint_mem_smoothLocus`, from
  `ThickenedMap.chartPoint_mem_smoothLocus_iff`).
* `SymplecticGeometry.StableMap.thickened.graphCoord A α σ c w`: the graph coordinates `W_c w`
  along a fibre chart `σ : B × ℂ → Y` of the family of `α`, such as
  `NodalCurveFamily.exists_fibreChart` gives: the point `graphPoint A α c (σ (b, w))` with
  `b = chartBase A α c`. Its first coordinate is the map `u` read in the chart, and its
  `γ`-coordinates are the points `v_γ w` of the charts of the other data. Over the base, these lie
  in the smooth locus of the family of `γ` (`thickened.snd_graphCoord_mem_smoothLocus`), where a
  fibre chart of that family reads them in `ℂ`. Where `σ (b, w)` lies over `b`, the
  `α`-coordinate is that point itself, which `σ` reads as `w` (`thickened.snd_graphCoord_self`).

For the topology of the thickened space:

* `SymplecticGeometry.StableMap.thickened.eventually_inter_subset`: the Vietoris argument of
  `thickened.eventually_preimage_subset`, for any closed set of `M × ((γ : A) → γ.val.chart.X)` in
  place of a closed set of `M`, so that it controls the `γ`-coordinates too.
* `SymplecticGeometry.StableMap.thickened.continuousAt_graphPoint`: `graphPoint` is continuous
  along continuous choices in the fibres, which upgrades `thickened.continuousAt_chartRead` from
  the first coordinate to all of them.
* `SymplecticGeometry.StableMap.thickened.continuousAt_graphCoord`: `(c, w) ↦ W_c w` is jointly
  continuous where `chartBase A α c` and `w` lie in the box of `σ`.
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

## References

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

/-- **The image in the charts is a graph over each chart**: two points of the image of `c` in the
charts with the same `α`-coordinate are equal. For a representative `x`, they are the points of
two points of the normalization with the same image in the glued curve
(`ThickenedMap.chartPoint_eq_chartPoint_iff`), which have the same image under `x.u` and the
same points in the charts of all data. -/
theorem thickened.eq_of_mem_graph_of_snd_eq (α : A) {c : thickened Jfam g n β A}
    {q q' : M × ((γ : A) → γ.val.chart.X)} (hq : q ∈ (graph Jfam β A c).2.1)
    (hq' : q' ∈ (graph Jfam β A c).2.1) (h : q.2 α = q'.2 α) : q = q' := by
  induction c with | h x hx => ?_
  rw [graph_mk] at hq hq'
  obtain ⟨w, rfl⟩ := x.mem_chartImage_iff.mp hq
  obtain ⟨w', rfl⟩ := x.mem_chartImage_iff.mp hq'
  have hww' := (x.chartPoint_eq_chartPoint_iff α).mp h
  refine Prod.ext ?_ (funext fun γ ↦ (x.chartPoint_eq_chartPoint_iff γ).mpr hww')
  dsimp only
  rw [← TauCeti.NodalGluing.GluedCurve.lift_mk x.curve.data x.u x.apply_fstPoint, hww',
    TauCeti.NodalGluing.GluedCurve.lift_mk]

variable (A) in
/-- **The point of the image in the charts over a point of the chart** of a datum `α` of `A`: at
a point `y` of the smooth locus of the family of the chart of `α`, a point of the image of `c` in
the charts whose `α`-coordinate is the image of `y` in the total space. Over
`thickened.chartBase A α c` there is exactly one such point (`thickened.graphPoint_mem`,
`thickened.snd_graphPoint_self`, `thickened.graphPoint_eq_of_mem`); elsewhere the value is a
point fixed once for all. Its first coordinate is `thickened.chartRead A α c y`. -/
def thickened.graphPoint (α : A) (c : thickened Jfam g n β A) (y : α.val.chart.Y) :
    M × ((γ : A) → γ.val.chart.X) :=
  @Classical.epsilon _ c.nonempty_prod_pi fun q ↦
    q ∈ (graph Jfam β A c).2.1 ∧ q.2 α = α.val.chart.family.incl y

theorem thickened.graphPoint_def (α : A) (c : thickened Jfam g n β A) (y : α.val.chart.Y) :
    thickened.graphPoint A α c y =
      @Classical.epsilon _ c.nonempty_prod_pi fun q ↦
        q ∈ (graph Jfam β A c).2.1 ∧ q.2 α = α.val.chart.family.incl y :=
  (rfl)

/-- The first coordinate of the point over `y` of the image in the charts is the map read in the
chart. -/
@[simp]
theorem thickened.fst_graphPoint (α : A) (c : thickened Jfam g n β A) (y : α.val.chart.Y) :
    (thickened.graphPoint A α c y).1 = thickened.chartRead A α c y := by
  rw [graphPoint_def, chartRead_def]

/-- The point over `y` lies in the image in the charts and has `α`-coordinate the image of `y`,
as soon as some point of the image in the charts does. -/
theorem thickened.graphPoint_spec (α : A) {c : thickened Jfam g n β A}
    {y : α.val.chart.Y}
    (hex : ∃ q ∈ (graph Jfam β A c).2.1, q.2 α = α.val.chart.family.incl y) :
    thickened.graphPoint A α c y ∈ (graph Jfam β A c).2.1 ∧
      (thickened.graphPoint A α c y).2 α = α.val.chart.family.incl y := by
  obtain ⟨q, hq, h⟩ := hex
  rw [graphPoint_def]
  exact Classical.epsilon_spec (p := fun q ↦
    q ∈ (graph Jfam β A c).2.1 ∧ q.2 α = α.val.chart.family.incl y) ⟨q, hq, h⟩

/-- **The point over `y` is the point of the image in the charts with that `α`-coordinate**: if
a point `q` of the image of `c` in the charts has `α`-coordinate the image of `y` in the total
space, then `thickened.graphPoint A α c y = q`. -/
theorem thickened.graphPoint_eq_of_mem (α : A) {c : thickened Jfam g n β A}
    {y : α.val.chart.Y} {q : M × ((γ : A) → γ.val.chart.X)}
    (hq : q ∈ (graph Jfam β A c).2.1) (h : q.2 α = α.val.chart.family.incl y) :
    thickened.graphPoint A α c y = q :=
  have hp := thickened.graphPoint_spec α ⟨q, hq, h⟩
  thickened.eq_of_mem_graph_of_snd_eq α hp.1 hq (hp.2.trans h.symm)

/-- **The point over `y` is that of a representative**: for a thickened map `x`, if `x` assigns to
a point `z` of the normalization the image of `y` in the chart of `α`, then the point over `y` of
the image in the charts of the class of `x` is `(x.u z, fun γ ↦ x.chartPoint γ z)`. -/
theorem thickened.graphPoint_mk (α : A) (x : ThickenedMap Jfam β A)
    (hx : Finite (CategoryTheory.Aut x)) {y : α.val.chart.Y} {z : Σ i, x.curve.X i}
    (h : x.chartPoint α z = α.val.chart.family.incl y) :
    thickened.graphPoint A α (thickened.mk x hx) y = (x.u z, fun γ ↦ x.chartPoint γ z) :=
  thickened.graphPoint_eq_of_mem α (graph_mk x hx ▸ x.mk_mem_chartImage z) h

/-- The point over a point `y` of the fibre over `thickened.chartBase A α c` lies in the image of
`c` in the charts. -/
theorem thickened.graphPoint_mem (α : A) {c : thickened Jfam g n β A} {y : α.val.chart.Y}
    (hy : α.val.chart.family.proj (α.val.chart.family.incl y) = thickened.chartBase A α c) :
    thickened.graphPoint A α c y ∈ (graph Jfam β A c).2.1 :=
  (thickened.graphPoint_spec α (thickened.exists_mem_graph_of_proj_eq α c hy)).1

/-- The `α`-coordinate of the point over a point `y` of the fibre over
`thickened.chartBase A α c` is the image of `y` in the total space. -/
theorem thickened.snd_graphPoint_self (α : A) {c : thickened Jfam g n β A} {y : α.val.chart.Y}
    (hy : α.val.chart.family.proj (α.val.chart.family.incl y) = thickened.chartBase A α c) :
    (thickened.graphPoint A α c y).2 α = α.val.chart.family.incl y :=
  (thickened.graphPoint_spec α (thickened.exists_mem_graph_of_proj_eq α c hy)).2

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
  induction c with | h x hx => ?_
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

/-- **The image in the charts inside a closed set stays over an open set nearby.** Let `S` be a
closed subset of `M × ((γ : A) → γ.val.chart.X)` and `W` an open subset of the total space of the
chart of `α`. If every point of the image of `c₀` in the charts that lies in `S` has its
`α`-coordinate in `W`, then the same holds for the image of every `c` in a neighbourhood of
`c₀`. -/
theorem thickened.eventually_inter_subset (α : A) {c₀ : thickened Jfam g n β A}
    {S : Set (M × ((γ : A) → γ.val.chart.X))} (hS : IsClosed S) {W : Set α.val.chart.X}
    (hW : IsOpen W)
    (h : ((graph Jfam β A c₀).2.1 : Set (M × ((γ : A) → γ.val.chart.X))) ∩ S ⊆
      (fun q ↦ q.2 α) ⁻¹' W) :
    ∀ᶠ c in 𝓝 c₀, ((graph Jfam β A c).2.1 : Set (M × ((γ : A) → γ.val.chart.X))) ∩ S ⊆
      (fun q ↦ q.2 α) ⁻¹' W := by
  have hU : IsOpen (S ∩ (fun q : M × ((γ : A) → γ.val.chart.X) ↦ q.2 α) ⁻¹' Wᶜ)ᶜ :=
    (hS.inter (hW.isClosed_compl.preimage
      ((continuous_apply α).comp continuous_snd))).isOpen_compl
  have hsub {K : Set (M × ((γ : A) → γ.val.chart.X))} :
      K ⊆ (S ∩ (fun q : M × ((γ : A) → γ.val.chart.X) ↦ q.2 α) ⁻¹' Wᶜ)ᶜ ↔
        K ∩ S ⊆ (fun q ↦ q.2 α) ⁻¹' W := by
    simp only [Set.subset_def, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage, not_and,
      not_not, and_imp]
  filter_upwards [(continuous_fst_snd_graph
      (Finset.ne_empty_of_mem α.property)).continuousAt.preimage_mem_nhds
    ((TopologicalSpace.Compacts.isOpen_subsets_of_isOpen hU).mem_nhds (hsub.mpr h))] with c hc
  exact hsub.mp hc

/-- **The point over `y` is continuous along continuous choices in the fibres.** Let `h` be a map
to the thickened space of `A` and `y` a map to the smooth locus of the family of the chart of
`α`, both continuous at `t₀`, with `y t` over `thickened.chartBase A α (h t)` for `t` near `t₀`.
Then `t ↦ thickened.graphPoint A α (h t) (y t)` is continuous at `t₀`. -/
theorem thickened.continuousAt_graphPoint (α : A) {T : Type*} [TopologicalSpace T]
    {h : T → thickened Jfam g n β A} {y : T → α.val.chart.Y} {t₀ : T}
    (hh : ContinuousAt h t₀) (hy : ContinuousAt y t₀)
    (hb : ∀ᶠ t in 𝓝 t₀, α.val.chart.family.proj (α.val.chart.family.incl (y t)) =
      thickened.chartBase A α (h t)) :
    ContinuousAt (fun t ↦ thickened.graphPoint A α (h t) (y t)) t₀ := by
  -- The points of the image of `h t₀` in the charts off `O` have their `α`-coordinates in a
  -- compact set `K`, which misses the image of `y t₀` since the image in the charts is a graph
  -- over the chart of `α` (`thickened.graphPoint_eq_of_mem`).
  refine (nhds_basis_opens _).tendsto_right_iff.mpr fun O ⟨hmem, hO⟩ ↦ ?_
  let K := (fun q : M × ((γ : A) → γ.val.chart.X) ↦ q.2 α) ''
    (((graph Jfam β A (h t₀)).2.1 : Set (M × ((γ : A) → γ.val.chart.X))) ∩ Oᶜ)
  have hK : IsCompact K :=
    ((graph Jfam β A (h t₀)).2.1.isCompact.inter_right hO.isClosed_compl).image
      ((continuous_apply α).comp continuous_snd)
  have hp₀ : α.val.chart.family.incl (y t₀) ∉ K := by
    rintro ⟨q, ⟨hq, hqO⟩, hqy⟩
    exact hqO (thickened.graphPoint_eq_of_mem α hq hqy ▸ hmem)
  obtain ⟨W, W', hW, hW', hKW, hpW', hWW'⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK isCompact_singleton
      (Set.disjoint_singleton_right.mpr hp₀)
  have hincl : ContinuousAt (fun t ↦ α.val.chart.family.incl (y t)) t₀ :=
    α.val.chart.family.isOpenEmbedding_incl.continuous.continuousAt.comp hy
  -- Near `t₀`, the points of the image of `h t` off `O` stay over `W`, while the image of `y t`
  -- stays in `W'`, and some point of the image of `h t` lies over it.
  filter_upwards [hh.eventually (thickened.eventually_inter_subset α hO.isClosed_compl hW
      fun q hq ↦ hKW ⟨q, hq, rfl⟩),
    hincl.preimage_mem_nhds (hW'.mem_nhds (hpW' rfl)), hb] with t ht htW' htb
  obtain ⟨q, hq, hqy⟩ := thickened.exists_mem_graph_of_proj_eq α (h t) htb
  rw [thickened.graphPoint_eq_of_mem α hq hqy]
  by_contra hqO
  exact Set.disjoint_left.mp hWW' (ht ⟨hq, hqO⟩) (show q.2 α ∈ W' from hqy ▸ htW')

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

end SymplecticGeometry

end
