/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Submersion.FiberChart
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Presented
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks

/-!
# Reading a presented map in the chart of a datum

For a datum `α` of a finite set `A` of thickening data, a presented map `x`
(`SymplecticGeometry.StableMap.PresentedMap`) lies over the point `x.b α` of the base of the chart
of `α`, and gives a map from the fibre of the chart over that point to `M`. This file defines that
map through the image of `x` in the charts, as a first step towards the continuity of the
footprint maps' inverses in the proof of [Pardon2016], Theorem 9.2.10. A point `c` of a thickened
space is read through its presented map `SymplecticGeometry.StableMap.thickened.toPresented A c`.

* `SymplecticGeometry.StableMap.PresentedMap.graphPoint x α y`, for a point `y` of the smooth locus
  of the family of the chart, is a point of the image of `x` in the charts
  (`SymplecticGeometry.StableMap.PresentedMap.chartImage`) whose `α`-coordinate is the image of
  `y` in the total space. The image in the charts is a graph over each chart
  (`PresentedMap.eq_of_mem_chartImage_of_snd_eq`): two of its points with the same
  `α`-coordinate come from points of the normalization with the same image in the glued curve.
  So there is at most one such point (`PresentedMap.graphPoint_eq_of_mem`), and over `x.b α`
  there is exactly one (`PresentedMap.graphPoint_mem`, `PresentedMap.snd_graphPoint_self`).
  Where there is none, the value is a point of `M × ((γ : A) → γ.val.chart.X)` fixed once for
  all `x`, so no `Nonempty M` is needed.
* `SymplecticGeometry.StableMap.PresentedMap.chartRead x α y` is the `M`-coordinate of
  `graphPoint x α y`: it is `x.u z` for every `z` with `x.chartPoint α z` equal to the image of
  `y` (`PresentedMap.chartRead_eq_of_chartPoint_eq`).

Since both are defined from the image in the charts alone, presented maps with the same image in
the charts, such as those of isomorphic thickened maps, have the same `graphPoint` and
`chartRead` (`PresentedMap.chartRead_eq_of_mem`).

For the topology of the presented maps, induced by the graph map:

* `SymplecticGeometry.StableMap.PresentedMap.continuous_b`: the point `x.b α` of the base depends
  continuously on `x`.
* `SymplecticGeometry.StableMap.PresentedMap.eventually_inter_subset`: if the points of the image
  in the charts of `x₀` that lie in a closed set `S` of `M × ((γ : A) → γ.val.chart.X)` have their
  `α`-coordinates in an open set `W`, the same holds for every `x` near `x₀`.
* `SymplecticGeometry.StableMap.PresentedMap.eventually_forall_u_notMem`: if `x₀.u` misses a
  closed set `K` of `M`, so does `x.u` for every `x` near `x₀`.
* `SymplecticGeometry.StableMap.PresentedMap.continuousAt_graphPoint`: `graphPoint` is continuous
  along maps into the presented maps and the smooth locus that are continuous and stay over the
  point of the base. The image in the charts is a graph over the compact fibre, every point of
  which it covers (`PresentedMap.exists_mem_chartImage_of_proj_eq`), so this follows from
  `PresentedMap.eventually_inter_subset`. Its first coordinate gives the same for `chartRead`
  (`PresentedMap.continuousAt_chartRead`).
* `SymplecticGeometry.StableMap.PresentedMap.continuousAt_chartRead_fiberTransport`: the map
  `(x, z) ↦ x.chartRead α (σ.fiberTransport (x.b α) (lift z))`, for a fibre chart `σ` of the
  family of `α`, is continuous at `(x₀, z₀)` and continuous in `x` near it: the hypotheses on
  continuity of the continuation of transverse intersection points.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Theorem 9.2.10.
-/

public noncomputable section

open scoped Manifold ContDiff Topology
open CategoryTheory TauCeti

namespace SymplecticGeometry

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ} {P : Type}
  {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

namespace PresentedMap

/-- **The image in the charts lies over the point of the base**: every point `q` of the image of
`x` in the charts has its `α`-coordinate in the fibre over `x.b α`. -/
theorem proj_eq_b_of_mem (x : PresentedMap Jfam β A) (α : A)
    {q : M × ((γ : A) → γ.val.chart.X)} (hq : q ∈ x.chartImage) :
    α.val.chart.family.proj (q.2 α) = x.b α := by
  obtain ⟨w, rfl⟩ := x.mem_chartImage_iff.mp hq
  exact x.proj_chartPoint α w

/-- The space `M × ((γ : A) → γ.val.chart.X)` that holds the images in the charts is not empty
as soon as there is a presented map: its image in the charts has a point. -/
theorem nonempty_prod_pi (x : PresentedMap Jfam β A) :
    Nonempty (M × ((γ : A) → γ.val.chart.X)) := by
  obtain ⟨w⟩ : Nonempty (Σ i, x.curve.X i) := inferInstance
  exact ⟨(x.u w, fun γ ↦ x.chartPoint γ w)⟩

/-- **The image in the charts is a graph over each chart**: two points of the image of `x` in the
charts with the same `α`-coordinate are equal. They are the points of two points of the
normalization with the same image in the glued curve
(`PresentedMap.chartPoint_eq_chartPoint_iff`), which have the same image under `x.u` and the
same points in the charts of all data. -/
theorem eq_of_mem_chartImage_of_snd_eq (x : PresentedMap Jfam β A) (α : A)
    {q q' : M × ((γ : A) → γ.val.chart.X)} (hq : q ∈ x.chartImage) (hq' : q' ∈ x.chartImage)
    (h : q.2 α = q'.2 α) : q = q' := by
  obtain ⟨w, rfl⟩ := x.mem_chartImage_iff.mp hq
  obtain ⟨w', rfl⟩ := x.mem_chartImage_iff.mp hq'
  have hww' := (x.chartPoint_eq_chartPoint_iff α).mp h
  refine Prod.ext ?_ (funext fun γ ↦ (x.chartPoint_eq_chartPoint_iff γ).mpr hww')
  dsimp only
  rw [← TauCeti.NodalGluing.GluedCurve.lift_mk x.curve.data x.u x.apply_fstPoint, hww',
    TauCeti.NodalGluing.GluedCurve.lift_mk]

/-- **The point of the image in the charts over a point of the chart** of a datum `α` of `A`: at
a point `y` of the smooth locus of the family of the chart of `α`, a point of the image of `x` in
the charts whose `α`-coordinate is the image of `y` in the total space. Over `x.b α` there is
exactly one such point (`PresentedMap.graphPoint_mem`, `PresentedMap.snd_graphPoint_self`,
`PresentedMap.graphPoint_eq_of_mem`); elsewhere the value is a point fixed once for all. Its first
coordinate is `x.chartRead α y`. -/
def graphPoint (x : PresentedMap Jfam β A) (α : A) (y : α.val.chart.Y) :
    M × ((γ : A) → γ.val.chart.X) :=
  @Classical.epsilon _ x.nonempty_prod_pi fun q ↦
    q ∈ x.chartImage ∧ q.2 α = α.val.chart.family.incl y

theorem graphPoint_def (x : PresentedMap Jfam β A) (α : A) (y : α.val.chart.Y) :
    x.graphPoint α y =
      @Classical.epsilon _ x.nonempty_prod_pi fun q ↦
        q ∈ x.chartImage ∧ q.2 α = α.val.chart.family.incl y :=
  (rfl)

/-- The point over `y` lies in the image in the charts and has `α`-coordinate the image of `y`,
as soon as some point of the image in the charts does. -/
theorem graphPoint_spec (x : PresentedMap Jfam β A) (α : A) {y : α.val.chart.Y}
    (hex : ∃ q ∈ x.chartImage, q.2 α = α.val.chart.family.incl y) :
    x.graphPoint α y ∈ x.chartImage ∧
      (x.graphPoint α y).2 α = α.val.chart.family.incl y := by
  obtain ⟨q, hq, h⟩ := hex
  rw [graphPoint_def]
  exact Classical.epsilon_spec (p := fun q ↦
    q ∈ x.chartImage ∧ q.2 α = α.val.chart.family.incl y) ⟨q, hq, h⟩

/-- **The point over `y` is the point of the image in the charts with that `α`-coordinate**: if
a point `q` of the image of `x` in the charts has `α`-coordinate the image of `y` in the total
space, then `x.graphPoint α y = q`. -/
theorem graphPoint_eq_of_mem (x : PresentedMap Jfam β A) (α : A) {y : α.val.chart.Y}
    {q : M × ((γ : A) → γ.val.chart.X)} (hq : q ∈ x.chartImage)
    (h : q.2 α = α.val.chart.family.incl y) : x.graphPoint α y = q :=
  have hp := x.graphPoint_spec α ⟨q, hq, h⟩
  x.eq_of_mem_chartImage_of_snd_eq α hp.1 hq (hp.2.trans h.symm)

/-- **The point over `y` is that of a point of the normalization**: if `x` assigns to a point `z`
of the normalization the image of `y` in the chart of `α`, then the point over `y` is
`(x.u z, fun γ ↦ x.chartPoint γ z)`. -/
theorem graphPoint_eq_of_chartPoint_eq (x : PresentedMap Jfam β A) (α : A) {y : α.val.chart.Y}
    {z : Σ i, x.curve.X i} (h : x.chartPoint α z = α.val.chart.family.incl y) :
    x.graphPoint α y = (x.u z, fun γ ↦ x.chartPoint γ z) :=
  x.graphPoint_eq_of_mem α (x.mk_mem_chartImage z) h

/-- **The map read in the chart** of a datum `α` of `A` by a presented map `x`: at a point `y` of
the smooth locus of the family of the chart, the `M`-coordinate of `x.graphPoint α y`, a point of
the image of `x` in the charts whose `α`-coordinate is the image of `y` in the total space. This
is `x.u z` for every point `z` of the normalization with `x.chartPoint α z` equal to that image
(`PresentedMap.chartRead_eq_of_chartPoint_eq`); so at a point `y` over `x.b α` it reads `x.u`
through `x.φ α`. At a point `y` where the image of `x` in the charts has no such point, the value
is a point of `M` fixed once for all. -/
def chartRead (x : PresentedMap Jfam β A) (α : A) (y : α.val.chart.Y) : M :=
  (x.graphPoint α y).1

theorem chartRead_def (x : PresentedMap Jfam β A) (α : A) (y : α.val.chart.Y) :
    x.chartRead α y = (x.graphPoint α y).1 :=
  (rfl)

/-- The first coordinate of the point over `y` of the image in the charts is the map read in the
chart. -/
@[simp]
theorem fst_graphPoint (x : PresentedMap Jfam β A) (α : A) (y : α.val.chart.Y) :
    (x.graphPoint α y).1 = x.chartRead α y :=
  (x.chartRead_def α y).symm

/-- **The map read in the chart at a point of the normalization**: the map read in the chart of
`α` by `x` takes the value `x.u z` at a point `y` whose image in the total space is the point
`x.chartPoint α z` that `x` assigns to `z`. -/
theorem chartRead_eq_of_chartPoint_eq (x : PresentedMap Jfam β A) (α : A) {y : α.val.chart.Y}
    {z : Σ i, x.curve.X i} (h : x.chartPoint α z = α.val.chart.family.incl y) :
    x.chartRead α y = x.u z := by
  rw [← fst_graphPoint, x.graphPoint_eq_of_chartPoint_eq α h]

/-- **The map read in the chart at a point of the image in the charts**: if a point `q` of the
image of `x` in the charts has `α`-coordinate equal to the image of `y` in the total space, then
the map read in the chart of `α` by `x` takes the value `q.1`, the `M`-coordinate of `q`, at
`y`. -/
theorem chartRead_eq_of_mem (x : PresentedMap Jfam β A) (α : A) {y : α.val.chart.Y}
    {q : M × ((γ : A) → γ.val.chart.X)} (hq : q ∈ x.chartImage)
    (h : q.2 α = α.val.chart.family.incl y) : x.chartRead α y = q.1 := by
  rw [← fst_graphPoint, x.graphPoint_eq_of_mem α hq h]

/-- **Every point of the fibre over the point of the base lies under the image in the charts**:
a point `p` of the total space of the chart of `α` over `x.b α` is the `α`-coordinate of a point
of the image of `x` in the charts. With `PresentedMap.proj_eq_b_of_mem`, the `α`-coordinates of
the image in the charts are exactly the fibre over `x.b α`. -/
theorem exists_mem_chartImage_of_proj_eq (x : PresentedMap Jfam β A) (α : A)
    {p : α.val.chart.X} (hp : α.val.chart.family.proj p = x.b α) :
    ∃ q ∈ x.chartImage, q.2 α = p := by
  obtain ⟨w, rfl⟩ := x.exists_chartPoint_eq α hp
  exact ⟨(x.u w, fun γ ↦ x.chartPoint γ w), x.mk_mem_chartImage w, rfl⟩

/-- The point over a point `y` of the fibre over `x.b α` lies in the image of `x` in the
charts. -/
theorem graphPoint_mem (x : PresentedMap Jfam β A) (α : A) {y : α.val.chart.Y}
    (hy : α.val.chart.family.proj (α.val.chart.family.incl y) = x.b α) :
    x.graphPoint α y ∈ x.chartImage :=
  (x.graphPoint_spec α (x.exists_mem_chartImage_of_proj_eq α hy)).1

/-- The `α`-coordinate of the point over a point `y` of the fibre over `x.b α` is the image of
`y` in the total space. -/
theorem snd_graphPoint_self (x : PresentedMap Jfam β A) (α : A) {y : α.val.chart.Y}
    (hy : α.val.chart.family.proj (α.val.chart.family.incl y) = x.b α) :
    (x.graphPoint α y).2 α = α.val.chart.family.incl y :=
  (x.graphPoint_spec α (x.exists_mem_chartImage_of_proj_eq α hy)).2

section Continuity

/-! ### Continuity in the presented maps -/

variable [TopologicalSpace P]

/-- **The point of the base of the chart depends continuously on the presented map**: the image
of the image in the charts under the projection to the base of `α` is the point `x.b α`. -/
@[fun_prop]
theorem continuous_b (α : A) : Continuous fun x : PresentedMap Jfam β A ↦ x.b α := by
  have hπ : Continuous fun q : M × ((γ : A) → γ.val.chart.X) ↦ α.val.chart.family.proj (q.2 α) :=
    α.val.chart.family.continuous_proj.comp ((continuous_apply α).comp continuous_snd)
  refine TopologicalSpace.Compacts.isEmbedding_singleton.continuous_iff.mpr ?_
  have h : (fun b ↦ ({b} : TopologicalSpace.Compacts _)) ∘ (fun x : PresentedMap Jfam β A ↦ x.b α) =
      TopologicalSpace.Compacts.map _ hπ ∘ chartImage := by
    funext x
    refine TopologicalSpace.Compacts.ext ?_
    rw [Function.comp_apply, Function.comp_apply, TopologicalSpace.Compacts.coe_map,
      TopologicalSpace.Compacts.coe_singleton]
    refine (Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨Set.Nonempty.image _ ?_, ?_⟩).symm
    · obtain ⟨w⟩ : Nonempty (Σ i, x.curve.X i) := inferInstance
      exact ⟨_, x.mk_mem_chartImage w⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact x.proj_eq_b_of_mem α hq
  rw [h]
  exact hπ.compacts_map.comp continuous_chartImage

/-- **The image in the charts inside a closed set stays over an open set nearby.** Let `S` be a
closed subset of `M × ((γ : A) → γ.val.chart.X)` and `W` an open subset of the total space of the
chart of `α`. If every point of the image of `x₀` in the charts that lies in `S` has its
`α`-coordinate in `W`, then the same holds for the image of every `x` in a neighbourhood of
`x₀`. -/
theorem eventually_inter_subset (α : A) {x₀ : PresentedMap Jfam β A}
    {S : Set (M × ((γ : A) → γ.val.chart.X))} (hS : IsClosed S) {W : Set α.val.chart.X}
    (hW : IsOpen W)
    (h : (x₀.chartImage : Set (M × ((γ : A) → γ.val.chart.X))) ∩ S ⊆ (fun q ↦ q.2 α) ⁻¹' W) :
    ∀ᶠ x in 𝓝 x₀, (x.chartImage : Set (M × ((γ : A) → γ.val.chart.X))) ∩ S ⊆
      (fun q ↦ q.2 α) ⁻¹' W := by
  have hU : IsOpen (S ∩ (fun q : M × ((γ : A) → γ.val.chart.X) ↦ q.2 α) ⁻¹' Wᶜ)ᶜ :=
    (hS.inter (hW.isClosed_compl.preimage
      ((continuous_apply α).comp continuous_snd))).isOpen_compl
  have hsub {K : Set (M × ((γ : A) → γ.val.chart.X))} :
      K ⊆ (S ∩ (fun q : M × ((γ : A) → γ.val.chart.X) ↦ q.2 α) ⁻¹' Wᶜ)ᶜ ↔
        K ∩ S ⊆ (fun q ↦ q.2 α) ⁻¹' W := by
    simp only [Set.subset_def, Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_preimage, not_and,
      not_not, and_imp]
  filter_upwards [continuous_chartImage.continuousAt.preimage_mem_nhds
    ((TopologicalSpace.Compacts.isOpen_subsets_of_isOpen hU).mem_nhds (hsub.mpr h))] with x hx
  exact hsub.mp hx

/-- **Nearby presented maps keep missing a closed set.** If the map of a presented map `x₀`
misses a closed subset `K` of `M`, then so does the map of every presented map in a
neighbourhood of `x₀`. -/
theorem eventually_forall_u_notMem (x₀ : PresentedMap Jfam β A) {K : Set M} (hK : IsClosed K)
    (h : ∀ z, x₀.u z ∉ K) : ∀ᶠ x in 𝓝 x₀, ∀ z, x.u z ∉ K := by
  have hU : IsOpen (Prod.fst ⁻¹' Kᶜ : Set (M × ((γ : A) → γ.val.chart.X))) :=
    hK.isOpen_compl.preimage continuous_fst
  -- The image of `x₀` in the charts lies over the complement of `K`.
  have h₀ : (x₀.chartImage : Set (M × ((γ : A) → γ.val.chart.X))) ⊆ Prod.fst ⁻¹' Kᶜ := by
    intro q hq
    obtain ⟨w, rfl⟩ := x₀.mem_chartImage_iff.mp hq
    exact h w
  filter_upwards [continuous_chartImage.continuousAt.preimage_mem_nhds
    ((TopologicalSpace.Compacts.isOpen_subsets_of_isOpen hU).mem_nhds h₀)] with x hx z
  exact hx (x.mk_mem_chartImage z)

/-- **The point over `y` is continuous along continuous choices in the fibres.** Let `h` be a map
to the presented maps and `y` a map to the smooth locus of the family of the chart of `α`, both
continuous at `t₀`, with `y t` over `(h t).b α` for `t` near `t₀`. Then
`t ↦ (h t).graphPoint α (y t)` is continuous at `t₀`. -/
theorem continuousAt_graphPoint (α : A) {T : Type*} [TopologicalSpace T]
    {h : T → PresentedMap Jfam β A} {y : T → α.val.chart.Y} {t₀ : T}
    (hh : ContinuousAt h t₀) (hy : ContinuousAt y t₀)
    (hb : ∀ᶠ t in 𝓝 t₀, α.val.chart.family.proj (α.val.chart.family.incl (y t)) = (h t).b α) :
    ContinuousAt (fun t ↦ (h t).graphPoint α (y t)) t₀ := by
  -- The points of the image of `h t₀` in the charts off `O` have their `α`-coordinates in a
  -- compact set `K`, which misses the image of `y t₀` since the image in the charts is a graph
  -- over the chart of `α` (`PresentedMap.graphPoint_eq_of_mem`).
  refine (nhds_basis_opens _).tendsto_right_iff.mpr fun O ⟨hmem, hO⟩ ↦ ?_
  let K := (fun q : M × ((γ : A) → γ.val.chart.X) ↦ q.2 α) ''
    (((h t₀).chartImage : Set (M × ((γ : A) → γ.val.chart.X))) ∩ Oᶜ)
  have hK : IsCompact K :=
    ((h t₀).chartImage.isCompact.inter_right hO.isClosed_compl).image
      ((continuous_apply α).comp continuous_snd)
  have hp₀ : α.val.chart.family.incl (y t₀) ∉ K := by
    rintro ⟨q, ⟨hq, hqO⟩, hqy⟩
    exact hqO ((h t₀).graphPoint_eq_of_mem α hq hqy ▸ hmem)
  obtain ⟨W, W', hW, hW', hKW, hpW', hWW'⟩ :=
    SeparatedNhds.of_isCompact_isCompact hK isCompact_singleton
      (Set.disjoint_singleton_right.mpr hp₀)
  have hincl : ContinuousAt (fun t ↦ α.val.chart.family.incl (y t)) t₀ :=
    α.val.chart.family.isOpenEmbedding_incl.continuous.continuousAt.comp hy
  -- Near `t₀`, the points of the image of `h t` off `O` stay over `W`, while the image of `y t`
  -- stays in `W'`, and some point of the image of `h t` lies over it.
  filter_upwards [hh.eventually (eventually_inter_subset α hO.isClosed_compl hW
      fun q hq ↦ hKW ⟨q, hq, rfl⟩),
    hincl.preimage_mem_nhds (hW'.mem_nhds (hpW' rfl)), hb] with t ht htW' htb
  obtain ⟨q, hq, hqy⟩ := (h t).exists_mem_chartImage_of_proj_eq α htb
  rw [(h t).graphPoint_eq_of_mem α hq hqy]
  by_contra hqO
  exact Set.disjoint_left.mp hWW' (ht ⟨hq, hqO⟩) (show q.2 α ∈ W' from hqy ▸ htW')

/-- **The map read in the chart is continuous along continuous choices in the fibres.** Let `h`
be a map to the presented maps and `y` a map to the smooth locus of the family of the chart of
`α`, both continuous at `t₀`, with `y t` over `(h t).b α` for `t` near `t₀`. Then
`t ↦ (h t).chartRead α (y t)` is continuous at `t₀`. -/
theorem continuousAt_chartRead (α : A) {T : Type*} [TopologicalSpace T]
    {h : T → PresentedMap Jfam β A} {y : T → α.val.chart.Y} {t₀ : T}
    (hh : ContinuousAt h t₀) (hy : ContinuousAt y t₀)
    (hb : ∀ᶠ t in 𝓝 t₀, α.val.chart.family.proj (α.val.chart.family.incl (y t)) = (h t).b α) :
    ContinuousAt (fun t ↦ (h t).chartRead α (y t)) t₀ :=
  continuous_fst.continuousAt.comp (continuousAt_graphPoint α hh hy hb)

/-- **The map read in the chart along a fibre transport is continuous**, in the form of the
hypotheses `hf` and `hfp` of the continuation of transverse intersection points
(`SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`). Let `σ` be a
partial diffeomorphism from `V ×ˢ D` to the smooth locus of the family of the chart of `α`, over
the base, with `V` open and containing `x₀.b α`, as `NodalCurveFamily.exists_fibreChart` gives;
and let `lift` be continuous on an open set `Z`, which it maps into the image of `σ`. For
`z₀ ∈ Z`, the map `f (x, z) := x.chartRead α (σ.fiberTransport (x.b α) (lift z))` is continuous
at `(x₀, z₀)`, and at every point `(x, z)` near `(x₀, z₀)` the map `f (·, z)` is continuous at
`x`. -/
theorem continuousAt_chartRead_fiberTransport (α : A) {x₀ : PresentedMap Jfam β A}
    {V : Set α.val.chart.B} {D : Set ℂ}
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hV : IsOpen V) (hx₀ : x₀.b α ∈ V) (hs : σ.source = V ×ˢ D)
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {C : Type*} [TopologicalSpace C] {Z : Set C} (hZ : IsOpen Z) {lift : C → α.val.chart.Y}
    (hlift : ContinuousOn lift Z) (hZσ : Set.MapsTo lift Z σ.target) {z₀ : C} (hz₀ : z₀ ∈ Z) :
    ContinuousAt (fun q : PresentedMap Jfam β A × C ↦
        q.1.chartRead α (σ.fiberTransport (q.1.b α) (lift q.2))) (x₀, z₀) ∧
      ∀ᶠ q in 𝓝 (x₀, z₀), ContinuousAt (fun x : PresentedMap Jfam β A ↦
        x.chartRead α (σ.fiberTransport (x.b α) (lift q.2))) q.1 := by
  set N := (fun q : PresentedMap Jfam β A × C ↦ q.1.b α) ⁻¹' V ∩ Prod.snd ⁻¹' Z
  have hN : IsOpen N :=
    (hV.preimage ((continuous_b α).comp continuous_fst)).inter (hZ.preimage continuous_snd)
  have hf : ∀ q ∈ N, ContinuousAt (fun q : PresentedMap Jfam β A × C ↦
      q.1.chartRead α (σ.fiberTransport (q.1.b α) (lift q.2))) q := by
    intro q hq
    have hT : ContinuousAt (fun q : PresentedMap Jfam β A × C ↦ (q.1.b α, lift q.2)) q :=
      ((continuous_b α).comp continuous_fst).continuousAt.prodMk
        ((hlift.continuousAt (hZ.mem_nhds hq.2)).comp continuousAt_snd)
    refine continuousAt_chartRead α continuousAt_fst
      (((PartialDiffeomorph.contMDiffOn_fiberTransport hs).continuousOn.continuousAt
        ((hV.prod σ.open_target).mem_nhds (Set.mk_mem_prod hq.1 (hZσ hq.2)))).comp
        (f := fun q : PresentedMap Jfam β A × C ↦ (q.1.b α, lift q.2)) hT) ?_
    filter_upwards [hN.mem_nhds hq] with q' hq'
    exact PartialDiffeomorph.apply_fiberTransport
      (f := fun y ↦ α.val.chart.family.proj (α.val.chart.family.incl y)) hσ hs hq'.1 (hZσ hq'.2)
  have h₀ : (x₀, z₀) ∈ N := ⟨hx₀, hz₀⟩
  refine ⟨hf _ h₀, ?_⟩
  filter_upwards [hN.mem_nhds h₀] with q hq
  exact (hf q hq).comp_of_eq (Continuous.prodMk_left q.2).continuousAt rfl

end Continuity

end PresentedMap

end StableMap

end SymplecticGeometry

end
