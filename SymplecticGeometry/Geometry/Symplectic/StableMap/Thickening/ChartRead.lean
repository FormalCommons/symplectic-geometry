/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Submersion.FiberChart
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Topology
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks

/-!
# Reading a point of a thickened space in the chart of a datum

For a datum `α` of a finite set `A` of thickening data, a point `c` of the thickened space of `A`
has, through any thickened map `x` of its class, a point of the base of the chart of `α` and a
map from the fibre of the chart over that point to `M`. This file defines both on the thickened
space, as a first step towards the continuity of the footprint maps' inverses in the proof of
[Pardon2016], Theorem 9.2.10.

* `SymplecticGeometry.StableMap.thickened.chartBase A α c` is the point `x.b α` of the base
  (`thickened.chartBase_mk`), which arrows of thickened maps keep.
* `SymplecticGeometry.StableMap.thickened.graphPoint A α c y`, for a point `y` of the smooth locus
  of the family of the chart, is a point of the image in the charts of `c` (the second component
  of `SymplecticGeometry.StableMap.graph`) whose `α`-coordinate is the image of `y` in the total
  space. The image in the charts is a graph over each chart
  (`thickened.eq_of_mem_graph_of_snd_eq`): two of its points with the same `α`-coordinate come
  from points of a representative `x` with the same image in the glued curve. So there is at most
  one such point (`thickened.graphPoint_eq_of_mem`), and over `chartBase A α c` there is exactly
  one (`thickened.graphPoint_mem`, `thickened.snd_graphPoint_self`). Where there is none, the
  value is a point of `M × ((γ : A) → γ.val.chart.X)` fixed once for all `c`, so no `Nonempty M`
  is needed.
* `SymplecticGeometry.StableMap.thickened.chartRead A α c y` is the `M`-coordinate of
  `graphPoint A α c y`: for a representative `x`, it is `x.u z` for every `z` with
  `x.chartPoint α z` equal to the image of `y` (`thickened.chartRead_mk`).

Reading through the image in the charts, which isomorphic thickened maps share, makes
`graphPoint` and `chartRead` well defined on the thickened space without a choice of
representative.

For the topology of the thickened space, induced by the graph map:

* `SymplecticGeometry.StableMap.thickened.continuous_chartBase`: `chartBase A α` is continuous.
* `SymplecticGeometry.StableMap.thickened.eventually_inter_subset`: if the points of the image in
  the charts of `c₀` that lie in a closed set `S` of `M × ((γ : A) → γ.val.chart.X)` have their
  `α`-coordinates in an open set `W`, the same holds for every `c` near `c₀`.
* `SymplecticGeometry.StableMap.thickened.eventually_forall_u_notMem`: if `x₀.u` misses a closed
  set `K` of `M`, so does `x.u` for every representative `x` of every class near the class of
  `x₀`.
* `SymplecticGeometry.StableMap.thickened.continuousAt_graphPoint`: `graphPoint` is continuous
  along maps into the thickened space and the smooth locus that are continuous and stay over
  `chartBase`. The image in the charts is a graph over the compact fibre, every point of which it
  covers (`thickened.exists_mem_graph_of_proj_eq`), so this follows from
  `thickened.eventually_inter_subset`. Its first coordinate gives the same for `chartRead`
  (`thickened.continuousAt_chartRead`).
* `SymplecticGeometry.StableMap.thickened.continuousAt_chartRead_fiberTransport`: the map
  `(c, z) ↦ chartRead A α c (σ.fiberTransport (chartBase A α c) (lift z))`, for a fibre chart
  `σ` of the family of `α`, is continuous at `(c₀, z₀)` and continuous in `c` near it: the
  hypotheses on continuity of the continuation of transverse intersection points.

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

variable (A) in
/-- **The point of the base of the chart** of a datum `α` of `A` at a point of the thickened
space: the point `x.b α` of any thickened map `x` of its class (`thickened.chartBase_mk`), which
is well defined since arrows of thickened maps keep it. -/
def thickened.chartBase (α : A) : thickened Jfam g n β A → α.val.chart.B :=
  ObjectProperty.IsoClasses.lift (fun x _ ↦ x.b α) fun _ _ _ _ f ↦ ThickenedMap.b_eq_of_hom f α

theorem thickened.chartBase_def (α : A) (c : thickened Jfam g n β A) :
    thickened.chartBase A α c =
      ObjectProperty.IsoClasses.lift (fun x _ ↦ x.b α)
        (fun _ _ _ _ f ↦ ThickenedMap.b_eq_of_hom f α) c :=
  (rfl)

@[simp]
theorem thickened.chartBase_mk (α : A) (x : ThickenedMap Jfam β A)
    (hx : Finite (CategoryTheory.Aut x)) :
    thickened.chartBase A α (ObjectProperty.IsoClasses.mk x hx) = x.b α :=
  ObjectProperty.IsoClasses.lift_mk _ _ x hx

/-- **The image in the charts lies over the point of the base**: every point `q` of the image of
`c` in the charts has its `α`-coordinate in the fibre over `thickened.chartBase A α c`. -/
theorem thickened.proj_eq_chartBase_of_mem (α : A) {c : thickened Jfam g n β A}
    {q : M × ((γ : A) → γ.val.chart.X)} (hq : q ∈ (graph Jfam β A c).2.1) :
    α.val.chart.family.proj (q.2 α) = thickened.chartBase A α c := by
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [graph_mk] at hq
  obtain ⟨w, rfl⟩ := x.mem_chartImage_iff.mp hq
  rw [chartBase_mk]
  exact x.proj_chartPoint α w

/-- The space `M × ((γ : A) → γ.val.chart.X)` that holds the images in the charts is not empty
as soon as the thickened space of `A` has a point: the image in the charts of a thickened map has
a point. -/
theorem thickened.nonempty_prod_pi (c : thickened Jfam g n β A) :
    Nonempty (M × ((γ : A) → γ.val.chart.X)) := by
  induction c using ObjectProperty.IsoClasses.ind with | h x _ => ?_
  obtain ⟨w⟩ : Nonempty (Σ i, x.curve.X i) := inferInstance
  exact ⟨(x.u w, fun γ ↦ x.chartPoint γ w)⟩

/-- **The image in the charts is a graph over each chart**: two points of the image of `c` in the
charts with the same `α`-coordinate are equal. For a representative `x`, they are the points of
two points of the normalization with the same image in the glued curve
(`ThickenedMap.chartPoint_eq_chartPoint_iff`), which have the same image under `x.u` and the
same points in the charts of all data. -/
theorem thickened.eq_of_mem_graph_of_snd_eq (α : A) {c : thickened Jfam g n β A}
    {q q' : M × ((γ : A) → γ.val.chart.X)} (hq : q ∈ (graph Jfam β A c).2.1)
    (hq' : q' ∈ (graph Jfam β A c).2.1) (h : q.2 α = q'.2 α) : q = q' := by
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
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
    thickened.graphPoint A α (ObjectProperty.IsoClasses.mk x hx) y =
      (x.u z, fun γ ↦ x.chartPoint γ z) :=
  thickened.graphPoint_eq_of_mem α (graph_mk x hx ▸ x.mk_mem_chartImage z) h

variable (A) in
/-- **The map read in the chart** of a datum `α` of `A` at a point `c` of the thickened space:
at a point `y` of the smooth locus of the family of the chart, the `M`-coordinate of
`thickened.graphPoint A α c y`, a point of the image of `c` in the charts whose `α`-coordinate is
the image of `y` in the total space. For a thickened map `x` of the class of `c`, this is `x.u z`
for every point `z` of the normalization with `x.chartPoint α z` equal to that image
(`thickened.chartRead_mk`); so at a point `y` over `thickened.chartBase A α c` it reads `x.u`
through `x.φ α`. At a point `y` where the image of `c` in the charts has no such point, the value
is a point of `M` fixed once for all. -/
def thickened.chartRead (α : A) (c : thickened Jfam g n β A) (y : α.val.chart.Y) : M :=
  (thickened.graphPoint A α c y).1

theorem thickened.chartRead_def (α : A) (c : thickened Jfam g n β A) (y : α.val.chart.Y) :
    thickened.chartRead A α c y = (thickened.graphPoint A α c y).1 :=
  (rfl)

/-- The first coordinate of the point over `y` of the image in the charts is the map read in the
chart. -/
@[simp]
theorem thickened.fst_graphPoint (α : A) (c : thickened Jfam g n β A) (y : α.val.chart.Y) :
    (thickened.graphPoint A α c y).1 = thickened.chartRead A α c y :=
  (thickened.chartRead_def α c y).symm

/-- **The map read in the chart is that of a representative**: for a thickened map `x`, the map
read in the chart of `α` at the class of `x` takes the value `x.u z` at a point `y` whose image
in the total space is the point `x.chartPoint α z` that `x` assigns to `z`. -/
theorem thickened.chartRead_mk (α : A) (x : ThickenedMap Jfam β A)
    (hx : Finite (CategoryTheory.Aut x)) {y : α.val.chart.Y} {z : Σ i, x.curve.X i}
    (h : x.chartPoint α z = α.val.chart.family.incl y) :
    thickened.chartRead A α (ObjectProperty.IsoClasses.mk x hx) y = x.u z := by
  rw [← fst_graphPoint, graphPoint_mk α x hx h]

/-- **The map read in the chart at a point of the image in the charts**: if a point `q` of the
image of `c` in the charts has `α`-coordinate equal to the image of `y` in the total space, then
the map read in the chart of `α` at `c` takes the value `q.1`, the `M`-coordinate of `q`, at
`y`. -/
theorem thickened.chartRead_eq_of_mem (α : A) {c : thickened Jfam g n β A}
    {y : α.val.chart.Y} {q : M × ((γ : A) → γ.val.chart.X)}
    (hq : q ∈ (graph Jfam β A c).2.1) (h : q.2 α = α.val.chart.family.incl y) :
    thickened.chartRead A α c y = q.1 := by
  rw [← fst_graphPoint, graphPoint_eq_of_mem α hq h]

/-- **Every point of the fibre over the point of the base lies under the image in the charts**:
a point `p` of the total space of the chart of `α` over `thickened.chartBase A α c` is the
`α`-coordinate of a point of the image of `c` in the charts. With
`thickened.proj_eq_chartBase_of_mem`, the `α`-coordinates of the image in the charts are exactly
the fibre over `thickened.chartBase A α c`. -/
theorem thickened.exists_mem_graph_of_proj_eq (α : A) (c : thickened Jfam g n β A)
    {p : α.val.chart.X} (hp : α.val.chart.family.proj p = thickened.chartBase A α c) :
    ∃ q ∈ (graph Jfam β A c).2.1, q.2 α = p := by
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [chartBase_mk] at hp
  obtain ⟨w, rfl⟩ := x.exists_chartPoint_eq α hp
  exact ⟨(x.u w, fun γ ↦ x.chartPoint γ w), graph_mk x hx ▸ x.mk_mem_chartImage w, rfl⟩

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

section Continuity

/-! ### Continuity in the thickened space -/

variable [TopologicalSpace P]

/-- **The point of the base of the chart depends continuously on the point of the thickened
space.** -/
@[fun_prop]
theorem thickened.continuous_chartBase (α : A) :
    Continuous (thickened.chartBase (Jfam := Jfam) (β := β) A α) := by
  have hπ : Continuous fun q : M × ((γ : A) → γ.val.chart.X) ↦ α.val.chart.family.proj (q.2 α) :=
    α.val.chart.family.continuous_proj.comp ((continuous_apply α).comp continuous_snd)
  refine TopologicalSpace.Compacts.isEmbedding_singleton.continuous_iff.mpr ?_
  have h : (fun b ↦ ({b} : TopologicalSpace.Compacts _)) ∘ thickened.chartBase A α =
      TopologicalSpace.Compacts.map _ hπ ∘ (fun G ↦ G.2.1) ∘ graph Jfam β A := by
    funext c
    refine TopologicalSpace.Compacts.ext ?_
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,
      TopologicalSpace.Compacts.coe_map, TopologicalSpace.Compacts.coe_singleton]
    refine (Set.eq_singleton_iff_nonempty_unique_mem.mpr ⟨Set.Nonempty.image _ ?_, ?_⟩).symm
    · induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
      obtain ⟨w⟩ : Nonempty (Σ i, x.curve.X i) := inferInstance
      rw [graph_mk]
      exact ⟨_, x.mk_mem_chartImage w⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact thickened.proj_eq_chartBase_of_mem α hq
  rw [h]
  exact hπ.compacts_map.comp
    (continuous_fst_snd_graph (Finset.ne_empty_of_mem α.property))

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

/-- **Representatives of nearby classes keep missing a closed set.** Let `A` be a set of data
that is not empty, `x₀` a thickened map of the thickened space of `A`, and `K` a closed subset of
`M` that `x₀.u` misses. Then for every class `c` in a neighbourhood of the class of `x₀`, every
thickened map `x` of class `c` has `x.u` missing `K`. -/
theorem thickened.eventually_forall_u_notMem (hA : A ≠ ∅) (x₀ : ThickenedMap Jfam β A)
    (hx₀ : Finite (Aut x₀)) {K : Set M} (hK : IsClosed K) (h : ∀ z, x₀.u z ∉ K) :
    ∀ᶠ c in 𝓝 (ObjectProperty.IsoClasses.mk x₀ hx₀),
      ∀ (x : ThickenedMap Jfam β A) (hx : Finite (Aut x)),
        ObjectProperty.IsoClasses.mk x hx = c → ∀ z, x.u z ∉ K := by
  have hU : IsOpen (Prod.fst ⁻¹' Kᶜ : Set (M × ((γ : A) → γ.val.chart.X))) :=
    hK.isOpen_compl.preimage continuous_fst
  -- The image of `x₀` in the charts lies over the complement of `K`.
  have h₀ : ((graph Jfam β A (ObjectProperty.IsoClasses.mk x₀ hx₀)).2.1 :
      Set (M × ((γ : A) → γ.val.chart.X))) ⊆ Prod.fst ⁻¹' Kᶜ := by
    intro q hq
    rw [graph_mk] at hq
    obtain ⟨w, rfl⟩ := x₀.mem_chartImage_iff.mp hq
    exact h w
  filter_upwards [(continuous_fst_snd_graph hA).continuousAt.preimage_mem_nhds
    ((TopologicalSpace.Compacts.isOpen_subsets_of_isOpen hU).mem_nhds h₀)] with c hc x hx hxc z
  subst hxc
  have hm : (x.u z, fun γ ↦ x.chartPoint γ z) ∈
      (graph Jfam β A (ObjectProperty.IsoClasses.mk x hx)).2.1 := by
    rw [graph_mk]
    exact x.mk_mem_chartImage z
  exact hc hm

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

/-- **The map read in the chart is continuous along continuous choices in the fibres.** Let `h`
be a map to the thickened space of `A` and `y` a map to the smooth locus of the family of the
chart of `α`, both continuous at `t₀`, with `y t` over `thickened.chartBase A α (h t)` for `t`
near `t₀`. Then `t ↦ thickened.chartRead A α (h t) (y t)` is continuous at `t₀`. -/
theorem thickened.continuousAt_chartRead (α : A) {T : Type*} [TopologicalSpace T]
    {h : T → thickened Jfam g n β A} {y : T → α.val.chart.Y} {t₀ : T}
    (hh : ContinuousAt h t₀) (hy : ContinuousAt y t₀)
    (hb : ∀ᶠ t in 𝓝 t₀, α.val.chart.family.proj (α.val.chart.family.incl (y t)) =
      thickened.chartBase A α (h t)) :
    ContinuousAt (fun t ↦ thickened.chartRead A α (h t) (y t)) t₀ :=
  continuous_fst.continuousAt.comp (thickened.continuousAt_graphPoint α hh hy hb)

/-- **The map read in the chart along a fibre transport is continuous**, in the form of the
hypotheses `hf` and `hfp` of the continuation of transverse intersection points
(`SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`). Let `σ` be a
partial diffeomorphism from `V ×ˢ D` to the smooth locus of the family of the chart of `α`, over
the base, with `V` open and containing `thickened.chartBase A α c₀`, as
`NodalCurveFamily.exists_fibreChart` gives; and let `lift` be continuous on an open set `Z`,
which it maps into the image of `σ`. For `z₀ ∈ Z`, the map
`f (c, z) := thickened.chartRead A α c (σ.fiberTransport (thickened.chartBase A α c) (lift z))`
is continuous at `(c₀, z₀)`, and at every point `(c, z)` near `(c₀, z₀)` the map `f (·, z)` is
continuous at `c`. -/
theorem thickened.continuousAt_chartRead_fiberTransport (α : A) {c₀ : thickened Jfam g n β A}
    {V : Set α.val.chart.B} {D : Set ℂ}
    {σ : PartialDiffeomorph (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, CurveChartModel g n α.val.r).prod 𝓘(ℝ, ℂ)) (α.val.chart.B × ℂ) α.val.chart.Y ∞}
    (hV : IsOpen V) (hc₀ : thickened.chartBase A α c₀ ∈ V) (hs : σ.source = V ×ˢ D)
    (hσ : ∀ q ∈ σ.source, α.val.chart.family.proj (α.val.chart.family.incl (σ q)) = q.1)
    {C : Type*} [TopologicalSpace C] {Z : Set C} (hZ : IsOpen Z) {lift : C → α.val.chart.Y}
    (hlift : ContinuousOn lift Z) (hZσ : Set.MapsTo lift Z σ.target) {z₀ : C} (hz₀ : z₀ ∈ Z) :
    ContinuousAt (fun q : thickened Jfam g n β A × C ↦ thickened.chartRead A α q.1
        (σ.fiberTransport (thickened.chartBase A α q.1) (lift q.2))) (c₀, z₀) ∧
      ∀ᶠ q in 𝓝 (c₀, z₀), ContinuousAt (fun c ↦ thickened.chartRead A α c
        (σ.fiberTransport (thickened.chartBase A α c) (lift q.2))) q.1 := by
  set N := (fun q : thickened Jfam g n β A × C ↦ thickened.chartBase A α q.1) ⁻¹' V ∩
    Prod.snd ⁻¹' Z
  have hN : IsOpen N :=
    (hV.preimage ((thickened.continuous_chartBase α).comp continuous_fst)).inter
      (hZ.preimage continuous_snd)
  have hf : ∀ q ∈ N, ContinuousAt (fun q : thickened Jfam g n β A × C ↦ thickened.chartRead A α
      q.1 (σ.fiberTransport (thickened.chartBase A α q.1) (lift q.2))) q := by
    intro q hq
    have hT : ContinuousAt (fun q : thickened Jfam g n β A × C ↦
        (thickened.chartBase A α q.1, lift q.2)) q :=
      ((thickened.continuous_chartBase α).comp continuous_fst).continuousAt.prodMk
        ((hlift.continuousAt (hZ.mem_nhds hq.2)).comp continuousAt_snd)
    refine thickened.continuousAt_chartRead α continuousAt_fst
      (((PartialDiffeomorph.contMDiffOn_fiberTransport hs).continuousOn.continuousAt
        ((hV.prod σ.open_target).mem_nhds (Set.mk_mem_prod hq.1 (hZσ hq.2)))).comp
        (f := fun q : thickened Jfam g n β A × C ↦ (thickened.chartBase A α q.1, lift q.2)) hT) ?_
    filter_upwards [hN.mem_nhds hq] with q' hq'
    exact PartialDiffeomorph.apply_fiberTransport
      (f := fun y ↦ α.val.chart.family.proj (α.val.chart.family.incl y)) hσ hs hq'.1 (hZσ hq'.2)
  have h₀ : (c₀, z₀) ∈ N := ⟨hc₀, hz₀⟩
  refine ⟨hf _ h₀, ?_⟩
  filter_upwards [hN.mem_nhds h₀] with q hq
  exact (hf q hq).comp_of_eq (Continuous.prodMk_left q.2).continuousAt rfl

end Continuity

end StableMap

end SymplecticGeometry

end
