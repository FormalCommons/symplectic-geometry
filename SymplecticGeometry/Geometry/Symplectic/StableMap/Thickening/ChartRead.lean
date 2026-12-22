/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Topology

/-!
# Reading a point of a thickened space in the chart of a datum

For a datum `α` of a finite set `A` of thickening data, a point `c` of the thickened space of `A`
has, through any thickened map `x` of its class, a point of the base of the chart of `α` and a
map from the fibre of the chart over that point to `M`. This file defines both on the thickened
space, as a first step towards the continuity of the footprint maps' inverses in the proof of
[Pardon2016], Theorem 9.2.10.

* `SymplecticGeometry.StableMap.thickened.chartBase A α c` is the point `x.b α` of the base
  (`thickened.chartBase_mk`), which arrows of thickened maps keep.
* `SymplecticGeometry.StableMap.thickened.chartRead A α c y`, for a point `y` of the smooth locus
  of the family of the chart, is the `M`-coordinate of a point of the image in the charts of `c`
  (the second component of `SymplecticGeometry.StableMap.graph`) whose `α`-coordinate is the
  image of `y` in the total space. All such points have the same `M`-coordinate: for a
  representative `x`, it is `x.u z` for every `z` with `x.chartPoint α z` equal to that image,
  since such points `z` have the same image in the glued curve (`thickened.chartRead_mk`). Where
  there is no such point, as off the fibre over `chartBase A α c`, the value is a point of
  `M × ((γ : A) → γ.val.chart.X)` fixed once for all `c`, so no `Nonempty M` is needed.

Reading through the image in the charts, which isomorphic thickened maps share, makes
`chartRead` well defined on the thickened space without a choice of representative.

For the topology of the thickened space, induced by the graph map:

* `SymplecticGeometry.StableMap.thickened.continuous_chartBase`: `chartBase A α` is continuous,
  since the image in the charts of `c`, projected to the base of the chart of `α`, is the single
  point `chartBase A α c`, and `Continuous.compacts_map` with
  `TopologicalSpace.Compacts.isEmbedding_singleton` gives continuity.
* `SymplecticGeometry.StableMap.thickened.eventually_preimage_subset`: if the points of the image
  in the charts of `c₀` whose `M`-coordinate lies in a closed set `S` have their `α`-coordinates
  in an open set `W`, the same holds near `c₀`, by
  `TopologicalSpace.Compacts.isOpen_subsets_of_isOpen` for the complement of
  `S ×ˢ (the preimage of Wᶜ)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Theorem 9.2.10.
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

variable (A) in
/-- **The point of the base of the chart** of a datum `α` of `A` at a point of the thickened
space: the point `x.b α` of any thickened map `x` of its class (`thickened.chartBase_mk`), which
is well defined since arrows of thickened maps keep it. -/
def thickened.chartBase (α : A) : thickened Jfam g n β A → α.val.chart.B :=
  thickened.lift (fun x _ ↦ x.b α) fun _ _ _ _ ⟨f⟩ ↦ ThickenedMap.b_eq_of_hom f.hom α

theorem thickened.chartBase_def (α : A) (c : thickened Jfam g n β A) :
    thickened.chartBase A α c =
      thickened.lift (fun x _ ↦ x.b α) (fun _ _ _ _ ⟨f⟩ ↦ ThickenedMap.b_eq_of_hom f.hom α) c :=
  (rfl)

@[simp]
theorem thickened.chartBase_mk (α : A) (x : ThickenedMap Jfam β A)
    (hx : Finite (CategoryTheory.Aut x)) :
    thickened.chartBase A α (thickened.mk x hx) = x.b α :=
  thickened.lift_mk _ _ x hx

/-- The space `M × ((γ : A) → γ.val.chart.X)` that holds the images in the charts is not empty
as soon as the thickened space of `A` has a point: the image in the charts of a thickened map has
a point. -/
theorem thickened.nonempty_prod_pi (c : thickened Jfam g n β A) :
    Nonempty (M × ((γ : A) → γ.val.chart.X)) := by
  induction c with | h x _ => ?_
  obtain ⟨q⟩ := (inferInstance : Nonempty (TauCeti.NodalGluing.GluedCurve x.curve.data))
  obtain ⟨w, -⟩ := Quotient.exists_rep q
  exact ⟨(x.u w, fun γ ↦ x.chartPoint γ w)⟩

variable (A) in
/-- **The map read in the chart** of a datum `α` of `A` at a point `c` of the thickened space:
at a point `y` of the smooth locus of the family of the chart, the `M`-coordinate of a point of
the image of `c` in the charts whose `α`-coordinate is the image of `y` in the total space. For a
thickened map `x` of the class of `c`, this is `x.u z` for every point `z` of the normalization
with `x.chartPoint α z` equal to that image (`thickened.chartRead_mk`); so at a point `y` over
`thickened.chartBase A α c` it reads `x.u` through `x.φ α`. At a point `y` where the image of `c`
in the charts has no such point, the value is a point of `M` fixed once for all. -/
def thickened.chartRead (α : A) (c : thickened Jfam g n β A) (y : α.val.chart.Y) : M :=
  (@Classical.epsilon _ c.nonempty_prod_pi fun q ↦
    q ∈ (graph Jfam β A c).2.1 ∧ q.2 α = α.val.chart.family.incl y).1

theorem thickened.chartRead_def (α : A) (c : thickened Jfam g n β A) (y : α.val.chart.Y) :
    thickened.chartRead A α c y =
      (@Classical.epsilon _ c.nonempty_prod_pi fun q ↦
        q ∈ (graph Jfam β A c).2.1 ∧ q.2 α = α.val.chart.family.incl y).1 :=
  (rfl)

/-- **The map read in the chart is that of a representative**: for a thickened map `x`, the map
read in the chart of `α` at the class of `x` takes the value `x.u z` at a point `y` whose image
in the total space is the point `x.chartPoint α z` that `x` assigns to `z`. -/
theorem thickened.chartRead_mk (α : A) (x : ThickenedMap Jfam β A)
    (hx : Finite (CategoryTheory.Aut x)) {y : α.val.chart.Y} {z : Σ i, x.curve.X i}
    (h : x.chartPoint α z = α.val.chart.family.incl y) :
    thickened.chartRead A α (thickened.mk x hx) y = x.u z := by
  rw [chartRead_def, graph_mk]
  obtain ⟨hmem, hq⟩ := Classical.epsilon_spec (p := fun q ↦
      q ∈ x.chartImage ∧ q.2 α = α.val.chart.family.incl y)
    ⟨(x.u z, fun γ ↦ x.chartPoint γ z), x.mk_mem_chartImage z, h⟩
  obtain ⟨w, hw⟩ := x.mem_chartImage_iff.mp hmem
  rw [← hw] at hq ⊢
  have hwz := (x.chartPoint_eq_chartPoint_iff α).mp (hq.trans h.symm)
  rw [← TauCeti.NodalGluing.GluedCurve.lift_mk x.curve.data x.u x.apply_fstPoint, hwz,
    TauCeti.NodalGluing.GluedCurve.lift_mk]

/-- **The map read in the chart at a point of the image in the charts**: if a point `q` of the
image of `c` in the charts has `α`-coordinate equal to the image of `y` in the total space, then
the map read in the chart of `α` at `c` takes the value `q.1`, the `M`-coordinate of `q`, at
`y`. -/
theorem thickened.chartRead_eq_of_mem (α : A) {c : thickened Jfam g n β A}
    {y : α.val.chart.Y} {q : M × ((γ : A) → γ.val.chart.X)}
    (hq : q ∈ (graph Jfam β A c).2.1) (h : q.2 α = α.val.chart.family.incl y) :
    thickened.chartRead A α c y = q.1 := by
  induction c with | h x hx => ?_
  rw [graph_mk] at hq
  obtain ⟨w, rfl⟩ := x.mem_chartImage_iff.mp hq
  exact thickened.chartRead_mk α x hx h

section Continuity

/-! ### Continuity in the thickened space -/

variable [TopologicalSpace P]

/-- **The point of the base of the chart depends continuously on the point of the thickened
space.** The image in the charts of `c`, projected to the base of the chart of `α` through the
`α`-coordinate, is the single point `thickened.chartBase A α c`, and the image of a compact set
under a continuous map depends continuously on it in the Vietoris topology. -/
@[fun_prop]
theorem thickened.continuous_chartBase (α : A) :
    Continuous (thickened.chartBase (Jfam := Jfam) (β := β) A α) := by
  have hπ : Continuous fun q : M × ((γ : A) → γ.val.chart.X) ↦ α.val.chart.family.proj (q.2 α) :=
    α.val.chart.family.continuous_proj.comp ((continuous_apply α).comp continuous_snd)
  refine TopologicalSpace.Compacts.isEmbedding_singleton.continuous_iff.mpr ?_
  have h : (fun b ↦ ({b} : TopologicalSpace.Compacts _)) ∘ thickened.chartBase A α =
      TopologicalSpace.Compacts.map _ hπ ∘ (fun G ↦ G.2.1) ∘ graph Jfam β A := by
    funext c
    rw [Function.comp_apply]
    induction c with | h x hx => ?_
    obtain ⟨q⟩ := (inferInstance : Nonempty (TauCeti.NodalGluing.GluedCurve x.curve.data))
    obtain ⟨w, -⟩ := Quotient.exists_rep q
    have : Nonempty (Σ i, x.curve.X i) := ⟨w⟩
    refine TopologicalSpace.Compacts.ext ?_
    rw [Function.comp_apply, Function.comp_apply, graph_mk, TopologicalSpace.Compacts.coe_map,
      ThickenedMap.coe_chartImage, ← Set.range_comp, TopologicalSpace.Compacts.coe_singleton,
      chartBase_mk]
    simp only [Function.comp_def, ThickenedMap.proj_chartPoint, Set.range_const]
  rw [h]
  exact hπ.compacts_map.comp ((continuous_fst.comp continuous_snd).comp
    (isEmbedding_graph (Finset.ne_empty_of_mem α.property)).continuous)

/-- **The image in the charts over a closed set stays in an open set nearby.** Let `S` be a
closed subset of `M` and `W` an open subset of the total space of the chart of `α`. If every
point of the image of `c₀` in the charts with `M`-coordinate in `S` has its `α`-coordinate in `W`,
then the same holds for the image of every `c` in a neighbourhood of `c₀`. -/
theorem thickened.eventually_preimage_subset (α : A) {c₀ : thickened Jfam g n β A} {S : Set M}
    (hS : IsClosed S) {W : Set α.val.chart.X} (hW : IsOpen W)
    (h : ((graph Jfam β A c₀).2.1 : Set (M × ((γ : A) → γ.val.chart.X))) ∩ Prod.fst ⁻¹' S ⊆
      (fun q ↦ q.2 α) ⁻¹' W) :
    ∀ᶠ c in 𝓝 c₀, ((graph Jfam β A c).2.1 : Set (M × ((γ : A) → γ.val.chart.X))) ∩
      Prod.fst ⁻¹' S ⊆ (fun q ↦ q.2 α) ⁻¹' W := by
  have hU : IsOpen (S ×ˢ ((fun q : (γ : A) → γ.val.chart.X ↦ q α) ⁻¹' W)ᶜ)ᶜ :=
    (hS.prod (hW.preimage (continuous_apply α)).isClosed_compl).isOpen_compl
  have hsub {K : Set (M × ((γ : A) → γ.val.chart.X))} :
      K ⊆ (S ×ˢ ((fun q : (γ : A) → γ.val.chart.X ↦ q α) ⁻¹' W)ᶜ)ᶜ ↔
        K ∩ Prod.fst ⁻¹' S ⊆ (fun q ↦ q.2 α) ⁻¹' W := by
    simp only [Set.subset_def, Set.mem_compl_iff, Set.mem_prod, Set.mem_inter_iff,
      Set.mem_preimage, not_and, not_not, and_imp]
  have hg : Continuous fun c : thickened Jfam g n β A ↦ (graph Jfam β A c).2.1 :=
    (continuous_fst.comp continuous_snd).comp
      (isEmbedding_graph (Finset.ne_empty_of_mem α.property)).continuous
  filter_upwards [hg.continuousAt.preimage_mem_nhds
    ((TopologicalSpace.Compacts.isOpen_subsets_of_isOpen hU).mem_nhds (hsub.mpr h))] with c hc
  exact hsub.mp hc

end Continuity

end StableMap

end SymplecticGeometry

end
