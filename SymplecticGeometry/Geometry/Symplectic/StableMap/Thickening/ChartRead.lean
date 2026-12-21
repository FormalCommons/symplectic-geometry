/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening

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

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], proof of Theorem 9.2.10.
-/

public noncomputable section

open scoped Manifold ContDiff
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

end StableMap

end SymplecticGeometry

end
