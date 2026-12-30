/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.ChartPresentation
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Datum
public import SymplecticGeometry.CategoryTheory.IsoClasses
public import TauCeti.RepresentationTheory.Continuous.Intertwining
public import TauCeti.RepresentationTheory.Pi.External
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.CategoryTheory.Endomorphism
import SymplecticGeometry.CategoryTheory.NatIso

/-!
# Thickened maps of the Gromov–Witten atlas

This file defines the thickened maps and the thickened spaces of the implicit atlas on the moduli
space of stable maps of genus `g` with `n` marks in a manifold `M`, for the thickening data
`SymplecticGeometry.StableMap.Datum` of `StableMap/Thickening/Datum.lean`
([Pardon2016], Definitions 9.2.3 and 9.2.4).

For a finite set `A` of data and a family `Jfam` of almost complex structures on `M` over `P`,
`SymplecticGeometry.StableMap.ThickenedMap Jfam β A` is an `A`-thickened map of class `β`
([Pardon2016], Definition 9.2.3): a parameter `p`, a smooth map `u` from a marked nodal curve
(a `SymplecticGeometry.StableMap.SmoothNodalMap`, as for stable maps), and for each datum `α`
a vector `e α`, a marking by the points where `u` meets the divisor of `α`, and an
isomorphism `φ α` to a fibre of its chart, such that `u` solves the thickened equation, in which
the perturbation of `e α` is pulled back along `φ α`
(`SymplecticGeometry.CurveChart.pullback`).
It extends `SymplecticGeometry.StableMap.PresentedMap Jfam β A`, the structure of all these
fields but the transversality of `u` to the divisors and the condition that the extra marks of
each datum are the points sent into its divisor. At each datum, a presented map holds one
presentation of its curve in the chart (`SymplecticGeometry.CurveChart.Presentation`, of
`StableMap/ChartPresentation.lean`, the structure of Pardon's data at a stable map), its field
`presentation`. Its points in the charts of the data are those of these presentations
(`SymplecticGeometry.CurveChart.Presentation.chartPoint`), and thickened maps use them through
this extension.
The isomorphisms of thickened maps are the arrows of the map groupoid between thickened maps with
the same parameter and vectors that intertwine the `φ α`. As for
`SymplecticGeometry.StableMap`, the groupoid is induced from the product of a discrete groupoid
with the map groupoid, here with target `M` times the total spaces of the charts
(`SymplecticGeometry.StableMap.ThickenedMap.toChartElements`); its API is `homMk`,
`homMkOfAuxiliaryIso`, `hom_ext`, `toElementsFunctor` and `nonempty_hom_iff`.

A family `γ` of elements of the groups of the data acts on the thickened maps (an `SMul`
instance): `γ α` acts on the presentation at each datum `α` (`ThickenedMap.smul_presentation`),
moving `b α` by `γ α` and composing `φ α` with the isomorphism of fibres
`CurveChart.fibreIso (γ α) (b α)`, and `α.ρ (γ α)` acts on `e α`. On the vectors, this is the
continuous linear equivalence
`(Representation.externalPi fun α ↦ α.val.ρ).toContinuousLinearEquiv γ` given by Tau Ceti's
external product of the representations of the data
(`ThickenedMap.externalPi_toContinuousLinearEquiv_e`). The thickened equation is kept because
the pullback of the perturbation is invariant
(`SymplecticGeometry.StableMap.Datum.pullback_perturbation_trans_fibreIso`). The action carries
arrows to arrows (the functor `SymplecticGeometry.StableMap.ThickenedMap.smulFunctor`), and it
is a `MulAction`, since the action on presentations is one
(`SymplecticGeometry.CurveChart.Presentation`) and the representations of the data are
multiplicative.
It is `ThickenedMap.keepCurveFunctor` for a map that keeps the curve (`ThickenedMap.KeepsCurve`;
the builder takes its source to be any category with a functor to thickened maps, here the
identity), fully faithful as the action reflects arrows
(`ThickenedMap.KeepsCurve.ReflectsArrows`), so the action keeps the finiteness of the automorphism
group (`ThickenedMap.finite_aut_smul_iff`) and descends to a `MulAction` on the thickened space
below (`thickened.smul_mk`), for which the
Kuranishi maps are equivariant (`SymplecticGeometry.StableMap.kuranishi_act`).

The thickened space `SymplecticGeometry.StableMap.thickened Jfam g n β A` is the set of
isomorphism classes of the `A`-thickened maps of class `β` with finite automorphism group, with
the API of `CategoryTheory.ObjectProperty.IsoClasses`, of which it is an abbreviation. Since an
arrow of thickened maps preserves the vectors, the vector `e α` descends to the Kuranishi map
`SymplecticGeometry.StableMap.kuranishi A α` of each datum `α` of `A`. The arrows of thickened
maps may permute the extra marks of the markings, so the order of these marks is not part of a
point of the thickened space.

The image of the normalization of a thickened map under its map and its points in the charts is
a compact subset `SymplecticGeometry.StableMap.PresentedMap.chartImage` of `M` times the total
spaces of the charts. When `A` is not empty, a thickened map is determined up to isomorphism by
its parameter, its vectors and this image
(`SymplecticGeometry.StableMap.ThickenedMap.nonempty_hom_iff_chartImage_eq`): over a datum `α`,
the image fixes the fibre of the chart, hence the curve through `φ α`, and the map. The graph of
a presented map (`SymplecticGeometry.StableMap.PresentedMap.graph`), in
`P × TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X)) × ((α : A) → α.val.E)`, is made
of these three, and it descends to the graph map `SymplecticGeometry.StableMap.graph` of the
thickened space, which is injective (`SymplecticGeometry.StableMap.graph_injective`). The
parameter is needed: a constant map can be holomorphic for every structure of the family.
The action of the groups of the data moves the image in the charts by the homeomorphism
`SymplecticGeometry.StableMap.chartSMulHomeomorph`, made of their actions on the total spaces of
the charts (`SymplecticGeometry.StableMap.ThickenedMap.chartImage_smul`,
`SymplecticGeometry.StableMap.graph_smul`). The topology of the thickened spaces is not defined
here.

When `A` is not empty, there is at most one arrow between two thickened maps
(`SymplecticGeometry.StableMap.ThickenedMap.subsingleton_hom`): an arrow keeps the points in the
chart of a datum of `A`, which tell apart the points of the glued curve, and an isomorphism out
of a prestable domain is determined by its action on the glued curve. So the automorphism group
of such a thickened map is trivial (`ThickenedMap.subsingleton_aut`), and in particular finite
(`ThickenedMap.finite_aut`),
as in the proof of [Pardon2016], Lemma 9.2.9.

For the empty set of data there is nothing to add to a map: a thickened map for no data is
pseudoholomorphic, its arrows are those of the map groupoid between maps with the same parameter
(`SymplecticGeometry.StableMap.ThickenedMap.homEquivOfEmpty`), and so its automorphism group is
the isotropy group of its map
(`SymplecticGeometry.StableMap.ThickenedMap.autMulEquivIsotropyOfEmpty`). Hence the thickened maps
for no data with finite automorphism group are the stable maps
(`SymplecticGeometry.StableMap.ThickenedMap.toStableMap`,
`SymplecticGeometry.StableMap.toThickenedMap`), and the thickened space of no data is the moduli
set (`SymplecticGeometry.StableMap.thickenedEmptyEquiv`). More generally, a stable map with a
marking, a point of the base and an isomorphism to a fibre for each datum of a set `A` whose
divisors it meets transversally gives the `A`-thickened map
`SymplecticGeometry.StableMap.ThickenedMap.ofStableMap`, with vanishing vectors; `toThickenedMap`
is its case `A = ∅` (`ThickenedMap.ofStableMap_empty`). Its automorphism group is finite
for every `A` (`ThickenedMap.finite_aut_ofStableMap`): it is trivial when `A` is not empty
(`subsingleton_aut`), and it is that of `toThickenedMap` when `A = ∅`. The construction uses of
`x` only its smooth nodal map, its parameter and the vanishing of its `∂bar`: it is the case of
a stable map of `SymplecticGeometry.StableMap.ThickenedMap.ofDelbarEqZero`, which builds the
thickened map with vector `0` from these, as for a presented map whose perturbation terms vanish
(`SymplecticGeometry.StableMap.PresentedMap.delbar_eq_zero_of_perturbation_eq_zero`). Both
extend the presented maps `SymplecticGeometry.StableMap.PresentedMap.ofStableMap` and
`SymplecticGeometry.StableMap.PresentedMap.ofDelbarEqZero`, with vector `0` and any presentations
of the curve in the charts of the data, which need no transversality; the thickened equation is
proved there, once.

The perturbations take values in all real linear maps from the tangent spaces of the fibres to
`TM`, not only in the antilinear ones. So a datum does not depend on an almost complex structure
of `M`, and the same data serve every structure of a family; the thickened equation projects the
perturbation onto its antilinear part for the structure at hand. Since the antilinear part is
additive, the equation says that the derivative of the map plus the sum of the pullbacks of the
perturbations is complex linear
(`SymplecticGeometry.StableMap.PresentedMap.isComplexLinear_mfderiv_add_sum_pullback`).

When `A` is not empty, the map of a thickened map has finite isotropy group
(`SymplecticGeometry.StableMap.ThickenedMap.finite_isotropy`), whatever its vectors: an automorphism
of the curve that intertwines the map permutes the points sent into the divisor of a datum `α`
(`ThickenedMap.isotropyToAuxiliaryAut`), so it is an automorphism of the curve marked by
`marking α`, and through `φ α` of a fibre of the chart of `α`, whose automorphisms form a stabilizer
of the finite group of the chart (`CurveChart.finite_auxiliaryAut_fibre`). So forgetting all the
data of a thickened map gives a map with finite automorphism group, as the footprint map to the
thickened space of `∅` needs. The map `isotropyToAuxiliaryAut` is the case `x = y` of
`ThickenedMap.markingIso`: an isomorphism `e` of the marked curves of thickened maps `x` and `y`
with `y.u ∘ e = x.u` is an isomorphism from the curve marked by `(x.presentation α).marking` to the
curve marked by `(y.presentation α).marking`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.3 and 9.2.4, Lemma 9.2.9.
-/

public noncomputable section

open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g n r : ℕ}

namespace StableMap

section ThickenedMap

open CategoryTheory TauCeti TauCeti.NodalGluing
open scoped TauCeti.ComplexManifold

variable {P : Type}

/-! ### Presented maps -/

/-- **A presented map** for a finite set `A` of thickening data, for a family `Jfam` of almost
complex structures on `M` over `P`, in the class `β`: a smooth map `u` of class `β` from a
prestable domain with `n` ordered marks (`SymplecticGeometry.StableMap.SmoothNodalMap`, which it
extends), a parameter `p`, and for each datum `α ∈ A` a vector `e α` of its obstruction space and
a presentation of the curve in the chart of `α` (`SymplecticGeometry.CurveChart.Presentation`): a
marking `marking α` with `n + r α` labels whose first `n` points are the marks of the curve, a
point `b α` of the base of the chart and an isomorphism `φ α` from the curve with `marking α` to
the fibre of the chart over `b α`, such that `u` solves the thickened equation.

These are the fields of `SymplecticGeometry.StableMap.ThickenedMap` except that `u` need not be
transverse to the divisors of the data, and the last `r α` points of `marking α` need not be the
points that `u` sends into the divisor of `α`. -/
structure PresentedMap (Jfam : P → SmoothAlmostComplexStructure I M) (β : secondHomology M)
    (A : Finset (Datum I M g n)) extends SmoothNodalMap I M g n β where
  /-- The parameter of the presented map. -/
  p : P
  /-- The vector of the obstruction space of each datum. -/
  e (α : A) : α.val.E
  /-- The presentation of the curve in the chart of each datum: a marking extending the ordered
  marks, a point of the base of the chart and an isomorphism to the fibre there. -/
  presentation (α : A) : α.val.chart.Presentation curve
  /-- **The thickened equation.** -/
  delbar_add_sum_eq_zero (z : Σ i, curve.X i) :
    (delbar (Jfam p) u z : TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u z)) +
      ∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam p).almostComplexStructureAt (u z)).toLinearMap
        (α.val.chart.pullback (α.val.perturbation (e α)).val (presentation α).φ u z) = 0

namespace PresentedMap

variable {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

/-- **Extensionality of presented maps**: two presented maps are equal when they have the same
smooth nodal map, parameter and vectors, and the same presentation at each datum. The
presentations are compared as heterogeneous equalities, since their types depend on the curve. -/
@[ext]
theorem ext {x y : PresentedMap Jfam β A} (h : x.toSmoothNodalMap = y.toSmoothNodalMap)
    (hp : x.p = y.p) (he : x.e = y.e) (hd : ∀ α, x.presentation α ≍ y.presentation α) : x = y := by
  obtain ⟨_, _, _, dx, _⟩ := x
  obtain ⟨_, _, _, dy, _⟩ := y
  dsimp only at h hp he hd
  subst h hp he
  obtain rfl : dx = dy := funext fun α ↦ eq_of_heq (hd α)
  rfl

/-- The image of the normalization of a presented map under the map and the points in the charts
of the data, a compact subset of `M × ((α : A) → α.val.chart.X)`. -/
def chartImage (x : PresentedMap Jfam β A) :
    TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X)) :=
  ⟨Set.range fun w ↦ (x.u w, fun α ↦ (x.presentation α).chartPoint w),
    isCompact_range (x.continuous_u.prodMk
      (continuous_pi fun α ↦ (x.presentation α).continuous_chartPoint))⟩

@[simp]
theorem coe_chartImage (x : PresentedMap Jfam β A) :
    (x.chartImage : Set (M × ((α : A) → α.val.chart.X))) =
      Set.range fun w ↦ (x.u w, fun α ↦ (x.presentation α).chartPoint w) :=
  (rfl)

@[simp]
theorem mem_chartImage_iff (x : PresentedMap Jfam β A) {q : M × ((α : A) → α.val.chart.X)} :
    q ∈ x.chartImage ↔ ∃ w, (x.u w, fun α ↦ (x.presentation α).chartPoint w) = q := by
  rw [← SetLike.mem_coe, coe_chartImage, Set.mem_range]

@[simp high]
theorem mk_mem_chartImage (x : PresentedMap Jfam β A) (w : Σ i, x.curve.X i) :
    (x.u w, fun α ↦ (x.presentation α).chartPoint w) ∈ x.chartImage :=
  x.mem_chartImage_iff.mpr ⟨w, rfl⟩

/-- **The graph** of a presented map: its parameter, its image in `M` times the total spaces of the
charts of the data (`chartImage`), and its vectors. -/
def graph (x : PresentedMap Jfam β A) :
    P × TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X)) × ((α : A) → α.val.E) :=
  (x.p, x.chartImage, x.e)

theorem graph_def (x : PresentedMap Jfam β A) : x.graph = (x.p, x.chartImage, x.e) :=
  (rfl)

/-- The first coordinate of the graph of a presented map is its parameter. -/
@[simp]
theorem fst_graph (x : PresentedMap Jfam β A) : x.graph.1 = x.p :=
  (rfl)

/-- The second coordinate of the graph of a presented map is its image in the charts. -/
@[simp]
theorem fst_snd_graph (x : PresentedMap Jfam β A) : x.graph.2.1 = x.chartImage :=
  (rfl)

/-- The third coordinate of the graph of a presented map is its family of vectors. -/
@[simp]
theorem snd_snd_graph (x : PresentedMap Jfam β A) : x.graph.2.2 = x.e :=
  (rfl)

/-- **The thickened equation as complex linearity**: for a presented map `x` and a point `z` of the
normalization, the derivative at `z` of `x.u` on the component of `z` plus the sum over the data `α`
of the pullbacks of the perturbations of `x.e α` along `(x.presentation α).φ` is complex linear,
from multiplication by `i` to `J_p` at `x.u z`. -/
theorem isComplexLinear_mfderiv_add_sum_pullback (x : PresentedMap Jfam β A)
    (z : Σ i, x.curve.X i) :
    IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
      ((Jfam x.p).almostComplexStructureAt (x.u z)).toLinearMap
      ((mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ x.u ⟨z.1, y⟩) z.2).toLinearMap +
        ∑ α : A, α.val.chart.pullback (α.val.perturbation (x.e α)).val (x.presentation α).φ x.u
            z) := by
  obtain ⟨i, w⟩ := z
  have h : IsComplexLinear
      ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X i)).almostComplexStructureAt
        w).toLinearMap
      ((Jfam x.p).almostComplexStructureAt (x.u ⟨i, w⟩)).toLinearMap
      ((mfderiv 𝓘(ℝ, ℂ) I (fun y ↦ x.u ⟨i, y⟩) w).toLinearMap +
        ∑ α : A, α.val.chart.pullback (α.val.perturbation (x.e α)).val (x.presentation α).φ x.u
            ⟨i, w⟩) := by
    have h0 := x.delbar_add_sum_eq_zero ⟨i, w⟩
    rw [delbar_def, toLinearMap_cauchyRiemannSection] at h0
    rw [isComplexLinear_iff_complexAntilinearPart_eq_zero
      ((Jfam x.p).almostComplexStructureAt (x.u ⟨i, w⟩)).square_neg, map_add, map_sum]
    exact h0
  refine isComplexLinear_of_apply fun v ↦ ?_
  convert h.apply v using 2
  refine congrArg _ ?_
  rw [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    ContinuousLinearMap.coe_coe]
  exact (SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace (E := ℂ) w v).symm

/-- A presented map whose perturbation terms all vanish, `α.val.perturbation (x.e α) = 0` for
every datum `α`, has vanishing `∂bar`: its thickened equation is then the pseudoholomorphy of its
map. -/
theorem delbar_eq_zero_of_perturbation_eq_zero (x : PresentedMap Jfam β A)
    (hx : ∀ α : A, α.val.perturbation (x.e α) = 0) (z : Σ i, x.curve.X i) :
    delbar (Jfam x.p) x.u z = 0 := by
  have h := x.delbar_add_sum_eq_zero z
  simp only [hx, ZeroMemClass.coe_zero, CurveChart.pullback_zero, map_zero,
    Finset.sum_const_zero, add_zero] at h
  exact ContinuousLinearMap.coe_injective h

/-- **The presented map with vector `0`** of a smooth nodal map `u` whose `∂bar` vanishes for the
structure at a parameter `p` (`hu`), for a finite set `A` of data: the parameter `p`, the curve
and the map of `u`, the vector `0` at each datum, and a presentation `d α` of the curve in the
chart of each datum `α`. The thickened equation is `hu`, since the perturbation of `0`
vanishes. -/
-- Exposed, as `ThickenedMap.restrict` is, so that the curve of the presented map is that of `u`
-- in the types of its fields.
@[expose] def ofDelbarEqZero (u : SmoothNodalMap I M g n β) (p : P)
    (hu : ∀ z, delbar (Jfam p) u.u z = 0) (A : Finset (Datum I M g n))
    (d : ∀ α : A, α.val.chart.Presentation u.curve) : PresentedMap Jfam β A where
  toSmoothNodalMap := u
  p := p
  e _ := 0
  presentation := d
  delbar_add_sum_eq_zero z := by
    simp only [map_zero, ZeroMemClass.coe_zero, CurveChart.pullback_zero, Finset.sum_const_zero,
      add_zero, hu z, ContinuousLinearMap.toLinearMap_zero]

section OfDelbarEqZero

variable (u : SmoothNodalMap I M g n β) (p : P) (hu : ∀ z, delbar (Jfam p) u.u z = 0)
  (A : Finset (Datum I M g n)) (d : ∀ α : A, α.val.chart.Presentation u.curve)

@[simp]
theorem ofDelbarEqZero_toSmoothNodalMap : (ofDelbarEqZero u p hu A d).toSmoothNodalMap = u :=
  (rfl)

@[simp]
theorem ofDelbarEqZero_u : (ofDelbarEqZero u p hu A d).u = u.u :=
  (rfl)

@[simp]
theorem ofDelbarEqZero_p : (ofDelbarEqZero u p hu A d).p = p :=
  (rfl)

/-- The vectors of the presented map with vector `0` vanish. -/
@[simp]
theorem ofDelbarEqZero_e : (ofDelbarEqZero u p hu A d).e = 0 :=
  (rfl)

/-- The presentation of the curve at a datum `α` is `d α`. -/
@[simp]
theorem ofDelbarEqZero_presentation (α : A) : (ofDelbarEqZero u p hu A d).presentation α = d α :=
  (rfl)

end OfDelbarEqZero

/-- **The presented map of a stable map** `x` with a presentation `d α` of its curve in the chart
of each datum `α` of a finite set `A`: the parameter, the curve and the map of `x`, these
presentations, and the vector `0` at each datum. It is `ofDelbarEqZero` for the smooth nodal map
and the parameter of `x`: the thickened equation is the pseudoholomorphy of `x`. -/
-- Exposed, as `ofDelbarEqZero` is, so that the curve of the presented map is that of `x` in the
-- types of its fields.
@[expose] def ofStableMap (x : StableMap Jfam g n β) (A : Finset (Datum I M g n))
    (d : ∀ α : A, α.val.chart.Presentation x.curve) : PresentedMap Jfam β A :=
  ofDelbarEqZero x.toSmoothNodalMap x.p x.isPrestableMap.delbar_eq_zero A d

section OfStableMap

variable (x : StableMap Jfam g n β) (A : Finset (Datum I M g n))
  (d : ∀ α : A, α.val.chart.Presentation x.curve)

@[simp]
theorem ofStableMap_toSmoothNodalMap : (ofStableMap x A d).toSmoothNodalMap = x.toSmoothNodalMap :=
  (rfl)

@[simp]
theorem ofStableMap_u : (ofStableMap x A d).u = x.u :=
  (rfl)

@[simp]
theorem ofStableMap_p : (ofStableMap x A d).p = x.p :=
  (rfl)

/-- The vectors of the presented map of a stable map vanish. -/
@[simp]
theorem ofStableMap_e : (ofStableMap x A d).e = 0 :=
  (rfl)

/-- The presentation of the curve at a datum `α` is `d α`. -/
@[simp]
theorem ofStableMap_presentation (α : A) : (ofStableMap x A d).presentation α = d α :=
  (rfl)

end OfStableMap

end PresentedMap

/-! ### Thickened maps -/

/-- **A thickened map** for a finite set `A` of thickening data ([Pardon2016], Definition 9.2.3),
for a family `Jfam` of almost complex structures on `M` over `P`, in the class `β`:

* a smooth map `u` of class `β` from a prestable domain of genus `g` with `n` ordered marks
  (`SymplecticGeometry.StableMap.SmoothNodalMap`): a nodal curve with `n`
  ordered marks and no auxiliary marks, presented by finitely many Hausdorff compact connected
  Riemann surfaces glued into a connected curve of arithmetic genus `g`, and a map from its
  normalization to `M`, smooth on each component, taking the same value at the two points of
  each flag pair;
* a parameter `p`;
* for each datum `α ∈ A`: a vector `e α` of its obstruction space; transversality of `u` to its
  divisor; a marking `marking α` with `n + r α` labels whose first `n` points are the marks of the
  curve and whose last `r α` points are exactly the points that `u` sends into the divisor, so
  that there are `r α` of them; a point `b α` of the base of its chart; and an isomorphism `φ α`
  of curves with `n + r α` marks, which may permute the last `r α`, from the curve with
  `marking α` to the fibre of the chart over `b α`;
* the thickened equation: at every point of the normalization, `∂bar_{J_p} u` plus the sum over
  `α ∈ A` of the antilinear parts, for `J_p`, of the pullbacks of the perturbations of `e α`
  along `φ α` (`CurveChart.pullback`) vanishes.

Each datum has its own marking, so the extra points of two data may coincide. Pardon's
perturbations are already antilinear; here they are projected to their antilinear part, since a
datum does not depend on the almost complex structure. Pardon does not ask explicitly that the
curve be connected; here it is, as for `SymplecticGeometry.StableMap`.

A thickened map extends the presented map `SymplecticGeometry.StableMap.PresentedMap` of its
fields other than the transversality and the condition on the extra marks, and has the points
in the charts of its presentations (`CurveChart.Presentation.chartPoint`) and its image in the
charts (`PresentedMap.chartImage`). -/
structure ThickenedMap (Jfam : P → SmoothAlmostComplexStructure I M) (β : secondHomology M)
    (A : Finset (Datum I M g n)) extends PresentedMap Jfam β A where
  /-- The map is transverse to the divisor of each datum. -/
  isTransverse (α : A) : IsTransverse curve.marking u α.val.divisor
  /-- The extra points of the marking of a datum are the points sent into its divisor. -/
  range_marking_point_inr (α : A) :
    Set.range (fun k ↦ (presentation α).marking.point (.inr k)) = transversePoints u α.val.divisor

namespace ThickenedMap

variable {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

/-- **Extensionality of thickened maps**: two thickened maps are equal when they have the same
smooth nodal map, parameter and vectors, and the same presentation at each datum. The
presentations are compared as heterogeneous equalities, since their types depend on the curve. -/
@[ext]
theorem ext {x y : ThickenedMap Jfam β A} (h : x.toSmoothNodalMap = y.toSmoothNodalMap)
    (hp : x.p = y.p) (he : x.e = y.e) (hd : ∀ α, x.presentation α ≍ y.presentation α) : x = y := by
  obtain ⟨x, _, _⟩ := x
  obtain ⟨y, _, _⟩ := y
  obtain rfl : x = y := PresentedMap.ext h hp he hd
  rfl

/-- The `k`-th extra mark of a datum `α` is a point that the map of a thickened map sends into the
divisor of `α`. -/
theorem marking_point_inr_mem_transversePoints (x : ThickenedMap Jfam β A) (α : A)
    (k : Fin α.val.r) : (x.presentation α).marking.point (.inr k) ∈ transversePoints x.u
        α.val.divisor :=
  x.range_marking_point_inr α ▸ ⟨k, rfl⟩

/-- The image under the map of a thickened map `x` of the `k`-th extra mark of a datum `α` lies in
the divisor of `α`. -/
theorem u_marking_inr_mem_carrier (x : ThickenedMap Jfam β A) (α : A) (k : Fin α.val.r) :
    x.u ((x.presentation α).marking.point (.inr k)) ∈ α.val.divisor.carrier :=
  mem_transversePoints.mp (x.marking_point_inr_mem_transversePoints α k)

/-- **A thickened map for no data is pseudoholomorphic**: for `A = ∅` the thickened equation
says that the map is `J_p`-holomorphic on every component. -/
theorem isPseudoholomorphic_of_eq_empty (x : ThickenedMap Jfam β A) (hA : A = ∅)
    (i : x.curve.ι) :
    IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (x.curve.X i))
      (Jfam x.p) fun z : x.curve.X i ↦ x.u ⟨i, z⟩ := by
  subst hA
  refine (forall_delbar_mk_eq_zero_iff (J := Jfam x.p) ((x.contMDiff i).mdifferentiable
    (by simp))).mp fun z ↦ ?_
  have h := x.delbar_add_sum_eq_zero ⟨i, z⟩
  rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h
  exact ContinuousLinearMap.coe_injective h

/-- An isomorphism `e` of the marked curves of thickened maps `x` and `y` with `y.u ∘ e = x.u`
carries the points that `x.u` sends into the divisor of a datum `α` onto those that `y.u` sends
there, so it is an isomorphism from the curve marked by `(x.presentation α).marking` to the curve
marked by `(y.presentation α).marking`. -/
def markingIso {x y : ThickenedMap Jfam β A}
    (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) (he : y.u ∘ e = x.u) (α : A) :
    AuxiliaryIso 𝓘(ℂ) ∞ (x.presentation α).marking (y.presentation α).marking :=
  AuxiliaryIso.ofImageRangeEq e.toIso
    (fun a ↦ by
        rw [(x.presentation α).marking_point_inl, (y.presentation α).marking_point_inl,
            AuxiliaryIso.coe_toIso, AuxiliaryIso.apply_inl])
    (by rw [x.range_marking_point_inr, y.range_marking_point_inr, AuxiliaryIso.coe_toIso, ← he,
      image_transversePoints_comp (EquivLike.surjective e)])

/-- The isomorphism of nodal curves underlying `markingIso e he α` is that of `e`. -/
@[simp]
theorem toIso_markingIso {x y : ThickenedMap Jfam β A}
    (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) (he : y.u ∘ e = x.u) (α : A) :
    (markingIso e he α).toIso = e.toIso :=
  AuxiliaryIso.toIso_ofImageRangeEq ..

/-- The isomorphism `markingIso e he α` acts as `e`. -/
@[simp]
theorem coe_markingIso {x y : ThickenedMap Jfam β A}
    (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) (he : y.u ∘ e = x.u) (α : A) :
    ⇑(markingIso e he α) = ⇑e :=
  AuxiliaryIso.coe_ofImageRangeEq ..

/-- The homomorphism that sends an automorphism of the marked curve of a thickened map that
intertwines its map to the same map, as an automorphism of the curve marked by
`(x.presentation α).marking`: it keeps the set of points sent into the divisor of `α`, the extra
marks of `(x.presentation α).marking`, and permutes them. -/
def isotropyToAuxiliaryAut (x : ThickenedMap Jfam β A) (α : A) :
    AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.curve.marking x.u →* AuxiliaryAut 𝓘(ℂ) ∞
        (x.presentation α).marking where
  toFun e := x.markingIso e.val (funext (AuxiliaryAut.mem_isotropy_iff_forall.mp e.property)) α
  map_one' := AuxiliaryIso.ext fun w ↦ by simp
  map_mul' _ _ := AuxiliaryIso.ext fun w ↦ by simp [AuxiliaryAut.mul_apply]

/-- The automorphism `isotropyToAuxiliaryAut x α e` acts as `e`. -/
@[simp]
theorem coe_isotropyToAuxiliaryAut (x : ThickenedMap Jfam β A) (α : A)
    (e : AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.curve.marking x.u) :
    ⇑(x.isotropyToAuxiliaryAut α e) = ⇑e.val :=
  coe_markingIso _ (funext (AuxiliaryAut.mem_isotropy_iff_forall.mp e.property)) α

/-- Distinct automorphisms intertwining the map stay distinct as automorphisms of the curve marked
by `(x.presentation α).marking`. -/
theorem isotropyToAuxiliaryAut_injective (x : ThickenedMap Jfam β A) (α : A) :
    Function.Injective (x.isotropyToAuxiliaryAut α) := fun e e' h ↦
  Subtype.ext <| AuxiliaryIso.ext fun w ↦ by
    simpa using DFunLike.congr_fun h w

/-- **A thickened map for at least one datum has finite isotropy.** If `A` is not empty, the
automorphisms of the marked curve of a thickened map that intertwine its map form a finite group.
Nothing is asked of the vectors `e α`. -/
theorem finite_isotropy (x : ThickenedMap Jfam β A) (hA : A.Nonempty) :
    Finite (AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.curve.marking x.u) := by
  obtain ⟨α⟩ := hA.coe_sort
  have := α.val.chart.finite_auxiliaryAut_of_auxiliaryIso (x.presentation α).φ
  exact Finite.of_injective _ (x.isotropyToAuxiliaryAut_injective α)

/-- An isomorphism `e` of the marked curves of thickened maps `x` and `y` with `y.u ∘ e = x.u` acts,
at each datum `α`, as an element `δ` of the group of `α` on the charts: `δ` sends
`(x.presentation α).b` to `(y.presentation α).b`, and the point that `y` assigns to `e w` in the
chart of `α` is the image under `δ` of the point that `x` assigns to `w`. -/
theorem exists_chartPoint_apply_eq_smul {x y : ThickenedMap Jfam β A}
    (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) (he : y.u ∘ e = x.u) (α : A) :
    ∃ δ : α.val.Γ, δ • (x.presentation α).b = (y.presentation α).b ∧ ∀ w,
        (y.presentation α).chartPoint (e w) = δ • (x.presentation α).chartPoint w := by
  -- The isomorphism `e`, read through `φ α` on both sides, as an arrow of fibres.
  let φf : α.val.chart.fibre (x.presentation α).b ⟶ α.val.chart.fibre (y.presentation α).b :=
    ((x.presentation α).φ.symm.trans (markingIso e he α)).trans (y.presentation α).φ
  obtain ⟨δ, hb, hδ⟩ := α.val.chart.exists_smul_fibreHomeomorph_eq φf
  refine ⟨δ, hb, fun w ↦ ?_⟩
  rw [CurveChart.Presentation.chartPoint_apply, CurveChart.Presentation.chartPoint_apply,
    CurveChart.smul_pointOf_of_smul_fibreHomeomorph _ hδ]
  simp [φf]

/-! ### Isomorphisms of thickened maps -/

-- Exposed and reducible as `SmoothNodalMap.toElements`, so that `x.toChartElements.obj` is
-- `x.curve`.
/-- The map of a thickened map together with its points in the charts of the data, as an object
of Tau Ceti's map groupoid with target `M × ((α : A) → α.val.chart.X)`. An arrow of this
groupoid intertwines both the maps and the isomorphisms to the charts. -/
@[expose, reducible] def toChartElements (x : ThickenedMap Jfam β A) :
    (AuxiliaryMarkedCurve.mapFunctor.{0, 0, 0, 1} 𝓘(ℂ) ∞ (Fin n) Empty
      (M × ((α : A) → α.val.chart.X))).Elements :=
  Functor.elementsMk _ x.curve fun z ↦ (x.u z, fun α ↦ (x.presentation α).chartPoint z)

/-- The thickened maps as objects of the product of the discrete groupoid on the parameters and
vectors with the map groupoid of `toChartElements`. -/
-- Exposed so that the arrows of the induced groupoid have components out of `x.toChartElements`,
-- for `homToChartElements`.
@[expose] def toProd (x : ThickenedMap Jfam β A) :
    Discrete (P × ((α : A) → α.val.E)) ×
      (AuxiliaryMarkedCurve.mapFunctor.{0, 0, 0, 1} 𝓘(ℂ) ∞ (Fin n) Empty
        (M × ((α : A) → α.val.chart.X))).Elements :=
  (⟨(x.p, x.e)⟩, x.toChartElements)

/-- **The groupoid of thickened maps.** An arrow `x ⟶ y` is an isomorphism `e` of the marked
curves with `y.u ∘ e = x.u` that intertwines the isomorphisms `φ α` to the charts, a point and its
image having the same point in the total space of the chart of each datum; it exists only when
the parameters and the vectors agree. It need not respect the order of the extra marks of the
markings. -/
instance : Groupoid.{1} (ThickenedMap Jfam β A) :=
  inferInstanceAs (Groupoid (InducedCategory _ (toProd (Jfam := Jfam) (β := β) (A := A))))

variable {x y z : ThickenedMap Jfam β A}

/-- The arrow of the map groupoid of `toChartElements` underlying an arrow of thickened maps: an
isomorphism of the curves that intertwines the maps and the points in the charts. -/
def homToChartElements (f : x ⟶ y) : x.toChartElements ⟶ y.toChartElements :=
  (InducedCategory.Hom.hom f).2

theorem homToChartElements_def (f : x ⟶ y) :
    homToChartElements f = (InducedCategory.Hom.hom f).2 :=
  (rfl)

@[simp]
theorem homToChartElements_id (x : ThickenedMap Jfam β A) :
    homToChartElements (𝟙 x) = 𝟙 x.toChartElements :=
  (rfl)

@[simp]
theorem homToChartElements_comp (f : x ⟶ y) (f' : y ⟶ z) :
    homToChartElements (f ≫ f') = homToChartElements f ≫ homToChartElements f' :=
  (rfl)

@[simp]
theorem toChartElements_val (x : ThickenedMap Jfam β A) (w : Σ i, x.curve.X i) :
    x.toChartElements.val w = (x.u w, fun α ↦ (x.presentation α).chartPoint w) :=
  (rfl)

/-- The underlying arrow of the map groupoid of an arrow of thickened maps. -/
def homToElements (f : x ⟶ y) : x.toElements ⟶ y.toElements :=
  AuxiliaryMarkedCurve.mapHomMk (p := x.toElements) (q := y.toElements)
    (homToChartElements f).hom
    (funext fun w ↦ by
      simpa only [toChartElements_val, Function.comp_apply] using
        congrArg Prod.fst (AuxiliaryMarkedCurve.val_hom_apply (homToChartElements f) w))

/-- The isomorphism of curves of `homToElements f` is that of `homToChartElements f`. -/
theorem homToElements_hom (f : x ⟶ y) :
    (homToElements f).hom = (homToChartElements f).hom :=
  AuxiliaryMarkedCurve.mapHomMk_hom _ _

@[simp]
theorem homToElements_id (x : ThickenedMap Jfam β A) :
    homToElements (𝟙 x) = 𝟙 x.toElements :=
  Functor.Elements.Hom.ext (by simp [homToElements_hom])

@[simp]
theorem homToElements_comp (f : x ⟶ y) (f' : y ⟶ z) :
    homToElements (f ≫ f') = homToElements f ≫ homToElements f' :=
  Functor.Elements.Hom.ext (by simp [homToElements_hom])

variable (Jfam β A) in
-- Exposed and reducible as `StableMap.toElementsFunctor`, so that `simp` sees its object and
-- arrow maps.
/-- The forgetful functor from thickened maps to Tau Ceti's map groupoid, which forgets the
parameter, the vectors, the markings and the isomorphisms to the charts. -/
@[expose, reducible] def toElementsFunctor : ThickenedMap Jfam β A ⥤
    (AuxiliaryMarkedCurve.mapFunctor.{0, 0, 0, 0} 𝓘(ℂ) ∞ (Fin n) Empty M).Elements where
  obj x := x.toElements
  map f := homToElements f
  map_id := homToElements_id
  map_comp := homToElements_comp

@[simp]
theorem toElementsFunctor_obj (x : ThickenedMap Jfam β A) :
    (toElementsFunctor Jfam β A).obj x = x.toElements :=
  (rfl)

@[simp]
theorem toElementsFunctor_map (f : x ⟶ y) :
    (toElementsFunctor Jfam β A).map f = homToElements f :=
  (rfl)

@[simp]
theorem homToElements_inv (f : x ⟶ y) : homToElements (inv f) = inv (homToElements f) :=
  (toElementsFunctor Jfam β A).map_inv f

/-- Two arrows of thickened maps are equal when their arrows of the map groupoid are. -/
@[ext]
theorem hom_ext {f f' : x ⟶ y} (h : homToElements f = homToElements f') : f = f' :=
  InducedCategory.hom_ext (Prod.ext (Subsingleton.elim _ _) (by
    rw [← homToChartElements_def, ← homToChartElements_def]
    exact Functor.Elements.Hom.ext (by
      simpa only [homToElements_hom] using congrArg Functor.Elements.Hom.hom h)))

/-- An arrow of thickened maps preserves the parameter. -/
theorem p_eq_of_hom (f : x ⟶ y) : x.p = y.p :=
  congrArg Prod.fst (Discrete.eq_of_hom (InducedCategory.Hom.hom f).1)

/-- An arrow of thickened maps preserves the vectors of the obstruction spaces. -/
theorem e_eq_of_hom (f : x ⟶ y) : x.e = y.e :=
  congrArg Prod.snd (Discrete.eq_of_hom (InducedCategory.Hom.hom f).1)

/-- **An arrow of thickened maps intertwines the isomorphisms to the charts**: a point and its
image under the underlying isomorphism of curves have the same point in the chart of each datum. -/
@[simp]
theorem chartPoint_map_hom_apply (f : x ⟶ y) (α : A) (w : Σ i, x.curve.X i) :
    (y.presentation α).chartPoint
        (DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
      (homToElements f).hom w) = (x.presentation α).chartPoint w :=
  by simpa only [homToElements_hom, toChartElements_val] using
    congrFun (congrArg Prod.snd (AuxiliaryMarkedCurve.val_hom_apply (homToChartElements f) w)) α

/-- An arrow of thickened maps preserves the points of the bases of the charts. -/
theorem b_eq_of_hom (f : x ⟶ y) (α : A) : (x.presentation α).b = (y.presentation α).b := by
  obtain ⟨w⟩ : Nonempty (Σ i, x.curve.X i) := inferInstance
  rw [← (x.presentation α).proj_chartPoint w, ← chartPoint_map_hom_apply f α w,
      CurveChart.Presentation.proj_chartPoint]

/-- **Thickened maps over a nonempty set of data have at most one arrow between them.** -/
theorem subsingleton_hom (x y : ThickenedMap Jfam β A) (hA : A.Nonempty) :
    Subsingleton (x ⟶ y) := by
  -- For a datum `α`, two arrows send each point to points with the same chart point, hence to the
  -- same point of the glued curve; an isomorphism out of a prestable domain is determined there.
  obtain ⟨α⟩ := hA.coe_sort
  refine ⟨fun f f' ↦ hom_ext (Functor.Elements.Hom.ext
    (x.isPrestableDomain.gluedCurveHomeomorph_injective (Homeomorph.ext fun z ↦ ?_)))⟩
  induction z using Quotient.ind with | _ w => ?_
  simpa [Iso.gluedCurveHomeomorph_mk] using (y.presentation α).chartPoint_eq_chartPoint_iff.mp
    ((chartPoint_map_hom_apply f α w).trans (chartPoint_map_hom_apply f' α w).symm)

/-- **A thickened map over a nonempty set of data has trivial automorphism group**
([Pardon2016], Lemma 9.2.9, the step that makes the automorphism groups of thickened maps finite).
A subsingleton group is finite (`Finite.of_subsingleton`), which is what the class
`CategoryTheory.ObjectProperty.IsoClasses.mk` of a thickened map asks. -/
theorem subsingleton_aut (x : ThickenedMap Jfam β A) (hA : A.Nonempty) : Subsingleton (Aut x) :=
  have := subsingleton_hom x x hA
  ⟨fun _ _ ↦ Aut.ext (Iso.ext (Subsingleton.elim _ _))⟩

/-- **A thickened map over a nonempty set of data has finite automorphism group**, since that
group is trivial (`subsingleton_aut`). -/
theorem finite_aut (x : ThickenedMap Jfam β A) (hA : A.Nonempty) : Finite (Aut x) :=
  have := subsingleton_aut x hA
  inferInstance

/-- **Arrows of thickened maps** from an arrow of the map groupoid between thickened maps with
the same parameter and the same vectors that intertwines the isomorphisms to the charts. -/
def homMk (f : x.toElements ⟶ y.toElements) (hp : x.p = y.p) (he : x.e = y.e)
    (hf : ∀ α w, (y.presentation α).chartPoint (DFunLike.coe
      (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) f.hom w) =
          (x.presentation α).chartPoint w) :
    x ⟶ y :=
  InducedCategory.homMk
    ((Discrete.eqToHom (Prod.ext hp he) : Discrete.mk (x.p, x.e) ⟶ Discrete.mk (y.p, y.e)),
      AuxiliaryMarkedCurve.mapHomMk (p := x.toChartElements) (q := y.toChartElements) f.hom
        (funext fun w ↦ by
          rw [Function.comp_apply, Prod.mk.injEq]
          exact ⟨SmoothNodalMap.u_map_hom_apply f w, funext (hf · w)⟩))

@[simp]
theorem homToElements_homMk (f : x.toElements ⟶ y.toElements) (hp : x.p = y.p) (he : x.e = y.e)
    (hf : ∀ α w, (y.presentation α).chartPoint (DFunLike.coe
      (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) f.hom w) =
          (x.presentation α).chartPoint w) :
    homToElements (homMk f hp he hf) = f :=
  Functor.Elements.Hom.ext (by simp [homToElements_hom, homMk, homToChartElements_def])

/-- **Arrows of thickened maps from isomorphisms of curves.** An isomorphism `e` of the marked
curves of two thickened maps with the same parameter and the same vectors, such that
`y.u ∘ e = x.u` and `e` intertwines the isomorphisms to the charts, is an arrow `x ⟶ y`. -/
def homMkOfAuxiliaryIso (hp : x.p = y.p) (he : x.e = y.e)
    (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) (hu : y.u ∘ e = x.u)
    (hf : ∀ α w, (y.presentation α).chartPoint (e w) = (x.presentation α).chartPoint w) : x ⟶ y :=
  homMk (AuxiliaryMarkedCurve.mapHomMk (p := x.toElements) (q := y.toElements) e hu) hp he
    (by simpa only [AuxiliaryMarkedCurve.mapHomMk_hom] using hf)

/-- The isomorphism of curves underlying `homMkOfAuxiliaryIso hp he e hu hf` is `e`. -/
@[simp]
theorem homToElements_homMkOfAuxiliaryIso_hom (hp : x.p = y.p) (he : x.e = y.e)
    (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) (hu : y.u ∘ e = x.u)
    (hf : ∀ α w, (y.presentation α).chartPoint (e w) = (x.presentation α).chartPoint w) :
    (homToElements (homMkOfAuxiliaryIso hp he e hu hf)).hom = e := by
  rw [homMkOfAuxiliaryIso, homToElements_homMk]
  exact AuxiliaryMarkedCurve.mapHomMk_hom (p := x.toElements) (q := y.toElements) e hu

/-- There is an arrow between two thickened maps exactly when they have the same parameter and the
same vectors, and an arrow of the map groupoid between them intertwines the isomorphisms to the
charts. -/
theorem nonempty_hom_iff : Nonempty (x ⟶ y) ↔ x.p = y.p ∧ x.e = y.e ∧
    ∃ f : x.toElements ⟶ y.toElements, ∀ α w, (y.presentation α).chartPoint (DFunLike.coe
      (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) f.hom w) =
          (x.presentation α).chartPoint w :=
  ⟨fun ⟨f⟩ ↦ ⟨p_eq_of_hom f, e_eq_of_hom f, homToElements f, chartPoint_map_hom_apply f⟩,
    fun ⟨hp, he, f, hf⟩ ↦ ⟨homMk f hp he hf⟩⟩

/-! ### The image in the charts -/

/-- Isomorphic thickened maps have the same image in the charts. -/
theorem chartImage_eq_of_hom (f : x ⟶ y) : x.chartImage = y.chartImage := by
  let e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking := (homToElements f).hom
  refine TopologicalSpace.Compacts.ext ?_
  rw [PresentedMap.coe_chartImage, PresentedMap.coe_chartImage,
    ← (EquivLike.surjective e).range_comp]
  congr 1
  funext w
  simp only [Function.comp_apply, e, SmoothNodalMap.u_map_hom_apply, chartPoint_map_hom_apply]

/-- **A thickened map is determined by its image in the charts.** If `A` is not empty, two
thickened maps with the same parameter and the same vectors have an arrow from the first to the
second as soon as the image in the charts of the first lies in that of the second. For a datum
`α` of `A`, the images fix the point `b α` of the base, and the isomorphism of curves is `φ α` of
the first followed by the inverse of `φ α` of the second. -/
theorem nonempty_hom_of_chartImage_le (hA : A.Nonempty) (hp : x.p = y.p) (he : x.e = y.e)
    (h : x.chartImage ≤ y.chartImage) : Nonempty (x ⟶ y) := by
  obtain ⟨a, ha⟩ := hA
  let α : A := ⟨a, ha⟩
  have hw (w : Σ i, x.curve.X i) :
      ∃ w', y.u w' = x.u w ∧ ∀ γ, (y.presentation γ).chartPoint w' =
          (x.presentation γ).chartPoint w := by
    obtain ⟨w', hw'⟩ := y.mem_chartImage_iff.mp (h (x.mk_mem_chartImage w))
    exact ⟨w', congrArg Prod.fst hw', fun γ ↦ congrFun (congrArg Prod.snd hw') γ⟩
  have hb : (x.presentation α).b = (y.presentation α).b := by
    obtain ⟨w⟩ : Nonempty (Σ i, x.curve.X i) := inferInstance
    obtain ⟨w', -, hw'⟩ := hw w
    rw [← (x.presentation α).proj_chartPoint w, ← hw' α, CurveChart.Presentation.proj_chartPoint]
  -- Compose `φ α` of `x` with the inverse of `φ α` of `y`, over a common point of the base.
  have key : ∀ {b b' : α.val.chart.B}, b = b' →
      ∀ (φ : AuxiliaryIso 𝓘(ℂ) ∞ (x.presentation α).marking (α.val.chart.fibre b).marking)
        (φ' : AuxiliaryIso 𝓘(ℂ) ∞ (y.presentation α).marking (α.val.chart.fibre b').marking),
      ∃ ψ : AuxiliaryIso 𝓘(ℂ) ∞ (x.presentation α).marking (y.presentation α).marking, ∀ w,
        α.val.chart.pointOf φ' (ψ w) = α.val.chart.pointOf φ w := by
    rintro b _ rfl φ φ'
    exact ⟨φ.trans φ'.symm, fun w ↦ by
      rw [← CurveChart.pointOf_trans, AuxiliaryIso.trans_assoc, AuxiliaryIso.symm_trans_self,
        AuxiliaryIso.trans_refl]⟩
  obtain ⟨ψ, hψ⟩ := key hb (x.presentation α).φ (y.presentation α).φ
  -- Forget the extra marks of `α`: `ψ` respects the ordered marks of the curves.
  let ψ₀ : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking :=
    ψ.forgetAuxiliary (x.presentation α).marking_point_inl (y.presentation α).marking_point_inl
  have hglued (w : Σ i, x.curve.X i) :
      ∃ w', y.u w' = x.u w ∧
          (∀ γ, (y.presentation γ).chartPoint w' = (x.presentation γ).chartPoint w) ∧
        (Quotient.mk _ (ψ₀ w) : GluedCurve y.curve.data) = Quotient.mk _ w' := by
    obtain ⟨w', hu, hc⟩ := hw w
    refine ⟨w', hu, hc, (y.presentation α).chartPoint_eq_chartPoint_iff.mp ?_⟩
    rw [hc α, AuxiliaryIso.coe_forgetAuxiliary, CurveChart.Presentation.chartPoint_def,
      CurveChart.Presentation.chartPoint_def]
    exact hψ w
  refine ⟨homMkOfAuxiliaryIso hp he ψ₀ (funext fun w ↦ ?_) fun γ w ↦ ?_⟩
  · obtain ⟨w', hu, -, hq⟩ := hglued w
    rw [Function.comp_apply, ← GluedCurve.lift_mk y.curve.data y.u y.apply_fstPoint, hq,
      GluedCurve.lift_mk, hu]
  · obtain ⟨w', -, hc, hq⟩ := hglued w
    rw [(y.presentation γ).chartPoint_eq_chartPoint_iff.mpr hq, hc]

/-- If `A` is not empty, there is an arrow between two thickened maps exactly when they have the
same parameter, the same vectors and the same image in the charts. -/
theorem nonempty_hom_iff_chartImage_eq (hA : A.Nonempty) :
    Nonempty (x ⟶ y) ↔ x.p = y.p ∧ x.e = y.e ∧ x.chartImage = y.chartImage :=
  ⟨fun ⟨f⟩ ↦ ⟨p_eq_of_hom f, e_eq_of_hom f, chartImage_eq_of_hom f⟩,
    fun ⟨hp, he, h⟩ ↦ nonempty_hom_of_chartImage_le hA hp he h.le⟩

/-! ### Functors that keep the curve -/

variable {P' : Type} {Jfam' : P' → SmoothAlmostComplexStructure I M} {β' : secondHomology M}
  {A' : Finset (Datum I M g n)} {C : Type*} [Category C] {Φ : C ⥤ ThickenedMap Jfam β A}
  {G : C → ThickenedMap Jfam' β' A'} {c c' : C}

/-- The isomorphism of curves of `Φ.map f`, for `f : c ⟶ c'`, as an arrow of the map groupoid
between `G c` and `G c'`, when `G` keeps the smooth nodal map of `Φ` (`hG`): the arrow of `f`
under the functor `Φ ⋙ toElementsFunctor` with its objects replaced by the equal objects
`(G c).toElements` (`CategoryTheory.Functor.copyObj`), which is `homToElements (Φ.map f)`
transported along `hG` (`keepCurveHom_eq`). -/
@[expose] def keepCurveHom (hG : ∀ c, (G c).toElements = (Φ.obj c).toElements) (f : c ⟶ c') :
    (G c).toElements ⟶ (G c').toElements :=
  ((Φ ⋙ toElementsFunctor Jfam β A).copyObj (fun c ↦ (G c).toElements)
    fun c ↦ eqToIso (hG c).symm).map f

theorem keepCurveHom_def (hG : ∀ c, (G c).toElements = (Φ.obj c).toElements) (f : c ⟶ c') :
    keepCurveHom hG f = ((Φ ⋙ toElementsFunctor Jfam β A).copyObj (fun c ↦ (G c).toElements)
      fun c ↦ eqToIso (hG c).symm).map f :=
  (rfl)

/-- `keepCurveHom hG f` is `homToElements (Φ.map f)` transported along `hG`. -/
theorem keepCurveHom_eq (hG : ∀ c, (G c).toElements = (Φ.obj c).toElements) (f : c ⟶ c') :
    keepCurveHom hG f = eqToHom (hG c) ≫ homToElements (Φ.map f) ≫ eqToHom (hG c').symm := by
  rw [keepCurveHom_def, Functor.copyObj_eqToIso_map, Functor.comp_map, toElementsFunctor_map]

variable (Φ G) in
/-- A map `G` from the objects of a category `C` to thickened maps, possibly of another family,
class or set of data, **keeps the curve** of a functor `Φ` from `C` to thickened maps when `G c`
has the smooth nodal map of `Φ.obj c` and, for each arrow `f : c ⟶ c'`, the isomorphism of curves
of `Φ.map f` is an arrow `G c ⟶ G c'`: the parameters and vectors of `G c` and `G c'` agree, and
it intertwines their points in the charts. For `Φ` the identity, `G` is a map of thickened maps. -/
structure KeepsCurve : Prop where
  toElements_eq (c : C) : (G c).toElements = (Φ.obj c).toElements
  p_eq {c c' : C} : (c ⟶ c') → (G c).p = (G c').p
  e_eq {c c' : C} : (c ⟶ c') → (G c).e = (G c').e
  chartPoint_eq {c c' : C} (f : c ⟶ c') (α : A') (w : Σ i, (G c).curve.X i) :
    ((G c').presentation α).chartPoint (DFunLike.coe
      (F := AuxiliaryIso 𝓘(ℂ) ∞ (G c).curve.marking (G c').curve.marking)
        (keepCurveHom toElements_eq f).hom w) = ((G c).presentation α).chartPoint w

/-- **The functor of a map that keeps the curve**: it sends `c` to `G c` and an arrow `f` to the
arrow with the isomorphism of curves of `Φ.map f`. -/
@[expose] def keepCurveFunctor (hG : KeepsCurve Φ G) :
    C ⥤ ThickenedMap Jfam' β' A' where
  obj := G
  map f := homMk (keepCurveHom hG.toElements_eq f) (hG.p_eq f) (hG.e_eq f) (hG.chartPoint_eq f)
  map_id c := hom_ext (by
    rw [homToElements_homMk, homToElements_id, keepCurveHom_def]
    exact CategoryTheory.Functor.map_id _ c)
  map_comp f f' := hom_ext (by
    rw [homToElements_homMk, homToElements_comp, homToElements_homMk, homToElements_homMk]
    simp only [keepCurveHom_def]
    exact CategoryTheory.Functor.map_comp _ f f')

@[simp]
theorem keepCurveFunctor_obj (hG : KeepsCurve Φ G) (c : C) : (keepCurveFunctor hG).obj c = G c :=
  (rfl)

/-- The isomorphism of curves of the image of `f` under `keepCurveFunctor hG` is that of `Φ.map f`,
read through the equalities `hG.toElements_eq` (`keepCurveHom`). -/
@[simp]
theorem homToElements_keepCurveFunctor_map (hG : KeepsCurve Φ G) (f : c ⟶ c') :
    homToElements ((keepCurveFunctor hG).map f) = keepCurveHom hG.toElements_eq f :=
  homToElements_homMk _ (hG.p_eq f) (hG.e_eq f) (hG.chartPoint_eq f)

variable {G : ThickenedMap Jfam β A → ThickenedMap Jfam' β' A'}

/-- A map that keeps the curve **reflects arrows** when, conversely, the isomorphism of curves of
each arrow `G x ⟶ G y` is an arrow `x ⟶ y`. -/
structure KeepsCurve.ReflectsArrows (hG : KeepsCurve (𝟭 _) G) : Prop where
  p_eq {x y : ThickenedMap Jfam β A} : (G x ⟶ G y) → x.p = y.p
  e_eq {x y : ThickenedMap Jfam β A} : (G x ⟶ G y) → x.e = y.e
  chartPoint_eq {x y : ThickenedMap Jfam β A} (f : G x ⟶ G y) (α : A) (w : Σ i, x.curve.X i) :
    (y.presentation α).chartPoint (DFunLike.coe
      (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
        (eqToHom (hG.toElements_eq x).symm ≫ homToElements f ≫
          eqToHom (hG.toElements_eq y)).hom w) = (x.presentation α).chartPoint w

/-- **The functor of a map that keeps the curve and reflects arrows is fully faithful**: the
preimage of an arrow `G x ⟶ G y` is the arrow `x ⟶ y` with the same isomorphism of curves. -/
@[expose, simps preimage]
def KeepsCurve.ReflectsArrows.fullyFaithful {hG : KeepsCurve (𝟭 _) G} (h : hG.ReflectsArrows) :
    (keepCurveFunctor hG).FullyFaithful where
  preimage f := homMk (eqToHom (hG.toElements_eq _).symm ≫ homToElements f ≫
    eqToHom (hG.toElements_eq _)) (h.p_eq f) (h.e_eq f) (h.chartPoint_eq f)
  -- The `eqToHom`s of the preimage are typed with `G x`, and `simp` matches them with
  -- `(keepCurveFunctor hG).obj x` only once `keepCurveFunctor` is unfolded, in the type of `f` too;
  -- `keepCurveFunctor_obj` does not rewrite the type of `f`.
  map_preimage f := hom_ext (by dsimp only [keepCurveFunctor] at f ⊢; simp [keepCurveHom_eq])
  preimage_map f := hom_ext (by dsimp only [keepCurveFunctor]; simp [keepCurveHom_eq])

end ThickenedMap

/-! ### The thickened spaces -/

/-- **The thickened space** $\overline{\mathcal M}^\beta_{g,n}(M)_A$ of a finite set `A` of
thickening data ([Pardon2016], Definition 9.2.4): the `A`-thickened maps of class `β` whose
automorphism group is finite, up to isomorphism. Isomorphic thickened maps have isomorphic
automorphism groups, so one has finite automorphism group exactly when the other has
(`CategoryTheory.Iso.finite_aut_iff`): these are the isomorphism classes of thickened maps whose
members have finite automorphism group.

Milestone: *Thickened moduli spaces of stable maps* (`Q40JG`, `KS994@1`), the thickened spaces,
as sets. -/
abbrev thickened (Jfam : P → SmoothAlmostComplexStructure I M) (g n : ℕ) (β : secondHomology M)
    (A : Finset (Datum I M g n)) : Type 1 :=
  ObjectProperty.IsoClasses fun x : ThickenedMap Jfam β A ↦ Finite (Aut x)

variable {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} {x y : ThickenedMap Jfam β A}

variable (A) in
/-- **The Kuranishi map** of a datum `α` of `A` on the thickened space: the class of a thickened
map goes to its vector `e α` of the obstruction space of `α`. -/
def kuranishi (α : A) : thickened Jfam g n β A → α.val.E :=
  ObjectProperty.IsoClasses.lift (fun x _ ↦ x.e α) fun _ _ _ _ f ↦
    congrFun (ThickenedMap.e_eq_of_hom f) α

@[simp]
theorem kuranishi_mk (α : A) (x : ThickenedMap Jfam β A) (hx : Finite (Aut x)) :
    kuranishi A α (ObjectProperty.IsoClasses.mk x hx) = x.e α :=
  ObjectProperty.IsoClasses.lift_mk _ _ x hx

/-- **The graph map** of the thickened space: the class of a thickened map goes to the graph of its
presented map (`PresentedMap.graph`): its parameter, the compact image of its normalization in `M`
times the total spaces of the charts of the data under the map and the isomorphisms to the fibres
(`PresentedMap.chartImage`), and its vectors. It is injective when `A` is not empty
(`graph_injective`). -/
def graph (Jfam : P → SmoothAlmostComplexStructure I M) (β : secondHomology M)
    (A : Finset (Datum I M g n)) :
    thickened Jfam g n β A →
      P × TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X)) × ((α : A) → α.val.E) :=
  ObjectProperty.IsoClasses.lift (fun x _ ↦ x.toPresentedMap.graph) fun _ _ _ _ f ↦ by
    rw [PresentedMap.graph_def, PresentedMap.graph_def, ThickenedMap.p_eq_of_hom f,
      ThickenedMap.chartImage_eq_of_hom f, ThickenedMap.e_eq_of_hom f]

@[simp]
theorem graph_mk (x : ThickenedMap Jfam β A) (hx : Finite (Aut x)) :
    graph Jfam β A (ObjectProperty.IsoClasses.mk x hx) = x.toPresentedMap.graph :=
  ObjectProperty.IsoClasses.lift_mk _ _ x hx

/-- **The graph map is injective** when `A` is not empty: a point of the thickened space is
determined by its parameter, its image in the charts and its vectors. -/
theorem graph_injective (hA : A ≠ ∅) : Function.Injective (graph Jfam β A) := by
  intro c c' h
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  induction c' using ObjectProperty.IsoClasses.ind with | h y hy => ?_
  rw [graph_mk, graph_mk, PresentedMap.graph_def, PresentedMap.graph_def, Prod.mk.injEq,
    Prod.mk.injEq] at h
  exact (ObjectProperty.IsoClasses.mk_eq_mk_iff _ _).mpr
    (ThickenedMap.nonempty_hom_of_chartImage_le (Finset.nonempty_of_ne_empty hA) h.1 h.2.2
      h.2.1.le)

/-! ### The action of the groups of the data -/

/-- The action of a family `γ` of elements of the groups of the data of `A` on `M` times the
total spaces of the charts of the data: trivial on `M`, and by `γ α` on the total space of the
chart of each datum `α`. -/
def chartSMulHomeomorph (γ : (α : A) → α.val.Γ) :
    M × ((α : A) → α.val.chart.X) ≃ₜ M × ((α : A) → α.val.chart.X) :=
  (Homeomorph.refl M).prodCongr (Homeomorph.piCongrRight fun α ↦ Homeomorph.smul (γ α))

@[simp]
theorem chartSMulHomeomorph_apply (γ : (α : A) → α.val.Γ) (q : M × ((α : A) → α.val.chart.X)) :
    chartSMulHomeomorph γ q = (q.1, fun α ↦ γ α • q.2 α) := by
  ext <;> simp [chartSMulHomeomorph]

namespace ThickenedMap

/-- **The action of the groups of the data on thickened maps.** A family `γ` of elements of the
groups of the data of `A` moves the point `b α` of the base of the chart of `α` to
`γ α • b α`, the isomorphism `φ α` to `φ α` followed by the isomorphism `fibreIso (γ α) (b α)`
of fibres, and the vector `e α` to `α.ρ (γ α) (e α)`, and keeps the map, the parameter and the
markings. It is a `MulAction` (the instance below), since the action on the presentation at each
datum is one. -/
instance : SMul ((α : A) → α.val.Γ) (ThickenedMap Jfam β A) where
  smul γ x :=
    { x with
      e := fun α ↦ α.val.ρ (γ α) (x.e α)
      presentation := fun α ↦ γ α • x.presentation α
      delbar_add_sum_eq_zero := fun z ↦ by
        simpa only [CurveChart.Presentation.φ_smul, Datum.pullback_perturbation_trans_fibreIso]
            using
          x.delbar_add_sum_eq_zero z }

section Fields

variable (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A)

@[simp]
theorem smul_toSmoothNodalMap : (γ • x).toSmoothNodalMap = x.toSmoothNodalMap :=
  (rfl)

theorem smul_curve : (γ • x).curve = x.curve :=
  (rfl)

@[simp]
theorem smul_u : (γ • x).u = x.u :=
  (rfl)

@[simp]
theorem smul_p : (γ • x).p = x.p :=
  (rfl)

@[simp]
theorem smul_e (α : A) : (γ • x).e α = α.val.ρ (γ α) (x.e α) :=
  (rfl)

/-- The continuous linear equivalence by which `γ` acts on the product of the obstruction spaces,
through the external product of the representations of the data, sends the vectors of `x` to
those of `γ • x`. -/
theorem externalPi_toContinuousLinearEquiv_e :
    (Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ x.e = (γ • x).e :=
  funext fun α ↦ by
    rw [Representation.toContinuousLinearEquiv_apply, Representation.externalPi_apply, smul_e]

/-- The presentation of `γ • x` at a datum `α` is that of `x` moved by `γ α`
(`CurveChart.Presentation.chartPoint_smul` gives its points in the chart). -/
@[simp]
theorem smul_presentation (α : A) : (γ • x).presentation α = γ α • x.presentation α :=
  (rfl)

/-- The image in the charts of `γ • x` is the image of that of `x` under the action of `γ α` on
the total space of the chart of each datum `α`. -/
theorem chartImage_smul :
    (γ • x).chartImage = x.chartImage.map (chartSMulHomeomorph γ)
      (chartSMulHomeomorph γ).continuous := by
  refine TopologicalSpace.Compacts.ext ?_
  rw [TopologicalSpace.Compacts.coe_map, PresentedMap.coe_chartImage, PresentedMap.coe_chartImage,
    ← Set.range_comp]
  exact congrArg Set.range (funext fun w ↦ by simp)

end Fields

/-- **The action of the groups of the data on thickened maps is a `MulAction`**: the
representations `α.ρ` are multiplicative on the vectors, and the action on the presentation at
each datum is a `MulAction` (`CurveChart.Presentation`). -/
instance : MulAction ((α : A) → α.val.Γ) (ThickenedMap Jfam β A) where
  one_smul x := ThickenedMap.ext (by simp) (by simp) (funext fun α ↦ by simp)
    fun α ↦ heq_of_eq (by rw [smul_presentation, Pi.one_apply, one_smul])
  mul_smul γ δ x := ThickenedMap.ext (by simp) (by simp) (funext fun α ↦ by simp)
    fun α ↦ heq_of_eq (by rw [smul_presentation, smul_presentation, smul_presentation,
      Pi.mul_apply, mul_smul])

variable {x y : ThickenedMap Jfam β A}

/-- Read through the action of `γ`, which keeps the curve, the isomorphism of curves of
`f : x ⟶ y` is that of `f`. -/
@[simp]
theorem keepCurveHom_smul (γ : (α : A) → α.val.Γ)
    (h : ∀ x : ThickenedMap Jfam β A, (γ • x).toElements = ((𝟭 _).obj x).toElements)
    (f : x ⟶ y) : keepCurveHom h f = homToElements f := by
  simp [keepCurveHom_eq]

/-- **The action of `γ` keeps the curve**, and moves the data of both ends of an arrow alike. -/
theorem keepsCurve_smul (γ : (α : A) → α.val.Γ) :
    KeepsCurve (𝟭 _) fun x : ThickenedMap Jfam β A ↦ γ • x where
  toElements_eq x := congrArg SmoothNodalMap.toElements (smul_toSmoothNodalMap γ x)
  p_eq f := (smul_p γ _).trans ((p_eq_of_hom f).trans (smul_p γ _).symm)
  e_eq f := funext fun α ↦ by rw [smul_e, smul_e, e_eq_of_hom f]
  chartPoint_eq f α w := by simp

/-- **The action of `γ` reflects arrows**: it is injective on the vectors and in the charts. -/
theorem keepsCurve_smul_reflectsArrows (γ : (α : A) → α.val.Γ) :
    (keepsCurve_smul (Jfam := Jfam) (β := β) γ).ReflectsArrows where
  p_eq f := (smul_p γ _).symm.trans ((p_eq_of_hom f).trans (smul_p γ _))
  e_eq f := ((Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ).injective
    (by rw [externalPi_toContinuousLinearEquiv_e, externalPi_toContinuousLinearEquiv_e,
      e_eq_of_hom f])
  chartPoint_eq f α w := smul_left_cancel (γ α) (by simpa using chartPoint_map_hom_apply f α w)

/-- The action of `γ` as a functor on the groupoid of thickened maps (`keepCurveFunctor`). -/
@[expose, reducible] def smulFunctor (γ : (α : A) → α.val.Γ) :
    ThickenedMap Jfam β A ⥤ ThickenedMap Jfam β A :=
  keepCurveFunctor (keepsCurve_smul γ)

theorem smulFunctor_obj (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) :
    (smulFunctor γ).obj x = γ • x :=
  (rfl)

/-- The functor `ThickenedMap.smulFunctor γ` is fully faithful. -/
noncomputable def fullyFaithfulSmulFunctor (γ : (α : A) → α.val.Γ) :
    (smulFunctor (Jfam := Jfam) (β := β) γ).FullyFaithful :=
  (keepsCurve_smul_reflectsArrows γ).fullyFaithful

instance (γ : (α : A) → α.val.Γ) : (smulFunctor (Jfam := Jfam) (β := β) γ).Full :=
  (fullyFaithfulSmulFunctor γ).full

instance (γ : (α : A) → α.val.Γ) : (smulFunctor (Jfam := Jfam) (β := β) γ).Faithful :=
  (fullyFaithfulSmulFunctor γ).faithful

/-- **The action keeps the finiteness of the automorphism group**: `γ • x` has finite
automorphism group exactly when `x` has, since `smulFunctor γ` is full and faithful. -/
theorem finite_aut_smul_iff (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) :
    Finite (Aut (γ • x)) ↔ Finite (Aut x) :=
  (fullyFaithfulSmulFunctor γ).finite_aut_iff x

/-- **The action keeps the triviality of the automorphism group**: `γ • x` has a trivial
automorphism group exactly when `x` has, since `smulFunctor γ` is full and faithful. -/
theorem subsingleton_aut_smul_iff (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) :
    Subsingleton (Aut (γ • x)) ↔ Subsingleton (Aut x) :=
  (fullyFaithfulSmulFunctor γ).subsingleton_aut_iff x

end ThickenedMap

/-- **The action of the groups of the data on the thickened space**: a family `γ` of elements of
the groups of the data of `A` sends the class of a thickened map `x` to the class of `γ • x`
(`thickened.smul_mk`). It is the action `ObjectProperty.IsoClasses.mulAction` defined by the
action on thickened maps, which carries arrows to arrows (`ThickenedMap.smulFunctor`), keeps the
finiteness of the automorphism group (`ThickenedMap.finite_aut_smul_iff`) and satisfies its laws,
since the action on thickened maps is a `MulAction`. -/
instance : MulAction ((α : A) → α.val.Γ) (thickened Jfam g n β A) :=
  ObjectProperty.IsoClasses.mulAction (fun γ x hx ↦ (ThickenedMap.finite_aut_smul_iff γ x).mpr hx)
    (fun γ _ _ e ↦ (ThickenedMap.smulFunctor γ).map e) (fun x ↦ eqToHom (one_smul _ x))
    fun γ δ x ↦ eqToHom (mul_smul γ δ x)

@[simp]
theorem thickened.smul_mk (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A)
    (hx : Finite (Aut x)) :
    γ • (ObjectProperty.IsoClasses.mk x hx : thickened Jfam g n β A) =
      ObjectProperty.IsoClasses.mk (γ • x) ((ThickenedMap.finite_aut_smul_iff γ x).mpr hx) :=
  ObjectProperty.IsoClasses.smul_mk _ _ γ x hx

/-- **The Kuranishi map is equivariant**: the Kuranishi map of a datum `α` of `A` intertwines the
action of a family `γ` on the thickened space with the representation of `γ α` on the obstruction
space of `α`. This is the form of the field `TauCeti.ImplicitAtlas.Core.kuranishi_act`. -/
@[simp]
theorem kuranishi_act (α : A) (γ : (α : A) → α.val.Γ) (c : thickened Jfam g n β A) :
    kuranishi A α (γ • c) = α.val.ρ (γ α) (kuranishi A α c) := by
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [thickened.smul_mk, kuranishi_mk, kuranishi_mk, ThickenedMap.smul_e]

/-- The graph map of `γ • c`: the same parameter, the image in the charts moved by the action of
`γ α` on the total space of the chart of each datum `α`, and the vectors moved by the action
of `γ` on the obstruction spaces, through the external product of the representations. -/
theorem graph_smul (γ : (α : A) → α.val.Γ) (c : thickened Jfam g n β A) :
    graph Jfam β A (γ • c) =
      ((graph Jfam β A c).1, (graph Jfam β A c).2.1.map (chartSMulHomeomorph γ)
        (chartSMulHomeomorph γ).continuous,
        (Representation.externalPi fun α : A ↦ α.val.ρ).toContinuousLinearEquiv γ
          (graph Jfam β A c).2.2) := by
  induction c using ObjectProperty.IsoClasses.ind with | h x hx => ?_
  rw [thickened.smul_mk, graph_mk, graph_mk, PresentedMap.graph_def, PresentedMap.graph_def,
    ThickenedMap.smul_p, ThickenedMap.chartImage_smul,
    ThickenedMap.externalPi_toContinuousLinearEquiv_e]

/-! ### The thickened space of no data -/

namespace ThickenedMap

variable {x y : ThickenedMap Jfam β (∅ : Finset (Datum I M g n))}

/-- **For no data, the arrows of thickened maps are those of the map groupoid**: between thickened
maps for the empty set of data with the same parameter, `homToElements` is a bijection onto the
arrows of the map groupoid, since there are no vectors and no isomorphisms to charts to match. -/
def homEquivOfEmpty (h : x.p = y.p) : (x ⟶ y) ≃ (x.toElements ⟶ y.toElements) where
  toFun := homToElements
  invFun f := homMk f h (Subsingleton.elim _ _) fun α ↦ isEmptyElim α
  left_inv _ := hom_ext (homToElements_homMk _ _ _ _)
  right_inv _ := homToElements_homMk _ _ _ _

@[simp]
theorem homEquivOfEmpty_apply (h : x.p = y.p) (f : x ⟶ y) :
    homEquivOfEmpty h f = homToElements f :=
  (rfl)

@[simp]
theorem homEquivOfEmpty_symm_apply (h : x.p = y.p) (f : x.toElements ⟶ y.toElements) :
    (homEquivOfEmpty h).symm f = homMk f h (Subsingleton.elim _ _) fun α ↦ isEmptyElim α :=
  (rfl)

/-- There is an arrow between two thickened maps for no data exactly when they have the same
parameter and there is an arrow between their underlying maps in the map groupoid, as for stable
maps (`SymplecticGeometry.StableMap.nonempty_hom_iff`). -/
theorem nonempty_hom_iff_of_empty :
    Nonempty (x ⟶ y) ↔ x.p = y.p ∧ Nonempty (x.toElements ⟶ y.toElements) :=
  ⟨fun ⟨f⟩ ↦ ⟨p_eq_of_hom f, ⟨homToElements f⟩⟩,
    fun ⟨hp, ⟨f⟩⟩ ↦ ⟨(homEquivOfEmpty hp).symm f⟩⟩

variable (x) in
/-- **The automorphisms of a thickened map for no data are the isotropy group of its map**: the
automorphisms of the marked curve that intertwine the map
(`TauCeti.NodalGluing.AuxiliaryMarkedCurve.autMulEquivIsotropy`). -/
def autMulEquivIsotropyOfEmpty :
    Aut x ≃* AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.curve.marking x.u :=
  MulEquiv.trans
    { toEquiv := Aut.isoEquiv.trans <| (Groupoid.isoEquivHom x x).trans <|
        (homEquivOfEmpty rfl).trans <| (Groupoid.isoEquivHom _ _).symm.trans Aut.isoEquiv.symm
      map_mul' a b := Aut.ext (Iso.ext (homToElements_comp b.asIso.hom a.asIso.hom)) }
    (AuxiliaryMarkedCurve.autMulEquivIsotropy x.toElements)

/-- The automorphism of the marked curve of an automorphism of a thickened map for no data is
that of its arrow of the map groupoid. -/
@[simp]
theorem coe_autMulEquivIsotropyOfEmpty_apply (a : Aut x) :
    (autMulEquivIsotropyOfEmpty x a : AuxiliaryAut 𝓘(ℂ) ∞ x.curve.marking) =
      (homToElements a.asIso.hom).hom := by
  rw [autMulEquivIsotropyOfEmpty, MulEquiv.trans_apply,
    AuxiliaryMarkedCurve.coe_autMulEquivIsotropy_apply]
  -- What is left holds by the definitions of `Aut.isoEquiv` and `Groupoid.isoEquivHom`.
  rfl

/-- A thickened map for no data has finite automorphism group exactly when its map has finite
isotropy group. -/
theorem finite_aut_iff_of_empty :
    Finite (Aut x) ↔ Finite (AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.curve.marking x.u) :=
  (autMulEquivIsotropyOfEmpty x).toEquiv.finite_iff

/-- **The stable map of a thickened map for no data** with finite automorphism group: its map and
parameter, which is pseudoholomorphic (`isPseudoholomorphic_of_eq_empty`) with finite isotropy
group (`finite_aut_iff_of_empty`). -/
-- Exposed, as `ThickenedMap.restrict` is, so that the curve of the stable map is that of `x`
-- in the types of the data of the stable map.
@[expose]
def toStableMap (x : ThickenedMap Jfam β (∅ : Finset (Datum I M g n))) (hx : Finite (Aut x)) :
    StableMap Jfam g n β where
  toSmoothNodalMap := x.toSmoothNodalMap
  p := x.p
  isPseudoholomorphic := x.isPseudoholomorphic_of_eq_empty rfl
  finite_isotropy := finite_aut_iff_of_empty.mp hx

@[simp]
theorem toStableMap_toSmoothNodalMap (hx : Finite (Aut x)) :
    (x.toStableMap hx).toSmoothNodalMap = x.toSmoothNodalMap :=
  (rfl)

@[simp]
theorem toStableMap_p (hx : Finite (Aut x)) : (x.toStableMap hx).p = x.p :=
  (rfl)

end ThickenedMap

namespace ThickenedMap

/-- **The thickened map with vector `0`** of a smooth nodal map `u` whose `∂bar` vanishes for the
structure at a parameter `p` (`hu`), for a finite set `A` of data whose divisors `u` meets
transversally (`hT`): the parameter `p`, the curve and the map of `u`, the vector `0` at each
datum, and at each datum `α` of `A` a marking `m' α` of the curve by the marks of `u` and the
points that `u` sends into the divisor of `α` (`hm₁`, `hm₂`), a point `b α` of the base of the
chart of `α`, and an isomorphism `φ α` from the curve marked by `m' α` to the fibre over `b α`.
It extends the presented map `PresentedMap.ofDelbarEqZero` of these presentations. -/
-- Exposed, as `ThickenedMap.restrict` is, so that the curve of the thickened map is that of `u`
-- in the types of its fields.
@[expose] def ofDelbarEqZero (u : SmoothNodalMap I M g n β) (p : P)
    (hu : ∀ z, delbar (Jfam p) u.u z = 0) (A : Finset (Datum I M g n))
    (hT : ∀ α : A, IsTransverse u.curve.marking u.u α.val.divisor)
    (m' : ∀ α : A, Marking u.curve.data (Fin n ⊕ Fin α.val.r))
    (hm₁ : ∀ α i, (m' α).point (.inl i) = u.curve.marking.point (.inl i))
    (hm₂ : ∀ α, Set.range (fun k ↦ (m' α).point (.inr k)) = transversePoints u.u α.val.divisor)
    (b : ∀ α : A, α.val.chart.B)
    (φ : ∀ α : A, AuxiliaryIso 𝓘(ℂ) ∞ (m' α) (α.val.chart.fibre (b α)).marking) :
    ThickenedMap Jfam β A where
  toPresentedMap := PresentedMap.ofDelbarEqZero u p hu A fun α ↦ ⟨m' α, hm₁ α, b α, φ α⟩
  isTransverse := hT
  range_marking_point_inr := hm₂

section OfDelbarEqZero

variable (u : SmoothNodalMap I M g n β) (p : P) (hu : ∀ z, delbar (Jfam p) u.u z = 0)
  (A : Finset (Datum I M g n)) (hT : ∀ α : A, IsTransverse u.curve.marking u.u α.val.divisor)
  (m' : ∀ α : A, Marking u.curve.data (Fin n ⊕ Fin α.val.r))
  (hm₁ : ∀ α i, (m' α).point (.inl i) = u.curve.marking.point (.inl i))
  (hm₂ : ∀ α, Set.range (fun k ↦ (m' α).point (.inr k)) = transversePoints u.u α.val.divisor)
  (b : ∀ α : A, α.val.chart.B)
  (φ : ∀ α : A, AuxiliaryIso 𝓘(ℂ) ∞ (m' α) (α.val.chart.fibre (b α)).marking)

/-- The thickened map with vector `0` extends the presented map with vector `0` of its
presentations. -/
@[simp]
theorem ofDelbarEqZero_toPresentedMap :
    (ofDelbarEqZero u p hu A hT m' hm₁ hm₂ b φ).toPresentedMap =
      PresentedMap.ofDelbarEqZero u p hu A fun α ↦ ⟨m' α, hm₁ α, b α, φ α⟩ :=
  (rfl)

@[simp]
theorem ofDelbarEqZero_u : (ofDelbarEqZero u p hu A hT m' hm₁ hm₂ b φ).u = u.u :=
  (rfl)

/-- The presentation of the curve at a datum `α` is the one given by `m' α`, `b α` and
`φ α`. -/
@[simp]
theorem ofDelbarEqZero_presentation (α : A) :
    (ofDelbarEqZero u p hu A hT m' hm₁ hm₂ b φ).presentation α = ⟨m' α, hm₁ α, b α, φ α⟩ :=
  (rfl)

end OfDelbarEqZero

/-- **The thickened map of a stable map** `x` for a finite set `A` of data whose divisors `x`
meets transversally (`hT`): the parameter, the curve and the map of `x`, the vector `0` at each
datum, and at each datum `α` of `A` a marking `m' α` of the curve by the marks of `x` and the
points that `x` sends into the divisor of `α` (`hm₁`, `hm₂`), a point `b α` of the base of the
chart of `α`, and an isomorphism `φ α` from the curve marked by `m' α` to the fibre over `b α`.
It extends the presented map `PresentedMap.ofStableMap` of these presentations, so it is
`ofDelbarEqZero` for the smooth nodal map and the parameter of `x`. -/
-- Exposed, as `ThickenedMap.restrict` is, so that the curve of the thickened map is that of `x`
-- in the types of its fields, and its restrictions are thickened maps of `x` by `rfl`.
@[expose] def ofStableMap (x : StableMap Jfam g n β) (A : Finset (Datum I M g n))
    (hT : ∀ α : A, IsTransverse x.curve.marking x.u α.val.divisor)
    (m' : ∀ α : A, Marking x.curve.data (Fin n ⊕ Fin α.val.r))
    (hm₁ : ∀ α i, (m' α).point (.inl i) = x.curve.marking.point (.inl i))
    (hm₂ : ∀ α, Set.range (fun k ↦ (m' α).point (.inr k)) = transversePoints x.u α.val.divisor)
    (b : ∀ α : A, α.val.chart.B)
    (φ : ∀ α : A, AuxiliaryIso 𝓘(ℂ) ∞ (m' α) (α.val.chart.fibre (b α)).marking) :
    ThickenedMap Jfam β A where
  toPresentedMap := PresentedMap.ofStableMap x A fun α ↦ ⟨m' α, hm₁ α, b α, φ α⟩
  isTransverse := hT
  range_marking_point_inr := hm₂

section OfStableMap

variable (x : StableMap Jfam g n β) (A : Finset (Datum I M g n))
  (hT : ∀ α : A, IsTransverse x.curve.marking x.u α.val.divisor)
  (m' : ∀ α : A, Marking x.curve.data (Fin n ⊕ Fin α.val.r))
  (hm₁ : ∀ α i, (m' α).point (.inl i) = x.curve.marking.point (.inl i))
  (hm₂ : ∀ α, Set.range (fun k ↦ (m' α).point (.inr k)) = transversePoints x.u α.val.divisor)
  (b : ∀ α : A, α.val.chart.B)
  (φ : ∀ α : A, AuxiliaryIso 𝓘(ℂ) ∞ (m' α) (α.val.chart.fibre (b α)).marking)

/-- The thickened map of a stable map extends the presented map of the stable map with its
presentations. -/
@[simp]
theorem ofStableMap_toPresentedMap :
    (ofStableMap x A hT m' hm₁ hm₂ b φ).toPresentedMap =
      PresentedMap.ofStableMap x A fun α ↦ ⟨m' α, hm₁ α, b α, φ α⟩ :=
  (rfl)

@[simp]
theorem ofStableMap_u : (ofStableMap x A hT m' hm₁ hm₂ b φ).u = x.u :=
  (rfl)

/-- The presentation of the curve at a datum `α` is the one given by `m' α`, `b α` and
`φ α`. -/
@[simp]
theorem ofStableMap_presentation (α : A) :
    (ofStableMap x A hT m' hm₁ hm₂ b φ).presentation α = ⟨m' α, hm₁ α, b α, φ α⟩ :=
  (rfl)

end OfStableMap

end ThickenedMap

/-- **The thickened map for no data of a stable map**: its map and parameter, with no vectors,
markings or isomorphisms to charts; the thickened map `ThickenedMap.ofStableMap` of `x` for the
empty set of data. The thickened equation for no data is the pseudoholomorphy of the map. -/
-- Exposed, as `ThickenedMap.ofStableMap` is, so that its curve is that of `x` in the types of the
-- fields of its extensions (`ThickenedMap.extend_toThickenedMap`).
@[expose] def toThickenedMap (x : StableMap Jfam g n β) :
    ThickenedMap Jfam β (∅ : Finset (Datum I M g n)) :=
  ThickenedMap.ofStableMap x ∅ isEmptyElim isEmptyElim isEmptyElim isEmptyElim isEmptyElim
    isEmptyElim

/-- The thickened map of a stable map for the empty set of data is its thickened map for no data,
whatever the (empty) families of markings, points and isomorphisms. -/
@[simp]
theorem ThickenedMap.ofStableMap_empty (x : StableMap Jfam g n β)
    (hT : ∀ α : (∅ : Finset (Datum I M g n)), IsTransverse x.curve.marking x.u α.val.divisor)
    (m' : ∀ α : (∅ : Finset (Datum I M g n)), Marking x.curve.data (Fin n ⊕ Fin α.val.r))
    (hm₁ : ∀ α i, (m' α).point (.inl i) = x.curve.marking.point (.inl i))
    (hm₂ : ∀ α, Set.range (fun k ↦ (m' α).point (.inr k)) = transversePoints x.u α.val.divisor)
    (b : ∀ α : (∅ : Finset (Datum I M g n)), α.val.chart.B)
    (φ : ∀ α, AuxiliaryIso 𝓘(ℂ) ∞ (m' α) (α.val.chart.fibre (b α)).marking) :
    ThickenedMap.ofStableMap x ∅ hT m' hm₁ hm₂ b φ = x.toThickenedMap := by
  obtain rfl := Subsingleton.elim m' fun α ↦ isEmptyElim α
  obtain rfl := Subsingleton.elim b fun α ↦ isEmptyElim α
  obtain rfl := Subsingleton.elim φ fun α ↦ isEmptyElim α
  rfl

@[simp]
theorem toThickenedMap_toSmoothNodalMap (x : StableMap Jfam g n β) :
    x.toThickenedMap.toSmoothNodalMap = x.toSmoothNodalMap :=
  (rfl)

@[simp]
theorem toThickenedMap_p (x : StableMap Jfam g n β) : x.toThickenedMap.p = x.p :=
  (rfl)

/-- The thickened map for no data of a stable map has finite automorphism group, its isotropy
group being finite. -/
theorem finite_aut_toThickenedMap (x : StableMap Jfam g n β) : Finite (Aut x.toThickenedMap) :=
  ThickenedMap.finite_aut_iff_of_empty (x := x.toThickenedMap) |>.mpr x.finite_isotropy

/-- The thickened map of a stable map has finite automorphism group, for every finite set `A` of
data: as for every thickened map, the group is finite if `A` is not empty (`finite_aut`), and it
is that of `x.toThickenedMap` if `A = ∅`. -/
theorem ThickenedMap.finite_aut_ofStableMap (x : StableMap Jfam g n β)
    (A : Finset (Datum I M g n)) (hT : ∀ α : A, IsTransverse x.curve.marking x.u α.val.divisor)
    (m' : ∀ α : A, Marking x.curve.data (Fin n ⊕ Fin α.val.r))
    (hm₁ : ∀ α i, (m' α).point (.inl i) = x.curve.marking.point (.inl i))
    (hm₂ : ∀ α, Set.range (fun k ↦ (m' α).point (.inr k)) = transversePoints x.u α.val.divisor)
    (b : ∀ α : A, α.val.chart.B)
    (φ : ∀ α : A, AuxiliaryIso 𝓘(ℂ) ∞ (m' α) (α.val.chart.fibre (b α)).marking) :
    Finite (Aut (ThickenedMap.ofStableMap x A hT m' hm₁ hm₂ b φ)) := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · rw [ThickenedMap.ofStableMap_empty]
    exact x.finite_aut_toThickenedMap
  · exact ThickenedMap.finite_aut _ hA

/-- A stable map is the stable map of its thickened map for no data. -/
@[simp]
theorem toThickenedMap_toStableMap (x : StableMap Jfam g n β) :
    x.toThickenedMap.toStableMap x.finite_aut_toThickenedMap = x :=
  (rfl)

/-- A thickened map for no data is the thickened map of its stable map. -/
@[simp]
theorem ThickenedMap.toStableMap_toThickenedMap
    (x : ThickenedMap Jfam β (∅ : Finset (Datum I M g n))) (hx : Finite (Aut x)) :
    (x.toStableMap hx).toThickenedMap = x := by
  -- The smooth nodal map and the parameter of `toStableMap` are those of the thickened map, and
  -- there are no data.
  exact ThickenedMap.ext (rfl) (rfl) (funext fun α ↦ isEmptyElim α) (fun α ↦ isEmptyElim α)

/-- **The thickened space of no data is the moduli set of stable maps**: a thickened map for the
empty set of data with finite automorphism group and a stable map are the same map with the same
parameter, and they are isomorphic as thickened maps exactly when they are as stable maps.
The class of a thickened map goes to the class of its stable map (`thickenedEmptyEquiv_mk`), and
the class of a stable map to the class of its thickened map (`thickenedEmptyEquiv_symm_mk`). -/
def thickenedEmptyEquiv (Jfam : P → SmoothAlmostComplexStructure I M) (g n : ℕ)
    (β : secondHomology M) : thickened Jfam g n β ∅ ≃ moduli Jfam g n β where
  toFun := ObjectProperty.IsoClasses.lift
    (fun x hx ↦ Groupoid.IsoClasses.mk (x.toStableMap hx)) fun x y _ _ e ↦ by
      rw [Groupoid.IsoClasses.mk_eq_mk_iff, StableMap.nonempty_hom_iff]
      exact ThickenedMap.nonempty_hom_iff_of_empty.mp ⟨e⟩
  invFun := Groupoid.IsoClasses.lift
    (fun x ↦ ObjectProperty.IsoClasses.mk x.toThickenedMap x.finite_aut_toThickenedMap)
    fun x y e ↦ by
      rw [ObjectProperty.IsoClasses.mk_eq_mk_iff, ThickenedMap.nonempty_hom_iff_of_empty]
      exact StableMap.nonempty_hom_iff.mp ⟨e⟩
  left_inv c := by
    induction c using ObjectProperty.IsoClasses.ind with
    | h x hx => simp [ThickenedMap.toStableMap_toThickenedMap]
  right_inv c := by
    induction c using Groupoid.IsoClasses.ind with | h x => simp [toThickenedMap_toStableMap]

@[simp]
theorem thickenedEmptyEquiv_mk (x : ThickenedMap Jfam β (∅ : Finset (Datum I M g n)))
    (hx : Finite (Aut x)) :
    thickenedEmptyEquiv Jfam g n β (ObjectProperty.IsoClasses.mk x hx) =
      Groupoid.IsoClasses.mk (x.toStableMap hx) := by
  rw [thickenedEmptyEquiv, Equiv.coe_fn_mk, ObjectProperty.IsoClasses.lift_mk]

@[simp]
theorem thickenedEmptyEquiv_symm_mk (x : StableMap Jfam g n β) :
    (thickenedEmptyEquiv Jfam g n β).symm (Groupoid.IsoClasses.mk x) =
      ObjectProperty.IsoClasses.mk x.toThickenedMap x.finite_aut_toThickenedMap := by
  rw [thickenedEmptyEquiv, Equiv.coe_fn_symm_mk, Groupoid.IsoClasses.lift_mk]

end ThickenedMap

end StableMap

end SymplecticGeometry

end
