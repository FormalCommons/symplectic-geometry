/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Linearization
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import TauCeti.LinearAlgebra.Complex.LinearPart
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.CategoryTheory.Conj
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.ComplexLinearPart
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic

/-!
# Thickening data and thickened maps of the Gromov–Witten atlas

This file defines the thickening data of the implicit atlas on the moduli space of stable maps
of genus `g` with `n` marks in a manifold `M` ([Pardon2016], Definition 9.2.1).

For a chart `c : SymplecticGeometry.CurveChart g n r` of stable curves, with total space `c.X`
and smooth locus `c.Y`, the perturbations live on `c.Y × M`. At `(y, x)` such a perturbation is a
real linear map from the vertical tangent space of the family at `y`, the tangent space of the
fibre through `y`, to `T_x M`: an element of `SymplecticGeometry.NodalCurveFamily.RelativeForms`.

* `SymplecticGeometry.CurveChart.perturbationForms`: the smooth relative forms
  (`SymplecticGeometry.NodalCurveFamily.smoothRelativeForms`) that vanish near the nodes and
  the marks (`SymplecticGeometry.CurveChart.markSet`) of the fibres
  (`SymplecticGeometry.NodalCurveFamily.relativeFormsVanishingNear`);
* `SymplecticGeometry.CurveChart.IsEquivariant`: a linear map from a representation of the group
  of the chart into the relative forms is equivariant, for the action of the group on the smooth
  locus of the total space and the trivial action on `M`.

`SymplecticGeometry.StableMap.Datum I M g n` is a thickening datum: a divisor, a number `r` of
extra marks with `2g + n + r > 2`, a chart of stable curves of genus `g` with `n + r` marks,
whose group `Datum.Γ` is the finite group of the datum, a finite-dimensional real representation
`ρ` of that group on a normed space `E`, and an equivariant linear map `perturbation` from `E`
into the perturbation forms of the chart.

For a finite set `A` of data and a family `Jfam` of almost complex structures on `M` over `P`,
`SymplecticGeometry.StableMap.ThickenedMap Jfam β A` is an `A`-thickened map of class `β`
([Pardon2016], Definition 9.2.3): a parameter `p`, a smooth map `u` from a marked nodal curve
(a `SymplecticGeometry.StableMap.SmoothNodalMap`, as for stable maps), and for each datum `α`
a vector `e α`, a marking by the points where `u` meets the divisor of `α`, and an
isomorphism `φ α` to a fibre of its chart, such that `u` solves the thickened equation. The
perturbation of `e α` is pulled back along `φ α`
(`SymplecticGeometry.StableMap.Datum.pullback`) through the vertical differential of the lift of
the normalization of a fibre to the smooth locus (`SymplecticGeometry.CurveChart.verticalDeriv`);
it is linear in the vector (`SymplecticGeometry.StableMap.Datum.pullbackₗ`).
At a point `z` the pullback depends on the map only through its value there
(`SymplecticGeometry.StableMap.Datum.pullback_eq_pullback_const`), and with `z` fixed it is smooth
in that value, read in a trivialization of `TM`; so is its antilinear part for an almost complex
structure of `M`
(`SymplecticGeometry.StableMap.Datum.contMDiffOn_continuousLinearMapAt_comp_pullback`,
`Datum.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback`).
The isomorphisms of thickened maps are the arrows of the map groupoid between thickened maps with
the same parameter and vectors that intertwine the `φ α`. As for
`SymplecticGeometry.StableMap`, the groupoid is induced from the product of a discrete groupoid
with the map groupoid, here with target `M` times the total spaces of the charts
(`SymplecticGeometry.StableMap.ThickenedMap.toChartElements`); its API is `homMk`,
`homMkOfAuxiliaryIso`, `hom_ext`, `toElementsFunctor` and `isIsomorphic_iff`.

A family `γ` of elements of the groups of the data acts on the thickened maps (an `SMul`
instance): it moves `b α` by `γ α`, composes `φ α` with the isomorphism of fibres
`CurveChart.fibreIso (γ α) (b α)` and applies `α.ρ (γ α)` to `e α`. The thickened equation is
kept because the pullback of the perturbation is invariant
(`SymplecticGeometry.StableMap.Datum.pullback_trans_fibreIso`). The action carries arrows to
arrows (`SymplecticGeometry.StableMap.ThickenedMap.smulHom`, the functor
`ThickenedMap.smulFunctor`), and its laws hold up to the arrows
`ThickenedMap.oneSmulHom` and `ThickenedMap.mulSmulHom`, which are the identity on the curves.
So it keeps the finiteness of the automorphism group (`ThickenedMap.finite_aut_smul_iff`) and
descends to a `MulAction` on the thickened space below (`thickened.smul_mk`), for which the
Kuranishi maps are equivariant (`SymplecticGeometry.StableMap.kuranishi_act`).

The thickened space `SymplecticGeometry.StableMap.thickened Jfam g n β A` is the set of
isomorphism classes of the `A`-thickened maps of class `β` with finite automorphism group, with
the API of `SymplecticGeometry.StableMap.moduli` (`thickened.mk`, `thickened.lift`,
`thickened.ind`, `thickened.mk_eq_mk_iff`). Since an arrow of thickened maps preserves the
vectors, the vector `e α` descends to the Kuranishi map
`SymplecticGeometry.StableMap.kuranishi A α` of each datum `α` of `A`. The arrows of thickened
maps may permute the extra marks of the markings, so the order of these marks is not part of a
point of the thickened space.

The image of the normalization of a thickened map under its map and its points in the charts is
a compact subset `SymplecticGeometry.StableMap.ThickenedMap.chartImage` of `M` times the total
spaces of the charts. When `A` is not empty, a thickened map is determined up to isomorphism by
its parameter, its vectors and this image
(`SymplecticGeometry.StableMap.ThickenedMap.isIsomorphic_iff_chartImage_eq`): over a datum `α`,
the image fixes the fibre of the chart, hence the curve through `φ α`, and the map. So the graph
map `SymplecticGeometry.StableMap.graph`, to
`P × TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X)) × ((α : A) → α.val.E)`, is
injective (`SymplecticGeometry.StableMap.graph_injective`). The parameter is needed: a constant
map can be holomorphic for every structure of the family.
The action of the groups of the data moves the image in the charts by the homeomorphism
`SymplecticGeometry.StableMap.chartSMulHomeomorph`, made of their actions on the total spaces of
the charts (`SymplecticGeometry.StableMap.ThickenedMap.chartImage_smul`,
`SymplecticGeometry.StableMap.graph_smul`). The topology of the thickened spaces is not defined
here.

For the empty set of data there is nothing to add to a map: a thickened map for no data is
pseudoholomorphic, its arrows are those of the map groupoid between maps with the same parameter
(`SymplecticGeometry.StableMap.ThickenedMap.homEquivOfEmpty`), and so its automorphism group is
the isotropy group of its map
(`SymplecticGeometry.StableMap.ThickenedMap.autMulEquivIsotropyOfEmpty`). Hence the thickened maps
for no data with finite automorphism group are the stable maps
(`SymplecticGeometry.StableMap.ThickenedMap.toStableMap`,
`SymplecticGeometry.StableMap.toThickenedMap`), and the thickened space of no data is the moduli
set (`SymplecticGeometry.StableMap.thickenedEmptyEquiv`).

The perturbations take values in all real linear maps from the tangent spaces of the fibres to
`TM`, not only in the antilinear ones. So a datum does not depend on an almost complex structure
of `M`, and the same data serve every structure of a family; the thickened equation projects the
perturbation onto its antilinear part for the structure at hand.

When `A` is not empty, the map of a thickened map has finite isotropy group
(`SymplecticGeometry.StableMap.ThickenedMap.finite_isotropy`), whatever its vectors: an
automorphism of the curve that intertwines the map permutes the points sent into the divisor of a
datum `α` (`ThickenedMap.isotropyToAuxiliaryAut`), so it is an automorphism of the curve marked by
`marking α`, and through `φ α` of a fibre of the chart of `α`, whose automorphisms form a
stabilizer of the finite group of the chart (`CurveChart.finite_auxiliaryAut_fibre`). So
forgetting all the data of a thickened map gives a map with finite automorphism group, as the
footprint map to the thickened space of `∅` needs.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.1, 9.2.3 and 9.2.4.
-/

public noncomputable section

open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g n r : ℕ}

namespace CurveChart

variable (c : CurveChart g n r)

variable (I M)

/-- **The perturbation forms** of a chart: the smooth relative forms with values in `TM` that
vanish near the nodes and the marks of the fibres. These are the values of the perturbations of
a thickening datum, Pardon's smooth sections over `C̄_α × M` supported away from the nodes and
marks, with values in all real linear maps from the tangent spaces of the fibres to `TM`. -/
def perturbationForms : Submodule ℝ (c.family.RelativeForms I M) :=
  c.family.smoothRelativeForms I M ⊓
    c.family.relativeFormsVanishingNear I M (c.family.nodes ∪ c.markSet)

theorem perturbationForms_def :
    c.perturbationForms I M = c.family.smoothRelativeForms I M ⊓
      c.family.relativeFormsVanishingNear I M (c.family.nodes ∪ c.markSet) :=
  (rfl)

variable {I M c} in
@[simp]
theorem mem_perturbationForms_iff {η : c.family.RelativeForms I M} :
    η ∈ c.perturbationForms I M ↔ η ∈ c.family.smoothRelativeForms I M ∧
      η ∈ c.family.relativeFormsVanishingNear I M (c.family.nodes ∪ c.markSet) := by
  rw [perturbationForms_def, Submodule.mem_inf]

variable {I M}

/-- **Equivariance of a perturbation**: a linear map `η` from a representation `ρ` of the group
of a chart into the relative forms is equivariant when the following holds for every `γ`. Let
`f` be a map of the smooth locus induced by `γ` (`CurveChart.exists_contMDiff_smul_incl`), let
`(y, x)` be a point of `Y × M`, `v` a vertical vector at `y`, and `w` a vertical vector at
`f y` equal to the image of `v` under the differential of `f`. Then `η (ρ γ e)` takes at
`(f y, x)` the value on `w` that `η e` takes at `(y, x)` on `v`. The group acts trivially
on `M`. -/
def IsEquivariant {V : Type*} [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ c.Γ V)
    (η : V →ₗ[ℝ] c.family.RelativeForms I M) : Prop :=
  ∀ (γ : c.Γ) (f : c.Y → c.Y), (∀ y, c.family.incl (f y) = γ • c.family.incl y) →
    ∀ (e : V) (y : c.Y) (x : M) (v : c.family.verticalSpace y)
      (w : c.family.verticalSpace (f y)),
      (w : TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (f y)) =
        mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
          (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) f y v →
      η (ρ γ e) (f y, x) w = η e (y, x) v

omit [IsManifold I ∞ M] in
/-- The zero map from any representation is equivariant. -/
theorem isEquivariant_zero {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : Representation ℝ c.Γ V) :
    c.IsEquivariant ρ (0 : V →ₗ[ℝ] c.family.RelativeForms I M) :=
  fun _ _ _ _ _ _ _ _ _ ↦ rfl

end CurveChart

namespace StableMap

variable (I M) in
/-- **A thickening datum** of the implicit atlas on the stable maps of genus `g` with `n` marks
in `M` ([Pardon2016], Definition 9.2.1):

* a divisor `divisor` of `M`, a compact codimension-two submanifold with boundary;
* a number `r` of extra marks with `2g + n + r > 2`;
* a chart `chart` of stable curves of genus `g` with `n` ordered and `r` auxiliary marks, whose
  finite group `Datum.Γ` acts on its base and on its total space;
* a finite-dimensional real normed space `E` with a representation `ρ` of that group;
* a linear map `perturbation` from `E` to the perturbation forms of the chart
  (`CurveChart.perturbationForms`), equivariant for `ρ` and the action of the group on the
  smooth locus of the chart.

Pardon's perturbations are antilinear for an almost complex structure of `M`. Here they are all
real linear maps from the tangent spaces of the fibres to `TM`, so that a datum does not depend
on the almost complex structure; only their antilinear parts enter the thickened equation.

Milestone: *Thickened moduli spaces of stable maps* (`Q40JG`, `KS994@1`), the thickening data. -/
structure Datum (g n : ℕ) where
  /-- The divisor of the datum. -/
  divisor : Divisor I M
  /-- The number of extra marks, the points where a map meets the divisor. -/
  r : ℕ
  /-- With the extra marks, curves of genus `g` with `n + r` marks can be stable. -/
  two_mul_add_lt : 2 < 2 * g + n + r
  /-- The chart of stable curves with `r` auxiliary marks. -/
  chart : CurveChart g n r
  /-- The obstruction space. -/
  E : Type
  [normedAddCommGroup : NormedAddCommGroup E]
  [normedSpace : NormedSpace ℝ E]
  [finiteDimensional : FiniteDimensional ℝ E]
  /-- The representation of the group of the chart on the obstruction space. -/
  ρ : Representation ℝ chart.Γ E
  /-- The perturbation that a vector of the obstruction space defines. -/
  perturbation : E →ₗ[ℝ] chart.perturbationForms I M
  /-- The perturbation is equivariant. -/
  isEquivariant_perturbation :
    chart.IsEquivariant ρ ((chart.perturbationForms I M).subtype ∘ₗ perturbation)

namespace Datum

attribute [instance] normedAddCommGroup normedSpace finiteDimensional

/-- The finite group of a thickening datum, the group of its chart. -/
abbrev Γ (α : Datum I M g n) : Type :=
  α.chart.Γ

variable (α : Datum I M g n)

/-- The perturbation of a vector of the obstruction space is smooth. -/
theorem perturbation_mem_smoothRelativeForms (e : α.E) :
    (α.perturbation e : α.chart.family.RelativeForms I M) ∈
      α.chart.family.smoothRelativeForms I M :=
  (CurveChart.mem_perturbationForms_iff.mp (α.perturbation e).property).1

/-- The perturbation of a vector of the obstruction space vanishes near the nodes and the marks
of the fibres of the chart. -/
theorem perturbation_mem_relativeFormsVanishingNear (e : α.E) :
    (α.perturbation e : α.chart.family.RelativeForms I M) ∈
      α.chart.family.relativeFormsVanishingNear I M (α.chart.family.nodes ∪ α.chart.markSet) :=
  (CurveChart.mem_perturbationForms_iff.mp (α.perturbation e).property).2

/-- **The perturbation is equivariant**: if `f` is the map of the smooth locus of the chart
induced by `γ`, and `w` is the image under the differential of `f` of a vertical vector `v` at
`y`, then the perturbation of `ρ γ e` takes at `(f y, x)` the value on `w` that the perturbation
of `e` takes at `(y, x)` on `v`. -/
theorem perturbation_apply_eq (γ : α.Γ) {f : α.chart.Y → α.chart.Y}
    (hf : ∀ y, α.chart.family.incl (f y) = γ • α.chart.family.incl y) (e : α.E) {y : α.chart.Y}
    (x : M) {v : α.chart.family.verticalSpace y} {w : α.chart.family.verticalSpace (f y)}
    (hw : (w : TangentSpace (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) (f y)) =
      mfderiv (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ))
        (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) f y v) :
    (α.perturbation (α.ρ γ e) : α.chart.family.RelativeForms I M) (f y, x) w =
      (α.perturbation e : α.chart.family.RelativeForms I M) (y, x) v :=
  α.isEquivariant_perturbation γ f hf e y x v w hw

end Datum

/-! ### Thickened maps -/

section ThickenedMap

open CategoryTheory TauCeti TauCeti.NodalGluing
open scoped TauCeti.ComplexManifold

namespace Datum

variable {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}

/-- **The pullback of the perturbation of a datum** along an isomorphism `φ` from a curve with
`n + r` marks `m` to the fibre of the chart over `b`, for a map `u` from the curve to `M`. At a
point `z` of the normalization it is the real linear map from the tangent space at `z` to
`T_{u z} M` that sends `v` to the perturbation of `e` at `(y, u z)`, `y` the image of `φ z` in
the smooth locus (`CurveChart.normalizationLift`), applied to the image of `v` under the
differential of `φ` followed by the vertical differential of the lift
(`CurveChart.verticalDeriv`). It is zero where `φ z` is a flag point. -/
def pullback (α : Datum I M g n) (e : α.E) {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u z) :=
  (α.perturbation e : α.chart.family.RelativeForms I M) (α.chart.normalizationLift b (φ z), u z) ∘ₗ
    α.chart.verticalDeriv b (φ z) ∘ₗ
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (φ z))

theorem pullback_apply (α : Datum I M g n) (e : α.E) {m : Marking d (Fin n ⊕ Fin α.r)}
    {b : α.chart.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    α.pullback e φ u z v = (α.perturbation e : α.chart.family.RelativeForms I M)
      (α.chart.normalizationLift b (φ z), u z)
        (α.chart.verticalDeriv b (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v)) :=
  (rfl)

/-- The pullback of the perturbation of a datum along `φ`, for a map `u` and at a point `z`, as a
real linear map of the vector of the obstruction space: `e ↦ α.pullback e φ u z`. -/
def pullbackₗ (α : Datum I M g n) {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : α.E →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u z) where
  toFun e := α.pullback e φ u z
  map_add' e e' := by
    ext v
    simp [pullback_apply]
  map_smul' t e := by
    ext v
    simp [pullback_apply]

/-- The bundled pullback at `e` is the pullback of the perturbation of `e`. -/
@[simp]
theorem pullbackₗ_apply (α : Datum I M g n) {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) (e : α.E) : α.pullbackₗ φ u z e = α.pullback e φ u z :=
  (rfl)

/-- The pullback of the zero vector of the obstruction space is zero. -/
@[simp]
theorem pullback_zero (α : Datum I M g n) {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : α.pullback 0 φ u z = 0 :=
  map_zero (α.pullbackₗ φ u z)

/-- The pullback is additive in the vector of the obstruction space. -/
theorem pullback_add (α : Datum I M g n) (e e' : α.E) {m : Marking d (Fin n ⊕ Fin α.r)}
    {b : α.chart.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : α.pullback (e + e') φ u z = α.pullback e φ u z + α.pullback e' φ u z :=
  map_add (α.pullbackₗ φ u z) e e'

/-- The pullback of a finite sum of vectors of the obstruction space is the sum of the
pullbacks. -/
theorem pullback_sum (α : Datum I M g n) {κ : Type*} (s : Finset κ) (e : κ → α.E)
    {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : α.pullback (∑ k ∈ s, e k) φ u z = ∑ k ∈ s, α.pullback (e k) φ u z :=
  map_sum (α.pullbackₗ φ u z) e s

/-- The pullback is homogeneous in the vector of the obstruction space. -/
theorem pullback_smul (α : Datum I M g n) (t : ℝ) (e : α.E) {m : Marking d (Fin n ⊕ Fin α.r)}
    {b : α.chart.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : α.pullback (t • e) φ u z = t • α.pullback e φ u z :=
  map_smul (α.pullbackₗ φ u z) t e

/-- The pullback vanishes at the points that `φ` sends to flag points of the fibre. -/
theorem pullback_eq_zero_of_mem (α : Datum I M g n) (e : α.E) {m : Marking d (Fin n ⊕ Fin α.r)}
    {b : α.chart.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    {z : Σ i, X i} (hz : φ z ∈ flagPointSet (α.chart.fibre b).data) : α.pullback e φ u z = 0 := by
  ext v
  simp [pullback_apply, α.chart.verticalDeriv_of_mem b hz]

/-- **The pullback through the differential of the lift along `φ`**: off the points that `φ`
sends to flag points, the pullback at `z` sends `v` to the perturbation of `e` at
`(y, u z)`, `y` the image of `φ z` in the smooth locus, evaluated on any vertical vector at `y`
that, read in the tangent space of the smooth locus, is the image of `v` under the differential
at `z` of `CurveChart.normalizationLift` after `φ`. For an unfolding `w` of the chart, taking
`w.iso x` for `φ` gives the pullback along the unfolding through its lift. -/
theorem pullback_apply_eq_of_coe_eq (α : Datum I M g n) (e : α.E)
    {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M) {z : Σ i, X i}
    (hz : φ z ∉ flagPointSet (α.chart.fibre b).data) (v : TangentSpace 𝓘(ℝ, ℂ) z.2)
    {w : α.chart.family.verticalSpace (α.chart.normalizationLift b (φ z))}
    (hw : (w : TangentSpace (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ))
        (α.chart.normalizationLift b (φ z))) =
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ))
        (α.chart.normalizationLift b ∘ φ) z v) :
    α.pullback e φ u z v =
      (α.perturbation e : α.chart.family.RelativeForms I M)
        (α.chart.normalizationLift b (φ z), u z) w := by
  rw [pullback_apply]
  congr 1
  ext
  rw [hw]
  exact α.chart.coe_verticalDeriv_mfderiv_apply b
    (by simpa only [AuxiliaryIso.coe_toIso] using φ.toIso.mdifferentiableAt_real z) hz v

/-- The pullback at `z` depends on the map `u` only through its value `u z`: it is the pullback
for the constant map with that value. -/
theorem pullback_eq_pullback_const (α : Datum I M g n) (e : α.E)
    {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : α.pullback e φ u z = α.pullback e φ (fun _ ↦ u z) z := by
  ext v
  rw [pullback_apply, pullback_apply]

/-- **The pullback along a composite**, on a tangent vector: for an arrow `φ` from a marked curve
to another and an arrow `ψ` from that curve to the fibre of the chart over `b`, the pullback of
the perturbation of `e` along `φ` followed by `ψ`, for a map `u`, at `z` and on `v`, is the
pullback along `ψ` at `φ z`, for the constant map with value `u z`, on the image of `v` under the
differential of `φ` at `z`. -/
theorem pullback_trans_apply (α : Datum I M g n) (e : α.E) {ι' Flag' : Type*} {X' : ι' → Type*}
    [∀ i, TopologicalSpace (X' i)] [∀ i, ChartedSpace ℂ (X' i)] {d' : FlagPairData ι' Flag' X'}
    {m' : Marking d' (Fin n ⊕ Fin α.r)} {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m' m) (ψ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking)
    (u : (Σ i, X' i) → M) (z : Σ i, X' i) (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    α.pullback e (φ.trans ψ) u z v =
      α.pullback e ψ (fun _ ↦ u z) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v) := by
  -- Generalize the point of the fibre and the vector there, which the dependent types fix.
  have key : ∀ w, w = ψ (φ z) → ∀ v' : TangentSpace 𝓘(ℝ, ℂ) w.2,
      v' = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v) →
      (α.perturbation e : α.chart.family.RelativeForms I M)
          (α.chart.normalizationLift b w, u z) (α.chart.verticalDeriv b w v') =
        α.pullback e ψ (fun _ ↦ u z) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v) := by
    rintro _ rfl _ rfl
    exact (α.pullback_apply e ψ (fun _ ↦ u z) (φ z) _).symm
  have hcomp : (⇑(φ.trans ψ) : (Σ i, X' i) → _) = ψ ∘ φ :=
    funext fun w ↦ AuxiliaryIso.trans_apply φ ψ w
  rw [pullback_apply]
  refine key _ (AuxiliaryIso.trans_apply φ ψ z) _ ?_
  rw [hcomp]
  exact mfderiv_comp_apply z
    (by simpa only [AuxiliaryIso.coe_toIso] using ψ.toIso.mdifferentiableAt_real (φ z))
    (by simpa only [AuxiliaryIso.coe_toIso] using φ.toIso.mdifferentiableAt_real z) _

/-- **The pullback along a composite**, as linear maps: for an arrow `φ` from a marked curve to
another and an arrow `ψ` from that curve to the fibre of the chart over `b`, the pullback of the
perturbation of `e` along `φ` followed by `ψ`, for a map `u`, at `z`, is the pullback along `ψ` at
`φ z`, for the constant map with value `u z`, composed with the differential of `φ` at `z`. -/
theorem pullback_trans (α : Datum I M g n) (e : α.E) {ι' Flag' : Type*} {X' : ι' → Type*}
    [∀ i, TopologicalSpace (X' i)] [∀ i, ChartedSpace ℂ (X' i)] {d' : FlagPairData ι' Flag' X'}
    {m' : Marking d' (Fin n ⊕ Fin α.r)} {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m' m) (ψ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking)
    (u : (Σ i, X' i) → M) (z : Σ i, X' i) :
    α.pullback e (φ.trans ψ) u z = α.pullback e ψ (fun _ ↦ u z) (φ z) ∘ₗ
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (φ z)) := by
  ext v
  exact α.pullback_trans_apply e φ ψ u z v

/-- **The pullback does not see an equality of base points**: following an arrow `f` into the
fibre of the chart over `b` by the `eqToHom` that identifies it with the fibre over an equal base
point `b'` leaves the pullback of the perturbation of `e` along `f` unchanged. -/
theorem pullback_comp_eqToHom (α : Datum I M g n) (e : α.E) {b b' : α.chart.B} (h : b = b') {D}
    (f : D ⟶ α.chart.fibre b) (u) (z) :
    α.pullback e (f ≫ eqToHom (congrArg α.chart.fibre h)) u z = α.pullback e f u z := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- **The pullback of the perturbation is invariant under the group of the datum**: for `γ` in
the group of the chart, the pullback of `α.ρ γ e` along `φ` followed by the isomorphism
`α.chart.fibreIso γ b` from the fibre over `b` to the fibre over `γ • b` is the pullback of `e`
along `φ`. -/
@[simp]
theorem pullback_trans_fibreIso (α : Datum I M g n) (γ : α.Γ) (e : α.E)
    {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) :
    α.pullback (α.ρ γ e) (φ.trans (α.chart.fibreIso γ b)) u z = α.pullback e φ u z := by
  by_cases hz : φ z ∈ flagPointSet (α.chart.fibre b).data
  · rw [α.pullback_eq_zero_of_mem e φ u hz, α.pullback_eq_zero_of_mem _ _ u
      ((AuxiliaryIso.apply_mem_flagPointSet_iff _ z).2 ((φ.apply_mem_flagPointSet_iff z).1 hz))]
  obtain ⟨f, -, hf⟩ := α.chart.exists_contMDiff_smul_incl γ
  ext v
  rw [pullback_trans_apply]
  -- A plain `rw [pullback_apply]` fails here on the motive, through the dependent types.
  refine (α.pullback_apply _ _ _ _ _).trans ?_
  -- Generalize the point of the chart and the vertical vector there, which the dependent types
  -- fix, to use the equivariance of the perturbation.
  have key : ∀ y', y' = f (α.chart.normalizationLift b (φ z)) →
      ∀ w' : α.chart.family.verticalSpace y',
      (w' : TangentSpace (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) y') =
        mfderiv (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ))
          (𝓘(ℝ, CurveChartModel g n α.r).prod 𝓘(ℝ, ℂ)) f (α.chart.normalizationLift b (φ z))
          (α.chart.verticalDeriv b (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v)) →
      (α.perturbation (α.ρ γ e) : α.chart.family.RelativeForms I M) (y', u z) w' =
        α.pullback e φ u z v := by
    rintro _ rfl w' hw'
    rw [pullback_apply]
    exact α.perturbation_apply_eq γ hf e (u z) hw'
  exact key _ (α.chart.normalizationLift_fibreIso γ b hf hz) _
    (α.chart.coe_verticalDeriv_fibreIso γ b hf hz _)

/-- The pullback along an isomorphism depends on it only through its function on points: two
isomorphisms to the same fibre of the chart, from curves with any markings, that act alike give
the same pullback. -/
theorem pullback_congr (α : Datum I M g n) (e : α.E) {m m' : Marking d (Fin n ⊕ Fin α.r)}
    {b : α.chart.B} {ψ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking}
    {φ : AuxiliaryIso 𝓘(ℂ) ∞ m' (α.chart.fibre b).marking} (h : ⇑ψ = ⇑φ)
    (u : (Σ i, X i) → M) : α.pullback e ψ u = α.pullback e φ u := by
  funext z
  ext v
  rw [pullback_apply, pullback_apply, h]

/-- **The pullback is smooth in the target point.** At a fixed point `z` of the curve, the
pullback for the constant map with value `y`, read in the trivialization of the tangent bundle of
`M` at `y₀`, is smooth in `y` on the chart source at `y₀`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_pullback (α : Datum I M g n) (e : α.E)
    {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (z : Σ i, X i) (y₀ : M) :
    ContMDiffOn (M' := ℂ →L[ℝ] F) I 𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun y ↦ (trivializationAt F (TangentSpace I) y₀).continuousLinearMapAt ℝ y ∘L
        LinearMap.toContinuousLinearMap (α.pullback e φ (fun _ ↦ y) z : ℂ →ₗ[ℝ] TangentSpace I y))
      (chartAt H y₀).source := by
  intro y₁ hy₁
  obtain ⟨A, hA⟩ :=
    NodalCurveFamily.mem_smoothRelativeForms_iff.mp (α.perturbation_mem_smoothRelativeForms e)
      (α.chart.normalizationLift b (φ z), y₁)
  -- The fixed linear map from the tangent space at `z` to the tangent space of the smooth locus
  -- at the point over `φ z`, through which the pullback reads the perturbation.
  let K : ℂ →ₗ[ℝ] CurveChartModel g n α.r × ℂ :=
    (α.chart.family.verticalSpace (α.chart.normalizationLift b (φ z))).subtype ∘ₗ
      α.chart.verticalDeriv b (φ z) ∘ₗ
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (φ z))
  have hR := ((A.contMDiffOn_continuousLinearMapAt_comp_tangentHom
    (α.chart.normalizationLift b (φ z)) y₀).clm_comp
      (contMDiffOn_const (c := LinearMap.toContinuousLinearMap K))).contMDiffAt
    ((chartAt H y₀).open_source.mem_nhds hy₁)
  refine (hR.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hc : Continuous fun y : M ↦ (α.chart.normalizationLift b (φ z), y) :=
    continuous_const.prodMk continuous_id
  filter_upwards [hc.continuousAt.preimage_mem_nhds hA] with y hy
  ext v
  -- Both sides apply the trivialization to the perturbation at `(·, y)` on `K v`. The model
  -- space `ℂ` stands for the tangent spaces of the curve, so `rw` does not see the coercions of
  -- `LinearMap.toContinuousLinearMap` and of the compositions; they unfold by definition.
  exact congrArg _ ((pullback_apply ..).trans (hy _))

/-- **The antilinear part of the pullback is smooth in the target point.** At a fixed point `z`
of the curve, the complex-antilinear part, for the complex structure of the component of `z` and
for `J` at `y`, of the pullback for the constant map with value `y`, read in the trivialization of
the tangent bundle of `M` at `y₀`, is smooth in `y` on the chart source at `y₀`. This is the term
of the datum in the thickened equation (`ThickenedMap.delbar_add_sum_eq_zero`), with the map
frozen at `y`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback
    [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)] (J : SmoothAlmostComplexStructure I M)
    (α : Datum I M g n) (e : α.E) {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (z : Σ i, X i) (y₀ : M) :
    ContMDiffOn (M' := ℂ →L[ℝ] F) I 𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun y ↦ (trivializationAt F (TangentSpace I) y₀).continuousLinearMapAt ℝ y ∘L
        LinearMap.toContinuousLinearMap (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).almostComplexStructureAt
            z.2).toLinearMap
          (J.almostComplexStructureAt y).toLinearMap (α.pullback e φ (fun _ ↦ y) z) :
            ℂ →ₗ[ℝ] TangentSpace I y))
      (chartAt H y₀).source :=
  J.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart _ _ (by simp)
    (α.contMDiffOn_continuousLinearMapAt_comp_pullback e φ z y₀)
end Datum

variable {P : Type}

/-- **A thickened map** for a finite set `A` of thickening data ([Pardon2016], Definition 9.2.3),
for a family `Jfam` of almost complex structures on `M` over `P`, in the class `β`:

* a smooth map `u` of class `β` from a prestable domain of genus `g` with `n` ordered marks
  (`SymplecticGeometry.StableMap.SmoothNodalMap`, which it extends): a nodal curve with `n`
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
  along `φ α` (`StableMap.Datum.pullback`) vanishes.

Each datum has its own marking, so the extra points of two data may coincide. Pardon's
perturbations are already antilinear; here they are projected to their antilinear part, since a
datum does not depend on the almost complex structure. Pardon does not ask explicitly that the
curve be connected; here it is, as for `SymplecticGeometry.StableMap`. -/
structure ThickenedMap (Jfam : P → SmoothAlmostComplexStructure I M) (β : secondHomology M)
    (A : Finset (Datum I M g n)) extends SmoothNodalMap I M g n β where
  /-- The parameter of the thickened map. -/
  p : P
  /-- The vector of the obstruction space of each datum. -/
  e (α : A) : α.val.E
  /-- The map is transverse to the divisor of each datum. -/
  isTransverse (α : A) : IsTransverse curve.marking u α.val.divisor
  /-- The marking by the ordered marks and the points sent into the divisor of a datum. -/
  marking (α : A) : Marking curve.data (Fin n ⊕ Fin α.val.r)
  /-- The marking of a datum extends the ordered marks. -/
  marking_point_inl (α : A) (i : Fin n) :
    (marking α).point (.inl i) = curve.marking.point (.inl i)
  /-- The extra points of the marking of a datum are the points sent into its divisor. -/
  range_marking_point_inr (α : A) :
    Set.range (fun k ↦ (marking α).point (.inr k)) = transversePoints u α.val.divisor
  /-- The point of the base of the chart of each datum. -/
  b (α : A) : α.val.chart.B
  /-- The isomorphism from the curve, marked by `marking α`, to the fibre of the chart. -/
  φ (α : A) : AuxiliaryIso 𝓘(ℂ) ∞ (marking α) (α.val.chart.fibre (b α)).marking
  /-- **The thickened equation.** -/
  delbar_add_sum_eq_zero (z : Σ i, curve.X i) :
    (delbar (Jfam p) u z : TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u z)) +
      ∑ α : A, complexAntilinearPart
        ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (curve.X z.1)).almostComplexStructureAt
          z.2).toLinearMap
        ((Jfam p).almostComplexStructureAt (u z)).toLinearMap
        (α.val.pullback (e α) (φ α) u z) = 0

namespace ThickenedMap

variable {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

/-- The `k`-th extra mark of a datum `α` is a point that the map of a thickened map sends into the
divisor of `α`. -/
theorem marking_point_inr_mem_transversePoints (x : ThickenedMap Jfam β A) (α : A)
    (k : Fin α.val.r) : (x.marking α).point (.inr k) ∈ transversePoints x.u α.val.divisor :=
  x.range_marking_point_inr α ▸ ⟨k, rfl⟩

/-- The image under the map of a thickened map `x` of the `k`-th extra mark of a datum `α` lies in
the divisor of `α`. -/
theorem u_marking_inr_mem_carrier (x : ThickenedMap Jfam β A) (α : A) (k : Fin α.val.r) :
    x.u ((x.marking α).point (.inr k)) ∈ α.val.divisor.carrier :=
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
there, so it is an isomorphism from the curve marked by `x.marking α` to the curve marked by
`y.marking α`. -/
def markingIso {x y : ThickenedMap Jfam β A}
    (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) (he : y.u ∘ e = x.u) (α : A) :
    AuxiliaryIso 𝓘(ℂ) ∞ (x.marking α) (y.marking α) :=
  AuxiliaryIso.ofImageRangeEq e.toIso
    (fun a ↦ by rw [x.marking_point_inl, y.marking_point_inl, AuxiliaryIso.coe_toIso,
      AuxiliaryIso.apply_inl])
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
intertwines its map to the same map, as an automorphism of the curve marked by `x.marking α`: it
keeps the set of points sent into the divisor of `α`, the extra marks of `x.marking α`, and
permutes them. -/
def isotropyToAuxiliaryAut (x : ThickenedMap Jfam β A) (α : A) :
    AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.curve.marking x.u →* AuxiliaryAut 𝓘(ℂ) ∞ (x.marking α) where
  toFun e := AuxiliaryIso.ofImageRangeEq e.val.toIso
    (fun a ↦ by rw [x.marking_point_inl, AuxiliaryIso.coe_toIso, AuxiliaryIso.apply_inl])
    (by rw [x.range_marking_point_inr, AuxiliaryIso.coe_toIso,
      image_transversePoints_of_mem_isotropy e.property])
  map_one' := AuxiliaryIso.ext fun w ↦ by simp
  map_mul' _ _ := AuxiliaryIso.ext fun w ↦ by simp [AuxiliaryAut.mul_apply]

/-- The automorphism `isotropyToAuxiliaryAut x α e` acts as `e`. -/
@[simp]
theorem coe_isotropyToAuxiliaryAut (x : ThickenedMap Jfam β A) (α : A)
    (e : AuxiliaryAut.isotropy 𝓘(ℂ) ∞ x.curve.marking x.u) :
    ⇑(x.isotropyToAuxiliaryAut α e) = ⇑e.val :=
  AuxiliaryIso.coe_ofImageRangeEq ..

/-- Distinct automorphisms intertwining the map stay distinct as automorphisms of the curve marked
by `x.marking α`. -/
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
  have := α.val.chart.finite_auxiliaryAut_of_auxiliaryIso (x.φ α)
  exact Finite.of_injective _ (x.isotropyToAuxiliaryAut_injective α)

/-- The point of the total space of the chart of a datum `α` that the isomorphism `φ α` assigns
to a point `z` of the normalization: the image of `φ α z` in the fibre over `b α`. -/
def chartPoint (x : ThickenedMap Jfam β A) (α : A) (z : Σ i, x.curve.X i) : α.val.chart.X :=
  α.val.chart.fibreHomeomorph (x.b α) (Quotient.mk _ (x.φ α z))

theorem chartPoint_def (x : ThickenedMap Jfam β A) (α : A) (z : Σ i, x.curve.X i) :
    x.chartPoint α z = α.val.chart.fibreHomeomorph (x.b α) (Quotient.mk _ (x.φ α z)) :=
  (rfl)

/-- The point that a thickened map assigns to `z` in the chart of `α` lies over `b α`. -/
theorem proj_chartPoint (x : ThickenedMap Jfam β A) (α : A) (z : Σ i, x.curve.X i) :
    α.val.chart.family.proj (x.chartPoint α z) = x.b α :=
  α.val.chart.family.proj_coe_fibre _

/-- The point that a thickened map assigns in the chart of a datum depends continuously on the
point of the normalization. -/
theorem continuous_chartPoint (x : ThickenedMap Jfam β A) (α : A) :
    Continuous (x.chartPoint α) :=
  continuous_subtypeVal.comp ((α.val.chart.fibreHomeomorph (x.b α)).continuous.comp
    (continuous_quot_mk.comp (x.φ α).toIso.continuous))

/-- Two points of the normalization have the same point in the chart of a datum exactly when
they have the same image in the glued curve. -/
theorem chartPoint_eq_chartPoint_iff (x : ThickenedMap Jfam β A) (α : A)
    {w w' : Σ i, x.curve.X i} :
    x.chartPoint α w = x.chartPoint α w' ↔
      (Quotient.mk _ w : GluedCurve x.curve.data) = Quotient.mk _ w' := by
  rw [chartPoint_def, chartPoint_def, Subtype.val_inj, EquivLike.apply_eq_iff_eq, Quotient.eq,
    Quotient.eq, gluedRelSetoid_r, gluedRelSetoid_r, ← AuxiliaryIso.coe_toIso,
    Iso.gluedRel_apply_iff]

/-! ### Isomorphisms of thickened maps -/

-- Exposed and reducible as `SmoothNodalMap.toElements`, so that `x.toChartElements.obj` is
-- `x.curve`.
/-- The map of a thickened map together with its points in the charts of the data, as an object
of Tau Ceti's map groupoid with target `M × ((α : A) → α.val.chart.X)`. An arrow of this
groupoid intertwines both the maps and the isomorphisms to the charts. -/
@[expose, reducible] def toChartElements (x : ThickenedMap Jfam β A) :
    (AuxiliaryMarkedCurve.mapFunctor.{0, 0, 0, 1} 𝓘(ℂ) ∞ (Fin n) Empty
      (M × ((α : A) → α.val.chart.X))).Elements :=
  Functor.elementsMk _ x.curve fun z ↦ (x.u z, fun α ↦ x.chartPoint α z)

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
    x.toChartElements.val w = (x.u w, fun α ↦ x.chartPoint α w) :=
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
    y.chartPoint α (DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
      (homToElements f).hom w) = x.chartPoint α w :=
  by simpa only [homToElements_hom, toChartElements_val] using
    congrFun (congrArg Prod.snd (AuxiliaryMarkedCurve.val_hom_apply (homToChartElements f) w)) α

/-- An arrow of thickened maps preserves the points of the bases of the charts. -/
theorem b_eq_of_hom (f : x ⟶ y) (α : A) : x.b α = y.b α := by
  obtain ⟨q⟩ := (inferInstance : Nonempty (GluedCurve x.curve.data))
  obtain ⟨w, -⟩ := Quotient.exists_rep q
  rw [← x.proj_chartPoint α w, ← chartPoint_map_hom_apply f α w, proj_chartPoint]

/-- **Arrows of thickened maps** from an arrow of the map groupoid between thickened maps with
the same parameter and the same vectors that intertwines the isomorphisms to the charts. -/
def homMk (f : x.toElements ⟶ y.toElements) (hp : x.p = y.p) (he : x.e = y.e)
    (hf : ∀ α w, y.chartPoint α (DFunLike.coe
      (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) f.hom w) = x.chartPoint α w) :
    x ⟶ y :=
  InducedCategory.homMk
    ((Discrete.eqToHom (Prod.ext hp he) : Discrete.mk (x.p, x.e) ⟶ Discrete.mk (y.p, y.e)),
      AuxiliaryMarkedCurve.mapHomMk (p := x.toChartElements) (q := y.toChartElements) f.hom
        (funext fun w ↦ by
          rw [Function.comp_apply, Prod.mk.injEq]
          exact ⟨SmoothNodalMap.u_map_hom_apply f w, funext (hf · w)⟩))

@[simp]
theorem homToElements_homMk (f : x.toElements ⟶ y.toElements) (hp : x.p = y.p) (he : x.e = y.e)
    (hf : ∀ α w, y.chartPoint α (DFunLike.coe
      (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) f.hom w) = x.chartPoint α w) :
    homToElements (homMk f hp he hf) = f :=
  Functor.Elements.Hom.ext (by simp [homToElements_hom, homMk, homToChartElements_def])

/-- **Arrows of thickened maps from isomorphisms of curves.** An isomorphism `e` of the marked
curves of two thickened maps with the same parameter and the same vectors, such that
`y.u ∘ e = x.u` and `e` intertwines the isomorphisms to the charts, is an arrow `x ⟶ y`. -/
def homMkOfAuxiliaryIso (hp : x.p = y.p) (he : x.e = y.e)
    (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) (hu : y.u ∘ e = x.u)
    (hf : ∀ α w, y.chartPoint α (e w) = x.chartPoint α w) : x ⟶ y :=
  homMk (AuxiliaryMarkedCurve.mapHomMk (p := x.toElements) (q := y.toElements) e hu) hp he
    (by simpa only [AuxiliaryMarkedCurve.mapHomMk_hom] using hf)

/-- The isomorphism of curves underlying `homMkOfAuxiliaryIso hp he e hu hf` is `e`. -/
@[simp]
theorem homToElements_homMkOfAuxiliaryIso_hom (hp : x.p = y.p) (he : x.e = y.e)
    (e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) (hu : y.u ∘ e = x.u)
    (hf : ∀ α w, y.chartPoint α (e w) = x.chartPoint α w) :
    (homToElements (homMkOfAuxiliaryIso hp he e hu hf)).hom = e := by
  rw [homMkOfAuxiliaryIso, homToElements_homMk]
  exact AuxiliaryMarkedCurve.mapHomMk_hom (p := x.toElements) (q := y.toElements) e hu

/-- Two thickened maps are isomorphic exactly when they have the same parameter and the same
vectors, and an arrow of the map groupoid between them intertwines the isomorphisms to the
charts. -/
theorem isIsomorphic_iff : IsIsomorphic x y ↔ x.p = y.p ∧ x.e = y.e ∧
    ∃ f : x.toElements ⟶ y.toElements, ∀ α w, y.chartPoint α (DFunLike.coe
      (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) f.hom w) = x.chartPoint α w :=
  ⟨fun ⟨e⟩ ↦ ⟨p_eq_of_hom e.hom, e_eq_of_hom e.hom, homToElements e.hom,
      chartPoint_map_hom_apply e.hom⟩,
    fun ⟨hp, he, f, hf⟩ ↦ ⟨(Groupoid.isoEquivHom _ _).symm (homMk f hp he hf)⟩⟩

/-! ### The image in the charts -/

/-- The image of the normalization of a thickened map under the map and the points in the charts
of the data, a compact subset of `M × ((α : A) → α.val.chart.X)`: the normalization is compact,
having finitely many compact components. -/
def chartImage (x : ThickenedMap Jfam β A) :
    TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X)) :=
  ⟨Set.range fun w ↦ (x.u w, fun α ↦ x.chartPoint α w),
    isCompact_range (x.continuous_u.prodMk (continuous_pi x.continuous_chartPoint))⟩

@[simp]
theorem coe_chartImage (x : ThickenedMap Jfam β A) :
    (x.chartImage : Set (M × ((α : A) → α.val.chart.X))) =
      Set.range fun w ↦ (x.u w, fun α ↦ x.chartPoint α w) :=
  (rfl)

@[simp]
theorem mem_chartImage_iff (x : ThickenedMap Jfam β A) {q : M × ((α : A) → α.val.chart.X)} :
    q ∈ x.chartImage ↔ ∃ w, (x.u w, fun α ↦ x.chartPoint α w) = q :=
  Set.mem_range

@[simp high]
theorem mk_mem_chartImage (x : ThickenedMap Jfam β A) (w : Σ i, x.curve.X i) :
    (x.u w, fun α ↦ x.chartPoint α w) ∈ x.chartImage :=
  x.mem_chartImage_iff.mpr ⟨w, rfl⟩

/-- Isomorphic thickened maps have the same image in the charts. -/
theorem chartImage_eq_of_hom (f : x ⟶ y) : x.chartImage = y.chartImage := by
  let e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking := (homToElements f).hom
  refine TopologicalSpace.Compacts.ext ?_
  rw [coe_chartImage, coe_chartImage, ← (EquivLike.surjective e).range_comp]
  congr 1
  funext w
  simp only [Function.comp_apply, e, SmoothNodalMap.u_map_hom_apply, chartPoint_map_hom_apply]

/-- **A thickened map is determined by its image in the charts.** If `A` is not empty, two
thickened maps with the same parameter and the same vectors are isomorphic as soon as the image
in the charts of the first lies in that of the second. For a datum `α` of `A`, the images fix
the point `b α` of the base, and the isomorphism of curves is `φ α` of the first followed by the
inverse of `φ α` of the second. -/
theorem isIsomorphic_of_chartImage_le (hA : A.Nonempty) (hp : x.p = y.p) (he : x.e = y.e)
    (h : x.chartImage ≤ y.chartImage) : IsIsomorphic x y := by
  obtain ⟨a, ha⟩ := hA
  let α : A := ⟨a, ha⟩
  have hw (w : Σ i, x.curve.X i) :
      ∃ w', y.u w' = x.u w ∧ ∀ γ, y.chartPoint γ w' = x.chartPoint γ w := by
    obtain ⟨w', hw'⟩ := y.mem_chartImage_iff.mp (h (x.mk_mem_chartImage w))
    exact ⟨w', congrArg Prod.fst hw', fun γ ↦ congrFun (congrArg Prod.snd hw') γ⟩
  have hb : x.b α = y.b α := by
    obtain ⟨q⟩ := (inferInstance : Nonempty (GluedCurve x.curve.data))
    obtain ⟨w, -⟩ := Quotient.exists_rep q
    obtain ⟨w', -, hw'⟩ := hw w
    rw [← x.proj_chartPoint α w, ← hw' α, proj_chartPoint]
  -- Compose `φ α` of `x` with the inverse of `φ α` of `y`, over a common point of the base.
  have key : ∀ {b b' : α.val.chart.B}, b = b' →
      ∀ (φ : AuxiliaryIso 𝓘(ℂ) ∞ (x.marking α) (α.val.chart.fibre b).marking)
        (φ' : AuxiliaryIso 𝓘(ℂ) ∞ (y.marking α) (α.val.chart.fibre b').marking),
      ∃ ψ : AuxiliaryIso 𝓘(ℂ) ∞ (x.marking α) (y.marking α), ∀ w,
        (α.val.chart.fibreHomeomorph b' (Quotient.mk _ (φ' (ψ w))) : α.val.chart.X) =
          α.val.chart.fibreHomeomorph b (Quotient.mk _ (φ w)) := by
    rintro b _ rfl φ φ'
    exact ⟨φ.trans φ'.symm, fun w ↦ by simp⟩
  obtain ⟨ψ, hψ⟩ := key hb (x.φ α) (y.φ α)
  -- Forget the extra marks of `α`: `ψ` respects the ordered marks of the curves.
  let ψ₀ : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking :=
    ψ.forgetAuxiliary (x.marking_point_inl α) (y.marking_point_inl α)
  have hglued (w : Σ i, x.curve.X i) :
      ∃ w', y.u w' = x.u w ∧ (∀ γ, y.chartPoint γ w' = x.chartPoint γ w) ∧
        (Quotient.mk _ (ψ₀ w) : GluedCurve y.curve.data) = Quotient.mk _ w' := by
    obtain ⟨w', hu, hc⟩ := hw w
    refine ⟨w', hu, hc, (y.chartPoint_eq_chartPoint_iff α).mp ?_⟩
    rw [hc α, AuxiliaryIso.coe_forgetAuxiliary, chartPoint_def, chartPoint_def]
    exact hψ w
  refine ⟨(Groupoid.isoEquivHom _ _).symm (homMkOfAuxiliaryIso hp he ψ₀ (funext fun w ↦ ?_)
    fun γ w ↦ ?_)⟩
  · obtain ⟨w', hu, -, hq⟩ := hglued w
    rw [Function.comp_apply, ← GluedCurve.lift_mk y.curve.data y.u y.apply_fstPoint, hq,
      GluedCurve.lift_mk, hu]
  · obtain ⟨w', -, hc, hq⟩ := hglued w
    rw [(y.chartPoint_eq_chartPoint_iff γ).mpr hq, hc]

/-- If `A` is not empty, two thickened maps are isomorphic exactly when they have the same
parameter, the same vectors and the same image in the charts. -/
theorem isIsomorphic_iff_chartImage_eq (hA : A.Nonempty) :
    IsIsomorphic x y ↔ x.p = y.p ∧ x.e = y.e ∧ x.chartImage = y.chartImage :=
  ⟨fun ⟨f⟩ ↦ ⟨p_eq_of_hom f.hom, e_eq_of_hom f.hom, chartImage_eq_of_hom f.hom⟩,
    fun ⟨hp, he, h⟩ ↦ isIsomorphic_of_chartImage_le hA hp he h.le⟩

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
def thickened (Jfam : P → SmoothAlmostComplexStructure I M) (g n : ℕ) (β : secondHomology M)
    (A : Finset (Datum I M g n)) : Type 1 :=
  Quotient ((isIsomorphicSetoid.{1} (ThickenedMap Jfam β A)).comap
    (Subtype.val : {x : ThickenedMap Jfam β A // Finite (Aut x)} → _))

variable {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)} {x y : ThickenedMap Jfam β A}

/-- The isomorphism class of a thickened map with finite automorphism group. -/
def thickened.mk (x : ThickenedMap Jfam β A) (hx : Finite (Aut x)) : thickened Jfam g n β A :=
  Quotient.mk _ ⟨x, hx⟩

/-- A function on the thickened maps with finite automorphism group that takes the same value on
isomorphic ones, as a function on the thickened space. -/
def thickened.lift {α : Sort*} (f : (x : ThickenedMap Jfam β A) → Finite (Aut x) → α)
    (hf : ∀ x hx y hy, IsIsomorphic x y → f x hx = f y hy) : thickened Jfam g n β A → α :=
  Quotient.lift (fun x ↦ f x.val x.property) fun x y ↦ hf x.val x.property y.val y.property

@[simp]
theorem thickened.lift_mk {α : Sort*} (f : (x : ThickenedMap Jfam β A) → Finite (Aut x) → α)
    (hf : ∀ x hx y hy, IsIsomorphic x y → f x hx = f y hy) (x : ThickenedMap Jfam β A)
    (hx : Finite (Aut x)) : thickened.lift f hf (thickened.mk x hx) = f x hx :=
  (rfl)

/-- **Induction on the thickened space**: a property that holds for the class of every thickened
map with finite automorphism group holds for every point of the thickened space. -/
@[elab_as_elim, induction_eliminator]
theorem thickened.ind {motive : thickened Jfam g n β A → Prop}
    (h : ∀ x hx, motive (thickened.mk x hx)) (c : thickened Jfam g n β A) : motive c :=
  Quotient.ind (fun x ↦ h x.val x.property) c

theorem thickened.mk_surjective (c : thickened Jfam g n β A) :
    ∃ x hx, thickened.mk x hx = c :=
  c.ind fun x hx ↦ ⟨x, hx, rfl⟩

theorem thickened.mk_eq_mk_iff {hx : Finite (Aut x)} {hy : Finite (Aut y)} :
    thickened.mk x hx = thickened.mk y hy ↔ IsIsomorphic x y :=
  Quotient.eq (r := (isIsomorphicSetoid.{1} (ThickenedMap Jfam β A)).comap Subtype.val)

/-- Isomorphic thickened maps have the same class. -/
theorem thickened.mk_eq_mk_of_iso (e : x ≅ y) {hx : Finite (Aut x)} {hy : Finite (Aut y)} :
    thickened.mk x hx = thickened.mk y hy :=
  thickened.mk_eq_mk_iff.mpr ⟨e⟩

variable (A) in
/-- **The Kuranishi map** of a datum `α` of `A` on the thickened space: the class of a thickened
map goes to its vector `e α` of the obstruction space of `α`. -/
def kuranishi (α : A) : thickened Jfam g n β A → α.val.E :=
  thickened.lift (fun x _ ↦ x.e α) fun _ _ _ _ ⟨f⟩ ↦
    congrFun (ThickenedMap.e_eq_of_hom f.hom) α

@[simp]
theorem kuranishi_mk (α : A) (x : ThickenedMap Jfam β A) (hx : Finite (Aut x)) :
    kuranishi A α (thickened.mk x hx) = x.e α :=
  thickened.lift_mk _ _ x hx

/-- **The graph map** of the thickened space: the class of a thickened map goes to its parameter,
the compact image of its normalization in `M` times the total spaces of the charts of the data
under the map and the isomorphisms to the fibres (`ThickenedMap.chartImage`), and its vectors.
It is injective when `A` is not empty (`graph_injective`). -/
def graph (Jfam : P → SmoothAlmostComplexStructure I M) (β : secondHomology M)
    (A : Finset (Datum I M g n)) :
    thickened Jfam g n β A →
      P × TopologicalSpace.Compacts (M × ((α : A) → α.val.chart.X)) × ((α : A) → α.val.E) :=
  thickened.lift (fun x _ ↦ (x.p, x.chartImage, x.e)) fun _ _ _ _ ⟨f⟩ ↦ by
    rw [ThickenedMap.p_eq_of_hom f.hom, ThickenedMap.chartImage_eq_of_hom f.hom,
      ThickenedMap.e_eq_of_hom f.hom]

@[simp]
theorem graph_mk (x : ThickenedMap Jfam β A) (hx : Finite (Aut x)) :
    graph Jfam β A (thickened.mk x hx) = (x.p, x.chartImage, x.e) :=
  thickened.lift_mk _ _ x hx

/-- **The graph map is injective** when `A` is not empty: a point of the thickened space is
determined by its parameter, its image in the charts and its vectors. -/
theorem graph_injective (hA : A ≠ ∅) : Function.Injective (graph Jfam β A) := by
  intro c c' h
  induction c with | h x hx => ?_
  induction c' with | h y hy => ?_
  rw [graph_mk, graph_mk, Prod.mk.injEq, Prod.mk.injEq] at h
  exact thickened.mk_eq_mk_iff.mpr (ThickenedMap.isIsomorphic_of_chartImage_le
    (Finset.nonempty_of_ne_empty hA) h.1 h.2.2 h.2.1.le)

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
markings. The action laws hold up to the arrows
`ThickenedMap.oneSmulHom` and `ThickenedMap.mulSmulHom`, since `fibreIso` need not be
multiplicative. -/
instance : SMul ((α : A) → α.val.Γ) (ThickenedMap Jfam β A) where
  smul γ x :=
    { x with
      e := fun α ↦ α.val.ρ (γ α) (x.e α)
      b := fun α ↦ γ α • x.b α
      φ := fun α ↦ (x.φ α).trans (α.val.chart.fibreIso (γ α) (x.b α))
      delbar_add_sum_eq_zero := fun z ↦ by
        simpa only [Datum.pullback_trans_fibreIso] using x.delbar_add_sum_eq_zero z }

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

@[simp]
theorem smul_marking : (γ • x).marking = x.marking :=
  (rfl)

@[simp]
theorem smul_b (α : A) : (γ • x).b α = γ α • x.b α :=
  (rfl)

@[simp]
theorem smul_φ (α : A) :
    (γ • x).φ α = (x.φ α).trans (α.val.chart.fibreIso (γ α) (x.b α)) :=
  (rfl)

/-- The point that `γ • x` assigns to `z` in the chart of `α` is the image under `γ α` of the
point that `x` assigns to it. -/
@[simp]
theorem chartPoint_smul (α : A) (z : Σ i, x.curve.X i) :
    (γ • x).chartPoint α z = γ α • x.chartPoint α z := by
  -- Generalize the point of the base and the isomorphism, which the dependent types fix.
  have key : ∀ q : Σ b', AuxiliaryIso 𝓘(ℂ) ∞ (x.marking α) (α.val.chart.fibre b').marking,
      q = ⟨γ α • x.b α, (x.φ α).trans (α.val.chart.fibreIso (γ α) (x.b α))⟩ →
      (α.val.chart.fibreHomeomorph q.1 (Quotient.mk _ (q.2 z)) : α.val.chart.X) =
        γ α • x.chartPoint α z := by
    rintro _ rfl
    rw [chartPoint_def, α.val.chart.smul_fibreHomeomorph, Iso.gluedCurveHomeomorph_mk,
      AuxiliaryIso.trans_apply, AuxiliaryIso.coe_toIso]
  rw [chartPoint_def]
  exact key ⟨(γ • x).b α, (γ • x).φ α⟩ (Sigma.ext (smul_b γ x α) (heq_of_eq (smul_φ γ x α)))

/-- The image in the charts of `γ • x` is the image of that of `x` under the action of `γ α` on
the total space of the chart of each datum `α`. -/
theorem chartImage_smul :
    (γ • x).chartImage = x.chartImage.map (chartSMulHomeomorph γ)
      (chartSMulHomeomorph γ).continuous := by
  refine TopologicalSpace.Compacts.ext ?_
  rw [TopologicalSpace.Compacts.coe_map, coe_chartImage, coe_chartImage, ← Set.range_comp]
  exact congrArg Set.range (funext fun w ↦ by simp)

end Fields

variable {x y z : ThickenedMap Jfam β A}

/-- **The action is compatible with arrows**: an arrow `f : x ⟶ y` of thickened maps gives an
arrow `γ • x ⟶ γ • y` with the same isomorphism of curves. -/
def smulHom (γ : (α : A) → α.val.Γ) (f : x ⟶ y) : γ • x ⟶ γ • y :=
  homMkOfAuxiliaryIso ((smul_p γ x).trans ((p_eq_of_hom f).trans (smul_p γ y).symm))
    (funext fun α ↦ by simp [e_eq_of_hom f])
    (homToElements f).hom (funext fun w ↦ SmoothNodalMap.u_map_hom_apply (homToElements f) w)
    fun α w ↦ by rw [chartPoint_smul, chartPoint_smul, chartPoint_map_hom_apply]

@[simp]
theorem homToElements_smulHom_hom (γ : (α : A) → α.val.Γ) (f : x ⟶ y) :
    (homToElements (smulHom γ f)).hom = (homToElements f).hom :=
  homToElements_homMkOfAuxiliaryIso_hom _ _ _ _ _

@[simp]
theorem smulHom_id (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) :
    smulHom γ (𝟙 x) = 𝟙 (γ • x) :=
  hom_ext (Functor.Elements.Hom.ext (by
    rw [homToElements_smulHom_hom, homToElements_id, homToElements_id]
    -- The identity of `x.curve` is that of `(γ • x).curve` (`smul_curve`); the curve occurs in
    -- the type of the identity, so `smul_curve` cannot rewrite it.
    rfl))

@[simp]
theorem smulHom_comp (γ : (α : A) → α.val.Γ) (f : x ⟶ y) (f' : y ⟶ z) :
    smulHom γ (f ≫ f') = smulHom γ f ≫ smulHom γ f' :=
  hom_ext (Functor.Elements.Hom.ext (by simp))

/-- The arrow `1 • x ⟶ x`, with the identity of the curve. -/
def oneSmulHom (x : ThickenedMap Jfam β A) : (1 : (α : A) → α.val.Γ) • x ⟶ x :=
  homMkOfAuxiliaryIso (smul_p 1 x) (funext fun α ↦ by simp) (AuxiliaryIso.refl _ _ _)
    (funext fun _ ↦ by simp) fun α w ↦ by simp [chartPoint_smul]

@[simp]
theorem homToElements_oneSmulHom_hom (x : ThickenedMap Jfam β A) :
    (homToElements (oneSmulHom x)).hom = AuxiliaryIso.refl 𝓘(ℂ) ∞ x.curve.marking :=
  homToElements_homMkOfAuxiliaryIso_hom _ _ _ _ _

/-- The arrow `(γ * δ) • x ⟶ γ • δ • x`, with the identity of the curve. -/
def mulSmulHom (γ δ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) : (γ * δ) • x ⟶ γ • δ • x :=
  homMkOfAuxiliaryIso (smul_p _ x) (funext fun α ↦ by simp)
    (AuxiliaryIso.refl _ _ _) (funext fun _ ↦ by simp) fun α w ↦ by
      simp [chartPoint_smul, mul_smul]

@[simp]
theorem homToElements_mulSmulHom_hom (γ δ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) :
    (homToElements (mulSmulHom γ δ x)).hom = AuxiliaryIso.refl 𝓘(ℂ) ∞ x.curve.marking :=
  homToElements_homMkOfAuxiliaryIso_hom _ _ _ _ _

/-- The action of `γ` as a functor on the groupoid of thickened maps: it sends `x` to `γ • x` and
an arrow `f` to `ThickenedMap.smulHom γ f`. -/
@[expose, simps]
def smulFunctor (γ : (α : A) → α.val.Γ) : ThickenedMap Jfam β A ⥤ ThickenedMap Jfam β A where
  obj x := γ • x
  map := smulHom γ
  map_id := smulHom_id γ
  map_comp := smulHom_comp γ

/-- `ThickenedMap.smulHom` keeps the isomorphism of curves, so the functor
`ThickenedMap.smulFunctor γ` is faithful. -/
instance (γ : (α : A) → α.val.Γ) : (smulFunctor (Jfam := Jfam) (β := β) γ).Faithful where
  map_injective {_ _} f f' h := hom_ext (Functor.Elements.Hom.ext (by
    rw [← homToElements_smulHom_hom γ f, ← homToElements_smulHom_hom γ f']
    exact congrArg (fun g ↦ (homToElements g).hom) h))

/-- The isomorphism `γ⁻¹ • γ • x ≅ x`, from the arrows `ThickenedMap.mulSmulHom` and
`ThickenedMap.oneSmulHom`. -/
def invSmulSmulIso (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) : γ⁻¹ • γ • x ≅ x :=
  (Groupoid.isoEquivHom _ _).symm
    (Groupoid.inv (mulSmulHom γ⁻¹ γ x) ≫ eqToHom (by rw [inv_mul_cancel]) ≫ oneSmulHom x)

/-- **The action keeps the finiteness of the automorphism group**: `γ • x` has finite
automorphism group exactly when `x` has. -/
theorem finite_aut_smul_iff (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A) :
    Finite (Aut (γ • x)) ↔ Finite (Aut x) := by
  -- The faithful functor `smulFunctor δ` embeds the automorphism group of `y` into that of
  -- `δ • y`.
  have h : ∀ (δ : (α : A) → α.val.Γ) (y : ThickenedMap Jfam β A),
      Finite (Aut (δ • y)) → Finite (Aut y) := fun δ y hy ↦
    have : Finite (Aut ((smulFunctor δ).obj y)) := by rwa [smulFunctor_obj]
    Finite.of_injective ((smulFunctor δ).mapAut y) fun a b hab ↦
      Aut.ext ((smulFunctor δ).mapIso_injective congr(($hab).asIso))
  exact ⟨h γ x, fun hx ↦ h γ⁻¹ _ ((CategoryTheory.Iso.finite_aut_iff (invSmulSmulIso γ x)).mpr hx)⟩

end ThickenedMap

/-- **The action of the groups of the data on the thickened space**: a family `γ` of elements of
the groups of the data of `A` sends the class of a thickened map `x` to the class of `γ • x`
(`thickened.smul_mk`). It is well defined since the action carries arrows to arrows
(`ThickenedMap.smulFunctor`) and keeps the finiteness of the automorphism group
(`ThickenedMap.finite_aut_smul_iff`); its laws hold on classes, through the arrows
`ThickenedMap.oneSmulHom` and `ThickenedMap.mulSmulHom`. -/
instance : MulAction ((α : A) → α.val.Γ) (thickened Jfam g n β A) where
  smul γ := thickened.lift
    (fun x hx ↦ thickened.mk (γ • x) ((ThickenedMap.finite_aut_smul_iff γ x).mpr hx))
    fun _ _ _ _ ⟨e⟩ ↦ thickened.mk_eq_mk_of_iso ((ThickenedMap.smulFunctor γ).mapIso e)
  one_smul c := by
    induction c with | h x hx => ?_
    exact thickened.mk_eq_mk_of_iso ((Groupoid.isoEquivHom _ _).symm (ThickenedMap.oneSmulHom x))
  mul_smul γ δ c := by
    induction c with | h x hx => ?_
    exact thickened.mk_eq_mk_of_iso
      ((Groupoid.isoEquivHom _ _).symm (ThickenedMap.mulSmulHom γ δ x))

@[simp]
theorem thickened.smul_mk (γ : (α : A) → α.val.Γ) (x : ThickenedMap Jfam β A)
    (hx : Finite (Aut x)) :
    γ • thickened.mk x hx =
      thickened.mk (γ • x) ((ThickenedMap.finite_aut_smul_iff γ x).mpr hx) :=
  thickened.lift_mk _ _ x hx

/-- **The Kuranishi map is equivariant**: the Kuranishi map of a datum `α` of `A` intertwines the
action of a family `γ` on the thickened space with the representation of `γ α` on the obstruction
space of `α`. This is the form of the field `TauCeti.ImplicitAtlas.Core.kuranishi_act`. -/
@[simp]
theorem kuranishi_act (α : A) (γ : (α : A) → α.val.Γ) (c : thickened Jfam g n β A) :
    kuranishi A α (γ • c) = α.val.ρ (γ α) (kuranishi A α c) := by
  induction c with | h x hx => ?_
  rw [thickened.smul_mk, kuranishi_mk, kuranishi_mk, ThickenedMap.smul_e]

/-- The graph map of `γ • c`: the same parameter, the image in the charts moved by the action of
`γ α` on the total space of the chart of each datum `α`, and the vectors moved by the
representations. -/
theorem graph_smul (γ : (α : A) → α.val.Γ) (c : thickened Jfam g n β A) :
    graph Jfam β A (γ • c) =
      ((graph Jfam β A c).1, (graph Jfam β A c).2.1.map (chartSMulHomeomorph γ)
        (chartSMulHomeomorph γ).continuous,
        fun α ↦ α.val.ρ (γ α) ((graph Jfam β A c).2.2 α)) := by
  induction c with | h x hx => ?_
  rw [thickened.smul_mk, graph_mk, graph_mk, ThickenedMap.smul_p, ThickenedMap.chartImage_smul]
  exact congrArg _ (congrArg _ (funext (ThickenedMap.smul_e γ x)))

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

/-- Two thickened maps for no data are isomorphic exactly when they have the same parameter and
isomorphic underlying maps in the map groupoid, as for stable maps
(`SymplecticGeometry.StableMap.isIsomorphic_iff`). -/
theorem isIsomorphic_iff_of_empty :
    IsIsomorphic x y ↔ x.p = y.p ∧ IsIsomorphic x.toElements y.toElements := by
  rw [isIsomorphic_iff]
  exact ⟨fun ⟨hp, _, f, _⟩ ↦ ⟨hp, ⟨(Groupoid.isoEquivHom _ _).symm f⟩⟩,
    fun ⟨hp, ⟨f⟩⟩ ↦ ⟨hp, Subsingleton.elim _ _, f.hom, fun α ↦ isEmptyElim α⟩⟩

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

/-- **The thickened map for no data of a stable map**: its map and parameter, with no vectors,
markings or isomorphisms to charts. The thickened equation for no data is the pseudoholomorphy
of the map. -/
def toThickenedMap (x : StableMap Jfam g n β) :
    ThickenedMap Jfam β (∅ : Finset (Datum I M g n)) where
  toSmoothNodalMap := x.toSmoothNodalMap
  p := x.p
  e α := isEmptyElim α
  isTransverse α := isEmptyElim α
  marking α := isEmptyElim α
  marking_point_inl α := isEmptyElim α
  range_marking_point_inr α := isEmptyElim α
  b α := isEmptyElim α
  φ α := isEmptyElim α
  delbar_add_sum_eq_zero z := by
    rw [Finset.univ_eq_empty, Finset.sum_empty, add_zero, x.isPrestableMap.delbar_eq_zero z,
      ContinuousLinearMap.toLinearMap_zero]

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
  cases x
  simp only [toThickenedMap, ThickenedMap.toStableMap]
  congr
  all_goals first
    | funext α; exact isEmptyElim α
    | exact Function.hfunext rfl fun α ↦ isEmptyElim α

/-- **The thickened space of no data is the moduli set of stable maps**: a thickened map for the
empty set of data with finite automorphism group and a stable map are the same map with the same
parameter, and they are isomorphic as thickened maps exactly when they are as stable maps.
The class of a thickened map goes to the class of its stable map (`thickenedEmptyEquiv_mk`), and
the class of a stable map to the class of its thickened map (`thickenedEmptyEquiv_symm_mk`). -/
def thickenedEmptyEquiv (Jfam : P → SmoothAlmostComplexStructure I M) (g n : ℕ)
    (β : secondHomology M) : thickened Jfam g n β ∅ ≃ moduli Jfam g n β where
  toFun := thickened.lift (fun x hx ↦ moduli.mk (x.toStableMap hx)) fun x _ y _ h ↦ by
    rw [moduli.mk_eq_mk_iff, StableMap.isIsomorphic_iff]
    exact ThickenedMap.isIsomorphic_iff_of_empty.mp h
  invFun := moduli.lift (fun x ↦ thickened.mk x.toThickenedMap x.finite_aut_toThickenedMap)
    fun x y h ↦ by
      rw [thickened.mk_eq_mk_iff, ThickenedMap.isIsomorphic_iff_of_empty]
      exact StableMap.isIsomorphic_iff.mp h
  left_inv c := by
    induction c with | h x hx => simp [ThickenedMap.toStableMap_toThickenedMap]
  right_inv c := by
    induction c with | h x => simp [toThickenedMap_toStableMap]

@[simp]
theorem thickenedEmptyEquiv_mk (x : ThickenedMap Jfam β (∅ : Finset (Datum I M g n)))
    (hx : Finite (Aut x)) :
    thickenedEmptyEquiv Jfam g n β (thickened.mk x hx) = moduli.mk (x.toStableMap hx) := by
  rw [thickenedEmptyEquiv, Equiv.coe_fn_mk, thickened.lift_mk]

@[simp]
theorem thickenedEmptyEquiv_symm_mk (x : StableMap Jfam g n β) :
    (thickenedEmptyEquiv Jfam g n β).symm (moduli.mk x) =
      thickened.mk x.toThickenedMap x.finite_aut_toThickenedMap := by
  rw [thickenedEmptyEquiv, Equiv.coe_fn_symm_mk, moduli.lift_mk]

end ThickenedMap

end StableMap

end SymplecticGeometry

end
