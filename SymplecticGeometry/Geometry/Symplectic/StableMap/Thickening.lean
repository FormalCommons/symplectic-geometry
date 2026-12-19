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
([Pardon2016], Definition 9.2.3): a parameter `p`, a map `u` from a marked nodal curve, and for
each datum `α` a vector `e α`, a marking by the points where `u` meets the divisor of `α`, and an
isomorphism `φ α` to a fibre of its chart, such that `u` solves the thickened equation. The
perturbation of `e α` is pulled back along `φ α`
(`SymplecticGeometry.StableMap.Datum.pullback`) through the vertical differential of the lift of
the normalization of a fibre to the smooth locus (`SymplecticGeometry.CurveChart.verticalDeriv`).
The isomorphisms of thickened maps are the arrows of the map groupoid between thickened maps with
the same parameter and vectors that intertwine the `φ α`. As for
`SymplecticGeometry.StableMap`, the groupoid is induced from the product of a discrete groupoid
with the map groupoid, here with target `M` times the total spaces of the charts
(`SymplecticGeometry.StableMap.ThickenedMap.toChartElements`); its API is `homMk`,
`homMkOfAuxiliaryIso`, `hom_ext`, `toElementsFunctor` and `isIsomorphic_iff`.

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
map can be holomorphic for every structure of the family. The topology of the thickened spaces is
not defined here.

The perturbations take values in all real linear maps from the tangent spaces of the fibres to
`TM`, not only in the antilinear ones. So a datum does not depend on an almost complex structure
of `M`, and the same data serve every structure of a family; the thickened equation projects the
perturbation onto its antilinear part for the structure at hand.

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

/-- The pullback of the zero vector of the obstruction space is zero. -/
@[simp]
theorem pullback_zero (α : Datum I M g n) {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : α.pullback 0 φ u z = 0 := by
  ext v
  simp [pullback_apply]

/-- The pullback is additive in the vector of the obstruction space. -/
theorem pullback_add (α : Datum I M g n) (e e' : α.E) {m : Marking d (Fin n ⊕ Fin α.r)}
    {b : α.chart.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : α.pullback (e + e') φ u z = α.pullback e φ u z + α.pullback e' φ u z := by
  ext v
  simp [pullback_apply]

/-- The pullback is homogeneous in the vector of the obstruction space. -/
theorem pullback_smul (α : Datum I M g n) (t : ℝ) (e : α.E) {m : Marking d (Fin n ⊕ Fin α.r)}
    {b : α.chart.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : α.pullback (t • e) φ u z = t • α.pullback e φ u z := by
  ext v
  simp [pullback_apply]

/-- The pullback vanishes at the points that `φ` sends to flag points of the fibre. -/
theorem pullback_eq_zero_of_mem (α : Datum I M g n) (e : α.E) {m : Marking d (Fin n ⊕ Fin α.r)}
    {b : α.chart.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    {z : Σ i, X i} (hz : φ z ∈ flagPointSet (α.chart.fibre b).data) : α.pullback e φ u z = 0 := by
  ext v
  simp [pullback_apply, α.chart.verticalDeriv_of_mem b hz]

end Datum

variable {P : Type}

/-- **A thickened map** for a finite set `A` of thickening data ([Pardon2016], Definition 9.2.3),
for a family `Jfam` of almost complex structures on `M` over `P`, in the class `β`:

* a parameter `p`, and a nodal curve with `n` ordered marks and no auxiliary marks, presented by
  finitely many Hausdorff compact connected Riemann surfaces glued into a connected curve of
  arithmetic genus `g`;
* a map `u` from its normalization to `M`, smooth on each component, taking the same value at the
  two points of each flag pair, of class `β`;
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
    (A : Finset (Datum I M g n)) where
  /-- The parameter of the thickened map. -/
  p : P
  /-- The marked nodal curve. -/
  curve : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) Empty
  /-- The map, on the normalization of the curve. -/
  u : (Σ i, curve.X i) → M
  [fintypeIndex : Fintype curve.ι]
  [decidableEqIndex : DecidableEq curve.ι]
  [fintypeFlag : Fintype curve.Flag]
  [decidableEqFlag : DecidableEq curve.Flag]
  [t2Space (i : curve.ι) : T2Space (curve.X i)]
  [isManifold (i : curve.ι) : IsManifold 𝓘(ℂ) ∞ (curve.X i)]
  [compactSpace (i : curve.ι) : CompactSpace (curve.X i)]
  [connectedSpace (i : curve.ι) : ConnectedSpace (curve.X i)]
  [connectedSpace_gluedCurve : ConnectedSpace (GluedCurve curve.data)]
  /-- The map is smooth on every component. -/
  contMDiff (i : curve.ι) : ContMDiff 𝓘(ℝ, ℂ) I ∞ fun z : curve.X i ↦ u ⟨i, z⟩
  /-- The map takes the same value at the two points of every flag pair. -/
  apply_fstPoint (f : curve.Flag) : u (fstPoint curve.data f) = u (sndPoint curve.data f)
  /-- The curve has arithmetic genus `g`. -/
  genus_eq : (dualGraph (fun i ↦ surfaceGenus (curve.X i)) curve.marking).arithmeticGenus = g
  /-- The class of the map is `β`. -/
  class_eq : normalizationClass ⟨u, continuous_sigma fun i ↦ (contMDiff i).continuous⟩ = β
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

attribute [instance] fintypeIndex decidableEqIndex fintypeFlag decidableEqFlag t2Space isManifold
  compactSpace connectedSpace connectedSpace_gluedCurve

variable {Jfam : P → SmoothAlmostComplexStructure I M} {β : secondHomology M}
  {A : Finset (Datum I M g n)}

/-- The curve of a thickened map is a prestable domain of genus `g`. -/
theorem isPrestableDomain (x : ThickenedMap Jfam β A) : IsPrestableDomain g x.curve :=
  .mk x.genus_eq

/-- The map of a thickened map is continuous on the normalization. -/
theorem continuous_u (x : ThickenedMap Jfam β A) : Continuous x.u :=
  continuous_sigma fun i ↦ (x.contMDiff i).continuous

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

-- Exposed and reducible as `StableMap.toElements`, so that `x.toElements.obj` is `x.curve`.
/-- The underlying map out of a marked nodal curve, as an object of Tau Ceti's map groupoid. -/
@[expose, reducible] def toElements (x : ThickenedMap Jfam β A) :
    (AuxiliaryMarkedCurve.mapFunctor.{0, 0, 0, 0} 𝓘(ℂ) ∞ (Fin n) Empty M).Elements :=
  Functor.elementsMk _ x.curve x.u

@[simp]
theorem toElements_obj (x : ThickenedMap Jfam β A) : x.toElements.obj = x.curve :=
  (rfl)

@[simp]
theorem toElements_val (x : ThickenedMap Jfam β A) : x.toElements.val = x.u :=
  (rfl)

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
  (α.val.chart.family.mem_fibre_iff).mp (α.val.chart.fibreHomeomorph (x.b α) _).property

/-- The point that a thickened map assigns in the chart of a datum depends continuously on the
point of the normalization. -/
theorem continuous_chartPoint (x : ThickenedMap Jfam β A) (α : A) :
    Continuous (x.chartPoint α) := by
  have hφ : Continuous (x.φ α) := by
    simpa only [AuxiliaryIso.coe_toIso, Iso.coe_toDiffeomorph] using
      (x.φ α).toIso.toDiffeomorph.continuous
  exact continuous_subtypeVal.comp
    ((α.val.chart.fibreHomeomorph (x.b α)).continuous.comp (continuous_quot_mk.comp hφ))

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

-- Exposed and reducible as `toElements`, so that `x.toChartElements.obj` is `x.curve`.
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

/-- **An arrow of thickened maps intertwines the maps**: `y.u (e w) = x.u w` for the underlying
isomorphism `e` of curves. -/
@[simp]
theorem u_map_hom_apply (f : x ⟶ y) (w : Σ i, x.curve.X i) :
    y.u (DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
      (homToElements f).hom w) = x.u w :=
  AuxiliaryMarkedCurve.val_hom_apply (homToElements f) w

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
          exact ⟨by simpa only [toElements_val] using AuxiliaryMarkedCurve.val_hom_apply f w,
            funext (hf · w)⟩))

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

/-- Isomorphic thickened maps have the same image in the charts. -/
theorem chartImage_eq_of_hom (f : x ⟶ y) : x.chartImage = y.chartImage := by
  let e : AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking := (homToElements f).hom
  refine TopologicalSpace.Compacts.ext ?_
  rw [coe_chartImage, coe_chartImage, ← (EquivLike.surjective e).range_comp]
  congr 1
  funext w
  simp only [Function.comp_apply, e, u_map_hom_apply, chartPoint_map_hom_apply]

/-- **A thickened map is determined by its image in the charts.** If `A` has a datum `α`, two
thickened maps with the same parameter and the same vectors are isomorphic as soon as the image
in the charts of the first lies in that of the second. The images fix the point `b α` of the
base, and the isomorphism of curves is `φ α` of the first followed by the inverse of `φ α` of
the second. -/
theorem isIsomorphic_of_chartImage_le (α : A) (hp : x.p = y.p) (he : x.e = y.e)
    (h : x.chartImage ≤ y.chartImage) : IsIsomorphic x y := by
  have hw (w : Σ i, x.curve.X i) :
      ∃ w', y.u w' = x.u w ∧ ∀ γ, y.chartPoint γ w' = x.chartPoint γ w := by
    have hmem := SetLike.coe_subset_coe.mpr h
      (show (x.u w, fun γ ↦ x.chartPoint γ w) ∈ (x.chartImage : Set _) by
        rw [coe_chartImage]
        exact Set.mem_range_self w)
    rw [coe_chartImage] at hmem
    obtain ⟨w', hw'⟩ := hmem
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
    { toIso := ψ.toIso
      perm := Equiv.refl _
      apply_inl' := fun i ↦ by
        rw [← x.marking_point_inl α i, ← y.marking_point_inl α i, AuxiliaryIso.coe_toIso,
          AuxiliaryIso.apply_inl]
      apply_inr' := fun j ↦ j.elim }
  have hψ₀ (w : Σ i, x.curve.X i) : ψ₀ w = ψ w := by
    rw [← AuxiliaryIso.coe_toIso ψ₀, ← AuxiliaryIso.coe_toIso ψ]
  have hglued (w : Σ i, x.curve.X i) :
      ∃ w', y.u w' = x.u w ∧ (∀ γ, y.chartPoint γ w' = x.chartPoint γ w) ∧
        (Quotient.mk _ (ψ₀ w) : GluedCurve y.curve.data) = Quotient.mk _ w' := by
    obtain ⟨w', hu, hc⟩ := hw w
    refine ⟨w', hu, hc, (y.chartPoint_eq_chartPoint_iff α).mp ?_⟩
    rw [hc α, hψ₀, chartPoint_def, chartPoint_def]
    exact hψ w
  refine ⟨(Groupoid.isoEquivHom _ _).symm (homMkOfAuxiliaryIso hp he ψ₀ (funext fun w ↦ ?_)
    fun γ w ↦ ?_)⟩
  · obtain ⟨w', hu, -, hq⟩ := hglued w
    rw [Function.comp_apply, ← GluedCurve.lift_mk y.curve.data y.u y.apply_fstPoint, hq,
      GluedCurve.lift_mk, hu]
  · obtain ⟨w', -, hc, hq⟩ := hglued w
    rw [(y.chartPoint_eq_chartPoint_iff γ).mpr hq, hc]

/-- If `A` has a datum `α`, two thickened maps are isomorphic exactly when they have the same
parameter, the same vectors and the same image in the charts. -/
theorem isIsomorphic_iff_chartImage_eq (α : A) :
    IsIsomorphic x y ↔ x.p = y.p ∧ x.e = y.e ∧ x.chartImage = y.chartImage :=
  ⟨fun ⟨f⟩ ↦ ⟨p_eq_of_hom f.hom, e_eq_of_hom f.hom, chartImage_eq_of_hom f.hom⟩,
    fun ⟨hp, he, h⟩ ↦ isIsomorphic_of_chartImage_le α hp he h.le⟩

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
  obtain ⟨α, hα⟩ := Finset.ne_empty_iff_nonempty.mp hA
  intro c c' h
  induction c with | h x hx => ?_
  induction c' with | h y hy => ?_
  rw [graph_mk, graph_mk, Prod.mk.injEq, Prod.mk.injEq] at h
  exact thickened.mk_eq_mk_iff.mpr
    (ThickenedMap.isIsomorphic_of_chartImage_le ⟨α, hα⟩ h.1 h.2.2 h.2.1.le)

end ThickenedMap

end StableMap

end SymplecticGeometry

end
