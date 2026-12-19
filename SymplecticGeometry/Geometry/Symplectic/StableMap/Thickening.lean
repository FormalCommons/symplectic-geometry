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
public import TauCeti.LinearAlgebra.Complex.LinearPart
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks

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
(`SymplecticGeometry.StableMap.Datum.pullback`) through the lift of the normalization of a fibre to
the smooth locus (`SymplecticGeometry.CurveChart.normalizationLift`), whose differential is
vertical (`SymplecticGeometry.CurveChart.mfderiv_normalizationLift_mem_verticalSpace`). The
isomorphisms of thickened maps (`SymplecticGeometry.StableMap.ThickenedMap.Hom`) are the arrows of
the map groupoid between thickened maps with the same parameter and vectors that intertwine the
`φ α`; they form a groupoid, with `homMk`, `hom_ext` and `isIsomorphic_iff`.

The perturbations take values in all real linear maps from the tangent spaces of the fibres to
`TM`, not only in the antilinear ones. So a datum does not depend on an almost complex structure
of `M`, and the same data serve every structure of a family; the thickened equation projects the
perturbation onto its antilinear part for the structure at hand.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.1 and 9.2.3.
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

section NormalizationLift

open TauCeti.NodalGluing

/-- **The lift of the normalization of a fibre to the smooth locus**: a map from the
normalization of `c.fibre b` to the smooth locus of the chart which, off the flag points, is the
quotient map onto the glued curve followed by `c.fibreHomeomorph b`, real differentiable, with a
complex linear differential (`CurveChart.exists_normalizationLift`). Its values at the flag
points are not specified. -/
def normalizationLift (b : c.B) : (Σ i, (c.fibre b).X i) → c.Y :=
  (c.exists_normalizationLift b).choose

/-- Off the flag points, `CurveChart.normalizationLift` has the properties that
`CurveChart.exists_normalizationLift` asks for. -/
theorem normalizationLift_spec (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    c.family.incl (c.normalizationLift b z) = c.fibreHomeomorph b (Quotient.mk _ z) ∧
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        (c.normalizationLift b) z ∧
      ∀ (v : ℂ) (hv : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
          (c.normalizationLift b) z v ∈ c.family.verticalSpace (c.normalizationLift b z)),
        (c.family.verticalStructure (c.normalizationLift b z) ⟨_, hv⟩ :
            TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.normalizationLift b z)) =
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.normalizationLift b) z
            (Complex.I * v) :=
  (c.exists_normalizationLift b).choose_spec z hz

/-- Off the flag points, the lift of the normalization lands in the fibre over `b`. -/
theorem proj_incl_normalizationLift (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    c.family.proj (c.family.incl (c.normalizationLift b z)) = b := by
  rw [(c.normalizationLift_spec b hz).1]
  exact (c.family.mem_fibre_iff).mp (c.fibreHomeomorph b _).property

/-- **The differential of the lift of the normalization is vertical** off the flag points: the
lift stays in one fibre near such a point, so its differential takes values in the tangent
spaces of the fibres. -/
theorem mfderiv_normalizationLift_mem_verticalSpace (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.normalizationLift b) z v ∈
      c.family.verticalSpace (c.normalizationLift b z) := by
  obtain ⟨_, _, _, _, _, -⟩ :=
    isPrestableDomain_iff.mp (c.isStableDomainCurve_fibre b).isPrestableDomain
  have hev : (c.family.proj ∘ c.family.incl) ∘ c.normalizationLift b =ᶠ[𝓝 z] fun _ ↦ b :=
    Filter.eventually_of_mem
      ((flagPointSet_finite (d := (c.fibre b).data)).isClosed.isOpen_compl.mem_nhds hz)
      fun _ hz' ↦ c.proj_incl_normalizationLift b hz'
  have hcomp := mfderiv_comp z
    (c.family.isSubmersion_proj_comp_incl.contMDiff.mdifferentiableAt (by simp))
    (c.normalizationLift_spec b hz).2.1
  rw [hev.mfderiv_eq, mfderiv_const] at hcomp
  rw [NodalCurveFamily.mem_verticalSpace_iff]
  exact (congrArg (fun L ↦ L v) hcomp).symm

/-- **The vertical differential of the lift of the normalization** at a point `z` of the
normalization of `c.fibre b`: off the flag points, the differential of
`CurveChart.normalizationLift`, with values in the vertical tangent space; zero at the flag
points. -/
def verticalDeriv (b : c.B) (z : Σ i, (c.fibre b).X i) :
    TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] c.family.verticalSpace (c.normalizationLift b z) :=
  haveI := Classical.dec
  if hz : z ∈ flagPointSet (c.fibre b).data then 0 else
    LinearMap.codRestrict _
      (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.normalizationLift b) z :
        TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] _)
      (c.mfderiv_normalizationLift_mem_verticalSpace b hz)

/-- Off the flag points, the vertical differential is the differential of the lift. -/
theorem coe_verticalDeriv_apply (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    (c.verticalDeriv b z v :
        TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.normalizationLift b z)) =
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (c.normalizationLift b) z v := by
  simp only [verticalDeriv, hz, ↓reduceDIte, LinearMap.codRestrict_apply,
    ContinuousLinearMap.coe_coe]

/-- At the flag points, the vertical differential is zero. -/
theorem verticalDeriv_of_mem (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∈ flagPointSet (c.fibre b).data) : c.verticalDeriv b z = 0 := by
  simp only [verticalDeriv, hz, ↓reduceDIte]

end NormalizationLift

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
  rw [pullback_apply, map_zero, ZeroMemClass.coe_zero, Pi.zero_apply, LinearMap.zero_apply,
    LinearMap.zero_apply]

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

/-! ### Isomorphisms of thickened maps -/

/-- **An isomorphism of thickened maps** `x ⟶ y`: an arrow of the map groupoid between their
underlying maps, between thickened maps with the same parameter and the same vectors `e`, which
intertwines the isomorphisms `φ α` to the charts on the glued curves: a point and its image have
the same point in the total space of the chart of each datum. It need not respect the order of the
extra marks of the markings. -/
@[ext]
structure Hom (x y : ThickenedMap Jfam β A) : Type where
  /-- The underlying arrow of the map groupoid. -/
  hom : x.toElements ⟶ y.toElements
  /-- The parameters agree. -/
  p_eq : x.p = y.p
  /-- The vectors of the obstruction spaces agree. -/
  e_eq : x.e = y.e
  /-- The arrow intertwines the isomorphisms to the charts. -/
  chartPoint_apply (α : A) (z : Σ i, x.curve.X i) :
    y.chartPoint α (DFunLike.coe (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking)
      hom.hom z) = x.chartPoint α z

/-- **The groupoid of thickened maps**, a subgroupoid of the product of the discrete groupoid on
`P` with the map groupoid. -/
instance : Groupoid (ThickenedMap Jfam β A) where
  Hom := Hom
  id x := ⟨𝟙 x.toElements, rfl, rfl, fun α z ↦ by
    rw [Functor.Elements.id_hom, AuxiliaryMarkedCurve.id_apply]⟩
  comp f f' := ⟨f.hom ≫ f'.hom, f.p_eq.trans f'.p_eq, f.e_eq.trans f'.e_eq, fun α w ↦ by
    rw [Functor.Elements.comp_hom, AuxiliaryMarkedCurve.comp_apply, f'.chartPoint_apply,
      f.chartPoint_apply]⟩
  inv {x y} f := ⟨Groupoid.inv f.hom, f.p_eq.symm, f.e_eq.symm, fun α w ↦ by
    have h := f.chartPoint_apply α (DFunLike.coe
      (F := AuxiliaryIso 𝓘(ℂ) ∞ y.curve.marking x.curve.marking) (Groupoid.inv f.hom).hom w)
    rwa [← AuxiliaryMarkedCurve.comp_apply, ← Functor.Elements.comp_hom, Groupoid.inv_comp,
      Functor.Elements.id_hom, AuxiliaryMarkedCurve.id_apply, eq_comm] at h⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f f' f'' := Hom.ext (Category.assoc f.hom f'.hom f''.hom)
  inv_comp f := Hom.ext (Groupoid.inv_comp f.hom)
  comp_inv f := Hom.ext (Groupoid.comp_inv f.hom)

variable {x y z : ThickenedMap Jfam β A}

/-- The underlying arrow of the map groupoid of an arrow of thickened maps. -/
def homToElements (f : x ⟶ y) : x.toElements ⟶ y.toElements :=
  Hom.hom f

@[simp]
theorem homToElements_id (x : ThickenedMap Jfam β A) :
    homToElements (𝟙 x) = 𝟙 x.toElements :=
  (rfl)

@[simp]
theorem homToElements_comp (f : x ⟶ y) (f' : y ⟶ z) :
    homToElements (f ≫ f') = homToElements f ≫ homToElements f' :=
  (rfl)

@[simp]
theorem homToElements_inv (f : x ⟶ y) : homToElements (inv f) = inv (homToElements f) := by
  rw [← Groupoid.inv_eq_inv, ← Groupoid.inv_eq_inv]
  -- The inverse in the groupoid of thickened maps is defined by that of the map groupoid.
  rfl

/-- Two arrows of thickened maps are equal when their arrows of the map groupoid are. -/
@[ext]
theorem hom_ext {f f' : x ⟶ y} (h : homToElements f = homToElements f') : f = f' :=
  Hom.ext h

/-- An arrow of thickened maps preserves the parameter. -/
theorem p_eq_of_hom (f : x ⟶ y) : x.p = y.p :=
  Hom.p_eq f

/-- An arrow of thickened maps preserves the vectors of the obstruction spaces. -/
theorem e_eq_of_hom (f : x ⟶ y) : x.e = y.e :=
  Hom.e_eq f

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
  Hom.chartPoint_apply f α w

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
  ⟨f, hp, he, hf⟩

@[simp]
theorem homToElements_homMk (f : x.toElements ⟶ y.toElements) (hp : x.p = y.p) (he : x.e = y.e)
    (hf : ∀ α w, y.chartPoint α (DFunLike.coe
      (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) f.hom w) = x.chartPoint α w) :
    homToElements (homMk f hp he hf) = f :=
  (rfl)

/-- Two thickened maps are isomorphic exactly when they have the same parameter and the same
vectors, and an arrow of the map groupoid between them intertwines the isomorphisms to the
charts. -/
theorem isIsomorphic_iff : IsIsomorphic x y ↔ x.p = y.p ∧ x.e = y.e ∧
    ∃ f : x.toElements ⟶ y.toElements, ∀ α w, y.chartPoint α (DFunLike.coe
      (F := AuxiliaryIso 𝓘(ℂ) ∞ x.curve.marking y.curve.marking) f.hom w) = x.chartPoint α w :=
  ⟨fun ⟨e⟩ ↦ ⟨p_eq_of_hom e.hom, e_eq_of_hom e.hom, homToElements e.hom,
      chartPoint_map_hom_apply e.hom⟩,
    fun ⟨hp, he, f, hf⟩ ↦ ⟨(Groupoid.isoEquivHom _ _).symm (homMk f hp he hf)⟩⟩

end ThickenedMap

end ThickenedMap

end StableMap

end SymplecticGeometry

end
