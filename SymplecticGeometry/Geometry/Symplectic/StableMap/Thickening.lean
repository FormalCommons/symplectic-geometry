/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic
public import Mathlib.RepresentationTheory.Basic

/-!
# Thickening data of the Gromov–Witten atlas

This file defines the thickening data of the implicit atlas on the moduli space of stable maps
of genus `g` with `n` marks in a manifold `M` ([Pardon2016], Definition 9.2.1).

For a chart `c : SymplecticGeometry.CurveChart g n r` of stable curves, with total space `c.X`
and smooth locus `c.Y`, the perturbations live on `c.Y × M`. At `(y, x)` such a perturbation is a
real linear map from the vertical tangent space of the family at `y`, the tangent space of the
fibre through `y`, to `T_x M`:

* `SymplecticGeometry.CurveChart.smoothRelativeForms`: those families of linear maps that are
  smooth, in the sense that near each point they are the restrictions to the vertical tangent
  spaces of a smooth section of `Hom(TY, TM)` over `Y × M`, a Tau Ceti
  `TauCeti.DomainDependentHomSection`. This is how `SymplecticGeometry.NodalCurveFamily` already
  states the smoothness of the complex structure of the fibres.
* `SymplecticGeometry.CurveChart.relativeFormsVanishingNear`: those that vanish for `y` near
  each point of a set `S` of the total space;
* `SymplecticGeometry.CurveChart.perturbationForms`: the smooth ones that vanish near the nodes
  and the marks (`SymplecticGeometry.CurveChart.markSet`) of the fibres;
* `SymplecticGeometry.CurveChart.IsEquivariant`: a linear map from a representation of the group
  of the chart into these forms is equivariant, for the action of the group on the smooth locus
  of the total space and the trivial action on `M`.

`SymplecticGeometry.StableMap.Datum I M g n` is a thickening datum: a divisor, a number `r` of
extra marks with `2g + n + r > 2`, a chart of stable curves of genus `g` with `n + r` marks,
whose group `Datum.Γ` is the finite group of the datum, a finite-dimensional real representation
`ρ` of that group on a normed space `E`, and an equivariant linear map `perturbation` from `E`
into the perturbation forms of the chart.

The perturbations take values in all real linear maps from the tangent spaces of the fibres to
`TM`, not only in the antilinear ones. So a datum does not depend on an almost complex structure
of `M`, and the same data serve every structure of a family; the thickened equation projects the
perturbation onto its antilinear part for the structure at hand.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.1.
-/

public noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff Topology

namespace SymplecticGeometry

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {g n r : ℕ}

namespace CurveChart

variable (c : CurveChart g n r)

/-- The marks of the fibres of a chart, as a set of points of its total space: the union of the
images of the sections `markSection`. -/
def markSet : Set c.X :=
  ⋃ k, Set.range (c.family.incl ∘ c.markSection k)

theorem mem_markSet_iff {x : c.X} :
    x ∈ c.markSet ↔ ∃ k b, c.family.incl (c.markSection k b) = x := by
  simp [markSet]

/-- The value of a mark at a point of the base lies in `markSet`. -/
theorem incl_markSection_mem_markSet (k : Fin n ⊕ Fin r) (b : c.B) :
    c.family.incl (c.markSection k b) ∈ c.markSet :=
  c.mem_markSet_iff.mpr ⟨k, b, rfl⟩

variable (I M)

/-- **The smooth relative forms** of a chart with values in `TM`: the families of real linear maps
from the vertical tangent space of the family at `y` to `T_x M`, for `(y, x)` in the product of
the smooth locus with `M`, which near each point of `Y × M` are the restrictions to the vertical
tangent spaces of a smooth section of `Hom(TY, TM)` over `Y × M`. -/
def smoothRelativeForms :
    Submodule ℝ (∀ q : c.Y × M, c.family.verticalSpace q.1 →ₗ[ℝ] TangentSpace I q.2) where
  carrier := {η | ∀ q₀, ∃ A : DomainDependentHomSection I M
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) c.Y ⊤,
    ∀ᶠ q in 𝓝 q₀, ∀ v, η q v = A.tangentHom q v}
  zero_mem' q₀ := ⟨0, .of_forall fun q v ↦ by simp⟩
  add_mem' {η η'} hη hη' q₀ := by
    obtain ⟨A, hA⟩ := hη q₀
    obtain ⟨A', hA'⟩ := hη' q₀
    exact ⟨A + A', (hA.and hA').mono fun q h v ↦ by
      rw [Pi.add_apply, LinearMap.add_apply, h.1 v, h.2 v]
      simp⟩
  smul_mem' a {η} hη q₀ := by
    obtain ⟨A, hA⟩ := hη q₀
    exact ⟨a • A, hA.mono fun q h v ↦ by
      rw [Pi.smul_apply, LinearMap.smul_apply, h v]
      simp⟩

variable {I M c} in
theorem mem_smoothRelativeForms_iff
    {η : ∀ q : c.Y × M, c.family.verticalSpace q.1 →ₗ[ℝ] TangentSpace I q.2} :
    η ∈ c.smoothRelativeForms I M ↔ ∀ q₀, ∃ A : DomainDependentHomSection I M
      (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) c.Y ⊤,
      ∀ᶠ q in 𝓝 q₀, ∀ v, η q v = A.tangentHom q v :=
  Iff.rfl

/-- The restriction of a smooth section of `Hom(TY, TM)` over `Y × M` to the vertical tangent
spaces is a smooth relative form. -/
theorem restrict_mem_smoothRelativeForms
    (A : DomainDependentHomSection I M (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) c.Y ⊤) :
    (fun q ↦ (A.tangentHom q).toLinearMap.comp (c.family.verticalSpace q.1).subtype) ∈
      c.smoothRelativeForms I M :=
  fun _ ↦ ⟨A, .of_forall fun _ _ ↦ rfl⟩

/-- **The relative forms vanishing near a set `S`** of the total space of a chart: those for which
each point of `S` has a neighbourhood in the total space such that the form is zero at `(y, x)`,
for every `x`, whenever the image of `y` lies in it. Equivalently, the closure in the total space
of the image of their support does not meet `S`. -/
def relativeFormsVanishingNear (S : Set c.X) :
    Submodule ℝ (∀ q : c.Y × M, c.family.verticalSpace q.1 →ₗ[ℝ] TangentSpace I q.2) where
  carrier := {η | ∀ x₀ ∈ S, ∀ᶠ x in 𝓝 x₀, ∀ q : c.Y × M, c.family.incl q.1 = x → η q = 0}
  zero_mem' _ _ := .of_forall fun _ _ _ ↦ rfl
  add_mem' {η η'} hη hη' x₀ hx₀ := ((hη x₀ hx₀).and (hη' x₀ hx₀)).mono fun x h q hq ↦ by
    simp [h.1 q hq, h.2 q hq]
  smul_mem' a {η} hη x₀ hx₀ := (hη x₀ hx₀).mono fun x h q hq ↦ by simp [h q hq]

omit [IsManifold I ∞ M] in
variable {I M c} in
theorem mem_relativeFormsVanishingNear_iff {S : Set c.X}
    {η : ∀ q : c.Y × M, c.family.verticalSpace q.1 →ₗ[ℝ] TangentSpace I q.2} :
    η ∈ c.relativeFormsVanishingNear I M S ↔
      ∀ x₀ ∈ S, ∀ᶠ x in 𝓝 x₀, ∀ q : c.Y × M, c.family.incl q.1 = x → η q = 0 :=
  Iff.rfl

omit [IsManifold I ∞ M] in
/-- A form vanishing near a set vanishes near every subset of it. -/
theorem relativeFormsVanishingNear_anti {S T : Set c.X} (h : S ⊆ T) :
    c.relativeFormsVanishingNear I M T ≤ c.relativeFormsVanishingNear I M S :=
  fun _ hη x₀ hx₀ ↦ hη x₀ (h hx₀)

/-- **The perturbation forms** of a chart: the smooth relative forms with values in `TM` that
vanish near the nodes and the marks of the fibres. These are the values of the perturbations of
a thickening datum, Pardon's smooth sections over `C̄_α × M` supported away from the nodes and
marks, with values in all real linear maps from the tangent spaces of the fibres to `TM`. -/
def perturbationForms :
    Submodule ℝ (∀ q : c.Y × M, c.family.verticalSpace q.1 →ₗ[ℝ] TangentSpace I q.2) :=
  c.smoothRelativeForms I M ⊓ c.relativeFormsVanishingNear I M (c.family.nodes ∪ c.markSet)

variable {I M c} in
theorem mem_perturbationForms_iff
    {η : ∀ q : c.Y × M, c.family.verticalSpace q.1 →ₗ[ℝ] TangentSpace I q.2} :
    η ∈ c.perturbationForms I M ↔ η ∈ c.smoothRelativeForms I M ∧
      η ∈ c.relativeFormsVanishingNear I M (c.family.nodes ∪ c.markSet) :=
  Submodule.mem_inf

variable {I M}

/-- **Equivariance of a perturbation**: a linear map `λ` from a representation `ρ` of the group
of a chart into the relative forms is equivariant when, for every `γ`, the map `f` of the smooth
locus induced by `γ` (`CurveChart.exists_contMDiff_smul_incl`), every point `(y, x)`, and every
vertical vector `v` at `y` whose image `w` under the differential of `f` is again vertical,
`λ (ρ γ e)` takes at `(f y, x)` the value on `w` that `λ e` takes at `(y, x)` on `v`. The group
acts trivially on `M`. -/
def IsEquivariant {V : Type*} [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ c.Γ V)
    (η : V →ₗ[ℝ] ∀ q : c.Y × M, c.family.verticalSpace q.1 →ₗ[ℝ] TangentSpace I q.2) : Prop :=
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
    c.IsEquivariant ρ
      (0 : V →ₗ[ℝ] ∀ q : c.Y × M, c.family.verticalSpace q.1 →ₗ[ℝ] TangentSpace I q.2) :=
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
    (α.perturbation e : ∀ q : α.chart.Y × M,
      α.chart.family.verticalSpace q.1 →ₗ[ℝ] TangentSpace I q.2) ∈
      α.chart.smoothRelativeForms I M :=
  (CurveChart.mem_perturbationForms_iff.mp (α.perturbation e).property).1

/-- The perturbation of a vector of the obstruction space vanishes near the nodes and the marks
of the fibres of the chart. -/
theorem perturbation_mem_relativeFormsVanishingNear (e : α.E) :
    (α.perturbation e : ∀ q : α.chart.Y × M,
      α.chart.family.verticalSpace q.1 →ₗ[ℝ] TangentSpace I q.2) ∈
      α.chart.relativeFormsVanishingNear I M (α.chart.family.nodes ∪ α.chart.markSet) :=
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
    (α.perturbation (α.ρ γ e) : ∀ q : α.chart.Y × M,
      α.chart.family.verticalSpace q.1 →ₗ[ℝ] TangentSpace I q.2) (f y, x) w =
      (α.perturbation e : ∀ q : α.chart.Y × M,
        α.chart.family.verticalSpace q.1 →ₗ[ℝ] TangentSpace I q.2) (y, x) v :=
  α.isEquivariant_perturbation γ f hf e y x v w hw

end Datum

end StableMap

end SymplecticGeometry

end
