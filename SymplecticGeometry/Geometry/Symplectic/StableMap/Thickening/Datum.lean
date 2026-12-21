/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.LinearAlgebra.Complex.LinearPart
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.ComplexLinearPart
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic

/-!
# Thickening data of the Gromov–Witten atlas and the pullback of their perturbations

This file defines the thickening data of the implicit atlas on the moduli space of stable maps
of genus `g` with `n` marks in a manifold `M` ([Pardon2016], Definition 9.2.1), and the pullback
of the perturbation of a datum to a marked curve, which enters the thickened equation of
`SymplecticGeometry.StableMap.ThickenedMap` in `StableMap/Thickening.lean`.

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

The perturbations take values in all real linear maps from the tangent spaces of the fibres to
`TM`, not only in the antilinear ones. So a datum does not depend on an almost complex structure
of `M`, and the same data serve every structure of a family.

For an isomorphism `φ` from a curve with `n + r` marks to a fibre of the chart and a map `u` from
the curve to `M`, the perturbation of a vector `e` is pulled back along `φ`
(`SymplecticGeometry.StableMap.Datum.pullback`) through the vertical differential of the lift of
the normalization of a fibre to the smooth locus (`SymplecticGeometry.CurveChart.verticalDeriv`);
it is linear in the vector (`SymplecticGeometry.StableMap.Datum.pullbackₗ`).
At a point `z` the pullback depends on the map only through its value there
(`SymplecticGeometry.StableMap.Datum.pullback_eq_pullback_const`); it vanishes near the points
where the perturbation vanishes near the image in the total space
(`SymplecticGeometry.StableMap.Datum.eventually_pullback_eq_zero`); and with `z` fixed it is smooth
in that value, read in a trivialization of `TM`; so is its antilinear part for an almost complex
structure of `M`
(`SymplecticGeometry.StableMap.Datum.contMDiffOn_continuousLinearMapAt_comp_pullback`,
`Datum.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback`).
Along a composite of isomorphisms it is the pullback along the second one composed with the
differential of the first (`Datum.pullback_trans`), and it is invariant under the group of the
datum (`Datum.pullback_trans_fibreIso`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 9.2.1.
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

section Pullback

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

/-- **The pullback vanishes where the perturbation does.** If the perturbation of `e` vanishes at
every point of the smooth locus whose image in the total space is near the image of `φ z₀`, then
the pullback along `φ` vanishes at every point near `z₀`, for every map `u`. -/
theorem eventually_pullback_eq_zero {α : Datum I M g n} {e : α.E}
    {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    {φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking} {z₀ : Σ i, X i}
    (h : ∀ᶠ x in 𝓝 (α.chart.fibreHomeomorph b (Quotient.mk _ (φ z₀)) : α.chart.X),
      ∀ p : α.chart.Y × M, α.chart.family.incl p.1 = x →
        (α.perturbation e : α.chart.family.RelativeForms I M) p = 0) :
    ∀ᶠ z in 𝓝 z₀, ∀ u : (Σ i, X i) → M, α.pullback e φ u z = 0 := by
  have hc : Continuous fun z : Σ i, X i ↦
      (α.chart.fibreHomeomorph b (Quotient.mk _ (φ z)) : α.chart.X) :=
    continuous_subtypeVal.comp ((α.chart.fibreHomeomorph b).continuous.comp
      (continuous_quotient_mk'.comp φ.contMDiff_real.continuous))
  filter_upwards [hc.continuousAt.preimage_mem_nhds h] with z hz u
  by_cases hφz : φ z ∈ flagPointSet (α.chart.fibre b).data
  · exact α.pullback_eq_zero_of_mem e φ u hφz
  ext v
  exact (pullback_apply ..).trans (LinearMap.congr_fun
    (hz (α.chart.normalizationLift b (φ z), u z) (α.chart.normalizationLift_spec b hφz).1) _)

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
    (φ.mdifferentiableAt_real z) hz v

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
  rw [pullback_apply]
  refine key _ (AuxiliaryIso.trans_apply φ ψ z) _ ?_
  rw [← AuxiliaryIso.coe_toIso, ← AuxiliaryIso.coe_toIso, ← AuxiliaryIso.coe_toIso,
    ← Iso.realMFDeriv_def, ← Iso.realMFDeriv_def, ← Iso.realMFDeriv_def, AuxiliaryIso.toIso_trans]
  -- The chain rule, applied to `v`. `ContinuousLinearMap.comp_apply` cannot be rewritten here:
  -- the tangent spaces of the composite and of its factors differ in their dependent types.
  exact DFunLike.congr_fun (Iso.realMFDeriv_trans φ.toIso ψ.toIso z) v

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

/-- **The pullback along an arrow followed by `eqToHom`**: for an arrow `f` from a marked curve
`D` to the fibre of the chart over `b` and an equality `h : b = b'`, following `f` by the
`eqToHom` to the fibre over `b'` that `h` gives does not change the pullback of the perturbation
of `e` along it, for any map `u` and at any point `z`. -/
theorem pullback_comp_eqToHom (α : Datum I M g n) (e : α.E) {b b' : α.chart.B} (h : b = b')
    {D : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin α.r)} (f : D ⟶ α.chart.fibre b)
    (u : (Σ i, D.X i) → M) (z : Σ i, D.X i) :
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

end Pullback

end StableMap

end SymplecticGeometry

end
