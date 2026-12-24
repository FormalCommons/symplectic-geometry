/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Equivariant
public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.LinearAlgebra.Complex.LinearPart
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Iso.MFDeriv
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.ComplexLinearPart
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Inhomogeneous.Basic

/-!
# Thickening data of the Gromov–Witten atlas and the pullback of relative forms

This file defines the thickening data of the implicit atlas on the moduli space of stable maps
of genus `g` with `n` marks in a manifold `M` ([Pardon2016], Definition 9.2.1), and the pullback
of a relative form of a chart to a marked curve, through which the perturbation of a datum
enters the thickened equation of `SymplecticGeometry.StableMap.ThickenedMap` in
`StableMap/Thickening.lean`.

For a chart `c : SymplecticGeometry.CurveChart g n r` of stable curves, with total space `c.X`
and smooth locus `c.Y`, the perturbations live on `c.Y × M`. At `(y, x)` such a perturbation is a
real linear map from the vertical tangent space of the family at `y`, the tangent space of the
fibre through `y`, to `T_x M`: an element of `SymplecticGeometry.NodalCurveFamily.RelativeForms`.
They lie in the perturbation forms of the chart
(`SymplecticGeometry.CurveChart.perturbationForms`), on which the group of the chart acts
(`SymplecticGeometry.CurveChart.instDistribMulActionPerturbationForms`); both are in
`StableMap/Thickening/Equivariant.lean`.

`SymplecticGeometry.StableMap.Datum I M g n` is a thickening datum: a divisor, a number `r` of
extra marks with `2g + n + r > 2`, a chart of stable curves of genus `g` with `n + r` marks,
whose group `Datum.Γ` is the finite group of the datum, a finite-dimensional real representation
`ρ` of that group on a normed space `E`, and a linear map `perturbation` from `E` into the
perturbation forms of the chart that intertwines `ρ` with the action of the group on them
(`Representation.IsIntertwiningMap`).

The perturbations take values in all real linear maps from the tangent spaces of the fibres to
`TM`, not only in the antilinear ones. So a datum does not depend on an almost complex structure
of `M`, and the same data serve every structure of a family.

For a relative form `η` of a chart, an isomorphism `φ` from a curve with `n + r` marks to a
fibre of the chart and a map `u` from the curve to `M`, the form is pulled back along `φ`
(`SymplecticGeometry.CurveChart.pullback`) through the vertical differential of the lift of
the normalization of a fibre to the smooth locus (`SymplecticGeometry.CurveChart.verticalDeriv`);
it is linear in the form (`SymplecticGeometry.CurveChart.pullbackₗ`). This pullback uses only the
chart, so the thickening data of other moduli spaces of curves can use it too; the thickened
equation of a datum `α` pulls back `α.perturbation e`, which is linear in `e`
(`SymplecticGeometry.CurveChart.perturbationPullbackₗ`, for any linear map into the perturbation
forms).
At a point `z` the pullback depends on the map only through its value there
(`SymplecticGeometry.CurveChart.pullback_eq_pullback_const`); it vanishes near the points
where the form vanishes near the image in the total space
(`SymplecticGeometry.CurveChart.eventually_pullback_eq_zero`), and so at the points sent into a
set near which the form vanishes
(`SymplecticGeometry.CurveChart.pullback_eq_zero_of_mem_relativeFormsVanishingNear`), such as
the nodes and the marks of the chart, into which `φ` sends the nodes and the marks of the curve
(`SymplecticGeometry.CurveChart.fibreHomeomorph_mk_mem_nodes_union_markSet`); and for
a smooth form, with `z` fixed, it is smooth in that value, read in a trivialization of `TM`;
so is its antilinear part for an almost complex structure of `M`
(`SymplecticGeometry.CurveChart.contMDiffOn_continuousLinearMapAt_comp_pullback`,
`CurveChart.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback`).
Along a composite of isomorphisms it is the pullback along the second one composed with the
differential of the first (`CurveChart.pullback_trans`), and the pullback of `γ • η` along an
isomorphism followed by `c.fibreIso γ b` is the pullback of `η`
(`CurveChart.pullback_trans_fibreIso`, and for the perturbation of a datum
`StableMap.Datum.pullback_perturbation_trans_fibreIso`, through the equivariance of the
perturbation read on relative forms, `StableMap.Datum.coe_perturbation_ρ`).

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
  /-- The perturbation is equivariant: it intertwines `ρ` with the action of the group of the
  chart on its perturbation forms. -/
  isIntertwiningMap_perturbation : ρ.IsIntertwiningMap
    (Representation.ofDistribMulAction ℝ chart.Γ (chart.perturbationForms I M)) perturbation

namespace Datum

attribute [instance] normedAddCommGroup normedSpace finiteDimensional

/-- The finite group of a thickening datum, the group of its chart. -/
abbrev Γ (α : Datum I M g n) : Type :=
  α.chart.Γ

end Datum

end StableMap

section Pullback

open CategoryTheory TauCeti TauCeti.NodalGluing
open scoped TauCeti.ComplexManifold

namespace CurveChart

omit [IsManifold I ∞ M]

variable (c : CurveChart g n r) {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}

/-- **The pullback of a relative form of a chart** along an isomorphism `φ` from a curve with
`n + r` marks `m` to the fibre of the chart over `b`, for a map `u` from the curve to `M`. At a
point `z` of the normalization it is the real linear map from the tangent space at `z` to
`T_{u z} M` that sends `v` to the value of `η` at `(y, u z)`, `y` the image of `φ z` in the
smooth locus (`CurveChart.normalizationLift`), on the image of `v` under the differential of `φ`
followed by the vertical differential of the lift (`CurveChart.verticalDeriv`). It is zero where
`φ z` is a flag point. -/
def pullback (η : c.family.RelativeForms I M) {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u z) :=
  η (c.normalizationLift b (φ z), u z) ∘ₗ c.verticalDeriv b (φ z) ∘ₗ
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (φ z))

theorem pullback_apply (η : c.family.RelativeForms I M) {m : Marking d (Fin n ⊕ Fin r)}
    {b : c.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    c.pullback η φ u z v = η (c.normalizationLift b (φ z), u z)
      (c.verticalDeriv b (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v)) :=
  (rfl)

/-- The pullback along `φ`, for a map `u` and at a point `z`, as a real linear map of the
relative form: `η ↦ c.pullback η φ u z`. -/
def pullbackₗ {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M) (z : Σ i, X i) :
    c.family.RelativeForms I M →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u z) where
  toFun η := c.pullback η φ u z
  map_add' η η' := by
    ext v
    simp [pullback_apply]
  map_smul' t η := by
    ext v
    simp [pullback_apply]

/-- The bundled pullback at `η` is the pullback of `η`. -/
@[simp]
theorem pullbackₗ_apply {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M) (z : Σ i, X i)
    (η : c.family.RelativeForms I M) : c.pullbackₗ φ u z η = c.pullback η φ u z :=
  (rfl)

/-- **The pullback of a linear family of perturbation forms**: for a real linear map `P` from `V`
to the perturbation forms of the chart, such as the perturbation of a thickening datum, the real
linear map that sends `v` to the pullback of `P v` along `φ`, for a map `u` and at a point `z`. It
is `P` followed by the bundled pullback `CurveChart.pullbackₗ`. -/
def perturbationPullbackₗ {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : V →ₗ[ℝ] c.perturbationForms I M) {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M) (z : Σ i, X i) :
    V →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z.2 →ₗ[ℝ] TangentSpace I (u z) :=
  c.pullbackₗ φ u z ∘ₗ (c.perturbationForms I M).subtype ∘ₗ P

theorem perturbationPullbackₗ_def [IsManifold I ∞ M] {V : Type*} [AddCommGroup V]
    [Module ℝ V] (P : V →ₗ[ℝ] c.perturbationForms I M) {m : Marking d (Fin n ⊕ Fin r)}
    {b : c.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) :
    c.perturbationPullbackₗ P φ u z = c.pullbackₗ φ u z ∘ₗ (c.perturbationForms I M).subtype ∘ₗ P :=
  (rfl)

/-- The pullback of a linear family of perturbation forms, at `v`, is the pullback of `P v`. -/
@[simp]
theorem perturbationPullbackₗ_apply [IsManifold I ∞ M] {V : Type*} [AddCommGroup V]
    [Module ℝ V] (P : V →ₗ[ℝ] c.perturbationForms I M) {m : Marking d (Fin n ⊕ Fin r)}
    {b : c.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M) (z : Σ i, X i)
    (v : V) : c.perturbationPullbackₗ P φ u z v = c.pullback (P v).val φ u z := by
  rw [perturbationPullbackₗ_def, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, pullbackₗ_apply]

/-- The pullback of the zero form is zero. -/
@[simp]
theorem pullback_zero {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M) (z : Σ i, X i) :
    c.pullback (0 : c.family.RelativeForms I M) φ u z = 0 :=
  map_zero (c.pullbackₗ φ u z)

/-- The pullback is additive in the relative form. -/
theorem pullback_add (η η' : c.family.RelativeForms I M) {m : Marking d (Fin n ⊕ Fin r)}
    {b : c.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : c.pullback (η + η') φ u z = c.pullback η φ u z + c.pullback η' φ u z :=
  map_add (c.pullbackₗ φ u z) η η'

/-- The pullback of a finite sum of relative forms is the sum of the pullbacks. -/
theorem pullback_sum {κ : Type*} (s : Finset κ) (η : κ → c.family.RelativeForms I M)
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : c.pullback (∑ k ∈ s, η k) φ u z = ∑ k ∈ s, c.pullback (η k) φ u z :=
  map_sum (c.pullbackₗ φ u z) η s

/-- The pullback is homogeneous in the relative form. -/
theorem pullback_smul (t : ℝ) (η : c.family.RelativeForms I M) {m : Marking d (Fin n ⊕ Fin r)}
    {b : c.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : c.pullback (t • η) φ u z = t • c.pullback η φ u z :=
  map_smul (c.pullbackₗ φ u z) t η

/-- The pullback vanishes at the points that `φ` sends to flag points of the fibre. -/
theorem pullback_eq_zero_of_mem (η : c.family.RelativeForms I M)
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    (u : (Σ i, X i) → M) {z : Σ i, X i} (hz : φ z ∈ flagPointSet (c.fibre b).data) :
    c.pullback η φ u z = 0 := by
  ext v
  simp [pullback_apply, c.verticalDeriv_of_mem b hz]

variable {c} in
/-- **The pullback vanishes where the form does.** If `η` vanishes at every point of the smooth
locus whose image in the total space is near the image of `φ z₀`, then the pullback of `η` along
`φ` vanishes at every point near `z₀`, for every map `u`. -/
theorem eventually_pullback_eq_zero {η : c.family.RelativeForms I M}
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    {φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking} {z₀ : Σ i, X i}
    (h : ∀ᶠ x in 𝓝 (c.fibreHomeomorph b (Quotient.mk _ (φ z₀)) : c.X),
      ∀ p : c.Y × M, c.family.incl p.1 = x → η p = 0) :
    ∀ᶠ z in 𝓝 z₀, ∀ u : (Σ i, X i) → M, c.pullback η φ u z = 0 := by
  have hc : Continuous fun z : Σ i, X i ↦ (c.fibreHomeomorph b (Quotient.mk _ (φ z)) : c.X) :=
    continuous_subtypeVal.comp ((c.fibreHomeomorph b).continuous.comp
      (continuous_quotient_mk'.comp φ.continuous))
  filter_upwards [hc.continuousAt.preimage_mem_nhds h] with z hz u
  by_cases hφz : φ z ∈ flagPointSet (c.fibre b).data
  · exact c.pullback_eq_zero_of_mem η φ u hφz
  ext v
  exact (pullback_apply ..).trans (LinearMap.congr_fun
    (hz (c.normalizationLift b (φ z), u z) (c.incl_normalizationLift b hφz)) _)

variable {c} in
/-- **The pullback vanishes where the form vanishes nearby.** If `η` vanishes near a set `S` of
the total space of the chart, then its pullback along `φ` vanishes, for every map `u`, at every
point that `φ` followed by the identification of the fibre over `b` with the fibre of the family
sends into `S`. -/
theorem pullback_eq_zero_of_mem_relativeFormsVanishingNear {S : Set c.X}
    {η : c.family.RelativeForms I M} (hη : η ∈ c.family.relativeFormsVanishingNear I M S)
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    {z : Σ i, X i} (hz : (c.fibreHomeomorph b (Quotient.mk _ (φ z)) : c.X) ∈ S)
    (u : (Σ i, X i) → M) : c.pullback η φ u z = 0 :=
  (eventually_pullback_eq_zero
    (NodalCurveFamily.eventually_nhds_of_mem_relativeFormsVanishingNear hη hz)).self_of_nhds u

/-- **An isomorphism to a fibre sends nodes and marks to nodes and marks.** For `φ` from a curve
with marks `m` to the fibre of the chart over `b`, a point `z` of the normalization whose image in
the glued curve is a node, or is the image of a mark `inl l` of `m`, is sent by `φ`, followed by
the identification of the fibre over `b` with the fibre of the family, to a node or a mark of the
chart. -/
theorem fibreHomeomorph_mk_mem_nodes_union_markSet {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) {z : Σ i, X i}
    (hz : Quotient.mk (gluedRelSetoid d) z ∈ nodeSet d ∨
      ∃ l, Quotient.mk (gluedRelSetoid d) z = Quotient.mk _ (m.point (.inl l))) :
    (c.fibreHomeomorph b (Quotient.mk _ (φ z)) : c.X) ∈ c.family.nodes ∪ c.markSet := by
  obtain hn | ⟨l, hl⟩ := hz
  · refine Or.inl ((c.fibreHomeomorph_mem_nodes_iff b _).2 ?_)
    rw [← AuxiliaryIso.coe_toIso, ← Iso.gluedCurveHomeomorph_mk,
      Iso.gluedCurveHomeomorph_mem_nodeSet_iff]
    exact hn
  · rw [(Marking.mk_eq_mk_point_iff _ _ _).1 hl, AuxiliaryIso.apply_inl, ← c.incl_markSection]
    exact Or.inr (c.incl_markSection_mem_markSet _ _)

/-- **The pullback through the differential of the lift along `φ`**: off the points that `φ`
sends to flag points, the pullback of `η` at `z` sends `v` to the value of `η` at `(y, u z)`, `y`
the image of `φ z` in the smooth locus, on any vertical vector at `y` that, read in the tangent
space of the smooth locus, is the image of `v` under the differential at `z` of
`CurveChart.normalizationLift` after `φ`. For an unfolding `w` of the chart, taking `w.iso x` for
`φ` gives the pullback along the unfolding through its lift. -/
theorem pullback_apply_eq_of_coe_eq (η : c.family.RelativeForms I M)
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M) {z : Σ i, X i}
    (hz : φ z ∉ flagPointSet (c.fibre b).data) (v : TangentSpace 𝓘(ℝ, ℂ) z.2)
    {w : c.family.verticalSpace (c.normalizationLift b (φ z))}
    (hw : (w : TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        (c.normalizationLift b (φ z))) =
      mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
        (c.normalizationLift b ∘ φ) z v) :
    c.pullback η φ u z v = η (c.normalizationLift b (φ z), u z) w := by
  rw [pullback_apply]
  congr 1
  ext
  rw [hw]
  exact c.coe_verticalDeriv_mfderiv_apply b (φ.mdifferentiableAt_real z) hz v

/-- The pullback at `z` depends on the map `u` only through its value `u z`: it is the pullback
for the constant map with that value. -/
theorem pullback_eq_pullback_const (η : c.family.RelativeForms I M)
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) : c.pullback η φ u z = c.pullback η φ (fun _ ↦ u z) z := by
  ext v
  rw [pullback_apply, pullback_apply]

/-- The pullback for a constant map, on a tangent vector at a point, is unchanged when the value
of the map, the point and the vector are replaced by equal ones; the tangent spaces at the two
points are both `ℂ`, so the two vectors can be compared. -/
theorem pullback_const_congr (η : c.family.RelativeForms I M) {m : Marking d (Fin n ⊕ Fin r)}
    {b : c.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) {y y' : M} {z z' : Σ i, X i}
    {v : TangentSpace 𝓘(ℝ, ℂ) z.2} {v' : TangentSpace 𝓘(ℝ, ℂ) z'.2} (hy : y = y') (hz : z = z')
    (hv : v = v') :
    c.pullback η φ (fun _ ↦ y) z v = c.pullback η φ (fun _ ↦ y') z' v' := by
  subst hy hz hv
  rfl

/-- **The pullback along a composite**, on a tangent vector: for an arrow `φ` from a marked curve
to another and an arrow `ψ` from that curve to the fibre of the chart over `b`, the pullback of
`η` along `φ` followed by `ψ`, for a map `u`, at `z` and on `v`, is the pullback along `ψ` at
`φ z`, for the constant map with value `u z`, on the image of `v` under the differential of `φ`
at `z`. -/
theorem pullback_trans_apply (η : c.family.RelativeForms I M) {ι' Flag' : Type*}
    {X' : ι' → Type*} [∀ i, TopologicalSpace (X' i)] [∀ i, ChartedSpace ℂ (X' i)]
    {d' : FlagPairData ι' Flag' X'} {m' : Marking d' (Fin n ⊕ Fin r)}
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m' m) (ψ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    (u : (Σ i, X' i) → M) (z : Σ i, X' i) (v : TangentSpace 𝓘(ℝ, ℂ) z.2) :
    c.pullback η (φ.trans ψ) u z v =
      c.pullback η ψ (fun _ ↦ u z) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v) := by
  -- Generalize the point of the fibre and the vector there, which the dependent types fix.
  have key : ∀ w, w = ψ (φ z) → ∀ v' : TangentSpace 𝓘(ℝ, ℂ) w.2,
      v' = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v) →
      η (c.normalizationLift b w, u z) (c.verticalDeriv b w v') =
        c.pullback η ψ (fun _ ↦ u z) (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v) := by
    rintro _ rfl _ rfl
    exact (c.pullback_apply η ψ (fun _ ↦ u z) (φ z) _).symm
  rw [pullback_apply]
  refine key _ (AuxiliaryIso.trans_apply φ ψ z) _ ?_
  exact AuxiliaryIso.mfderiv_trans_apply φ ψ z v

/-- **The pullback along a composite**, as linear maps: for an arrow `φ` from a marked curve to
another and an arrow `ψ` from that curve to the fibre of the chart over `b`, the pullback of `η`
along `φ` followed by `ψ`, for a map `u`, at `z`, is the pullback along `ψ` at `φ z`, for the
constant map with value `u z`, composed with the differential of `φ` at `z`. -/
theorem pullback_trans (η : c.family.RelativeForms I M) {ι' Flag' : Type*} {X' : ι' → Type*}
    [∀ i, TopologicalSpace (X' i)] [∀ i, ChartedSpace ℂ (X' i)] {d' : FlagPairData ι' Flag' X'}
    {m' : Marking d' (Fin n ⊕ Fin r)} {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m' m) (ψ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking)
    (u : (Σ i, X' i) → M) (z : Σ i, X' i) :
    c.pullback η (φ.trans ψ) u z = c.pullback η ψ (fun _ ↦ u z) (φ z) ∘ₗ
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (φ z)) := by
  ext v
  exact c.pullback_trans_apply η φ ψ u z v

/-- **The pullback along an arrow followed by `eqToHom`**: for an arrow `f` from a marked curve
`D` to the fibre of the chart over `b` and an equality `h : b = b'`, following `f` by the
`eqToHom` to the fibre over `b'` that `h` gives does not change the pullback of `η` along it, for
any map `u` and at any point `z`. -/
theorem pullback_comp_eqToHom (η : c.family.RelativeForms I M) {b b' : c.B} (h : b = b')
    {D : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ (Fin n) (Fin r)} (f : D ⟶ c.fibre b)
    (u : (Σ i, D.X i) → M) (z : Σ i, D.X i) :
    c.pullback η (f ≫ eqToHom (congrArg c.fibre h)) u z = c.pullback η f u z := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- **The pullback is invariant under the group of the chart**: for `γ` in the group of the
chart, the pullback of `γ • η` (`CurveChart.instDistribMulActionRelativeForms`) along `φ`
followed by the isomorphism `c.fibreIso γ b` from the fibre over `b` to the fibre over `γ • b` is
the pullback of `η` along `φ`. -/
theorem pullback_trans_fibreIso (γ : c.Γ) (η : c.family.RelativeForms I M)
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) :
    c.pullback (γ • η) (φ.trans (c.fibreIso γ b)) u z = c.pullback η φ u z := by
  by_cases hz : φ z ∈ flagPointSet (c.fibre b).data
  · rw [c.pullback_eq_zero_of_mem η φ u hz, c.pullback_eq_zero_of_mem _ _ u
      ((AuxiliaryIso.apply_mem_flagPointSet_iff _ z).2 ((φ.apply_mem_flagPointSet_iff z).1 hz))]
  ext v
  rw [pullback_trans_apply]
  -- A plain `rw [pullback_apply]` fails here on the motive, through the dependent types.
  refine (c.pullback_apply _ _ _ _ _).trans ?_
  -- Generalize the point of the chart and the vertical vector there, which the dependent types
  -- fix, to use the value of `γ • η` at the image of a point under `γ`.
  have key : ∀ y', y' = γ • c.normalizationLift b (φ z) →
      ∀ w' : c.family.verticalSpace y',
      (w' : TangentSpace (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) y') =
        mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ))
          (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) (γ • · : c.Y → c.Y)
          (c.normalizationLift b (φ z))
          (c.verticalDeriv b (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v)) →
      (γ • η) (y', u z) w' = c.pullback η φ u z v := by
    rintro _ rfl w' hw'
    rw [pullback_apply]
    exact smul_relativeForms_apply_smul γ η _ (u z) _ w' hw'
  exact key _ (c.normalizationLift_fibreIso γ b (c.incl_smul_Y γ) hz) _
    (c.coe_verticalDeriv_fibreIso γ b (c.incl_smul_Y γ) hz _)

/-- The pullback along an isomorphism depends on it only through its function on points: two
isomorphisms to the same fibre of the chart, from curves with any markings, that act alike give
the same pullback. -/
theorem pullback_congr (η : c.family.RelativeForms I M) {m m' : Marking d (Fin n ⊕ Fin r)}
    {b : c.B} {ψ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking}
    {φ : AuxiliaryIso 𝓘(ℂ) ∞ m' (c.fibre b).marking} (h : ⇑ψ = ⇑φ)
    (u : (Σ i, X i) → M) : c.pullback η ψ u = c.pullback η φ u := by
  funext z
  ext v
  rw [pullback_apply, pullback_apply, h]

/-- **The pullback along an arrow followed by an identity of the total space.** If `ψ` acts as
`φ`, and `f` is an arrow from the curve over `b`, with any marking, to the curve over `b'` that
sends each point to itself in the total space of the chart, then the pullback of `η` along `ψ`
followed by `f` is the pullback along `φ`: such an arrow lies over `b' = b` and acts as the
identity. -/
theorem pullback_trans_eq_of_fibreHomeomorph (η : c.family.RelativeForms I M)
    {m m' : Marking d (Fin n ⊕ Fin r)} {b b' : c.B} {m₁ : Marking (c.fibre b).data (Fin n ⊕ Fin r)}
    (ψ : AuxiliaryIso 𝓘(ℂ) ∞ m m₁) (f : AuxiliaryIso 𝓘(ℂ) ∞ m₁ (c.fibre b').marking)
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m' (c.fibre b).marking) (hψ : ∀ z, ψ z = φ z)
    (hf : ∀ z, (c.fibreHomeomorph b' (Quotient.mk _ (f z)) : c.X) =
      c.fibreHomeomorph b (Quotient.mk _ z))
    (u : (Σ i, X i) → M) : c.pullback η (ψ.trans f) u = c.pullback η φ u := by
  obtain rfl : b' = b := c.eq_of_fibreHomeomorph _ hf
  have hf' := c.toIso_eq_refl_of_fibreHomeomorph f hf
  refine c.pullback_congr η (funext fun z ↦ ?_) u
  rw [AuxiliaryIso.trans_apply, ← AuxiliaryIso.coe_toIso f, hf', Iso.refl_apply, hψ]

/-- **The pullback is smooth in the target point.** For a smooth relative form `η` and a fixed
point `z` of the curve, the pullback of `η` for the constant map with value `y`, read in the
trivialization of the tangent bundle of `M` at `y₀`, is smooth in `y` on the chart source at
`y₀`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_pullback [IsManifold I ∞ M]
    {η : c.family.RelativeForms I M} (hη : η ∈ c.family.smoothRelativeForms I M)
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (z : Σ i, X i) (y₀ : M) :
    ContMDiffOn (M' := ℂ →L[ℝ] F) I 𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun y ↦ (trivializationAt F (TangentSpace I) y₀).continuousLinearMapAt ℝ y ∘L
        LinearMap.toContinuousLinearMap
          (c.pullback η φ (fun _ ↦ y) z : ℂ →ₗ[ℝ] TangentSpace I y))
      (chartAt H y₀).source := by
  intro y₁ hy₁
  obtain ⟨A, hA⟩ :=
    NodalCurveFamily.mem_smoothRelativeForms_iff.mp hη (c.normalizationLift b (φ z), y₁)
  -- The fixed linear map from the tangent space at `z` to the tangent space of the smooth locus
  -- at the point over `φ z`, through which the pullback reads the form.
  let K : ℂ →ₗ[ℝ] CurveChartModel g n r × ℂ :=
    (c.family.verticalSpace (c.normalizationLift b (φ z))).subtype ∘ₗ
      c.verticalDeriv b (φ z) ∘ₗ
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) (φ z))
  have hR := ((A.contMDiffOn_continuousLinearMapAt_comp_tangentHom
    (c.normalizationLift b (φ z)) y₀).clm_comp
      (contMDiffOn_const (c := LinearMap.toContinuousLinearMap K))).contMDiffAt
    ((chartAt H y₀).open_source.mem_nhds hy₁)
  refine (hR.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have hc : Continuous fun y : M ↦ (c.normalizationLift b (φ z), y) :=
    continuous_const.prodMk continuous_id
  filter_upwards [hc.continuousAt.preimage_mem_nhds hA] with y hy
  ext v
  -- Both sides apply the trivialization to the form at `(·, y)` on `K v`. The model space `ℂ`
  -- stands for the tangent spaces of the curve, so `rw` does not see the coercions of
  -- `LinearMap.toContinuousLinearMap` and of the compositions; they unfold by definition.
  exact congrArg _ ((pullback_apply ..).trans (hy _))

/-- **The antilinear part of the pullback is smooth in the target point.** For a smooth relative
form `η` and a fixed point `z` of the curve, the complex-antilinear part, for the complex
structure of the component of `z` and for `J` at `y`, of the pullback of `η` for the constant map
with value `y`, read in the trivialization of the tangent bundle of `M` at `y₀`, is smooth in `y`
on the chart source at `y₀`. For the perturbation of a thickening datum, this is its term in the
thickened equation (`StableMap.PresentedMap.delbar_add_sum_eq_zero`), with the map frozen at
`y`. -/
theorem contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_pullback
    [IsManifold I ∞ M] [∀ i, IsManifold 𝓘(ℂ) ∞ (X i)] (J : SmoothAlmostComplexStructure I M)
    {η : c.family.RelativeForms I M} (hη : η ∈ c.family.smoothRelativeForms I M)
    {m : Marking d (Fin n ⊕ Fin r)} {b : c.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (c.fibre b).marking) (z : Σ i, X i) (y₀ : M) :
    ContMDiffOn (M' := ℂ →L[ℝ] F) I 𝓘(ℝ, ℂ →L[ℝ] F) ∞
      (fun y ↦ (trivializationAt F (TangentSpace I) y₀).continuousLinearMapAt ℝ y ∘L
        LinearMap.toContinuousLinearMap (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold ℂ (X z.1)).almostComplexStructureAt
            z.2).toLinearMap
          (J.almostComplexStructureAt y).toLinearMap (c.pullback η φ (fun _ ↦ y) z) :
            ℂ →ₗ[ℝ] TangentSpace I y))
      (chartAt H y₀).source :=
  J.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart _ _ (by simp)
    (c.contMDiffOn_continuousLinearMapAt_comp_pullback hη φ z y₀)

end CurveChart

namespace StableMap.Datum

variable (α : Datum I M g n) {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}

/-- **The perturbation is equivariant**, as relative forms: the perturbation of `α.ρ γ e` is
`γ` acting on the perturbation of `e`. -/
theorem coe_perturbation_ρ (γ : α.Γ) (e : α.E) :
    (α.perturbation (α.ρ γ e)).val = γ • (α.perturbation e).val := by
  rw [α.isIntertwiningMap_perturbation.isIntertwining,
    Representation.ofDistribMulAction_apply_apply, CurveChart.coe_smul_perturbationForms]

/-- **The pullback of the perturbation is invariant under the group of the datum**: for `γ` in
the group of the chart, the pullback of the perturbation of `α.ρ γ e` along `φ` followed by the
isomorphism `α.chart.fibreIso γ b` from the fibre over `b` to the fibre over `γ • b` is the
pullback of the perturbation of `e` along `φ`. -/
@[simp]
theorem pullback_perturbation_trans_fibreIso (γ : α.Γ) (e : α.E)
    {m : Marking d (Fin n ⊕ Fin α.r)} {b : α.chart.B}
    (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking) (u : (Σ i, X i) → M)
    (z : Σ i, X i) :
    α.chart.pullback (α.perturbation (α.ρ γ e)).val (φ.trans (α.chart.fibreIso γ b)) u z =
      α.chart.pullback (α.perturbation e).val φ u z := by
  rw [coe_perturbation_ρ]
  exact α.chart.pullback_trans_fibreIso γ _ φ u z

end StableMap.Datum

end Pullback

end SymplecticGeometry

end
