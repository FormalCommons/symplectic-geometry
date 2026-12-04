/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Measure.WithDensity
public import SymplecticGeometry.Geometry.Manifold.Riemannian.ComplexL2Form
public import TauCeti.Geometry.Manifold.DifferentialForm.AlmostComplexType
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Null
import TauCeti.Geometry.Manifold.Measure.Atlas
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import Mathlib.LinearAlgebra.LinearPMap
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.MeasureTheory.Function.LpSection.AeMem
import SymplecticGeometry.Topology.Algebra.Module.Alternating.AlmostComplexType
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Pullback
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Basic
import SymplecticGeometry.Analysis.Complex.Wirtinger.IntegrationByParts
import SymplecticGeometry.Geometry.Manifold.PartitionOfUnity
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Basic

/-!
# Weighted `L²` spaces and the weak `∂̄` on an open set

This file sets up the Hilbert spaces on which the weak `∂̄` operator of `L²` theory acts, on an
open set `Ω` of a manifold with a measure `μ` (on a complex manifold, the Riemannian volume of a
smooth metric) and a weight `ψ : M → ℝ` continuous on `Ω`.

* The weighted measure `SymplecticGeometry.weightedRestrict μ Ω ψ` is `μ` restricted to `Ω`, with
  density `exp (-ψ)`. It has the null sets of `μ.restrict Ω`
  (`SymplecticGeometry.weightedRestrict_apply_eq_zero_iff`,
  `SymplecticGeometry.ae_weightedRestrict_iff`), charges every nonempty open subset of `Ω` when
  `μ` charges nonempty open sets (`SymplecticGeometry.weightedRestrict_pos_of_isOpen`), and is
  finite on compact subsets of `Ω` when `μ` is locally finite
  (`SymplecticGeometry.weightedRestrict_lt_top_of_isCompact`), and finite when `μ Ω` is finite
  and `ψ` is bounded below on `Ω` (`SymplecticGeometry.isFiniteMeasure_weightedRestrict`).
* Square-integrable functions for this measure are `MeasureTheory.Lp ℂ 2 (weightedRestrict μ Ω ψ)`.
* For a smooth almost complex structure `J` (on a complex manifold `M`, the structure
  `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M`), the square-integrable forms of
  type `(p,q)` for a measure `μ` form the closed subspace
  `SymplecticGeometry.ComplexL2Form.ofType J p q μ` of the space
  `SymplecticGeometry.ComplexL2Form I M (p + q) μ` of square-integrable complex-valued
  `(p + q)`-forms: the classes whose values have type `(p,q)` at almost every point
  (Tau Ceti's `ContinuousAlternatingMap.IsOfType`). The `(0,1)`- and `(0,2)`-forms of `L²` theory
  are `ComplexL2Form.ofType J 0 1 μ` and `ComplexL2Form.ofType J 0 2 μ` for the weighted measure.
  A compactly supported smooth form of type `(p,q)` has its class there
  (`SymplecticGeometry.complexCompactlySupportedForms.toComplexL2Form_mem_ofType`).

On a complex manifold `M` modelled on `E`, with a continuous Riemannian metric and its volume
`TauCeti.riemannianVolume 𝓘(ℝ, E) M`, the file then defines the weak `∂̄` operators as partial
linear maps between these spaces, for an open set `Ω` and weights `ψ₁`, `ψ₂`, `ψ₃`:

* `SymplecticGeometry.weakDbar E Ω ψ₁ ψ₂` from functions to `(0,1)`-forms and
  `SymplecticGeometry.weakDbarOne E Ω ψ₂ ψ₃` from `(0,1)`- to `(0,2)`-forms are the maximal
  operators of distribution theory. Their graphs (`SymplecticGeometry.mem_graph_weakDbar_iff`,
  `SymplecticGeometry.mem_graph_weakDbarOne_iff`) consist of the pairs whose readings in every
  preferred chart `φ = extChartAt 𝓘(ℝ, E) x`, through the pullback by `φ.symm`, are locally
  integrable for Haar measure on the chart image `D` of `Ω` and satisfy the weak equations
  `∫_D u ∂̄θ(v) = -∫_D f(v) θ` (`SymplecticGeometry.HasWeakDbarOn`) and
  `∫_D (f(w) ∂̄θ(v) - f(v) ∂̄θ(w)) = -∫_D h(v, w) θ` (`SymplecticGeometry.HasWeakDbarOneOn`)
  against every smooth `θ` with compact support in `D`, where `∂̄θ` is Tau Ceti's
  `TauCeti.conjWirtingerDeriv`. These are the coordinate formulas of Tau Ceti's
  `TauCeti.SmoothAlmostComplexStructure.delBar` on functions and one-forms of a model space,
  integrated by parts.
* The graphs are those of linear maps because a form whose readings integrate to zero against
  every test function vanishes almost everywhere
  (`SymplecticGeometry.ae_eq_zero_of_forall_integral_mpullbackWithin_mul_eq_zero`): almost
  everywhere for the Riemannian volume is almost everywhere in the charts
  (`TauCeti.ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm`, from Tau
  Ceti's `TauCeti.ae_riemannianVolume` and `TauCeti.Manifold.ae_iff_of_isAddHaarMeasure`).
* `SymplecticGeometry.weakDbarOne_weakDbar`: the range of `weakDbar` lies in the kernel of
  `weakDbarOne`. Tested against `θ`, the equation for `∂̄f = 0` is the equation for `∂̄u = f`
  tested against the derivatives `∂̄θ(v)`, and the second conjugate Wirtinger derivatives of `θ`
  commute (`TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm`): this is `∂̄∂̄ = 0` on test
  functions in coordinates.
* `SymplecticGeometry.hasWeakDbarOn_of_contMDiffOn`: a function smooth on `Ω` has its classical
  `∂̄` (Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.dbarFunction`) as weak `∂̄`. In a
  chart, the pullback of `∂̄F` by the holomorphic inverse chart is the conjugate Wirtinger
  derivative of the reading of `F` (Tau Ceti's
  `TauCeti.conjWirtingerDeriv_comp_apply_of_mdifferentiableAt`), and the weak equation is
  integration by parts (`TauCeti.integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul`).
* `SymplecticGeometry.weakDbar_apply_of_contMDiffOn`: for `Ω` with compact closure and weights
  continuous on `closure Ω`, the class of a function smooth near `closure Ω` lies in the domain
  of `weakDbar`, which sends it to the class of its classical `∂̄`. The function is first cut off
  by a smooth bump equal to `1` near `closure Ω`, so that its `∂̄` (Tau Ceti's
  `TauCeti.SmoothAlmostComplexStructure.delBar` of the `0`-form) is a compactly supported form,
  whose class is `SymplecticGeometry.complexCompactlySupportedForms.toComplexL2Form`.

The shape of this API follows Tau Ceti's weak exterior derivative `TauCeti.L2Form.weakExtDeriv`,
with `TauCeti.L2Form.mem_graph_weakExtDeriv_iff` and
`TauCeti.L2Form.range_toL2Operator_mextDerivₗ_le_ker_weakExtDeriv`; the operators here are
defined by their graphs (`Submodule.toLinearPMap`) rather than as adjoints.

## Main definitions

* `SymplecticGeometry.weightedRestrict μ Ω ψ`: the measure `exp (-ψ) • μ` restricted to `Ω`.
* `SymplecticGeometry.ComplexL2Form.ofType J p q μ`: the square-integrable forms of type `(p,q)`.
* `SymplecticGeometry.HasWeakDbarOn`, `SymplecticGeometry.HasWeakDbarOneOn`: the weak equations
  `∂̄u = f` and `∂̄f = h` in the charts.
* `SymplecticGeometry.weakDbar`, `SymplecticGeometry.weakDbarOne`: the weak `∂̄` operators.

## Main results

* `SymplecticGeometry.ae_weightedRestrict_iff`: almost everywhere for the weighted measure is
  almost everywhere on `Ω` for `μ`.
* `SymplecticGeometry.weightedRestrict_lt_top_of_isCompact`: compact subsets of `Ω` have finite
  weighted measure.
* `SymplecticGeometry.ComplexL2Form.isClosed_ofType`: the forms of type `(p,q)` form a closed
  subspace, hence a Hilbert space.
* `SymplecticGeometry.mem_graph_weakDbar_iff`, `SymplecticGeometry.mem_graph_weakDbarOne_iff`:
  the graphs of the weak operators.
* `SymplecticGeometry.weakDbarOne_weakDbar`: `∂̄ ∂̄ = 0` for the weak operators.
* `SymplecticGeometry.hasWeakDbarOn_of_contMDiffOn`: the classical `∂̄` of a smooth function is
  its weak `∂̄`.
* `SymplecticGeometry.weakDbar_apply_of_contMDiffOn`: a function smooth near the compact closure
  of `Ω` is in the domain of `weakDbar`, with its classical `∂̄` as image.

## References

* [J.-P. Demailly, *Complex Analytic and Differential Geometry*][Demailly2012], Chapter VIII.
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter IV.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace SymplecticGeometry

section WeightedMeasure

variable {M : Type*} [MeasurableSpace M] {μ : Measure M} {Ω s : Set M}
  {ψ : M → ℝ}

/-- The measure `μ` restricted to `Ω`, with density `exp (-ψ)`: the measure of the weighted `L²`
spaces on `Ω` with weight `ψ`. -/
def weightedRestrict (μ : Measure M) (Ω : Set M) (ψ : M → ℝ) : Measure M :=
  (μ.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (Real.exp (-ψ x))

theorem weightedRestrict_def (μ : Measure M) (Ω : Set M) (ψ : M → ℝ) :
    weightedRestrict μ Ω ψ =
      (μ.restrict Ω).withDensity fun x ↦ ENNReal.ofReal (Real.exp (-ψ x)) :=
  (rfl)

/-- The weighted measure of a measurable set `s` is the integral of `exp (-ψ)` over `s ∩ Ω`. -/
theorem weightedRestrict_apply (hs : MeasurableSet s) :
    weightedRestrict μ Ω ψ s = ∫⁻ x in s ∩ Ω, ENNReal.ofReal (Real.exp (-ψ x)) ∂μ := by
  rw [weightedRestrict_def, withDensity_apply _ hs, Measure.restrict_restrict hs]

/-- For `Ω` measurable and `ψ` almost everywhere measurable on `Ω`, a set is null for the weighted
measure exactly when its part in `Ω` is null for `μ`. -/
theorem weightedRestrict_apply_eq_zero_iff (hΩ : MeasurableSet Ω)
    (hψ : AEMeasurable ψ (μ.restrict Ω)) :
    weightedRestrict μ Ω ψ s = 0 ↔ μ (s ∩ Ω) = 0 := by
  rw [weightedRestrict_def, withDensity_apply_eq_zero' (by fun_prop)]
  simp [Real.exp_pos, Measure.restrict_apply' hΩ]

/-- For `ψ` almost everywhere measurable on `Ω`, a property holds almost everywhere for the
weighted measure exactly when it holds at almost every point of `Ω` for `μ`. -/
theorem ae_weightedRestrict_iff (hψ : AEMeasurable ψ (μ.restrict Ω)) {P : M → Prop} :
    (∀ᵐ x ∂weightedRestrict μ Ω ψ, P x) ↔ ∀ᵐ x ∂μ.restrict Ω, P x := by
  rw [weightedRestrict_def, ae_withDensity_iff' (by fun_prop)]
  simp [Real.exp_pos]

/-- The weighted measure is absolutely continuous with respect to `μ` restricted to `Ω`. -/
theorem weightedRestrict_absolutelyContinuous : weightedRestrict μ Ω ψ ≪ μ.restrict Ω := by
  rw [weightedRestrict_def]
  exact withDensity_absolutelyContinuous _ _

/-- If `Ω` has finite measure and `ψ` is bounded below on `Ω`, the weighted measure is finite:
the density `exp (-ψ)` is bounded on `Ω`. -/
theorem isFiniteMeasure_weightedRestrict (hμΩ : μ Ω ≠ (∞ : ℝ≥0∞)) (hψ : BddBelow (ψ '' Ω)) :
    IsFiniteMeasure (weightedRestrict μ Ω ψ) := by
  obtain ⟨C, hC⟩ := hψ
  refine ⟨?_⟩
  rw [weightedRestrict_apply MeasurableSet.univ, univ_inter]
  calc ∫⁻ x in Ω, ENNReal.ofReal (Real.exp (-ψ x)) ∂μ
      ≤ ∫⁻ _ in Ω, ENNReal.ofReal (Real.exp (-C)) ∂μ :=
        setLIntegral_mono measurable_const fun x hx ↦
          ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (hC (mem_image_of_mem ψ hx))))
    _ = ENNReal.ofReal (Real.exp (-C)) * μ Ω := setLIntegral_const _ _
    _ < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμΩ.lt_top

variable [TopologicalSpace M]

/-- If `μ` charges every nonempty open set, the weighted measure charges every nonempty open
subset of `Ω`. -/
theorem weightedRestrict_pos_of_isOpen [μ.IsOpenPosMeasure] (hΩ : MeasurableSet Ω)
    (hψ : AEMeasurable ψ (μ.restrict Ω)) {U : Set M} (hU : IsOpen U) (hne : U.Nonempty)
    (hUΩ : U ⊆ Ω) : 0 < weightedRestrict μ Ω ψ U := by
  rw [pos_iff_ne_zero, Ne, weightedRestrict_apply_eq_zero_iff hΩ hψ, inter_eq_left.2 hUΩ]
  exact hU.measure_ne_zero μ hne

variable [OpensMeasurableSpace M]

/-- If `μ` is locally finite, every compact subset of `Ω` has finite weighted measure: the weight
`exp (-ψ)` is bounded on a neighbourhood of finite measure of it. -/
theorem weightedRestrict_lt_top_of_isCompact [IsLocallyFiniteMeasure μ] (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) {K : Set M} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    weightedRestrict μ Ω ψ K < (∞ : ℝ≥0∞) := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image (hψ.neg.mono hKΩ)
  obtain ⟨U, hKU, hU, hμU⟩ := hK.exists_open_superset_measure_lt_top μ
  set W := U ∩ (Ω ∩ (fun x ↦ -ψ x) ⁻¹' Iio (C + 1))
  have hW : IsOpen W := hU.inter (hψ.neg.isOpen_inter_preimage hΩ isOpen_Iio)
  have hKW : K ⊆ W := fun x hx ↦
    ⟨hKU hx, hKΩ hx, (hC (mem_image_of_mem _ hx)).trans_lt (lt_add_one C)⟩
  calc weightedRestrict μ Ω ψ K ≤ weightedRestrict μ Ω ψ W := measure_mono hKW
    _ = ∫⁻ x in W ∩ Ω, ENNReal.ofReal (Real.exp (-ψ x)) ∂μ :=
      weightedRestrict_apply hW.measurableSet
    _ ≤ ∫⁻ _ in W ∩ Ω, ENNReal.ofReal (Real.exp (C + 1)) ∂μ :=
      setLIntegral_mono measurable_const fun x hx ↦
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 hx.1.2.2.le)
    _ = ENNReal.ofReal (Real.exp (C + 1)) * μ (W ∩ Ω) := setLIntegral_const _ _
    _ < (∞ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono (inter_subset_left.trans inter_subset_left)).trans_lt hμU)

end WeightedMeasure

section OfType

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  {J : TauCeti.SmoothAlmostComplexStructure I M} {p q : ℕ} {μ : Measure M}

namespace ComplexL2Form

variable (J p q μ) in
/-- The square-integrable complex-valued forms of type `(p,q)` for the almost complex structure
`J` and the measure `μ`: the classes in `ComplexL2Form I M (p + q) μ` whose value at almost
every point `x` has type `(p,q)` for the complex structure `J x` of the tangent space. -/
def ofType : Submodule ℂ (ComplexL2Form I M (p + q) μ) where
  carrier := {f | ∀ᵐ x ∂μ, ((WithHermitianGram.toWithHermitianGram I M (p + q) x).symm
    (f x)).IsOfType (J.toEndomorphism x) p q}
  add_mem' {f g} hf hg := by
    filter_upwards [hf, hg, TauCeti.LpSection.coeFn_add f g] with x hfx hgx h
    simpa only [Set.mem_ofPred_eq, h, map_add] using hfx.add hgx
  zero_mem' := by
    filter_upwards [ComplexL2Form.coeFn_zero I M (p + q) μ] with x h
    simp [h]
  smul_mem' c f hf := by
    filter_upwards [hf, TauCeti.LpSection.coeFn_smul f c] with x hfx h
    simpa only [Set.mem_ofPred_eq, h, map_smul] using hfx.smul c

/-- A square-integrable form lies in `ofType J p q μ` exactly when its value at almost every
point has type `(p,q)`. -/
theorem mem_ofType_iff {f : ComplexL2Form I M (p + q) μ} :
    f ∈ ofType J p q μ ↔ ∀ᵐ x ∂μ, ((WithHermitianGram.toWithHermitianGram I M (p + q) x).symm
      (f x)).IsOfType (J.toEndomorphism x) p q :=
  Iff.rfl

variable (J p q μ) in
/-- The square-integrable forms of type `(p,q)` form a closed subspace. -/
theorem isClosed_ofType : IsClosed (ofType J p q μ : Set (ComplexL2Form I M (p + q) μ)) :=
  TauCeti.LpSection.isClosed_setOf_ae_mem fun x ↦
    (ContinuousAlternatingMap.isClosed_setOf_isOfType (J.toEndomorphism x) (p + q) p q).preimage
      (WithHermitianGram.toWithHermitianGram I M (p + q) x).symm.continuous

/-- The square-integrable forms of type `(p,q)` form a Hilbert space. -/
instance : CompleteSpace (ofType J p q μ) :=
  (isClosed_ofType J p q μ).completeSpace_coe

/-- A square-integrable form of type `(p,q)` for `μ` is zero if its values agree `μ`-almost
everywhere with those of a rough form `f'` that vanishes `ν`-almost everywhere, for a measure `ν`
with `μ ≪ ν`. -/
theorem ofType_eq_zero_of_ae {ν : Measure M} (hμν : μ ≪ ν) {f : ofType J p q μ}
    {f' : TauCeti.RoughForm I M ℂ (p + q)}
    (hf : ∀ᵐ x ∂μ, (WithHermitianGram.toWithHermitianGram I M (p + q) x).symm (f.val x) = f' x)
    (h0 : ∀ᵐ x ∂ν, f' x = 0) : f = 0 := by
  refine Subtype.ext ((TauCeti.LpSection.ext_iff _ _).2 ?_)
  filter_upwards [hf, hμν.ae_le h0,
    ComplexL2Form.coeFn_zero I M (p + q) μ] with x h₁ h₂ h₃
  rw [Submodule.coe_zero, h₃]
  exact (WithHermitianGram.toWithHermitianGram I M (p + q) x).symm.injective
    (h₁.trans (h₂.trans (map_zero _).symm))

end ComplexL2Form

namespace complexCompactlySupportedForms

/-- The class of a compactly supported smooth form of type `(p,q)` is a square-integrable form of
type `(p,q)`. -/
theorem toComplexL2Form_mem_ofType [IsFiniteMeasureOnCompacts μ]
    {α : complexCompactlySupportedForms I M (p + q)} (hα : α.val.IsOfType J p q) :
    toComplexL2Form I M (p + q) μ α ∈ ComplexL2Form.ofType J p q μ := by
  filter_upwards [coeFn_toComplexL2Form α] with x hx
  rw [hx, ContinuousLinearEquiv.symm_apply_apply]
  exact hα.apply x

end complexCompactlySupportedForms

end OfType

end SymplecticGeometry

namespace TauCeti

section ChartAE

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {Ω : Set M}

/-- A property holds at almost every point of an open set `Ω` for the Riemannian volume exactly
when, in every preferred chart, it holds at the inverse image of almost every point of the chart
image of `Ω`, for a Haar measure `ν` on the model. -/
theorem ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm (ν : Measure E)
    [ν.IsAddHaarMeasure] (hΩ : IsOpen Ω) {P : M → Prop} :
    (∀ᵐ p ∂(riemannianVolume I M).restrict Ω, P p) ↔
      ∀ x : M, ∀ᵐ y ∂ν.restrict ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω),
        P ((extChartAt I x).symm y) := by
  rw [ae_restrict_iff' hΩ.measurableSet]
  rw [ae_riemannianVolume, Manifold.ae_iff_of_isAddHaarMeasure ν]
  refine forall_congr' fun x ↦ ?_
  rw [ae_restrict_iff' (isOpen_extChartAt_target_inter_preimage hΩ _).measurableSet]
  exact Filter.eventually_congr
    (ae_of_all _ fun y ↦ ⟨fun h hy ↦ h hy.1 hy.2, fun h h1 h2 ↦ h ⟨h1, h2⟩⟩)

end ChartAE

end TauCeti

namespace SymplecticGeometry

open TauCeti

section WeakDbar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable (Ω : Set M) in
/-- `u` has the weak `∂̄` `f` on `Ω`: in the preferred chart `φ = extChartAt 𝓘(ℝ, E) x` at every
point `x`, on the chart image `D = φ.target ∩ φ.symm ⁻¹' Ω` of `Ω`, the reading `u ∘ φ.symm` of
`u` and the evaluations of the pullback of the `1`-form `f` by `φ.symm` are locally integrable for
Haar measure, and `∫_D (u ∘ φ.symm) ∂̄θ(v) = -∫_D (φ.symm)^* f (v) θ` for every vector `v` and every
smooth `θ : E → ℂ` with compact support in `D`. -/
def HasWeakDbarOn (u : M → ℂ) (f : RoughForm 𝓘(ℝ, E) M ℂ 1) : Prop :=
  ∀ x : M, ∀ v : E,
    LocallyIntegrableOn (fun y ↦ u ((extChartAt 𝓘(ℝ, E) x).symm y))
      ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω)
      (Module.finBasis ℝ E).addHaar ∧
    LocallyIntegrableOn (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm
        (range 𝓘(ℝ, E)) f y ![v])
      ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω)
      (Module.finBasis ℝ E).addHaar ∧
    ∀ θ : E → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω →
      ∫ y in (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω,
          u ((extChartAt 𝓘(ℝ, E) x).symm y) * conjWirtingerDeriv θ y v
            ∂(Module.finBasis ℝ E).addHaar =
        -∫ y in (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω,
          mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) f y ![v] *
            θ y ∂(Module.finBasis ℝ E).addHaar

variable (Ω : Set M) in
/-- The `1`-form `f` has the weak `∂̄` `h` on `Ω`: in the preferred chart `φ = extChartAt 𝓘(ℝ, E) x`
at every point `x`, on the chart image `D = φ.target ∩ φ.symm ⁻¹' Ω` of `Ω`, the evaluations of
the pullbacks `f'` and `h'` of `f` and of the `2`-form `h` by `φ.symm` are locally integrable for
Haar measure, and `∫_D (f'(w) ∂̄θ(v) - f'(v) ∂̄θ(w)) = -∫_D h'(v, w) θ` for all vectors `v`, `w`
and every smooth `θ : E → ℂ` with compact support in `D`. -/
def HasWeakDbarOneOn (f : RoughForm 𝓘(ℝ, E) M ℂ 1) (h : RoughForm 𝓘(ℝ, E) M ℂ 2) : Prop :=
  ∀ x : M, ∀ v w : E,
    LocallyIntegrableOn (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm
        (range 𝓘(ℝ, E)) f y ![v])
      ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω)
      (Module.finBasis ℝ E).addHaar ∧
    LocallyIntegrableOn (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm
        (range 𝓘(ℝ, E)) h y ![v, w])
      ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω)
      (Module.finBasis ℝ E).addHaar ∧
    ∀ θ : E → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω →
      ∫ y in (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω,
          (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) f y ![w] *
              conjWirtingerDeriv θ y v -
            mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) f y ![v] *
              conjWirtingerDeriv θ y w) ∂(Module.finBasis ℝ E).addHaar =
        -∫ y in (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω,
          mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) h y
            ![v, w] * θ y ∂(Module.finBasis ℝ E).addHaar

/-! ### Closure properties of the weak equations -/

section Equations

variable {Ω : Set M}

/-- The weak equation `∂̄u = f` is additive. -/
theorem HasWeakDbarOn.add {u₁ u₂ : M → ℂ} {f₁ f₂ : RoughForm 𝓘(ℝ, E) M ℂ 1}
    (h₁ : HasWeakDbarOn Ω u₁ f₁) (h₂ : HasWeakDbarOn Ω u₂ f₂) :
    HasWeakDbarOn Ω (u₁ + u₂) (f₁ + f₂) := by
  intro x v
  obtain ⟨a₁, b₁, c₁⟩ := h₁ x v
  obtain ⟨a₂, b₂, c₂⟩ := h₂ x v
  simp only [mpullbackWithin_add, Pi.add_apply, ContinuousAlternatingMap.add_apply]
  refine ⟨a₁.add a₂, b₁.add b₂, fun θ hθ hθc hθD ↦ ?_⟩
  simp only [add_mul]
  rw [integral_add (a₁.integrable_mul_conjWirtingerDeriv (hθ.of_le (by simp)) hθc hθD v)
      (a₂.integrable_mul_conjWirtingerDeriv (hθ.of_le (by simp)) hθc hθD v),
    integral_add (by exact (b₁.integrable_smul_right_of_hasCompactSupport
        hθ.continuous.continuousOn hθc hθD).restrict)
      (by exact (b₂.integrable_smul_right_of_hasCompactSupport
        hθ.continuous.continuousOn hθc hθD).restrict),
    c₁ θ hθ hθc hθD, c₂ θ hθ hθc hθD, neg_add]

/-- The weak equation `∂̄u = f` is homogeneous. -/
theorem HasWeakDbarOn.const_smul {u : M → ℂ} {f : RoughForm 𝓘(ℝ, E) M ℂ 1}
    (h : HasWeakDbarOn Ω u f) (c : ℂ) : HasWeakDbarOn Ω (c • u) (c • f) := by
  intro x v
  obtain ⟨a, b, hc⟩ := h x v
  simp only [mpullbackWithin_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  refine ⟨a.smul c, b.smul c, fun θ hθ hθc hθD ↦ ?_⟩
  simp only [mul_assoc, integral_const_mul, hc θ hθ hθc hθD, mul_neg]

/-- The weak equation `∂̄ 0 = 0`. -/
theorem hasWeakDbarOn_zero : HasWeakDbarOn Ω (0 : M → ℂ) (0 : RoughForm 𝓘(ℝ, E) M ℂ 1) := by
  intro x v
  simp only [mpullbackWithin_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_mul,
    integral_zero, neg_zero]
  exact ⟨integrableOn_zero.locallyIntegrableOn, integrableOn_zero.locallyIntegrableOn,
    fun _ _ _ _ ↦ trivial⟩

/-- The weak equation `∂̄f = h` for `1`-forms is additive. -/
theorem HasWeakDbarOneOn.add {f₁ f₂ : RoughForm 𝓘(ℝ, E) M ℂ 1}
    {h₁ h₂ : RoughForm 𝓘(ℝ, E) M ℂ 2} (H₁ : HasWeakDbarOneOn Ω f₁ h₁)
    (H₂ : HasWeakDbarOneOn Ω f₂ h₂) : HasWeakDbarOneOn Ω (f₁ + f₂) (h₁ + h₂) := by
  intro x v w
  obtain ⟨a₁, b₁, c₁⟩ := H₁ x v w
  obtain ⟨a₂, b₂, c₂⟩ := H₂ x v w
  obtain ⟨a₁', -, -⟩ := H₁ x w v
  obtain ⟨a₂', -, -⟩ := H₂ x w v
  simp only [mpullbackWithin_add, Pi.add_apply, ContinuousAlternatingMap.add_apply]
  refine ⟨a₁.add a₂, b₁.add b₂, fun θ hθ hθc hθD ↦ ?_⟩
  have i₁ := (a₁'.integrable_mul_conjWirtingerDeriv (hθ.of_le (by simp)) hθc hθD v).sub
    (a₁.integrable_mul_conjWirtingerDeriv (hθ.of_le (by simp)) hθc hθD w)
  have i₂ := (a₂'.integrable_mul_conjWirtingerDeriv (hθ.of_le (by simp)) hθc hθD v).sub
    (a₂.integrable_mul_conjWirtingerDeriv (hθ.of_le (by simp)) hθc hθD w)
  simp only [add_mul, add_sub_add_comm]
  rw [integral_add (by exact i₁) (by exact i₂),
    integral_add (by exact (b₁.integrable_smul_right_of_hasCompactSupport
        hθ.continuous.continuousOn hθc hθD).restrict)
      (by exact (b₂.integrable_smul_right_of_hasCompactSupport
        hθ.continuous.continuousOn hθc hθD).restrict),
    c₁ θ hθ hθc hθD, c₂ θ hθ hθc hθD, neg_add]

/-- The weak equation `∂̄f = h` for `1`-forms is homogeneous. -/
theorem HasWeakDbarOneOn.const_smul {f : RoughForm 𝓘(ℝ, E) M ℂ 1}
    {h : RoughForm 𝓘(ℝ, E) M ℂ 2} (H : HasWeakDbarOneOn Ω f h) (c : ℂ) :
    HasWeakDbarOneOn Ω (c • f) (c • h) := by
  intro x v w
  obtain ⟨a, b, hc⟩ := H x v w
  simp only [mpullbackWithin_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul]
  refine ⟨a.smul c, b.smul c, fun θ hθ hθc hθD ↦ ?_⟩
  simp only [mul_assoc, ← mul_sub, integral_const_mul, hc θ hθ hθc hθD, mul_neg]

/-- The weak equation `∂̄ 0 = 0` for `1`-forms. -/
theorem hasWeakDbarOneOn_zero :
    HasWeakDbarOneOn Ω (0 : RoughForm 𝓘(ℝ, E) M ℂ 1) (0 : RoughForm 𝓘(ℝ, E) M ℂ 2) := by
  intro x v w
  simp only [mpullbackWithin_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_mul,
    sub_zero, integral_zero, neg_zero]
  exact ⟨integrableOn_zero.locallyIntegrableOn, integrableOn_zero.locallyIntegrableOn,
    fun _ _ _ _ ↦ trivial⟩

/-- **`∂̄ ∂̄ = 0` weakly.** If `∂̄u = f` weakly on `Ω`, then `∂̄f = 0` weakly on `Ω`: tested
against `θ`, the weak equation for `f` is the weak equation for `u` tested against the conjugate
Wirtinger derivatives of `θ`, whose second derivatives commute. -/
theorem HasWeakDbarOn.hasWeakDbarOneOn_zero {u : M → ℂ} {f : RoughForm 𝓘(ℝ, E) M ℂ 1}
    (h : HasWeakDbarOn Ω u f) : HasWeakDbarOneOn Ω f 0 := by
  intro x v w
  obtain ⟨-, hfv, hv⟩ := h x v
  obtain ⟨-, hfw, hw⟩ := h x w
  simp only [mpullbackWithin_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_mul,
    integral_zero, neg_zero]
  refine ⟨hfv, integrableOn_zero.locallyIntegrableOn, fun θ hθ hθc hθD ↦ ?_⟩
  have hθ' (z : E) : ContDiff ℝ ∞ fun y ↦ conjWirtingerDeriv θ y z :=
    contDiff_iff_contDiffAt.2 fun y ↦ hθ.contDiffAt.conjWirtingerDeriv_apply (by simp) z
  have hθD' (z : E) : tsupport (fun y ↦ conjWirtingerDeriv θ y z) ⊆ _ :=
    (tsupport_conjWirtingerDeriv_apply_subset θ z).trans hθD
  have key₁ := hw _ (hθ' v) (hθc.conjWirtingerDeriv_apply v) (hθD' v)
  have key₂ := hv _ (hθ' w) (hθc.conjWirtingerDeriv_apply w) (hθD' w)
  rw [integral_sub (hfw.integrable_mul_conjWirtingerDeriv (hθ.of_le (by simp)) hθc hθD v)
    (hfv.integrable_mul_conjWirtingerDeriv (hθ.of_le (by simp)) hθc hθD w), sub_eq_zero,
    ← neg_inj, ← key₁, ← key₂]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp only [conjWirtingerDeriv_conjWirtingerDeriv_comm ((hθ.of_le (by simp)).contDiffAt) v w]

end Equations

/-! ### Changing the readings on null sets, and uniqueness of the weak `∂̄` -/

section Metric

variable [IsManifold 𝓘(ℝ, E) 1 M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {Ω : Set M}

/-- Forms that agree almost everywhere on `Ω` have pullbacks by the inverse chart that agree
almost everywhere on the chart image of `Ω`. -/
theorem ae_mpullbackWithin_extChartAt_symm_eq {k : ℕ} (hΩ : IsOpen Ω)
    {f f' : RoughForm 𝓘(ℝ, E) M ℂ k}
    (hf : ∀ᵐ p ∂(riemannianVolume 𝓘(ℝ, E) M).restrict Ω, f' p = f p) (x : M) (v : Fin k → E) :
    ∀ᵐ y ∂(Module.finBasis ℝ E).addHaar.restrict
        ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω),
      mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) f' y v =
        mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) f y v :=
  ((ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm (I := 𝓘(ℝ, E)) _
    hΩ).1 hf x).mono
    fun y hy ↦ (mpullbackWithin_apply _ _ f' y v).trans ((congrArg (fun A ↦ A fun i ↦
      mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) y (v i)) hy).trans
        (mpullbackWithin_apply _ _ f y v).symm)

/-- The weak equation `∂̄u = f` only depends on `u` and `f` up to null sets of `Ω`. -/
theorem HasWeakDbarOn.congr_ae (hΩ : IsOpen Ω) {u u' : M → ℂ} {f f' : RoughForm 𝓘(ℝ, E) M ℂ 1}
    (h : HasWeakDbarOn Ω u f) (hu : ∀ᵐ p ∂(riemannianVolume 𝓘(ℝ, E) M).restrict Ω, u' p = u p)
    (hf : ∀ᵐ p ∂(riemannianVolume 𝓘(ℝ, E) M).restrict Ω, f' p = f p) :
    HasWeakDbarOn Ω u' f' := by
  intro x v
  obtain ⟨h₁, h₂, h₃⟩ := h x v
  have hu' := (ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm
    (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E).addHaar hΩ).1 hu x
  have hf' := ae_mpullbackWithin_extChartAt_symm_eq hΩ hf x ![v]
  refine ⟨(locallyIntegrableOn_congr hu').2 h₁, (locallyIntegrableOn_congr hf').2 h₂,
    fun θ hθ hθc hθD ↦ ?_⟩
  refine (integral_congr_ae ?_).trans ((h₃ θ hθ hθc hθD).trans
    (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hu'] with y hy
    rw [hy]
  · filter_upwards [hf'] with y hy
    exact (congrArg (· * θ y) hy).symm

/-- The weak equation `∂̄f = h` for `1`-forms only depends on `f` and `h` up to null sets of
`Ω`. -/
theorem HasWeakDbarOneOn.congr_ae (hΩ : IsOpen Ω) {f f' : RoughForm 𝓘(ℝ, E) M ℂ 1}
    {h h' : RoughForm 𝓘(ℝ, E) M ℂ 2} (H : HasWeakDbarOneOn Ω f h)
    (hf : ∀ᵐ p ∂(riemannianVolume 𝓘(ℝ, E) M).restrict Ω, f' p = f p)
    (hh : ∀ᵐ p ∂(riemannianVolume 𝓘(ℝ, E) M).restrict Ω, h' p = h p) :
    HasWeakDbarOneOn Ω f' h' := by
  intro x v w
  obtain ⟨h₁, h₂, h₃⟩ := H x v w
  have hfv := ae_mpullbackWithin_extChartAt_symm_eq hΩ hf x ![v]
  have hfw := ae_mpullbackWithin_extChartAt_symm_eq hΩ hf x ![w]
  have hh' := ae_mpullbackWithin_extChartAt_symm_eq hΩ hh x ![v, w]
  refine ⟨(locallyIntegrableOn_congr hfv).2 h₁, (locallyIntegrableOn_congr hh').2 h₂,
    fun θ hθ hθc hθD ↦ ?_⟩
  refine (integral_congr_ae ?_).trans ((h₃ θ hθ hθc hθD).trans
    (congrArg Neg.neg (integral_congr_ae ?_)))
  · filter_upwards [hfv, hfw] with y hyv hyw
    exact congrArg₂ (fun a b : ℂ ↦ a * conjWirtingerDeriv θ y v - b * conjWirtingerDeriv θ y w)
      hyw hyv
  · filter_upwards [hh'] with y hy
    exact (congrArg (· * θ y) hy).symm

/-- A `k`-form whose pullbacks by the inverse charts are locally integrable and integrate to zero
against every test function on the chart images of an open set `Ω` vanishes almost everywhere on
`Ω`. -/
theorem ae_eq_zero_of_forall_integral_mpullbackWithin_mul_eq_zero (hΩ : IsOpen Ω) {k : ℕ}
    {f : RoughForm 𝓘(ℝ, E) M ℂ k}
    (hf : ∀ (x : M) (v : Fin k → E), LocallyIntegrableOn
      (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) f y v)
      ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω)
      (Module.finBasis ℝ E).addHaar)
    (h : ∀ (x : M) (v : Fin k → E) (θ : E → ℂ), ContDiff ℝ ∞ θ → HasCompactSupport θ →
      tsupport θ ⊆ (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω →
      ∫ y in (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω,
          mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) f y v *
            θ y ∂(Module.finBasis ℝ E).addHaar = 0) :
    ∀ᵐ p ∂(riemannianVolume 𝓘(ℝ, E) M).restrict Ω, f p = 0 := by
  rw [ae_restrict_riemannianVolume_iff_forall_ae_restrict_extChartAt_symm
    (I := 𝓘(ℝ, E)) (Module.finBasis ℝ E).addHaar hΩ]
  intro x
  have hD := isOpen_extChartAt_target_inter_preimage (I := 𝓘(ℝ, E)) hΩ x
  set b := Module.finBasis ℝ E
  -- The pullback vanishes almost everywhere on the families of basis vectors.
  have hb : ∀ σ : Fin k → Fin (Module.finrank ℝ E), ∀ᵐ y ∂b.addHaar.restrict
      ((extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω),
      mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) f y
        (fun i ↦ b (σ i)) = 0 := by
    intro σ
    rw [ae_restrict_iff' hD.measurableSet]
    refine hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf x _) fun g hg hgc hgD ↦ ?_
    have hg' : ContDiff ℝ ∞ fun y ↦ (g y : ℂ) := Complex.ofRealCLM.contDiff.comp hg
    have := h x (fun i ↦ b (σ i)) _ hg' (hgc.comp_left Complex.ofReal_zero)
      ((tsupport_comp_subset Complex.ofReal_zero g).trans hgD)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hgD h)]] at this
    simpa only [Complex.real_smul, mul_comm] using this
  filter_upwards [ae_all_iff.2 hb, ae_restrict_mem hD.measurableSet] with y hy hyD
  obtain ⟨L, hL⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓘(ℝ, E)) hyD.1
  have h0 : mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) f y =
      0 := by
    refine ContinuousAlternatingMap.toAlternatingMap_injective (b.ext_alternating fun σ _ ↦ ?_)
    exact hy σ
  ext v
  have h1 : f ((extChartAt 𝓘(ℝ, E) x).symm y) (fun i ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
      (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) y (L.symm (v i))) = 0 :=
    (mpullbackWithin_apply _ _ f y _).symm.trans (congrArg (fun A ↦ A fun i ↦ L.symm (v i)) h0)
  have h2 : (fun i ↦ mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) y
      (L.symm (v i))) = v :=
    funext fun i ↦ by rw [← hL]; exact L.apply_symm_apply (v i)
  rw [h2] at h1
  exact h1

end Metric

/-! ### The weak `∂̄` operators -/

section Operators

variable [IsManifold 𝓘(ℂ, E) ∞ M]

local instance : IsManifold 𝓘(ℝ, E) ∞ M :=
  IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)

/-- **The classical `∂̄` is a weak `∂̄`.** A function `F` smooth on an open set `Ω` of a complex
manifold satisfies the weak equation `∂̄F = f` on `Ω` for every `1`-form `f` that agrees on `Ω`
with its classical `∂̄`: `f x ![v] = ∂̄F x (v)` for `x ∈ Ω`. In a chart, the pullback of `∂̄F` by
the holomorphic inverse chart is the conjugate Wirtinger derivative of the reading of `F`, and the
weak equation is integration by parts against the test function. -/
theorem hasWeakDbarOn_of_contMDiffOn {Ω : Set M} (hΩ : IsOpen Ω) {F : M → ℂ}
    (hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F Ω) {f : RoughForm 𝓘(ℝ, E) M ℂ 1}
    (hf : ∀ x ∈ Ω, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      f x ![v] = (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction F x v) :
    HasWeakDbarOn Ω F f := by
  intro x v
  set φ := extChartAt 𝓘(ℝ, E) x
  set D := φ.target ∩ φ.symm ⁻¹' Ω
  have hD : IsOpen D := isOpen_extChartAt_target_inter_preimage hΩ x
  -- The reading of `F` in the chart is smooth on the chart image of `Ω`.
  have hG : ContDiffOn ℝ ∞ (F ∘ φ.symm) D := contMDiffOn_iff_contDiffOn.1
    (hF.comp ((contMDiffOn_extChartAt_symm x).mono inter_subset_left) fun _ hy ↦ hy.2)
  have hGa {y : E} (hy : y ∈ D) : ContDiffAt ℝ ∞ (F ∘ φ.symm) y := hG.contDiffAt (hD.mem_nhds hy)
  -- There, the pullback of `f` is the conjugate Wirtinger derivative of the reading of `F`.
  have hpull : EqOn (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) f y ![v])
      (fun y ↦ conjWirtingerDeriv (F ∘ φ.symm) y v) D := by
    intro y hy
    have hhol : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) φ.symm y :=
      (mdifferentiableOn_extChartAt_symm (I := 𝓘(ℂ, E)) (x := x) y hy.1).mdifferentiableAt
        ((isOpen_extChartAt_target x).mem_nhds hy.1)
    have hFd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) F (φ.symm y) :=
      (hF.contMDiffAt (hΩ.mem_nhds hy.2)).mdifferentiableAt (by simp)
    dsimp only
    rw [conjWirtingerDeriv_comp_apply_of_mdifferentiableAt hhol hFd, ← hf _ hy.2,
      mpullbackWithin_apply]
    congr 1
    ext i
    fin_cases i
    simp [mfderivWithin_univ]
  have hcont : ContinuousOn (fun y ↦ conjWirtingerDeriv (F ∘ φ.symm) y v) D := fun y hy ↦
    ((hGa hy).conjWirtingerDeriv_apply (m := 0) (by simp) v).continuousAt.continuousWithinAt
  refine ⟨hG.continuousOn.locallyIntegrableOn hD.measurableSet,
    (hcont.congr hpull).locallyIntegrableOn hD.measurableSet, fun θ hθ hθc hθD ↦ ?_⟩
  rw [setIntegral_congr_fun hD.measurableSet fun y hy ↦ congrArg (· * θ y) (hpull hy),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp [conjWirtingerDeriv_of_notMem_tsupport fun h ↦ hy (hθD h)],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hθD h)]]
  simpa only [Function.comp_def, mul_comm (θ _)] using
    integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul (μ := (Module.finBasis ℝ E).addHaar)
      (fun z hz ↦ (hGa (hθD hz)).of_le (by simp)) (hθ.of_le (by simp)) hθc v

variable [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {Ω : Set M}
  {ψ₁ ψ₂ ψ₃ : M → ℝ}

variable (Ω ψ₁ ψ₂) in
/-- The graph of the weak `∂̄` from functions to `(0,1)`-forms: the pairs of classes with
representatives that satisfy the weak equation `HasWeakDbarOn`. -/
private def weakDbarGraph : Submodule ℂ
    (Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁) ×
      ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)) where
  carrier := {p | ∃ (u : M → ℂ) (f : RoughForm 𝓘(ℝ, E) M ℂ 1),
    ⇑p.1 =ᵐ[weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁] u ∧
    (∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
        (p.2.val x) = f x) ∧
    HasWeakDbarOn Ω u f}
  add_mem' := by
    rintro ⟨u₁, f₁⟩ ⟨u₂, f₂⟩ ⟨u, f, hu, hf, h⟩ ⟨u', f', hu', hf', h'⟩
    refine ⟨u + u', f + f', (Lp.coeFn_add _ _).trans (hu.add hu'), ?_, h.add h'⟩
    filter_upwards [hf, hf', TauCeti.LpSection.coeFn_add f₁.val f₂.val] with x h₁ h₂ h₃
    simp only [Prod.snd_add, Submodule.coe_add, h₃, map_add, h₁, h₂, Pi.add_apply]
  zero_mem' := by
    refine ⟨0, 0, Lp.coeFn_zero _ _ _, ?_, hasWeakDbarOn_zero⟩
    filter_upwards [ComplexL2Form.coeFn_zero 𝓘(ℝ, E) M (0 + 1)
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)] with x hx
    simp [hx]
  smul_mem' := by
    rintro c ⟨u₁, f₁⟩ ⟨u, f, hu, hf, h⟩
    refine ⟨c • u, c • f, (Lp.coeFn_smul _ _).trans (hu.const_smul c), ?_, h.const_smul c⟩
    filter_upwards [hf, TauCeti.LpSection.coeFn_smul f₁.val c] with x h₁ h₂
    simp only [Prod.smul_snd, Submodule.coe_smul, h₂, map_smul, h₁, Pi.smul_apply]

variable (Ω ψ₂ ψ₃) in
/-- The graph of the weak `∂̄` from `(0,1)`-forms to `(0,2)`-forms: the pairs of classes with
representatives that satisfy the weak equation `HasWeakDbarOneOn`. -/
private def weakDbarOneGraph : Submodule ℂ
    (ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂) ×
      ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 2
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃)) where
  carrier := {p | ∃ (f : RoughForm 𝓘(ℝ, E) M ℂ 1) (h : RoughForm 𝓘(ℝ, E) M ℂ 2),
    (∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂,
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
        (p.1.val x) = f x) ∧
    (∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃,
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
        (p.2.val x) = h x) ∧
    HasWeakDbarOneOn Ω f h}
  add_mem' := by
    rintro ⟨f₁, h₁⟩ ⟨f₂, h₂⟩ ⟨f, h, hf, hh, H⟩ ⟨f', h', hf', hh', H'⟩
    refine ⟨f + f', h + h', ?_, ?_, H.add H'⟩
    · filter_upwards [hf, hf', TauCeti.LpSection.coeFn_add f₁.val f₂.val] with x e₁ e₂ e₃
      simp only [Prod.fst_add, Submodule.coe_add, e₃, map_add, e₁, e₂, Pi.add_apply]
    · filter_upwards [hh, hh', TauCeti.LpSection.coeFn_add h₁.val h₂.val] with x e₁ e₂ e₃
      simp only [Prod.snd_add, Submodule.coe_add, e₃, map_add, e₁, e₂, Pi.add_apply]
  zero_mem' := by
    refine ⟨0, 0, ?_, ?_, hasWeakDbarOneOn_zero⟩
    · filter_upwards [ComplexL2Form.coeFn_zero 𝓘(ℝ, E) M (0 + 1)
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)] with x hx
      simp [hx]
    · filter_upwards [ComplexL2Form.coeFn_zero 𝓘(ℝ, E) M (0 + 2)
        (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃)] with x hx
      simp [hx]
  smul_mem' := by
    rintro c ⟨f₁, h₁⟩ ⟨f, h, hf, hh, H⟩
    refine ⟨c • f, c • h, ?_, ?_, H.const_smul c⟩
    · filter_upwards [hf, TauCeti.LpSection.coeFn_smul f₁.val c] with x e₁ e₂
      simp only [Prod.smul_fst, Submodule.coe_smul, e₂, map_smul, e₁, Pi.smul_apply]
    · filter_upwards [hh, TauCeti.LpSection.coeFn_smul h₁.val c] with x e₁ e₂
      simp only [Prod.smul_snd, Submodule.coe_smul, e₂, map_smul, e₁, Pi.smul_apply]

private theorem weakDbarGraph_snd_eq_zero (hΩ : IsOpen Ω)
    (hψ₁ : AEMeasurable ψ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) :
    ∀ p ∈ weakDbarGraph (E := E) Ω ψ₁ ψ₂, p.1 = 0 → p.2 = 0 := by
  rintro ⟨u₀, f₀⟩ ⟨u, f, hu, hf, h⟩ (rfl : u₀ = 0)
  have hu0 : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).restrict Ω, (0 : M → ℂ) x = u x :=
    (ae_weightedRestrict_iff hψ₁).1 ((Lp.coeFn_zero _ _ _).symm.trans hu)
  have h' := h.congr_ae hΩ hu0 (ae_of_all _ fun _ ↦ rfl)
  have hv (v : Fin 1 → E) : v = ![v 0] := funext fun i ↦ by fin_cases i; rfl
  refine ComplexL2Form.ofType_eq_zero_of_ae weightedRestrict_absolutelyContinuous hf
    (ae_eq_zero_of_forall_integral_mpullbackWithin_mul_eq_zero hΩ (fun x v ↦ ?_)
      fun x v θ hθ hθc hθD ↦ ?_)
  · rw [hv v]
    exact (h' x (v 0)).2.1
  · have := (h' x (v 0)).2.2 θ hθ hθc hθD
    simp only [Pi.zero_apply, zero_mul, integral_zero] at this
    rw [hv v]
    exact neg_eq_zero.1 this.symm

private theorem weakDbarOneGraph_snd_eq_zero (hΩ : IsOpen Ω)
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) :
    ∀ p ∈ weakDbarOneGraph (E := E) Ω ψ₂ ψ₃, p.1 = 0 → p.2 = 0 := by
  rintro ⟨f₀, h₀⟩ ⟨f, h, hf, hh, H⟩ (rfl : f₀ = 0)
  have hf0 : ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, E) M).restrict Ω,
      (0 : RoughForm 𝓘(ℝ, E) M ℂ 1) x = f x := by
    refine (ae_weightedRestrict_iff hψ₂).1 ?_
    filter_upwards [hf, ComplexL2Form.coeFn_zero 𝓘(ℝ, E) M (0 + 1)
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)] with x h₁ h₂
    rw [← h₁, Submodule.coe_zero, h₂, map_zero]
    rfl
  have H' := H.congr_ae hΩ hf0 (ae_of_all _ fun _ ↦ rfl)
  have hv (v : Fin 2 → E) : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  refine ComplexL2Form.ofType_eq_zero_of_ae weightedRestrict_absolutelyContinuous hh
    (ae_eq_zero_of_forall_integral_mpullbackWithin_mul_eq_zero hΩ (fun x v ↦ ?_)
      fun x v θ hθ hθc hθD ↦ ?_)
  · rw [hv v]
    exact (H' x (v 0) (v 1)).2.1
  · have := (H' x (v 0) (v 1)).2.2 θ hθ hθc hθD
    simp only [mpullbackWithin_zero, Pi.zero_apply, ContinuousAlternatingMap.coe_zero, zero_mul,
      sub_zero, integral_zero] at this
    rw [hv v]
    exact neg_eq_zero.1 this.symm

variable (E Ω ψ₁ ψ₂) in
/-- The **weak `∂̄`** from functions to `(0,1)`-forms on an open set `Ω` of a complex manifold
with a continuous Riemannian metric, between the weighted `L²` spaces of weights `ψ₁` and `ψ₂`
for the Riemannian volume: the maximal operator, whose graph consists of the pairs `(u, f)` with
`∂̄u = f` weakly in every chart (`HasWeakDbarOn`, `SymplecticGeometry.mem_graph_weakDbar_iff`).
It is meaningful for `Ω` open and weights almost everywhere measurable on `Ω`; otherwise its graph
need not be that of a linear map, and its values are junk. -/
def weakDbar : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁) →ₗ.[ℂ]
    ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂) :=
  (weakDbarGraph Ω ψ₁ ψ₂).toLinearPMap

variable (E Ω ψ₂ ψ₃) in
/-- The **weak `∂̄`** from `(0,1)`-forms to `(0,2)`-forms on an open set `Ω` of a complex manifold
with a continuous Riemannian metric, between the weighted `L²` spaces of weights `ψ₂` and `ψ₃`
for the Riemannian volume: the maximal operator, whose graph consists of the pairs `(f, h)` with
`∂̄f = h` weakly in every chart (`HasWeakDbarOneOn`,
`SymplecticGeometry.mem_graph_weakDbarOne_iff`). It is meaningful for `Ω` open and weights almost
everywhere measurable on `Ω`; otherwise its graph need not be that of a linear map, and its
values are junk. -/
def weakDbarOne : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂) →ₗ.[ℂ]
    ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 2
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃) :=
  (weakDbarOneGraph Ω ψ₂ ψ₃).toLinearPMap

/-- For `Ω` open and weights almost everywhere measurable on `Ω`, `(u, f)` lies in the graph of
the weak `∂̄` exactly when `∂̄u = f` weakly in every chart, for the representatives of the
classes `u` and `f`. -/
theorem mem_graph_weakDbar_iff (hΩ : IsOpen Ω)
    (hψ₁ : AEMeasurable ψ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    {u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)}
    {f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)} :
    (u, f) ∈ (weakDbar E Ω ψ₁ ψ₂).graph ↔
      HasWeakDbarOn Ω u fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
        (f.val x) := by
  rw [weakDbar, Submodule.toLinearPMap_graph_eq _ (weakDbarGraph_snd_eq_zero hΩ hψ₁)]
  refine ⟨fun ⟨u', f', hu, hf, h⟩ ↦ ?_, fun h ↦ ⟨_, _, ae_eq_refl _, ae_of_all _ fun _ ↦ rfl, h⟩⟩
  exact h.congr_ae hΩ ((ae_weightedRestrict_iff hψ₁).1 hu) ((ae_weightedRestrict_iff hψ₂).1 hf)

/-- For `Ω` open and weights almost everywhere measurable on `Ω`, `(f, h)` lies in the graph of
the weak `∂̄` on `(0,1)`-forms exactly when `∂̄f = h` weakly in every chart, for the
representatives of the classes `f` and `h`. -/
theorem mem_graph_weakDbarOne_iff (hΩ : IsOpen Ω)
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₃ : AEMeasurable ψ₃ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    {f : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 1
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂)}
    {h : ComplexL2Form.ofType (SmoothAlmostComplexStructure.ofComplexManifold E M) 0 2
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃)} :
    (f, h) ∈ (weakDbarOne E Ω ψ₂ ψ₃).graph ↔
      HasWeakDbarOneOn Ω
        (fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
          (f.val x))
        fun x ↦ (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 2) x).symm
          (h.val x) := by
  rw [weakDbarOne, Submodule.toLinearPMap_graph_eq _ (weakDbarOneGraph_snd_eq_zero hΩ hψ₂)]
  refine ⟨fun ⟨f', h', hf, hh, H⟩ ↦ ?_,
    fun H ↦ ⟨_, _, ae_of_all _ fun _ ↦ rfl, ae_of_all _ fun _ ↦ rfl, H⟩⟩
  exact H.congr_ae hΩ ((ae_weightedRestrict_iff hψ₂).1 hf) ((ae_weightedRestrict_iff hψ₃).1 hh)

/-- **`∂̄ ∂̄ = 0` for the weak operators.** For `Ω` open and weights `ψ₁`, `ψ₂` almost everywhere
measurable on `Ω`, the range of the weak `∂̄` on functions lies in the kernel of the weak `∂̄` on
`(0,1)`-forms. -/
theorem weakDbarOne_weakDbar (hΩ : IsOpen Ω)
    (hψ₁ : AEMeasurable ψ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) :
    LinearMap.range (weakDbar E Ω ψ₁ ψ₂).toFun ≤ (weakDbarOne E Ω ψ₂ ψ₃).ker := by
  rintro _ ⟨u, rfl⟩
  have hu := (mem_graph_weakDbar_iff hΩ hψ₁ hψ₂).1 ((weakDbar E Ω ψ₁ ψ₂).mem_graph u)
  have h0 : ((weakDbar E Ω ψ₁ ψ₂).toFun u, 0) ∈ (weakDbarOne E Ω ψ₂ ψ₃).graph := by
    rw [weakDbarOne, Submodule.toLinearPMap_graph_eq _ (weakDbarOneGraph_snd_eq_zero hΩ hψ₂)]
    refine ⟨_, 0, ae_of_all _ fun _ ↦ rfl, ?_, hu.hasWeakDbarOneOn_zero⟩
    filter_upwards [ComplexL2Form.coeFn_zero 𝓘(ℝ, E) M (0 + 2)
      (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₃)] with x hx
    rw [Submodule.coe_zero, hx, map_zero]
    rfl
  obtain ⟨y, hy₁, hy₂⟩ := (LinearPMap.mem_graph_iff _).1 h0
  exact Submodule.mem_map.2 ⟨y, hy₂, hy₁⟩

/-- **The weak `∂̄` of a function smooth near the closure.** Let `Ω` be an open set with compact
closure in a complex manifold with a continuous Riemannian metric, let the weights `ψ₁`, `ψ₂` be
continuous on `closure Ω`, and let `F` be smooth on an open set `U ⊇ closure Ω`. Then the class
`u` of `F` in the weighted `L²` space of weight `ψ₁` lies in the domain of `weakDbar E Ω ψ₁ ψ₂`,
and `weakDbar` sends it to the class of the classical `∂̄F`: at almost every point `x`, its value
on `v` is `∂̄F x (v)` (Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.dbarFunction`). -/
theorem weakDbar_apply_of_contMDiffOn [T2Space M] (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hψ₁ : ContinuousOn ψ₁ (closure Ω)) (hψ₂ : ContinuousOn ψ₂ (closure Ω)) {U : Set M}
    (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {F : M → ℂ}
    (hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F U) :
    ∃ (u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))
      (hu : u ∈ (weakDbar E Ω ψ₁ ψ₂).domain),
      u =ᵐ[weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁] F ∧
      ∀ᵐ x ∂weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂, ∀ v : TangentSpace 𝓘(ℝ, E) x,
        (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm
            ((weakDbar E Ω ψ₁ ψ₂ ⟨u, hu⟩).val x) ![v] =
          (SmoothAlmostComplexStructure.ofComplexManifold E M).dbarFunction F x v := by
  set μ := riemannianVolume 𝓘(ℝ, E) M
  set J := SmoothAlmostComplexStructure.ofComplexManifold E M
  -- A smooth cutoff `χ`, equal to `1` near `closure Ω`, with compact support in `U`.
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  obtain ⟨V, hV, hΩV, hVU, hVc⟩ := exists_open_between_and_isCompact_closure hΩc hU hΩU
  obtain ⟨χ, hχV, hχ1, -⟩ :=
    isClosed_closure.exists_contMDiffMap_tsupport_subset_eventually_eq_one 𝓘(ℝ, E) hV hΩV
  set G : M → ℂ := fun x ↦ χ x • F x
  have hGF : ∀ᶠ x in 𝓝ˢ (closure Ω), G x = F x := hχ1.mono fun x hx ↦ by simp [G, hx]
  have hGF' {x : M} (hx : x ∈ Ω) : G =ᶠ[𝓝 x] F :=
    hGF.filter_mono (nhds_le_nhdsSet (subset_closure hx))
  have hsupp : tsupport G ⊆ closure V := closure_mono fun x hx ↦ by
    by_contra h
    exact hx (by simp [G, image_eq_zero_of_notMem_tsupport fun h' ↦ h (hχV h')])
  have hGc : HasCompactSupport G := hVc.of_isClosed_subset (isClosed_tsupport _) hsupp
  have hGs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ G := contMDiff_of_tsupport fun x hx ↦
    χ.contMDiff.contMDiffAt.smul (hF.contMDiffAt (hU.mem_nhds (hVU (hsupp hx))))
  -- `∂̄ (χ F)`, a compactly supported smooth form of type `(0,1)`.
  set β : SmoothForm 𝓘(ℝ, E) M ℂ (0 + 1) := J.delBar (SmoothForm.ofFunction ⟨G, hGs⟩)
  have hG0 : (fun y ↦ (SmoothForm.ofFunction ⟨G, hGs⟩).val y 0) = G :=
    SmoothForm.ofFunction_apply_zero _
  have hβ (x : M) (v : TangentSpace 𝓘(ℝ, E) x) : β.val x ![v] = J.dbarFunction G x v := by
    rw [SmoothAlmostComplexStructure.delBar_apply_apply_eq_dbarFunction, hG0]
  have hβc : β ∈ complexCompactlySupportedForms 𝓘(ℝ, E) M (0 + 1) := by
    rw [mem_complexCompactlySupportedForms]
    refine hGc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx ↦ ?_)
      (isClosed_tsupport _))
    by_contra h
    refine hx ((ContinuousAlternatingMap.eq_zero_iff_forall_apply_fin_one _).2 fun v ↦ ?_)
    rw [hβ, (notMem_tsupport_iff_eventuallyEq.1 h).dbarFunction_eq,
      SmoothAlmostComplexStructure.dbarFunction_zero, zero_apply]
  -- The weighted measures are finite.
  have hμΩ : μ Ω ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono subset_closure).trans_lt hΩc.measure_lt_top).ne
  have := isFiniteMeasure_weightedRestrict hμΩ
    ((hΩc.bddBelow_image hψ₁).mono (image_mono subset_closure))
  have := isFiniteMeasure_weightedRestrict hμΩ
    ((hΩc.bddBelow_image hψ₂).mono (image_mono subset_closure))
  have hψ₁m : AEMeasurable ψ₁ (μ.restrict Ω) :=
    (hψ₁.mono subset_closure).aemeasurable hΩ.measurableSet
  have hψ₂m : AEMeasurable ψ₂ (μ.restrict Ω) :=
    (hψ₂.mono subset_closure).aemeasurable hΩ.measurableSet
  -- The classes of `χ F` and of `∂̄ (χ F)`.
  have hGm : MemLp G 2 (weightedRestrict μ Ω ψ₁) :=
    hGs.continuous.memLp_of_hasCompactSupport hGc
  set u := hGm.toLp G
  set f : ComplexL2Form.ofType J 0 1 (weightedRestrict μ Ω ψ₂) :=
    ⟨complexCompactlySupportedForms.toComplexL2Form 𝓘(ℝ, E) M (0 + 1)
      (weightedRestrict μ Ω ψ₂) ⟨β, hβc⟩,
      complexCompactlySupportedForms.toComplexL2Form_mem_ofType
        (SmoothForm.isOfType_zero_zero _ J).delBar⟩
  have huF : ∀ᵐ x ∂μ.restrict Ω, u x = F x := by
    refine (ae_weightedRestrict_iff hψ₁m).1 ?_
    filter_upwards [hGm.coeFn_toLp, (ae_weightedRestrict_iff hψ₁m).2
      (ae_restrict_mem hΩ.measurableSet)] with x h₁ h₂
    rw [h₁]
    exact (hGF' h₂).eq_of_nhds
  have hfβ : ∀ᵐ x ∂μ.restrict Ω,
      (WithHermitianGram.toWithHermitianGram 𝓘(ℝ, E) M (0 + 1) x).symm (f.val x) = β.val x := by
    refine (ae_weightedRestrict_iff hψ₂m).1 ?_
    filter_upwards [complexCompactlySupportedForms.coeFn_toComplexL2Form
      (μ := weightedRestrict μ Ω ψ₂) ⟨β, hβc⟩] with x hx
    rw [hx, ContinuousLinearEquiv.symm_apply_apply]
  -- The weak equation, from the classical one for `F` on `Ω`.
  have hgraph : (u, f) ∈ (weakDbar E Ω ψ₁ ψ₂).graph := by
    refine (mem_graph_weakDbar_iff hΩ hψ₁m hψ₂m).2 ?_
    refine (hasWeakDbarOn_of_contMDiffOn hΩ (hF.mono (subset_closure.trans hΩU))
      fun x hx v ↦ ?_).congr_ae hΩ huF hfβ
    rw [hβ, (hGF' hx).dbarFunction_eq]
  have hu := LinearPMap.mem_domain_of_mem_graph hgraph
  refine ⟨u, hu, (ae_weightedRestrict_iff hψ₁m).2 huF, ?_⟩
  rw [← (LinearPMap.image_iff hu).2 hgraph]
  filter_upwards [(ae_weightedRestrict_iff hψ₂m).2 (hfβ.and
    (ae_restrict_mem hΩ.measurableSet))] with x ⟨hx, hxΩ⟩ v
  rw [hx, hβ, (hGF' hxΩ).dbarFunction_eq]

end Operators

end WeakDbar

end SymplecticGeometry

end
