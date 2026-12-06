/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Riemannian.ComplexL2Form
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.CoordFrameReading
import SymplecticGeometry.Geometry.Manifold.Riemannian.VolumeChart
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Geometry.Manifold.ExtChartAt.Image
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Geometry.Manifold.SmoothApprox.LpOpen
import SymplecticGeometry.Analysis.Complex.Wirtinger.IntegrationByParts
public import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.MeasureTheory.Function.LpSection.AeMem
import SymplecticGeometry.MeasureTheory.Function.LpSpace.Indicator
import SymplecticGeometry.Topology.Algebra.Module.Alternating.AlmostComplexType
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import SymplecticGeometry.Geometry.Manifold.PartitionOfUnity
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.Support
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Integral.Bochner.WithDensity
import TauCeti.MeasureTheory.Function.LpSection.LpSMul

/-!
# Weighted `L²` spaces and the weak `∂̄` on an open set

This file sets up the Hilbert spaces on which the weak `∂̄` operator of `L²` theory acts, on an
open set `Ω` of a manifold with a measure `μ` (on a complex manifold, the Riemannian volume of a
smooth metric) and a weight `ψ : M → ℝ` continuous on `Ω`.

* The weighted measure `SymplecticGeometry.weightedRestrict μ Ω ψ` is `μ` restricted to `Ω`, with
  density `exp (-ψ)`. It has the null sets of `μ.restrict Ω`
  (`SymplecticGeometry.weightedRestrict_apply_eq_zero_iff`,
  `SymplecticGeometry.ae_weightedRestrict_iff`), charges every nonempty open subset of `Ω` when
  `μ` charges nonempty open sets (`SymplecticGeometry.weightedRestrict_pos_of_isOpen`), is
  finite on compact subsets of `Ω` when `μ` is locally finite
  (`SymplecticGeometry.weightedRestrict_lt_top_of_isCompact`), and is finite when `μ Ω` is
  finite and `ψ` is bounded below on `Ω` (`SymplecticGeometry.isFiniteMeasure_weightedRestrict`,
  from Tau Ceti's `MeasureTheory.isFiniteMeasure_withDensity_ofReal_exp`).
* Square-integrable functions for this measure are `MeasureTheory.Lp ℂ 2 (weightedRestrict μ Ω ψ)`.
  On a finite-dimensional Hausdorff second-countable manifold, for `μ` locally finite and
  `1 ≤ p < ∞`, the classes of smooth functions with compact support inside `Ω` are dense in
  `Lp F p (weightedRestrict μ Ω ψ)`
  (`SymplecticGeometry.dense_hasCompactSupport_contMDiff_weightedRestrict`), by the density of
  `MeasureTheory.Lp.dense_hasCompactSupport_contMDiff_tsupport_subset` for measures finite on the
  compact subsets of an open set.
* For a smooth almost complex structure `J` (on a complex manifold `M`, the structure
  `TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M`), the square-integrable forms of
  type `(p,q)` for a measure `μ` form the closed subspace
  `SymplecticGeometry.ComplexL2Form.ofType J p q μ` of the space
  `SymplecticGeometry.ComplexL2Form I M (p + q) μ` of square-integrable complex-valued
  `(p + q)`-forms: the classes whose values have type `(p,q)` at almost every point
  (Tau Ceti's `ContinuousAlternatingMap.IsOfType`). The `(0,1)`- and `(0,2)`-forms of `L²` theory
  are `ComplexL2Form.ofType J 0 1 μ` and `ComplexL2Form.ofType J 0 2 μ` for the weighted measure.
  A compactly supported smooth form of type `(p,q)` has its class there
  (`SymplecticGeometry.complexCompactlySupportedForms.toComplexL2Form_mem_ofType`). For the
  weighted measure, which need not be finite on every compact subset of `M`, a smooth form that
  vanishes off a compact set of finite measure, such as a compact subset of `Ω`, has a class
  `SymplecticGeometry.ComplexL2Form.ofSmoothForm`, of type `(p,q)` when the form is
  (`SymplecticGeometry.ComplexL2Form.ofSmoothForm_mem_ofType`).

For a continuous Riemannian metric, comparison of Haar measure with the weighted volume on
compact chart sets makes chart readings of weighted `Lᵖ` functions locally integrable for
`1 ≤ p`, with `L¹` bounds. The readings of square-integrable complex forms are measurable and
bounded on compact sets by their Hermitian Gram norm, so they too are locally integrable.
For one- and two-forms, the readings on any finite family of vectors are locally integrable
for every Haar measure. The declarations are listed under *Main results* below; these estimates
let weak equations pass to limits in `Geometry/Manifold/Complex/Dbar/Closed.lean`.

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
* `SymplecticGeometry.hasWeakDbarOn_dbarRoughForm`: a function that is `C¹` on `Ω` satisfies the
  weak equation with its classical `∂̄`, the `1`-form
  `TauCeti.SmoothAlmostComplexStructure.dbarRoughForm`, whose value at a point is Tau Ceti's
  `TauCeti.SmoothAlmostComplexStructure.dbarFunction` there. In a chart, the pullback of this
  `1`-form is the conjugate Wirtinger derivative of the reading, since the inverse chart is
  holomorphic (`mpullbackWithin_extChartAt_symm_dbarRoughForm_apply`, in the same
  namespace), and the weak equation is integration by parts
  (`TauCeti.integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul`).
* `SymplecticGeometry.weakDbarOne_weakDbar`: the range of `weakDbar` lies in the kernel of
  `weakDbarOne`. Tested against `θ`, the equation for `∂̄f = 0` is the equation for `∂̄u = f`
  tested against the derivatives `∂̄θ(v)`, and the second conjugate Wirtinger derivatives of `θ`
  commute (`TauCeti.conjWirtingerDeriv_conjWirtingerDeriv_comm`): this is `∂̄∂̄ = 0` on test
  functions in coordinates.
* `SymplecticGeometry.mem_graph_weakDbar_ofSmoothForm_delBar`: for a smooth function `g` with
  compact support whose support has finite weighted measure, `weakDbar` sends the class of `g` to
  the class of its classical `∂̄`. That `∂̄g`, Tau Ceti's
  `TauCeti.SmoothAlmostComplexStructure.delBar` of the `0`-form of `g`, is a smooth form of type
  `(0,1)` that vanishes off `tsupport g`
  (`TauCeti.SmoothAlmostComplexStructure.delBar_ofFunction_eq_zero_of_notMem_tsupport`), so it
  has a class `SymplecticGeometry.ComplexL2Form.ofSmoothForm` among the weighted `(0,1)`-forms;
  the weak equation is `SymplecticGeometry.hasWeakDbarOn_dbarRoughForm`. The next two results
  both build their classes this way.
* `SymplecticGeometry.dense_domain_weakDbar`: for weights continuous on `Ω`, `weakDbar` is densely
  defined. The class of a smooth function `g` with compact support inside `Ω` lies in its domain
  (`SymplecticGeometry.mem_domain_weakDbar_of_contMDiff`), since `tsupport g` is a compact subset
  of `Ω`. Such classes are dense by
  `SymplecticGeometry.dense_hasCompactSupport_contMDiff_weightedRestrict`.
* `SymplecticGeometry.weakDbar_apply_of_contMDiffOn`: for `Ω` with compact closure and weights
  continuous and bounded below on `Ω`, the class of a function `F` smooth near `closure Ω` lies
  in the domain of `weakDbar`, which sends it to the class of its classical `∂̄`. Globalizing `F`
  near `closure Ω` (`IsCompact.exists_contMDiff_hasCompactSupport_eventuallyEq`) replaces it by
  a compactly supported smooth function equal to `F` near `closure Ω`, to which
  `SymplecticGeometry.mem_graph_weakDbar_ofSmoothForm_delBar` applies, the weighted measures being
  finite.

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
* `SymplecticGeometry.integral_weightedRestrict`: integrals for the weighted measure are
  integrals over `Ω` against `exp (-ψ) • μ`; `SymplecticGeometry.integrable_weightedRestrict_iff`
  is the same for integrability.
* `SymplecticGeometry.memLp_two_weightedRestrict_of_norm_le_mul`: a pointwise bound
  `‖s‖² e^{-ψ'} ≤ C ‖t‖² e^{-ψ}` on `Ω` carries square integrability of `t` for the weight `ψ` to
  `s` for the weight `ψ'`.
* `SymplecticGeometry.weightedRestrict_lt_top_of_isCompact`,
  `SymplecticGeometry.memLp_weightedRestrict_of_hasCompactSupport`: compact subsets of `Ω` have
  finite weighted measure, so continuous functions with compact support in `Ω` are in `Lᵖ`.
* `SymplecticGeometry.isFiniteMeasure_weightedRestrict`: the weighted measure is finite when
  `μ Ω` is finite and the weight is bounded below on `Ω`.
* `SymplecticGeometry.dense_hasCompactSupport_contMDiff_weightedRestrict`: smooth functions with
  compact support in `Ω` are dense in the weighted `Lᵖ` spaces.
* `SymplecticGeometry.exists_setLIntegral_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict`,
  `SymplecticGeometry.exists_map_restrict_extChartAt_symm_le_smul_weightedRestrict`: on compact
  subsets of the chart images of `Ω`, Haar measure is controlled by the weighted measure.
* `SymplecticGeometry.integrableOn_comp_extChartAt_symm_of_memLp`,
  `SymplecticGeometry.locallyIntegrableOn_comp_extChartAt_symm_of_memLp`,
  `SymplecticGeometry.exists_eLpNorm_one_comp_extChartAt_symm_le_mul_eLpNorm`: weighted
  `Lᵖ` functions read in a chart are locally integrable, with `L¹` bounds on compact sets.
* `SymplecticGeometry.ComplexL2Form.locallyIntegrableOn_mpullbackWithin_extChartAt_symm`:
  square-integrable forms for the weighted measure read in a chart are locally integrable.
* `SymplecticGeometry.ComplexL2Form.locallyIntegrableOn_coordFrameReading` and
  `SymplecticGeometry.ComplexL2Form.locallyIntegrableOn_coordFrameReading₂`: the readings of
  square-integrable one- and two-forms on finite families of vectors are locally integrable
  for any Haar measure on the chart image of the weighted domain.
* `SymplecticGeometry.ComplexL2Form.isClosed_ofType`: the forms of type `(p,q)` form a closed
  subspace, hence a Hilbert space.
* `SymplecticGeometry.ComplexL2Form.ofSmoothForm_mem_ofType`: the class of a smooth form of type
  `(p,q)` that vanishes off a compact set of finite measure has type `(p,q)`.
* `SymplecticGeometry.ComplexL2Form.coeFn_ofSmoothForm_delBar_ofFunction`: the `ofSmoothForm`
  class of `∂̄g`, for `g` smooth with compact support, is represented by the function `∂̄g`.
* `SymplecticGeometry.ComplexL2Form.coeFn_ofSmoothForm_delBar_ofFunction_eq_dbarRoughForm`: the
  same, as an equality of `1`-forms.
* `SymplecticGeometry.mem_graph_weakDbar_iff`, `SymplecticGeometry.mem_graph_weakDbarOne_iff`:
  the graphs of the weak operators.
* `SymplecticGeometry.HasWeakDbarOneOn.integral_sub_eq_neg_integral`: the weak equation
  `∂̄f = h` in a chart, for any Haar measure and as integrals over the whole model.
* `SymplecticGeometry.hasWeakDbarOn_dbarRoughForm`: the weak `∂̄` of a `C¹` function is its
  classical `∂̄`, the `1`-form `TauCeti.SmoothAlmostComplexStructure.dbarRoughForm`.
* `SymplecticGeometry.weakDbarOne_weakDbar`: `∂̄ ∂̄ = 0` for the weak operators.
* `SymplecticGeometry.mem_graph_weakDbar_ofSmoothForm_delBar`: `weakDbar` sends the class of a
  smooth compactly supported function to the `ofSmoothForm` class of its classical `∂̄`.
* `SymplecticGeometry.mem_domain_weakDbar_of_contMDiff`, `SymplecticGeometry.dense_domain_weakDbar`:
  smooth functions with compact support in `Ω` lie in the domain of `weakDbar`, which is dense.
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

/-- For `Ω` measurable, almost every point for the weighted measure lies in `Ω`: the analogue of
`MeasureTheory.ae_restrict_mem`. -/
theorem ae_weightedRestrict_mem (hΩ : MeasurableSet Ω) :
    ∀ᵐ x ∂weightedRestrict μ Ω ψ, x ∈ Ω :=
  weightedRestrict_absolutelyContinuous.ae_le (ae_restrict_mem hΩ)

/-- For `ψ` almost everywhere measurable on `Ω`, the integral of `F` for the weighted measure is
the integral of `exp (-ψ) • F` over `Ω`. -/
theorem integral_weightedRestrict {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hψ : AEMeasurable ψ (μ.restrict Ω)) (F : M → G) :
    ∫ x, F x ∂weightedRestrict μ Ω ψ = ∫ x in Ω, Real.exp (-ψ x) • F x ∂μ := by
  rw [weightedRestrict_def]
  exact TauCeti.MeasureTheory.integral_withDensity_ofReal (by fun_prop)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) F

/-- For `ψ` almost everywhere measurable on `Ω`, a function `g` is integrable for the weighted
measure exactly when `exp (-ψ) • g` is integrable over `Ω`. -/
theorem integrable_weightedRestrict_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hψ : AEMeasurable ψ (μ.restrict Ω)) {g : M → G} :
    Integrable g (weightedRestrict μ Ω ψ) ↔
      Integrable (fun x ↦ Real.exp (-ψ x) • g x) (μ.restrict Ω) := by
  rw [weightedRestrict_def]
  exact TauCeti.MeasureTheory.integrable_withDensity_ofReal_iff (by fun_prop)
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)

/-- **Change of weight.** Let `ψ`, `ψ'` be almost everywhere measurable on `Ω`, and `s`, `t`
functions with `‖s‖ ≤ a ‖t‖` and `a² exp (-ψ') ≤ C exp (-ψ)` at almost every point of `Ω`. If `t`
is square integrable for the weight `ψ` and `s` is almost everywhere strongly measurable on `Ω`,
then `s` is square integrable for the weight `ψ'`. -/
theorem memLp_two_weightedRestrict_of_norm_le_mul {F G : Type*} [NormedAddCommGroup F]
    [NormedAddCommGroup G] {ψ' : M → ℝ} (hψ : AEMeasurable ψ (μ.restrict Ω))
    (hψ' : AEMeasurable ψ' (μ.restrict Ω)) {s : M → F} {t : M → G} {a : M → ℝ} {C : ℝ}
    (hs : AEStronglyMeasurable s (μ.restrict Ω)) (ht : MemLp t 2 (weightedRestrict μ Ω ψ))
    (hst : ∀ᵐ x ∂μ.restrict Ω, ‖s x‖ ≤ a x * ‖t x‖)
    (ha : ∀ᵐ x ∂μ.restrict Ω, a x ^ 2 * Real.exp (-ψ' x) ≤ C * Real.exp (-ψ x)) :
    MemLp s 2 (weightedRestrict μ Ω ψ') := by
  have ht2 := (integrable_weightedRestrict_iff hψ).1
    ((memLp_two_iff_integrable_sq_norm ht.aestronglyMeasurable).1 ht)
  rw [memLp_two_iff_integrable_sq_norm (hs.mono_ac weightedRestrict_absolutelyContinuous),
    integrable_weightedRestrict_iff hψ']
  refine (ht2.const_mul C).mono' (hψ'.neg.exp.aestronglyMeasurable.smul (hs.norm.pow 2)) ?_
  filter_upwards [hst, ha] with x h₁ h₂
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, norm_pow, norm_norm, smul_eq_mul]
  calc Real.exp (-ψ' x) * ‖s x‖ ^ 2
      ≤ Real.exp (-ψ' x) * (a x * ‖t x‖) ^ 2 := by gcongr
    _ = ‖t x‖ ^ 2 * (a x ^ 2 * Real.exp (-ψ' x)) := by ring
    _ ≤ ‖t x‖ ^ 2 * (C * Real.exp (-ψ x)) := by gcongr
    _ = C * (Real.exp (-ψ x) * ‖t x‖ ^ 2) := by ring

/-- If `Ω` is measurable with finite measure and `ψ` is bounded below on `Ω`, the weighted measure
is finite: its density `exp (-ψ)` is bounded on `Ω`. -/
theorem isFiniteMeasure_weightedRestrict (hΩ : MeasurableSet Ω) (hμΩ : μ Ω ≠ (∞ : ℝ≥0∞))
    (hψ : BddBelow (ψ '' Ω)) : IsFiniteMeasure (weightedRestrict μ Ω ψ) := by
  have : Fact (μ Ω < (∞ : ℝ≥0∞)) := ⟨hμΩ.lt_top⟩
  obtain ⟨C, hC⟩ := hψ
  rw [weightedRestrict_def]
  exact isFiniteMeasure_withDensity_ofReal_exp (M := -C)
    ((ae_restrict_mem hΩ).mono fun x hx ↦ neg_le_neg (hC (mem_image_of_mem ψ hx)))

/-- For `ψ` almost everywhere measurable on `Ω`, `μ` restricted to `Ω` is absolutely continuous
with respect to the weighted measure: both have the same null sets. -/
theorem absolutelyContinuous_weightedRestrict (hψ : AEMeasurable ψ (μ.restrict Ω)) :
    μ.restrict Ω ≪ weightedRestrict μ Ω ψ :=
  Measure.ae_le_iff_absolutelyContinuous.1 fun _ hs ↦ (ae_weightedRestrict_iff hψ).1 hs

/-- **Change of weight by a factor.** Let `ψ`, `ψ'` be almost everywhere measurable on `Ω` and
`0 ≤ c`. If `f` is square integrable for the weight `ψ`, then `√(c exp (ψ' - ψ)) f` is square
integrable for the weight `ψ'`. -/
theorem memLp_two_weightedRestrict_sqrt_mul_exp_sub_mul {ψ' : M → ℝ}
    (hψ : AEMeasurable ψ (μ.restrict Ω)) (hψ' : AEMeasurable ψ' (μ.restrict Ω)) {f : M → ℝ}
    (hf : MemLp f 2 (weightedRestrict μ Ω ψ)) {c : ℝ} (hc : 0 ≤ c) :
    MemLp (fun x ↦ √(c * Real.exp (ψ' x - ψ x)) * f x) 2 (weightedRestrict μ Ω ψ') := by
  refine memLp_two_weightedRestrict_of_norm_le_mul (a := fun x ↦ √(c * Real.exp (ψ' x - ψ x)))
    (C := c) hψ hψ' ?_ hf (ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦ ?_)
  · exact ((hψ'.sub hψ).exp.const_mul c).sqrt.aestronglyMeasurable.mul
      (hf.aestronglyMeasurable.mono_ac (absolutelyContinuous_weightedRestrict hψ))
  · rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  · refine le_of_eq ?_
    rw [Real.sq_sqrt (by positivity), mul_assoc, ← Real.exp_add]
    ring_nf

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

/-- If `μ` is locally finite, a continuous function with compact support inside `Ω` is in `Lᵖ` of
the weighted measure, for every `p`. Mathlib's `Continuous.memLp_of_hasCompactSupport` does not
apply, since the weighted measure need not be finite on compact sets that leave `Ω`. -/
theorem memLp_weightedRestrict_of_hasCompactSupport [IsLocallyFiniteMeasure μ] {G : Type*}
    [NormedAddCommGroup G] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) {g : M → G}
    (hg : Continuous g) (hgc : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω) {p : ℝ≥0∞} :
    MemLp g p (weightedRestrict μ Ω ψ) :=
  hg.memLp_of_hasCompactSupport_of_measure_tsupport_ne_top hgc
    (weightedRestrict_lt_top_of_isCompact hΩ hψ hgc hgΩ).ne

end WeightedMeasure

section WeightedDense

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SecondCountableTopology M]
  [MeasurableSpace M] [BorelSpace M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure M} {Ω : Set M} {ψ : M → ℝ} {p : ℝ≥0∞}

/-- On a finite-dimensional Hausdorff second-countable manifold with a locally finite measure `μ`,
for `Ω` open, `ψ` continuous on `Ω` and `1 ≤ p < ∞`, the classes of smooth functions with compact
support inside `Ω` are dense in the weighted space `Lp F p (weightedRestrict μ Ω ψ)`. -/
theorem dense_hasCompactSupport_contMDiff_weightedRestrict [IsLocallyFiniteMeasure μ]
    (hp : p ≠ ⊤) [Fact (1 ≤ p)] (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) :
    Dense {u : Lp F p (weightedRestrict μ Ω ψ) | ∃ g : M → F,
      u =ᵐ[weightedRestrict μ Ω ψ] g ∧ HasCompactSupport g ∧ tsupport g ⊆ Ω ∧
        ContMDiff I 𝓘(ℝ, F) ∞ g} :=
  Lp.dense_hasCompactSupport_contMDiff_tsupport_subset I hp hΩ
    (ae_weightedRestrict_mem hΩ.measurableSet)
    fun _ hK hKΩ ↦ weightedRestrict_lt_top_of_isCompact hΩ hψ hK hKΩ

end WeightedDense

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

-- Stated through `InnerProductSpace`, so that the type of an operator into `ofType J p q μ`, such
-- as `weakDbar`, carries the module structure that `LinearPMap.adjoint` builds. With
-- `Submodule.module` there, elaborating terms built from `LinearPMap.adjoint (weakDbar …)` ran
-- out of heartbeats.
/-- The `ℂ`-module structure of `ofType J p q μ`, as the one its inner product space structure
induces. It agrees with `Submodule.module` by unfolding instances. -/
instance instModuleOfType : Module ℂ (ofType J p q μ) :=
  InnerProductSpace.toNormedSpace.toModule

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

/-- The product of a square-integrable form of type `(p,q)` for `μ` with a complex function that
is almost everywhere strongly measurable and bounded `μ`-almost everywhere is again a
square-integrable form of type `(p,q)` for `μ`. -/
theorem exists_ofType_ae_eq_smul (f : ofType J p q μ) {η : M → ℂ} (hη : AEStronglyMeasurable η μ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, ‖η x‖ ≤ B) :
    ∃ g : ofType J p q μ, ∀ᵐ x ∂μ, g.val x = η x • f.val x := by
  have hη' := memLp_top_of_bound hη B hB
  have h₁ : ∀ᵐ x ∂μ, (hη'.toLp η • f.val) x = η x • f.val x := by
    filter_upwards [TauCeti.LpSection.coeFn_lpSMul (hη'.toLp η) f.val, hη'.coeFn_toLp]
      with x hx hηx
    rw [hx, hηx]
  refine ⟨⟨_, ?_⟩, h₁⟩
  rw [mem_ofType_iff]
  filter_upwards [h₁, mem_ofType_iff.1 f.property] with x hx hfx
  rw [hx, map_smul]
  exact hfx.smul (η x)

variable {k : ℕ} {K : Set M}

/-- The class `ofSmoothForm` of a smooth form of type `(p,q)` is a square-integrable form of
type `(p,q)`. -/
theorem ofSmoothForm_mem_ofType {β : TauCeti.SmoothForm I M ℂ (p + q)} (hK : IsCompact K)
    (hKμ : μ K ≠ ⊤) (hβ : ∀ x ∉ K, β.val x = 0) (hβJ : β.IsOfType J p q) :
    ofSmoothForm μ hK hKμ hβ ∈ ofType J p q μ := by
  filter_upwards [coeFn_symm_ofSmoothForm hK hKμ hβ] with x hx
  rw [hx]
  exact hβJ.apply x

/-- For a smooth function `g` with compact support of finite measure, the class `ofSmoothForm` of
`∂̄g` is represented by the function `∂̄g`: at almost every point `x`, its value on `v` is
`J.dbarFunction g x v`. -/
theorem coeFn_ofSmoothForm_delBar_ofFunction {g : M → ℂ} (hgc : HasCompactSupport g)
    (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hgμ : μ (tsupport g) ≠ ⊤) :
    ∀ᵐ x ∂μ, ∀ v : TangentSpace I x,
      (WithHermitianGram.toWithHermitianGram I M (0 + 1) x).symm
          (ofSmoothForm μ hgc hgμ
            (fun _ ↦ J.delBar_ofFunction_eq_zero_of_notMem_tsupport ⟨g, hg⟩) x) ![v] =
        J.dbarFunction g x v := by
  filter_upwards [coeFn_symm_ofSmoothForm hgc hgμ
    fun _ ↦ J.delBar_ofFunction_eq_zero_of_notMem_tsupport ⟨g, hg⟩] with x hx v
  rw [hx, TauCeti.SmoothAlmostComplexStructure.delBar_apply_apply_eq_dbarFunction]
  exact congrArg (fun f ↦ J.dbarFunction f x v) (TauCeti.SmoothForm.ofFunction_apply_zero _)

/-- For a smooth function `g` with compact support of finite measure, the class `ofSmoothForm` of
`∂̄g` is represented by the `1`-form `∂̄g`: at almost every point `x`, its value is
`J.dbarRoughForm g x`, the alternating map of one vector `v ↦ J.dbarFunction g x (v 0)`. -/
theorem coeFn_ofSmoothForm_delBar_ofFunction_eq_dbarRoughForm {g : M → ℂ}
    (hgc : HasCompactSupport g) (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hgμ : μ (tsupport g) ≠ ⊤) :
    ∀ᵐ x ∂μ, (WithHermitianGram.toWithHermitianGram I M (0 + 1) x).symm
          (ofSmoothForm μ hgc hgμ
            (fun _ ↦ J.delBar_ofFunction_eq_zero_of_notMem_tsupport ⟨g, hg⟩) x) =
        J.dbarRoughForm g x := by
  filter_upwards [coeFn_ofSmoothForm_delBar_ofFunction hgc hg hgμ] with x hx
  exact ContinuousAlternatingMap.ext_fin_one fun v ↦ by simpa using hx v

end ComplexL2Form

namespace complexCompactlySupportedForms

/-- The class of a compactly supported smooth form of type `(p,q)` is a square-integrable form of
type `(p,q)`. -/
theorem toComplexL2Form_mem_ofType [IsFiniteMeasureOnCompacts μ]
    {α : complexCompactlySupportedForms I M (p + q)} (hα : α.val.IsOfType J p q) :
    toComplexL2Form I M (p + q) μ α ∈ ComplexL2Form.ofType J p q μ := by
  have hK := mem_complexCompactlySupportedForms.1 α.property
  have hα0 : ∀ x ∉ _root_.tsupport (α := E [⋀^Fin (p + q)]→L[ℝ] ℂ) α.val.val, α.val.val x = 0 :=
    fun _ ↦ image_eq_zero_of_notMem_tsupport
  rw [← ComplexL2Form.ofSmoothForm_eq_toComplexL2Form hK hα0 α.property]
  exact ComplexL2Form.ofSmoothForm_mem_ofType hK _ hα0 hα

end complexCompactlySupportedForms

end OfType

open TauCeti

/-! ### Weighted `Lᵖ` functions read in a chart

On a compact subset `K` of the chart image of `Ω`, the chart density of the Riemannian volume and
the weight `exp (-ψ)` are bounded below by positive constants, so Haar measure on `K`, carried to
`M` by the inverse chart, is at most a constant multiple of the weighted measure. Hence the chart
readings of weighted `Lᵖ` functions, `1 ≤ p`, are locally integrable on the chart image of `Ω`,
with `L¹` norms on `K` bounded by a constant multiple of the weighted `Lᵖ` norm. -/

section ChartComparison

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {Ω : Set M} {ψ : M → ℝ}
  {x : M} {K : Set E}

/-- On a compact subset `K` of the chart image `D` of an open set `Ω`, coordinate integrals of a
function `g ≥ 0` read in the preferred chart at `x` are at most a constant multiple, independent
of `g`, of its integral for the weighted measure on `Ω`. -/
theorem exists_setLIntegral_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict
    (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) (x : M) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ g : M → ℝ≥0∞,
      ∫⁻ y in K, g ((extChartAt I x).symm y) ∂(Module.finBasis ℝ E).addHaar ≤
        C * ∫⁻ p, g p ∂weightedRestrict (riemannianVolume I M) Ω ψ := by
  -- Tau Ceti's chart comparison is stated for the Borel σ-algebra `borel E`.
  obtain rfl : ‹MeasurableSpace E› = borel E := BorelSpace.measurable_eq
  let _ : MeasurableSpace E := borel E
  set φ := extChartAt I x
  obtain ⟨L, hL, hKL, hLD⟩ :=
    exists_compact_between hK (isOpen_extChartAt_target_inter_preimage (I := I) hΩ x) hKD
  -- On `L`, the chart density is at least `m₁ > 0` and the weight at least `m₂ > 0`.
  obtain ⟨m₁, hm₁, hρ⟩ := hL.exists_forall_le'
    ((continuousOn_chartVolumeDensity_extChartAt_symm (I := I) x).mono fun y hy ↦ (hLD hy).1)
    fun y hy ↦ chartVolumeDensity_pos x (by
      rw [TangentBundle.trivializationAt_baseSet]
      exact extChartAt_symm_mem_chart_source (hLD hy).1)
  obtain ⟨m₂, hm₂, hw⟩ := hL.exists_forall_le' (a := 0)
    (f := fun y ↦ Real.exp (-ψ (φ.symm y))) (Real.continuous_exp.comp_continuousOn
      (hψ.neg.comp ((continuousOn_extChartAt_symm x).mono fun y hy ↦ (hLD hy).1)
        fun y hy ↦ (hLD hy).2)) fun y _ ↦ Real.exp_pos _
  refine ⟨ENNReal.ofReal m₂⁻¹ * ENNReal.ofReal m₁⁻¹,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, fun g ↦ ?_⟩
  set G : M → ℝ≥0∞ := Ω.indicator fun p ↦ ENNReal.ofReal (Real.exp (-ψ p)) * g p
  have hG : ∫⁻ p, g p ∂weightedRestrict (riemannianVolume I M) Ω ψ =
      ∫⁻ p, G p ∂riemannianVolume I M := by
    have hw : AEMeasurable (fun p ↦ ENNReal.ofReal (Real.exp (-ψ p)))
        ((riemannianVolume I M).restrict Ω) :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((Real.continuous_exp.comp_continuousOn hψ.neg).aemeasurable hΩ.measurableSet)
    rw [weightedRestrict_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _ hw
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), lintegral_indicator hΩ.measurableSet]
    rfl
  calc ∫⁻ y in K, g (φ.symm y) ∂(Module.finBasis ℝ E).addHaar
      ≤ ∫⁻ y in interior L, g (φ.symm y) ∂(Module.finBasis ℝ E).addHaar := lintegral_mono_set hKL
    _ ≤ ∫⁻ y in interior L, ENNReal.ofReal m₂⁻¹ * G (φ.symm y) ∂(Module.finBasis ℝ E).addHaar := by
        refine setLIntegral_mono' isOpen_interior.measurableSet fun y hy ↦ ?_
        have hy := interior_subset hy
        rw [show G (φ.symm y) = ENNReal.ofReal (Real.exp (-ψ (φ.symm y))) * g (φ.symm y) from
          indicator_of_mem (s := Ω) (show φ.symm y ∈ Ω from (hLD hy).2) _,
          ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        refine le_mul_of_one_le_left bot_le (ENNReal.one_le_ofReal.2 ?_)
        rw [inv_mul_eq_div, one_le_div hm₂]
        exact hw y hy
    _ = ENNReal.ofReal m₂⁻¹ * ∫⁻ y in interior L, G (φ.symm y) ∂(Module.finBasis ℝ E).addHaar :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal m₂⁻¹ * (ENNReal.ofReal m₁⁻¹ * ∫⁻ p, G p ∂riemannianVolume I M) := by
        gcongr
        exact setLIntegral_comp_extChartAt_symm_le_mul_lintegral x isOpen_interior
          (fun y hy ↦ (hLD (interior_subset hy)).1) hm₁ (fun y hy ↦ hρ y (interior_subset hy)) G
    _ = _ := by rw [hG, mul_assoc]

/-- Haar measure on a compact subset `K` of the chart image of an open set `Ω`, carried to `M` by
the inverse of the preferred chart at `x`, is at most a constant multiple of the weighted measure
on `Ω`. -/
theorem exists_map_restrict_extChartAt_symm_le_smul_weightedRestrict (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ((Module.finBasis ℝ E).addHaar.restrict K).map (extChartAt I x).symm ≤
      C • weightedRestrict (riemannianVolume I M) Ω ψ := by
  obtain ⟨C, hC, hle⟩ :=
    exists_setLIntegral_comp_extChartAt_symm_le_mul_lintegral_weightedRestrict hΩ hψ x hK hKD
  have hm := aemeasurable_extChartAt_symm_restrict (Module.finBasis ℝ E).addHaar x
    hK.isClosed.measurableSet fun y hy ↦ (hKD hy).1
  refine ⟨C, hC, Measure.le_iff.2 fun s hs ↦ ?_⟩
  rw [← lintegral_indicator_one hs, lintegral_map' (measurable_one.indicator hs).aemeasurable hm,
    smul_apply, smul_eq_mul, ← lintegral_indicator_one hs]
  exact hle _

/-- A function of `Lᵖ`, `1 ≤ p`, for the weighted measure on an open set `Ω` has its reading in
the preferred chart at `x` integrable on every compact subset of the chart image of `Ω`. -/
theorem integrableOn_comp_extChartAt_symm_of_memLp {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : M → F}
    (hf : MemLp f p (weightedRestrict (riemannianVolume I M) Ω ψ)) (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) (hK : IsCompact K)
    (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    IntegrableOn (fun y ↦ f ((extChartAt I x).symm y)) K (Module.finBasis ℝ E).addHaar := by
  obtain ⟨C, hC, hle⟩ := exists_map_restrict_extChartAt_symm_le_smul_weightedRestrict hΩ hψ x hK hKD
  have : IsFiniteMeasure ((Module.finBasis ℝ E).addHaar.restrict K) :=
    isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
  have hm := aemeasurable_extChartAt_symm_restrict (Module.finBasis ℝ E).addHaar x
    hK.isClosed.measurableSet fun y hy ↦ (hKD hy).1
  have hf' := (hf.of_measure_le_smul hC hle).integrable hp
  exact (integrable_map_measure hf'.aestronglyMeasurable hm).1 hf'

/-- A function of `Lᵖ`, `1 ≤ p`, for the weighted measure on an open set `Ω` has its reading in
every preferred chart locally integrable on the chart image of `Ω`, for Haar measure. -/
theorem locallyIntegrableOn_comp_extChartAt_symm_of_memLp {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {f : M → F}
    (hf : MemLp f p (weightedRestrict (riemannianVolume I M) Ω ψ)) (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) (x : M) :
    LocallyIntegrableOn (fun y ↦ f ((extChartAt I x).symm y))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) (Module.finBasis ℝ E).addHaar :=
  (locallyIntegrableOn_iff
    (isOpen_extChartAt_target_inter_preimage (I := I) hΩ x).isLocallyClosed).2
    fun _ hKD hK ↦ integrableOn_comp_extChartAt_symm_of_memLp hp hf hΩ hψ x hK hKD

/-- On a compact subset `K` of the chart image of an open set `Ω`, the `L¹` norm of the reading
in the preferred chart at `x` of a function is at most a constant multiple, independent of the
function, of its `Lᵖ` norm for the weighted measure on `Ω`, for `1 ≤ p`. -/
theorem exists_eLpNorm_one_comp_extChartAt_symm_le_mul_eLpNorm {F : Type*}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : 1 ≤ p) (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω)
    (x : M) (hK : IsCompact K) (hKD : K ⊆ (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : M → F,
      AEStronglyMeasurable f (weightedRestrict (riemannianVolume I M) Ω ψ) →
      eLpNorm (fun y ↦ f ((extChartAt I x).symm y)) 1
          ((Module.finBasis ℝ E).addHaar.restrict K) ≤
        C * eLpNorm f p (weightedRestrict (riemannianVolume I M) Ω ψ) := by
  obtain ⟨C, hC, hle⟩ := exists_map_restrict_extChartAt_symm_le_smul_weightedRestrict hΩ hψ x hK hKD
  set ν := ((Module.finBasis ℝ E).addHaar.restrict K).map (extChartAt I x).symm
  have hm := aemeasurable_extChartAt_symm_restrict (Module.finBasis ℝ E).addHaar x
    hK.isClosed.measurableSet fun y hy ↦ (hKD hy).1
  have hν : ν univ ≠ ⊤ := by
    rw [Measure.map_apply_of_aemeasurable hm MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact hK.measure_lt_top.ne
  have hexp : 0 ≤ 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal := by
    rcases eq_or_ne p ⊤ with rfl | hp'
    · simp
    · rw [ENNReal.toReal_one, sub_nonneg]
      exact one_div_le_one_div_of_le zero_lt_one
        (by simpa using ENNReal.toReal_mono hp' hp)
  refine ⟨ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) * C ^ (1 / p).toReal,
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hexp hν)
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC), fun f hf ↦ ?_⟩
  have hfν : AEStronglyMeasurable f ν := hf.mono_ac (Measure.absolutelyContinuous_of_le_smul hle)
  calc eLpNorm (fun y ↦ f ((extChartAt I x).symm y)) 1
        ((Module.finBasis ℝ E).addHaar.restrict K)
      = eLpNorm f 1 ν := (eLpNorm_map_measure hfν hm).symm
    _ ≤ eLpNorm f p ν * ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hfν
    _ ≤ C ^ (1 / p).toReal * eLpNorm f p (weightedRestrict (riemannianVolume I M) Ω ψ) *
          ν univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal) := by
        gcongr
        exact eLpNorm_le_of_measure_le_smul hle
    _ = _ := by ring

end ChartComparison

/-! ### Square-integrable forms read in a chart

The reading of a class `f` of square-integrable complex-valued `k`-forms in the preferred chart
`φ` at `x`, on a vector `v`, is `y ↦ (φ⁻¹)^* f (y) (v)`, the pullback by the inverse chart. It is
measurable on the chart image of `Ω`
(`SymplecticGeometry.ComplexL2Form.aestronglyMeasurable_mpullbackWithin_extChartAt_symm`). Over
compact sets, the reading is bounded by the Hermitian Gram norm of `f`
(`SymplecticGeometry.WithHermitianGram.exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le`),
so for the weighted measure it is locally integrable, by the comparison of measures above. -/

section ChartReadings

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] {Ω : Set M} {ψ : M → ℝ}
  {k : ℕ}

namespace ComplexL2Form

/-- For a weight `ψ` continuous on an open set `Ω`, the reading of a class of square-integrable
forms for the weighted measure in the preferred chart at `x`, the pullback of a representative by
the inverse chart evaluated on `v`, is locally integrable on the chart image of `Ω` for Haar
measure. -/
theorem locallyIntegrableOn_mpullbackWithin_extChartAt_symm (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω)
    (f : ComplexL2Form I M k (weightedRestrict (riemannianVolume I M) Ω ψ)) (x : M)
    (v : Fin k → E) :
    LocallyIntegrableOn (fun y ↦ mpullbackWithin 𝓘(ℝ, E) I (extChartAt I x).symm (range I)
        (fun p ↦ (WithHermitianGram.toWithHermitianGram I M k p).symm (f p)) y v)
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) (Module.finBasis ℝ E).addHaar := by
  refine (locallyIntegrableOn_iff
    (isOpen_extChartAt_target_inter_preimage (I := I) hΩ x).isLocallyClosed).2
    fun K hKD hK ↦ ?_
  obtain ⟨C, hC⟩ := WithHermitianGram.exists_norm_symm_apply_mfderivWithin_extChartAt_symm_le
    (k := k) x hK fun y hy ↦ (hKD hy).1
  have hn := (integrableOn_comp_extChartAt_symm_of_memLp one_le_two f.memLp_norm hΩ hψ x hK
    hKD).const_mul (C * ∏ i, ‖v i‖)
  refine hn.mono' ((f.aestronglyMeasurable_mpullbackWithin_extChartAt_symm hΩ
    (absolutelyContinuous_weightedRestrict (hψ.aemeasurable hΩ.measurableSet)) x v).mono_set
      hKD) ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
  refine (congrArg norm (mpullbackWithin_apply _ _ _ y v)).trans_le ?_
  exact (hC y hy _ v).trans_eq (by ring)

variable {ι : Type*} [Fintype ι]

/-- The readings on a finite family of vectors of a square-integrable complex one-form are
locally integrable for any Haar measure on the chart image of the weighted domain. -/
theorem locallyIntegrableOn_coordFrameReading (b : ι → E) (x : M) (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω)
    (f : ComplexL2Form I M 1 (weightedRestrict (riemannianVolume I M) Ω ψ))
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    LocallyIntegrableOn (RoughForm.coordFrameReading b x
        (fun y ↦ (WithHermitianGram.toWithHermitianGram I M 1 y).symm (f y)))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) μ := by
  refine LocallyIntegrableOn.of_isAddHaarMeasure (μ := (Module.finBasis ℝ E).addHaar) _ ?_
  rw [locallyIntegrableOn_iff (isOpen_extChartAt_target_inter_preimage hΩ x).isLocallyClosed]
  refine fun K hKS hK ↦ Integrable.of_eval fun j ↦ ?_
  simp only [RoughForm.coordFrameReading_apply_eq_mpullbackWithin]
  exact (locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ f x
    ![b j]).integrableOn_compact_subset hKS hK

/-- The readings on pairs from a finite family of vectors of a square-integrable complex
two-form are locally integrable for any Haar measure on the chart image of the weighted domain. -/
theorem locallyIntegrableOn_coordFrameReading₂ (b : ι → E) (x : M) (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω)
    (f : ComplexL2Form I M 2 (weightedRestrict (riemannianVolume I M) Ω ψ))
    (μ : Measure E) [μ.IsAddHaarMeasure] :
    LocallyIntegrableOn (RoughForm.coordFrameReading₂ b x
        (fun y ↦ (WithHermitianGram.toWithHermitianGram I M 2 y).symm (f y)))
      ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' Ω) μ := by
  refine LocallyIntegrableOn.of_isAddHaarMeasure (μ := (Module.finBasis ℝ E).addHaar) _ ?_
  rw [locallyIntegrableOn_iff (isOpen_extChartAt_target_inter_preimage hΩ x).isLocallyClosed]
  refine fun K hKS hK ↦ Integrable.of_eval fun i ↦ Integrable.of_eval fun j ↦ ?_
  simp only [RoughForm.coordFrameReading₂_apply_eq_mpullbackWithin]
  exact (locallyIntegrableOn_mpullbackWithin_extChartAt_symm hΩ hψ f x
    ![b i, b j]).integrableOn_compact_subset hKS hK

end ComplexL2Form

end ChartReadings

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

/-- The weak equation `∂̄u = f` on `Ω`, unfolded. -/
theorem hasWeakDbarOn_def {Ω : Set M} {u : M → ℂ} {f : RoughForm 𝓘(ℝ, E) M ℂ 1} :
    HasWeakDbarOn Ω u f ↔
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
              θ y ∂(Module.finBasis ℝ E).addHaar :=
  Iff.rfl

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

/-- The weak equation `∂̄f = h` on `Ω`, unfolded. -/
theorem hasWeakDbarOneOn_def {Ω : Set M} {f : RoughForm 𝓘(ℝ, E) M ℂ 1}
    {h : RoughForm 𝓘(ℝ, E) M ℂ 2} : HasWeakDbarOneOn Ω f h ↔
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
              ![v, w] * θ y ∂(Module.finBasis ℝ E).addHaar :=
  Iff.rfl

/-- The weak equation `∂̄f = h` on `Ω`, read in the chart at `x`, for any Haar measure `μ` on the
model and as integrals over the whole model: for a smooth `θ : E → ℂ` with compact support in
the chart image `D` of `Ω`, `∫ (f'(w) ∂̄θ(v) - f'(v) ∂̄θ(w)) ∂μ = -∫ h'(v, w) θ ∂μ`, where `f'`
and `h'` are the pullbacks of `f` and `h` by the inverse chart. -/
theorem HasWeakDbarOneOn.integral_sub_eq_neg_integral {Ω : Set M}
    {f : RoughForm 𝓘(ℝ, E) M ℂ 1} {h : RoughForm 𝓘(ℝ, E) M ℂ 2} (hfh : HasWeakDbarOneOn Ω f h)
    (x : M) (v w : E) (μ : Measure E) [μ.IsAddHaarMeasure] {θ : E → ℂ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ)
    (hθS : tsupport θ ⊆ (extChartAt 𝓘(ℝ, E) x).target ∩ (extChartAt 𝓘(ℝ, E) x).symm ⁻¹' Ω) :
    ∫ y, (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) f y ![w] *
          conjWirtingerDeriv θ y v -
        mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) f y ![v] *
          conjWirtingerDeriv θ y w) ∂μ =
      -∫ y, mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) h y
          ![v, w] * θ y ∂μ := by
  have h2 := (hasWeakDbarOneOn_def.1 hfh x v w).2.2 θ hθ hθc hθS
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero] at h2
  · rw [Measure.isAddLeftInvariant_eq_smul μ (Module.finBasis ℝ E).addHaar,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, h2, smul_neg]
  · intro y hy
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hθS h), mul_zero]
  · intro y hy
    simp [conjWirtingerDeriv_of_notMem_tsupport fun h ↦ hy (hθS h)]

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

/-! ### The weak equation for a function that is `C¹` on `Ω` -/

section Classical

variable [IsManifold 𝓘(ℂ, E) ∞ M] {Ω : Set M}

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

/-- **The weak `∂̄` of a `C¹` function is its classical `∂̄`.** On a complex manifold, a function
`u : M → ℂ` that is `C¹` on an open set `Ω` satisfies the weak equation `∂̄u = f` on `Ω`, where
`f` is the `1`-form `TauCeti.SmoothAlmostComplexStructure.dbarRoughForm u` for the complex
structure of `M`, whose value at `p` is the classical `∂̄u` at `p`. Nothing is assumed about `u`
off `Ω`, nor about its integrability on `Ω`. -/
theorem hasWeakDbarOn_dbarRoughForm (hΩ : IsOpen Ω) {u : M → ℂ}
    (hu : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 1 u Ω) :
    HasWeakDbarOn Ω u ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm u) := by
  intro x v
  set φ := extChartAt 𝓘(ℝ, E) x
  set D := φ.target ∩ φ.symm ⁻¹' Ω
  have hD : IsOpen D := isOpen_extChartAt_target_inter_preimage (I := 𝓘(ℝ, E)) hΩ x
  -- The reading of `u` is `C¹` on the chart image of `Ω`.
  have hr : ContDiffOn ℝ 1 (u ∘ φ.symm) D := hu.contDiffOn_comp_extChartAt_symm x
  have hrD : ∀ y ∈ D, ContDiffAt ℝ 1 (u ∘ φ.symm) y := fun y hy ↦
    hr.contDiffAt (hD.mem_nhds hy)
  -- On the chart image of `Ω`, the pullback of `∂̄u` is the `∂̄` of the reading.
  have hpull : EqOn (fun y ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E))
      ((SmoothAlmostComplexStructure.ofComplexManifold E M).dbarRoughForm u) y ![v])
      (fun y ↦ conjWirtingerDeriv (u ∘ φ.symm) y v) D := fun y hy ↦
    SmoothAlmostComplexStructure.mpullbackWithin_extChartAt_symm_dbarRoughForm_apply
      x hy.1 u v
  have hcont : ContinuousOn (fun y ↦ conjWirtingerDeriv (u ∘ φ.symm) y v) D :=
    (hr.conjWirtingerDeriv_apply_of_isOpen (m := 0) hD (by simp) v).continuousOn
  refine ⟨hr.continuousOn.locallyIntegrableOn hD.measurableSet,
    (hcont.congr hpull).locallyIntegrableOn hD.measurableSet, fun θ hθ hθc hθD ↦ ?_⟩
  -- Both integrands vanish off the support of `θ`, which lies in `D`.
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [conjWirtingerDeriv_of_notMem_tsupport fun h ↦ hy (hθD h), zero_apply,
        mul_zero],
    setIntegral_congr_fun hD.measurableSet fun y hy ↦ congrArg (· * θ y) (hpull hy),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hθD h), mul_zero]]
  refine (integral_mul_conjWirtingerDeriv_apply_eq_neg_integral_mul (v := u ∘ φ.symm)
    (fun y hy ↦ hrD y (hθD hy)) (hθ.of_le (by simp)) hθc v).trans ?_
  simp_rw [mul_comm (θ _)]

end Classical

/-! ### The weak `∂̄` operators -/

section Operators

variable [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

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

/-- For `Ω` open and weights `ψ₁`, `ψ₂` almost everywhere measurable on `Ω`, let `g` be a smooth
function with compact support whose support has finite measure for the weighted measure of
weight `ψ₂`. Then the pair of the class `u` of `g` and the class `ofSmoothForm` of the classical
`∂̄g` lies in the graph of the weak `∂̄` `weakDbar E Ω ψ₁ ψ₂`. -/
theorem mem_graph_weakDbar_ofSmoothForm_delBar (hΩ : IsOpen Ω)
    (hψ₁ : AEMeasurable ψ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    (hψ₂ : AEMeasurable ψ₂ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω))
    {u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)} {g : M → ℂ}
    (hug : u =ᵐ[weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁] g)
    (hgc : HasCompactSupport g) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g)
    (hgμ : weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₂ (tsupport g) ≠ ⊤) :
    (u, ⟨ComplexL2Form.ofSmoothForm _ hgc hgμ fun _ ↦
        SmoothAlmostComplexStructure.delBar_ofFunction_eq_zero_of_notMem_tsupport
          (SmoothAlmostComplexStructure.ofComplexManifold E M) ⟨g, hg⟩,
      ComplexL2Form.ofSmoothForm_mem_ofType _ _ _
        (SmoothForm.isOfType_zero_zero _ _).delBar⟩) ∈ (weakDbar E Ω ψ₁ ψ₂).graph := by
  refine (mem_graph_weakDbar_iff hΩ hψ₁ hψ₂).2 <|
    (hasWeakDbarOn_dbarRoughForm hΩ (hg.contMDiffOn.of_le (by simp))).congr_ae hΩ
      ((ae_weightedRestrict_iff hψ₁).1 hug) ((ae_weightedRestrict_iff hψ₂).1 ?_)
  exact ComplexL2Form.coeFn_ofSmoothForm_delBar_ofFunction_eq_dbarRoughForm
    (μ := weightedRestrict _ Ω ψ₂) (J := .ofComplexManifold E M) hgc hg hgμ

/-- For `Ω` open, a weight `ψ₁` almost everywhere measurable on `Ω` and a weight `ψ₂` continuous
on `Ω`, the class `u` of a smooth function `g` with compact support inside `Ω` lies in the domain
of the weak `∂̄` `weakDbar E Ω ψ₁ ψ₂`. -/
theorem mem_domain_weakDbar_of_contMDiff (hΩ : IsOpen Ω)
    (hψ₁ : AEMeasurable ψ₁ ((riemannianVolume 𝓘(ℝ, E) M).restrict Ω)) (hψ₂ : ContinuousOn ψ₂ Ω)
    {u : Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁)} {g : M → ℂ}
    (hug : u =ᵐ[weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁] g)
    (hgc : HasCompactSupport g) (hgΩ : tsupport g ⊆ Ω) (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ g) :
    u ∈ (weakDbar E Ω ψ₁ ψ₂).domain :=
  LinearPMap.mem_domain_of_mem_graph <|
    mem_graph_weakDbar_ofSmoothForm_delBar hΩ hψ₁ (hψ₂.aemeasurable hΩ.measurableSet) hug hgc hg
      (weightedRestrict_lt_top_of_isCompact hΩ hψ₂ hgc hgΩ).ne

/-- **The weak `∂̄` is densely defined.** For `Ω` open in a Hausdorff complex manifold with a
continuous Riemannian metric, and weights `ψ₁`, `ψ₂` continuous on `Ω`, the domain of
`weakDbar E Ω ψ₁ ψ₂` is dense in the weighted `L²` space of weight `ψ₁`: it contains the classes
of the smooth functions with compact support inside `Ω`. -/
theorem dense_domain_weakDbar [T2Space M] (hΩ : IsOpen Ω) (hψ₁ : ContinuousOn ψ₁ Ω)
    (hψ₂ : ContinuousOn ψ₂ Ω) :
    Dense ((weakDbar E Ω ψ₁ ψ₂).domain :
      Set (Lp ℂ 2 (weightedRestrict (riemannianVolume 𝓘(ℝ, E) M) Ω ψ₁))) := by
  refine (dense_hasCompactSupport_contMDiff_weightedRestrict 𝓘(ℝ, E) (p := 2)
    ENNReal.ofNat_ne_top hΩ hψ₁).mono ?_
  rintro u ⟨g, hug, hgc, hgΩ, hg⟩
  exact mem_domain_weakDbar_of_contMDiff hΩ (hψ₁.aemeasurable hΩ.measurableSet) hψ₂ hug hgc hgΩ
    hg

/-- **The weak `∂̄` of a function smooth near the closure.** Let `Ω` be an open set with compact
closure in a complex manifold with a continuous Riemannian metric, let the weights `ψ₁`, `ψ₂` be
continuous and bounded below on `Ω`, and let `F` be smooth on an open set `U ⊇ closure Ω`. Then
the class `u` of `F` in the weighted `L²` space of weight `ψ₁` lies in the domain of
`weakDbar E Ω ψ₁ ψ₂`, and `weakDbar` sends it to the class of the classical `∂̄F`: at almost
every point `x`, its value on `v` is `∂̄F x (v)` (Tau Ceti's
`TauCeti.SmoothAlmostComplexStructure.dbarFunction`). -/
theorem weakDbar_apply_of_contMDiffOn [T2Space M] (hΩ : IsOpen Ω) (hΩc : IsCompact (closure Ω))
    (hψ₁ : ContinuousOn ψ₁ Ω) (hψ₁b : BddBelow (ψ₁ '' Ω)) (hψ₂ : ContinuousOn ψ₂ Ω)
    (hψ₂b : BddBelow (ψ₂ '' Ω)) {U : Set M} (hU : IsOpen U) (hΩU : closure Ω ⊆ U) {F : M → ℂ}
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
  -- A smooth function `G` with compact support, equal to `F` near `closure Ω`.
  obtain ⟨G, hGs, hGc, -, hGF⟩ :=
    hΩc.exists_contMDiff_hasCompactSupport_eventuallyEq 𝓘(ℝ, E) hU hΩU hF
  have hGF' {x : M} (hx : x ∈ Ω) : G =ᶠ[𝓝 x] F :=
    hGF.filter_mono (nhds_le_nhdsSet (subset_closure hx))
  -- The weighted measures are finite.
  have hμΩ : μ Ω ≠ (∞ : ℝ≥0∞) :=
    ((measure_mono subset_closure).trans_lt hΩc.measure_lt_top).ne
  have := isFiniteMeasure_weightedRestrict hΩ.measurableSet hμΩ hψ₁b
  have := isFiniteMeasure_weightedRestrict hΩ.measurableSet hμΩ hψ₂b
  have hψ₁m : AEMeasurable ψ₁ (μ.restrict Ω) := hψ₁.aemeasurable hΩ.measurableSet
  have hψ₂m : AEMeasurable ψ₂ (μ.restrict Ω) := hψ₂.aemeasurable hΩ.measurableSet
  -- The class of `G`, and the pair of it and the class of `∂̄G` in the graph.
  have hGm : MemLp G 2 (weightedRestrict μ Ω ψ₁) := hGs.continuous.memLp_of_hasCompactSupport hGc
  have hgraph := mem_graph_weakDbar_ofSmoothForm_delBar hΩ hψ₁m hψ₂m hGm.coeFn_toLp hGc hGs
    (measure_ne_top _ _)
  have hu := LinearPMap.mem_domain_of_mem_graph hgraph
  refine ⟨_, hu, ?_, ?_⟩
  · filter_upwards [hGm.coeFn_toLp, ae_weightedRestrict_mem hΩ.measurableSet] with x h₁ h₂
    rw [h₁]
    exact (hGF' h₂).eq_of_nhds
  rw [← (LinearPMap.image_iff hu).2 hgraph]
  filter_upwards [ComplexL2Form.coeFn_ofSmoothForm_delBar_ofFunction
    (μ := weightedRestrict μ Ω ψ₂) hGc hGs (measure_ne_top _ _),
    ae_weightedRestrict_mem hΩ.measurableSet] with x hx hxΩ v
  rw [hx v, J.dbarFunction_congr_of_eventuallyEq (hGF' hxΩ)]

end Operators

end WeakDbar

end SymplecticGeometry

end
