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
import SymplecticGeometry.MeasureTheory.Function.LpSection.AeMem
import SymplecticGeometry.Topology.Algebra.Module.Alternating.AlmostComplexType

/-!
# Weighted `L²` spaces of functions and `(0,q)`-forms on an open set

This file sets up the Hilbert spaces on which the weak `∂̄` operator of `L²` theory acts, on an
open set `Ω` of a manifold with a measure `μ` (on a complex manifold, the Riemannian volume of a
smooth metric) and a weight `ψ : M → ℝ` continuous on `Ω`.

* The weighted measure `SymplecticGeometry.weightedRestrict μ Ω ψ` is `μ` restricted to `Ω`, with
  density `exp (-ψ)`. It has the null sets of `μ.restrict Ω`
  (`SymplecticGeometry.weightedRestrict_apply_eq_zero_iff`,
  `SymplecticGeometry.ae_weightedRestrict_iff`), charges every nonempty open subset of `Ω` when
  `μ` charges nonempty open sets (`SymplecticGeometry.weightedRestrict_pos_of_isOpen`), and is
  finite on compact subsets of `Ω` when `μ` is locally finite
  (`SymplecticGeometry.weightedRestrict_lt_top_of_isCompact`).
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

## Main definitions

* `SymplecticGeometry.weightedRestrict μ Ω ψ`: the measure `exp (-ψ) • μ` restricted to `Ω`.
* `SymplecticGeometry.ComplexL2Form.ofType J p q μ`: the square-integrable forms of type `(p,q)`.

## Main results

* `SymplecticGeometry.ae_weightedRestrict_iff`: almost everywhere for the weighted measure is
  almost everywhere on `Ω` for `μ`.
* `SymplecticGeometry.weightedRestrict_lt_top_of_isCompact`: compact subsets of `Ω` have finite
  weighted measure.
* `SymplecticGeometry.ComplexL2Form.isClosed_ofType`: the forms of type `(p,q)` form a closed
  subspace, hence a Hilbert space.

## References

* [J.-P. Demailly, *Complex Analytic and Differential Geometry*][Demailly2012], Chapter VIII.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff ENNReal Manifold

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

variable [TopologicalSpace M] [OpensMeasurableSpace M]

/-- For `Ω` open and `ψ` continuous on `Ω`, a set is null for the weighted measure exactly when
its part in `Ω` is null for `μ`. -/
theorem weightedRestrict_apply_eq_zero_iff (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) :
    weightedRestrict μ Ω ψ s = 0 ↔ μ (s ∩ Ω) = 0 := by
  have h : AEMeasurable (fun x ↦ ENNReal.ofReal (Real.exp (-ψ x))) (μ.restrict Ω) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn hψ.neg)).aemeasurable hΩ.measurableSet
  rw [weightedRestrict_def, withDensity_apply_eq_zero' h]
  simp [Real.exp_pos, Measure.restrict_apply' hΩ.measurableSet]

/-- For `Ω` open and `ψ` continuous on `Ω`, a property holds almost everywhere for the weighted
measure exactly when it holds at almost every point of `Ω` for `μ`. -/
theorem ae_weightedRestrict_iff (hΩ : IsOpen Ω) (hψ : ContinuousOn ψ Ω) {P : M → Prop} :
    (∀ᵐ x ∂weightedRestrict μ Ω ψ, P x) ↔ ∀ᵐ x ∂μ.restrict Ω, P x := by
  have h : AEMeasurable (fun x ↦ ENNReal.ofReal (Real.exp (-ψ x))) (μ.restrict Ω) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      (Real.continuous_exp.comp_continuousOn hψ.neg)).aemeasurable hΩ.measurableSet
  rw [weightedRestrict_def, ae_withDensity_iff' h]
  simp [Real.exp_pos]

/-- If `μ` charges every nonempty open set, the weighted measure charges every nonempty open
subset of `Ω`. -/
theorem weightedRestrict_pos_of_isOpen [μ.IsOpenPosMeasure] (hΩ : IsOpen Ω)
    (hψ : ContinuousOn ψ Ω) {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) (hUΩ : U ⊆ Ω) :
    0 < weightedRestrict μ Ω ψ U := by
  rw [pos_iff_ne_zero, Ne, weightedRestrict_apply_eq_zero_iff hΩ hψ, inter_eq_left.2 hUΩ]
  exact hU.measure_ne_zero μ hne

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
    filter_upwards [TauCeti.LpSection.coeFn_zero (𝕜 := ℂ) (F := E [⋀^Fin (p + q)]→L[ℝ] ℂ)
      (E := WithHermitianGram I M (p + q)) (p := 2) (μ := μ)] with x h
    simp [h]
  smul_mem' c f hf := by
    filter_upwards [hf, TauCeti.LpSection.coeFn_smul (f := f) c] with x hfx h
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

end
