/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Flow
import TauCeti.Geometry.Manifold.Flow.Complete
import TauCeti.Geometry.Manifold.Flow.Variational
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Duhamel's formula for the parameter derivative of a perturbed flow

In the setting of `SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.SlabPerturbation.Flow`,
let `φ = flowOf X₀` and let `D u` be the derivative at `s = 0` of
`s ↦ flowOf (X₀ + ∑ i, s i • Y i) u x`. Transporting `D u w` back to `x` by the differential of
`φ (-u)` gives a curve `K` in `T_x M`, and `K` has derivative the transport back to `x` of the
perturbation `∑ i, w i • Y i` met along the orbit
(`TauCeti.hasDerivAt_mfderiv_flowOf_neg_mfderiv_flowOf_add_sum_smul`). Since `K 0 = 0`,
integrating and carrying the result forward by the differential of `φ t` gives the
variation-of-constants formula
`D t w = dφₜ(x) (∫ u in 0..t, dφ₋ᵤ(φᵤ x) (∑ i, w i • Y i (φᵤ x)))`
(`TauCeti.mfderiv_flowOf_add_sum_smul_apply_eq_mfderiv_flowOf_integral`).

The derivative of `K` is computed in an extended chart `e` around `φ u₀ x`: near `u₀`,
`K u = P(u)⁻¹ J(u)`, where `P(u) = d(e ∘ φᵤ)ₓ` solves the homogeneous variational equation
`P' = A P` (Tau Ceti's `TauCeti.hasDerivAt_mfderiv_extChartAt_comp_flowOf`) and the chart reading
`J(u) = de(D u w)` solves the inhomogeneous one `J' = A J + b`
(`TauCeti.hasDerivAt_mfderiv_extChartAt_flowOf_add_sum_smul`). Then
`(P⁻¹ J)' = -P⁻¹ A P P⁻¹ J + P⁻¹ (A J + b) = P⁻¹ b`. The argument is that of Tau Ceti's
`TauCeti.fst_fderiv_perturbedFlow_apply_eq_neg_integral` in a normed space, adapted here to a
manifold, where it runs chart by chart; that theorem is stated for the negative gradient flow, so
its right-hand side carries a minus sign that does not appear here.

## Main declarations

* `TauCeti.isInvertible_mfderiv_extChartAt_comp_flowOf`,
  `TauCeti.ringInverse_mfderiv_extChartAt_comp_flowOf_apply`: read in a chart, the differential
  of a flow map is invertible, and its inverse is the differential of the flow map back.
* `TauCeti.sum_smul_mpullbackWithin_extChartAt_symm_apply`: the chart reading of a linear
  combination of vector fields.
* `TauCeti.hasDerivAt_mfderiv_flowOf_neg_mfderiv_flowOf_add_sum_smul`: the derivative of the
  parameter derivative transported back to the initial point.
* `TauCeti.continuous_mfderiv_flowOf_neg_apply_sum_smul`: the transported perturbation depends
  continuously on the time.
* `TauCeti.mfderiv_flowOf_add_sum_smul_apply_eq_mfderiv_flowOf_integral`: Duhamel's formula.

## References

* [P. Hartman, *Ordinary Differential Equations*][Hartman2002], Chapter V, Theorem 3.1
  (the derivative of the solution of an equation with respect to a parameter)
-/

public section

open Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

section Chart

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

/-- **The differential of a flow map read in a chart is invertible.** Let `v` be a `C¹` vector
field on a Hausdorff boundaryless manifold modelled on a finite-dimensional space, `(u, x)` a
point of the domain of its flow `φ = flowOf v`, and `e = extChartAt I z` an extended chart whose
source contains `φᵤ x`. Then `d(e ∘ φᵤ)ₓ` is invertible. -/
theorem isInvertible_mfderiv_extChartAt_comp_flowOf [T2Space M]
    {v : (x : M) → TangentSpace I x} (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {u : ℝ} {x z : M} (hu : (u, x) ∈ flowDomain v)
    (hy : flowOf v u x ∈ (extChartAt I z).source) :
    (mfderiv I 𝓘(ℝ, E) (extChartAt I z ∘ flowOf v u) x).IsInvertible := by
  have he := mdifferentiableAt_extChartAt (I := I) (x := z)
    (by rwa [← extChartAt_source I] : flowOf v u x ∈ (chartAt H z).source)
  rw [mfderiv_comp x he (mdifferentiableAt_flowOf_apply hv hu)]
  exact (isInvertible_mfderiv_extChartAt hy).comp
    ((isInvertible_mfderiv_iff_injective rfl).2 (bijective_mfderiv_flowOf hv hu).1)

/-- **The inverse of the differential of a flow map read in a chart.** In the setting of
`TauCeti.isInvertible_mfderiv_extChartAt_comp_flowOf`, the inverse of `d(e ∘ φᵤ)ₓ` sends the
chart reading `de w` of a tangent vector `w` at `φᵤ x` to `dφ₋ᵤ w`. -/
theorem ringInverse_mfderiv_extChartAt_comp_flowOf_apply [T2Space M]
    {v : (x : M) → TangentSpace I x} (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    {u : ℝ} {x z : M} (hu : (u, x) ∈ flowDomain v)
    (hy : flowOf v u x ∈ (extChartAt I z).source) (w : TangentSpace I (flowOf v u x)) :
    Ring.inverse (M₀ := E →L[ℝ] E) (mfderiv I 𝓘(ℝ, E) (extChartAt I z ∘ flowOf v u) x)
        (mfderiv I 𝓘(ℝ, E) (extChartAt I z) (flowOf v u x) w) =
      (mfderiv I I (flowOf v (-u)) (flowOf v u x) w : E) := by
  have he := mdifferentiableAt_extChartAt (I := I) (x := z)
    (by rwa [← extChartAt_source I] : flowOf v u x ∈ (chartAt H z).source)
  have hinv := isInvertible_mfderiv_extChartAt_comp_flowOf hv hu hy
  rw [mfderiv_comp x he (mdifferentiableAt_flowOf_apply hv hu)] at hinv ⊢
  rw [ContinuousLinearMap.ringInverse_eq_inverse]
  refine hinv.inverse_apply_eq.mpr ?_
  -- The composite is applied to a vector at `flowOf v (-u) (flowOf v u x)`, a point equal to
  -- `x` but not by definition, so `ContinuousLinearMap.comp_apply` cannot rewrite it; both
  -- tangent spaces are `E`, and the composite applies the two maps in turn by definition.
  exact congrArg (fun a : E ↦ (mfderiv I 𝓘(ℝ, E) (extChartAt I z) (flowOf v u x) a : E))
    (mfderiv_flowOf_mfderiv_flowOf_neg_apply hv hu w).symm

omit [FiniteDimensional ℝ E] in
/-- **The chart reading of a linear combination of vector fields.** On a boundaryless model, the
inverse-chart pullbacks of vector fields `Y i`, combined with coefficients `w i` at the chart
image of a point `y` of the chart source, give the image of `∑ i, w i • Y i y` under the
derivative of the chart. -/
theorem sum_smul_mpullbackWithin_extChartAt_symm_apply {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (Y : ι → (x : M) → TangentSpace I x) {y z : M} (hy : y ∈ (extChartAt I z).source) :
    ∑ i, w i • (show E from VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I z).symm (Y i)
        (range I) (extChartAt I z y)) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I z) y (∑ i, w i • Y i y) := by
  simp only [map_sum, map_smul, I.range_eq_univ, VectorField.mpullbackWithin_univ]
  exact Finset.sum_congr rfl fun i _ ↦ congrArg (w i • ·)
    (VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv _ hy (by simp [I.range_eq_univ]))

end Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {ι : Type*} [Fintype ι] {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {Y : ι → (x : M) → TangentSpace 𝓘(ℝ, E) x}

variable (hX₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hY : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
      (fun x ↦ (⟨x, Y i x⟩ : TangentBundle 𝓘(ℝ, E) M)))
include hX₀ hY

/-- **The transported parameter derivative of a perturbed flow.** In the setting of
`TauCeti.contMDiff_flowOf_add_sum_smul`, write `φ = flowOf X₀` and let `D u` be the derivative of
`s ↦ flowOf (X₀ + ∑ i, s i • Y i) u x` at `s = 0`. For a direction `w`, the curve
`u ↦ dφ₋ᵤ(φᵤ x) (D u w)` in `T_x M` has derivative, at every time `t`, the perturbation
`∑ i, w i • Y i` at `φₜ x` transported back to `x`: `dφ₋ₜ(φₜ x) (∑ i, w i • Y i (φₜ x))`. -/
theorem hasDerivAt_mfderiv_flowOf_neg_mfderiv_flowOf_add_sum_smul (x : M) (w : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun u ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ (-u)) (flowOf X₀ u x)
        (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) u x) 0 w) :
          E))
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ (-t)) (flowOf X₀ t x)
        (∑ i, w i • Y i (flowOf X₀ t x)) : E) t := by
  have hv : CMDiff 1 (fun y ↦ (⟨y, X₀ y⟩ : TangentBundle 𝓘(ℝ, E) M)) := hX₀.of_le (by simp)
  set z := flowOf X₀ t x
  set e := extChartAt 𝓘(ℝ, E) z
  have hcomplete := isCompleteVectorField_of_compactSpace hv
  have ht := hcomplete.mem_flowDomain t x
  have hz : z ∈ e.source := mem_extChartAt_source z
  -- Near `t` the orbit stays in the chart source.
  have hnear : ∀ᶠ u in 𝓝 t, flowOf X₀ u x ∈ e.source :=
    (mdifferentiableAt_flowOf hv ht).continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source z).mem_nhds hz)
  set P : ℝ → E →L[ℝ] E := fun u ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e ∘ flowOf X₀ u) x
  set J : ℝ → E := fun u ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e (flowOf X₀ u x)
    (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) u x) 0 w) : E)
  set A := fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X₀ (range 𝓘(ℝ, E)))
    (e z)
  set b : E := ∑ i, w i • (show E from VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Y i)
    (range 𝓘(ℝ, E)) (e z))
  have hP : HasDerivAt P (A.comp (P t)) t := hasDerivAt_mfderiv_extChartAt_comp_flowOf hv ht hz
  have hJ : HasDerivAt J (A (J t) + b) t :=
    hasDerivAt_mfderiv_extChartAt_flowOf_add_sum_smul hX₀ hY hz w
  -- `P t` is invertible, with inverse `de v ↦ dφ₋ₜ v`.
  have hPu : IsUnit (P t) := ContinuousLinearMap.isInvertible_iff_isUnit.1
    (isInvertible_mfderiv_extChartAt_comp_flowOf hv ht hz)
  have hinvP := (hasFDerivAt_ringInverse (𝕜 := ℝ) hPu.unit).comp_hasDerivAt t
    (hPu.unit_spec ▸ hP)
  rw [hPu.unit_spec] at hinvP
  have hK := hinvP.clm_apply hJ
  refine (hK.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hnear] with u hu
    exact (ringInverse_mfderiv_extChartAt_comp_flowOf_apply hv (hcomplete.mem_flowDomain u x)
      hu _).symm
  · -- `(P⁻¹ J)' = -P⁻¹ A P P⁻¹ J + P⁻¹ (A J + b) = P⁻¹ b`.
    have hPP : P t * Ring.inverse (P t) = 1 := Ring.mul_inverse_cancel _ hPu
    have hb : b = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e z (∑ i, w i • Y i z) :=
      sum_smul_mpullbackWithin_extChartAt_symm_apply w Y hz
    have hfin : Ring.inverse (P t) b =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ (-t)) z (∑ i, w i • Y i z) : E) := by
      rw [hb]
      exact ringInverse_mfderiv_extChartAt_comp_flowOf_apply hv ht hz _
    rw [← hfin]
    have hPP' : ∀ v, P t (Ring.inverse (P t) v) = v := fun v ↦ by
      simpa using DFunLike.congr_fun hPP v
    have hUi : (↑hPu.unit⁻¹ : E →L[ℝ] E) = Ring.inverse (P t) := by
      rw [← Ring.inverse_unit, hPu.unit_spec]
    rw [neg_apply, ContinuousLinearMap.mulLeftRight_apply, neg_apply, hUi, mul_apply_eq_comp,
      mul_apply_eq_comp, ContinuousLinearMap.comp_apply, hPP', map_add, Function.comp_apply]
    abel

/-- **The transported perturbation is continuous in the time.** In the setting of
`TauCeti.contMDiff_flowOf_add_sum_smul`, with `φ = flowOf X₀`, the vector
`dφ₋ᵤ(φᵤ x) (∑ i, w i • Y i (φᵤ x))` of `T_x M` depends continuously on `u`. -/
theorem continuous_mfderiv_flowOf_neg_apply_sum_smul (x : M) (w : ι → ℝ) :
    Continuous fun u ↦ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ (-u)) (flowOf X₀ u x)
      (∑ i, w i • Y i (flowOf X₀ u x)) : E) := by
  have hv : CMDiff 1 (fun y ↦ (⟨y, X₀ y⟩ : TangentBundle 𝓘(ℝ, E) M)) := hX₀.of_le (by simp)
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  set z := flowOf X₀ t x
  set e := extChartAt 𝓘(ℝ, E) z
  have hcomplete := isCompleteVectorField_of_compactSpace hv
  have ht := hcomplete.mem_flowDomain t x
  have hz : z ∈ e.source := mem_extChartAt_source z
  have hcurve := (mdifferentiableAt_flowOf hv ht).continuousAt
  have hnear : ∀ᶠ u in 𝓝 t, flowOf X₀ u x ∈ e.source :=
    hcurve.preimage_mem_nhds ((isOpen_extChartAt_source z).mem_nhds hz)
  set P : ℝ → E →L[ℝ] E := fun u ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (e ∘ flowOf X₀ u) x
  have hP : ContinuousAt P t := (hasDerivAt_mfderiv_extChartAt_comp_flowOf hv ht hz).continuousAt
  have hPu : IsUnit (P t) := ContinuousLinearMap.isInvertible_iff_isUnit.1
    (isInvertible_mfderiv_extChartAt_comp_flowOf hv ht hz)
  have hinv : ContinuousAt (fun u ↦ Ring.inverse (P u)) t :=
    (hPu.unit_spec ▸ NormedRing.inverse_continuousAt hPu.unit).comp hP
  -- The chart reading of the perturbation along the orbit.
  set b : ℝ → E := fun u ↦ ∑ i, w i • (show E from VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
    e.symm (Y i) (range 𝓘(ℝ, E)) (e (flowOf X₀ u x)))
  have he : ContinuousAt (fun u ↦ e (flowOf X₀ u x)) t :=
    ContinuousAt.comp (f := fun u ↦ flowOf X₀ u x) (continuousAt_extChartAt z) hcurve
  have hb : ContinuousAt b t := by
    refine tendsto_finsetSum _ fun i _ ↦ continuousAt_const.smul ?_
    refine ContinuousAt.comp (g := VectorField.mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (Y i)
      (range 𝓘(ℝ, E))) ?_ he
    exact ((MDifferentiableAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mem
      ((hY i).mdifferentiableAt (x := z) (by simp)) hz).differentiableAt
        (by simp)).continuousAt
  refine (hinv.clm_apply hb).congr ?_
  filter_upwards [hnear] with u hu
  simp only [b]
  rw [sum_smul_mpullbackWithin_extChartAt_symm_apply w Y hu]
  exact ringInverse_mfderiv_extChartAt_comp_flowOf_apply hv (hcomplete.mem_flowDomain u x) hu _

/-- **Duhamel's formula for a perturbed flow.** In the setting of
`TauCeti.contMDiff_flowOf_add_sum_smul`, write `φ = flowOf X₀` and let `D t` be the derivative
of `s ↦ flowOf (X₀ + ∑ i, s i • Y i) t x` at `s = 0`. Then for every direction `w`,
`D t w = dφₜ(x) (∫ u in 0..t, dφ₋ᵤ(φᵤ x) (∑ i, w i • Y i (φᵤ x)))`: the perturbation met along
the orbit is transported back to `x`, integrated, and carried forward to time `t`. This is the
analogue on a manifold of Tau Ceti's `TauCeti.fst_fderiv_perturbedFlow_apply_eq_neg_integral`,
whose minus sign comes from its use of the negative gradient. -/
theorem mfderiv_flowOf_add_sum_smul_apply_eq_mfderiv_flowOf_integral (x : M) (w : ι → ℝ)
    (t : ℝ) :
    mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) t x) 0 w =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ t) x
        (show E from ∫ u in (0 : ℝ)..t, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ (-u))
          (flowOf X₀ u x) (∑ i, w i • Y i (flowOf X₀ u x)) : E)) := by
  have hv : CMDiff 1 (fun y ↦ (⟨y, X₀ y⟩ : TangentBundle 𝓘(ℝ, E) M)) := hX₀.of_le (by simp)
  have ht := (isCompleteVectorField_of_compactSpace hv).mem_flowDomain t x
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_mfderiv_flowOf_neg_mfderiv_flowOf_add_sum_smul hX₀ hY x w u)
    ((continuous_mfderiv_flowOf_neg_apply_sum_smul hX₀ hY x w).intervalIntegrable 0 t)
  -- At time `0` the perturbed flows all fix `x`, so the parameter derivative vanishes.
  have h0 : mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E)
      (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) 0 x) 0 = 0 := by
    rw [show (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) 0 x) = fun _ ↦ x from
      funext fun _ ↦ flowOf_zero _ x]
    exact mfderiv_const
  have hK0 : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ (-0)) (flowOf X₀ 0 x)
      (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) 0 x) 0 w) :
        E) = 0 := by
    rw [h0]
    -- The zero map applied to `w` is `0` by definition; `zero_apply` cannot rewrite it here,
    -- since `w : ι → ℝ` is a tangent vector at `0` only up to definitional unfolding.
    exact map_zero _
  rw [hK0] at hFTC
  -- All tangent spaces are `E`; the integral is a vector at `x` only up to this identification,
  -- so the two sides are matched by `congrArg` rather than by rewriting.
  exact (mfderiv_flowOf_mfderiv_flowOf_neg_apply hv ht _).symm.trans
    (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (flowOf X₀ t) x) (hFTC.trans (sub_zero _)).symm)

end TauCeti

end
