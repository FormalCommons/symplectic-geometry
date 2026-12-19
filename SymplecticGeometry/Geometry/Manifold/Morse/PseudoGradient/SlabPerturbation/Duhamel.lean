/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import SymplecticGeometry.Geometry.Manifold.Flow.Chart
import SymplecticGeometry.Geometry.Manifold.Flow.Parametric.Variational
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Geometry.Manifold.Flow.Variational
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Duhamel's formula for the parameter derivative of a perturbed flow

On a Hausdorff `C²` manifold with a boundaryless model in a finite-dimensional space, with `C¹`
vector fields `X₀` and `Y i`, let `φ = flowOf X₀` and let `D u` be the derivative at `s = 0` of
`s ↦ flowOf (X₀ + ∑ i, s i • Y i) u x`. Transporting `D u w` back to `x` by the differential of
`φ (-u)` gives a curve `K` in `T_x M`, and at every time at which the flow from `x` is defined,
`K` has derivative the transport back to `x` of the perturbation `∑ i, w i • Y i` met along the
orbit (`TauCeti.hasDerivAt_mfderiv_flowOf_neg_mfderiv_flowOf_add_sum_smul`). Since `K 0 = 0`,
integrating and carrying the result forward by the differential of `φ t` gives, for every time
`t` at which the flow from `x` is defined, the variation-of-constants formula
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
its right-hand side carries a minus sign that does not appear here. The derivative of `P⁻¹ J` is
Tau Ceti's `HasDerivAt.clm_inverse_apply_of_completeSpace`, and `P⁻¹` is read off by
`TauCeti.ringInverse_mfderiv_extChartAt_comp_flowOf_apply` and `b` by
`VectorField.sum_smul_mpullbackWithin_extChartAt_symm_apply`.

## Main declarations

* `TauCeti.hasDerivAt_mfderiv_flowOf_neg_mfderiv_flowOf_add_sum_smul`: the derivative of the
  parameter derivative transported back to the initial point.
* `TauCeti.continuousOn_mfderiv_flowOf_neg_apply_sum_smul`: the transported perturbation depends
  continuously on the time.
* `TauCeti.mfderiv_flowOf_add_sum_smul_apply_eq_mfderiv_flowOf_integral`: Duhamel's formula.

## References

* [P. Hartman, *Ordinary Differential Equations*][Hartman2002], Chapter V, Theorem 3.1
  (the derivative of the solution of an equation with respect to a parameter)
-/

public section

open Set Filter
open scoped Manifold Topology

namespace TauCeti
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  {ι : Type*} [Fintype ι] {X₀ : (x : M) → TangentSpace I x}
  {Y : ι → (x : M) → TangentSpace I x}

variable (hX₀ : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X₀ x⟩ : TangentBundle I M)))
    (hY : ∀ i, ContMDiff I I.tangent 1 (fun x ↦ (⟨x, Y i x⟩ : TangentBundle I M)))
include hX₀ hY

/-- **The transported parameter derivative of a perturbed flow.** On a Hausdorff `C²` manifold
with a boundaryless model in a finite-dimensional space, let `X₀` and every `Y i` be `C¹`
vector fields, write `φ = flowOf X₀`, and let `D u` be the derivative of
`s ↦ flowOf (X₀ + ∑ i, s i • Y i) u x` at `s = 0`. Let `(t, x)` lie in the flow domain of `X₀`
and let `w` be a direction. Then the curve `u ↦ dφ₋ᵤ(φᵤ x) (D u w)` in `T_x M` has derivative at
`t` the perturbation `∑ i, w i • Y i` at `φₜ x` transported back to `x`:
`dφ₋ₜ(φₜ x) (∑ i, w i • Y i (φₜ x))`. -/
theorem hasDerivAt_mfderiv_flowOf_neg_mfderiv_flowOf_add_sum_smul {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain X₀) (w : ι → ℝ) :
    HasDerivAt (fun u ↦ (mfderiv I I (flowOf X₀ (-u)) (flowOf X₀ u x)
        (mfderiv 𝓘(ℝ, ι → ℝ) I (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) u x) 0 w) :
          E))
      (mfderiv I I (flowOf X₀ (-t)) (flowOf X₀ t x)
        (∑ i, w i • Y i (flowOf X₀ t x)) : E) t := by
  set z := flowOf X₀ t x
  set e := extChartAt I z
  have hz : z ∈ e.source := mem_extChartAt_source z
  -- Near `t` the flow from `x` is defined and stays in the chart source.
  have hnear : ∀ᶠ u in 𝓝 t, (u, x) ∈ flowDomain X₀ ∧ flowOf X₀ u x ∈ e.source :=
    (Continuous.prodMk_left x).continuousAt.preimage_mem_nhds
      ((isOpen_setOf_mem_flowDomain_and_flowOf_mem hX₀ (isOpen_extChartAt_source z)).mem_nhds
        ⟨ht, hz⟩)
  set P : ℝ → E →L[ℝ] E := fun u ↦ mfderiv I 𝓘(ℝ, E) (e ∘ flowOf X₀ u) x
  set J : ℝ → E := fun u ↦ (mfderiv I 𝓘(ℝ, E) e (flowOf X₀ u x)
    (mfderiv 𝓘(ℝ, ι → ℝ) I (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) u x) 0 w) : E)
  set A := fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I e.symm X₀ (range I)) (e z)
  set b : E := ∑ i, w i • (show E from VectorField.mpullbackWithin 𝓘(ℝ, E) I e.symm (Y i)
    (range I) (e z))
  have hP : HasDerivAt P (A.comp (P t)) t := hasDerivAt_mfderiv_extChartAt_comp_flowOf hX₀ ht hz
  have hJ : HasDerivAt J (A (J t) + b) t := by
    simpa only [A, b, I.range_eq_univ, VectorField.mpullbackWithin_univ] using
      hasDerivAt_mfderiv_extChartAt_flowOf_add_sum_smul hX₀ hY ht hz w
  -- `P t` is invertible, with inverse `de v ↦ dφ₋ₜ v`.
  have hPi : (P t).IsInvertible := isInvertible_mfderiv_extChartAt_comp_flowOf hX₀ ht hz
  refine ((hP.clm_inverse_apply_of_completeSpace hPi hJ).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [hnear] with u hu
    rw [← ContinuousLinearMap.ringInverse_eq_inverse]
    exact (ringInverse_mfderiv_extChartAt_comp_flowOf_apply hX₀ hu.1 hu.2 _).symm
  · -- `(P⁻¹ J)' = P⁻¹ (A J + b) - P⁻¹ A P P⁻¹ J = P⁻¹ b`.
    have hb : b = mfderiv I 𝓘(ℝ, E) e z (∑ i, w i • Y i z) :=
      VectorField.sum_smul_mpullbackWithin_extChartAt_symm_apply w Y hz
    have hfin : (P t).inverse b =
        (mfderiv I I (flowOf X₀ (-t)) z (∑ i, w i • Y i z) : E) := by
      rw [hb, ← ContinuousLinearMap.ringInverse_eq_inverse]
      exact ringInverse_mfderiv_extChartAt_comp_flowOf_apply hX₀ ht hz _
    rw [← hfin, ContinuousLinearMap.comp_apply, hPi.self_apply_inverse, map_add,
      add_sub_cancel_left]

/-- **The transported perturbation is continuous in the time.** On a Hausdorff `C²` manifold
with a boundaryless model in a finite-dimensional space, let `X₀` and every `Y i` be `C¹`
vector fields and write `φ = flowOf X₀`. Then the vector `dφ₋ᵤ(φᵤ x) (∑ i, w i • Y i (φᵤ x))` of
`T_x M` depends continuously on `u` on the set of times at which the flow from `x` is
defined. -/
theorem continuousOn_mfderiv_flowOf_neg_apply_sum_smul (x : M) (w : ι → ℝ) :
    ContinuousOn (fun u ↦ (mfderiv I I (flowOf X₀ (-u)) (flowOf X₀ u x)
      (∑ i, w i • Y i (flowOf X₀ u x)) : E)) {u | (u, x) ∈ flowDomain X₀} := by
  intro t ht
  refine ContinuousAt.continuousWithinAt ?_
  set z := flowOf X₀ t x
  set e := extChartAt I z
  have hz : z ∈ e.source := mem_extChartAt_source z
  have hcurve := (mdifferentiableAt_flowOf hX₀ ht).continuousAt
  have hnear : ∀ᶠ u in 𝓝 t, (u, x) ∈ flowDomain X₀ ∧ flowOf X₀ u x ∈ e.source :=
    (Continuous.prodMk_left x).continuousAt.preimage_mem_nhds
      ((isOpen_setOf_mem_flowDomain_and_flowOf_mem hX₀ (isOpen_extChartAt_source z)).mem_nhds
        ⟨ht, hz⟩)
  set P : ℝ → E →L[ℝ] E := fun u ↦ mfderiv I 𝓘(ℝ, E) (e ∘ flowOf X₀ u) x
  have hP : ContinuousAt P t := (hasDerivAt_mfderiv_extChartAt_comp_flowOf hX₀ ht hz).continuousAt
  have hPu : IsUnit (P t) := ContinuousLinearMap.isInvertible_iff_isUnit.1
    (isInvertible_mfderiv_extChartAt_comp_flowOf hX₀ ht hz)
  have hinv : ContinuousAt (fun u ↦ Ring.inverse (P u)) t := hP.ringInverse hPu
  -- The chart reading of the perturbation along the orbit.
  set b : ℝ → E := fun u ↦ ∑ i, w i • (show E from VectorField.mpullbackWithin 𝓘(ℝ, E) I
    e.symm (Y i) (range I) (e (flowOf X₀ u x)))
  have he : ContinuousAt (fun u ↦ e (flowOf X₀ u x)) t :=
    ContinuousAt.comp (f := fun u ↦ flowOf X₀ u x) (continuousAt_extChartAt z) hcurve
  have hb : ContinuousAt b t := by
    refine tendsto_finsetSum _ fun i _ ↦ continuousAt_const.smul ?_
    refine ContinuousAt.comp (g := VectorField.mpullbackWithin 𝓘(ℝ, E) I e.symm (Y i)
      (range I)) ?_ he
    exact ((MDifferentiableAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mem
      ((hY i).mdifferentiableAt (x := z) (by simp)) hz).differentiableAt
        (by simp [I.range_eq_univ])).continuousAt
  refine (hinv.clm_apply hb).congr ?_
  filter_upwards [hnear] with u hu
  simp only [b]
  rw [VectorField.sum_smul_mpullbackWithin_extChartAt_symm_apply w Y hu.2]
  exact ringInverse_mfderiv_extChartAt_comp_flowOf_apply hX₀ hu.1 hu.2 _

/-- **Duhamel's formula for a perturbed flow.** On a Hausdorff `C²` manifold with a boundaryless
model in a finite-dimensional space, let `X₀` and every `Y i` be `C¹` vector fields, write
`φ = flowOf X₀`, and let `D t` be the derivative of `s ↦ flowOf (X₀ + ∑ i, s i • Y i) t x` at
`s = 0`. If `(t, x)` lies in the flow domain of `X₀`, then for every direction `w`,
`D t w = dφₜ(x) (∫ u in 0..t, dφ₋ᵤ(φᵤ x) (∑ i, w i • Y i (φᵤ x)))`: the perturbation met along
the orbit is transported back to `x`, integrated, and carried forward to time `t`. This is the
analogue on a manifold of Tau Ceti's `TauCeti.fst_fderiv_perturbedFlow_apply_eq_neg_integral`,
whose minus sign comes from its use of the negative gradient. -/
theorem mfderiv_flowOf_add_sum_smul_apply_eq_mfderiv_flowOf_integral {t : ℝ} {x : M}
    (ht : (t, x) ∈ flowDomain X₀) (w : ι → ℝ) :
    mfderiv 𝓘(ℝ, ι → ℝ) I (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) t x) 0 w =
      mfderiv I I (flowOf X₀ t) x
        (show E from ∫ u in (0 : ℝ)..t, (mfderiv I I (flowOf X₀ (-u))
          (flowOf X₀ u x) (∑ i, w i • Y i (flowOf X₀ u x)) : E)) := by
  -- The flow from `x` is defined at every time between `0` and `t`.
  have hI := uIcc_subset_setOf_mem_flowDomain ht
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu ↦ hasDerivAt_mfderiv_flowOf_neg_mfderiv_flowOf_add_sum_smul hX₀ hY (hI hu) w)
    (((continuousOn_mfderiv_flowOf_neg_apply_sum_smul hX₀ hY x w).mono hI).intervalIntegrable)
  -- At time `0` the perturbed flows all fix `x`, so the parameter derivative vanishes.
  have h0 : mfderiv 𝓘(ℝ, ι → ℝ) I
      (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) 0 x) 0 = 0 := by
    rw [show (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) 0 x) = fun _ ↦ x from
      funext fun _ ↦ flowOf_zero _ x]
    exact mfderiv_const
  have hK0 : (mfderiv I I (flowOf X₀ (-0)) (flowOf X₀ 0 x)
      (mfderiv 𝓘(ℝ, ι → ℝ) I (fun s : ι → ℝ ↦ flowOf (X₀ + ∑ i, s i • Y i) 0 x) 0 w) :
        E) = 0 := by
    rw [h0]
    -- The zero map applied to `w` is `0` by definition; `zero_apply` cannot rewrite it here,
    -- since `w : ι → ℝ` is a tangent vector at `0` only up to definitional unfolding.
    exact map_zero _
  rw [hK0] at hFTC
  -- All tangent spaces are `E`; the integral is a vector at `x` only up to this identification,
  -- so the two sides are matched by `congrArg` rather than by rewriting.
  exact (mfderiv_flowOf_mfderiv_flowOf_neg_apply hX₀ ht _).symm.trans
    (congrArg (mfderiv I I (flowOf X₀ t) x) (hFTC.trans (sub_zero _)).symm)

end TauCeti

end
