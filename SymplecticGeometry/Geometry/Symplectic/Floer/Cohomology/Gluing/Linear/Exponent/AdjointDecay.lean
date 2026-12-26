/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Adjoint.Decay
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.WeightedDecay
import TauCeti.Analysis.Sobolev.Cylinder.Regularity
import TauCeti.Analysis.Sobolev.Strip.ExpWeight
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Decay of the `L²` annihilators of the weighted cylinder operator

Let `Φ i` be frames along the cylinders of a thickened Floer trajectory and `κ` an admissible
weight of rate `δ` (`ThickenedTrajectory.IsAdmissibleWeight`). On the cylinder `i`, the weighted
operator `(Φ i).weightedOperatorL κ 2 : H¹ → L²` is the first-order operator of the field
`(Φ i).weightedCoeff κ`. This file shows that a square-integrable `η` on the strip that is
orthogonal, for the real part of the `L²` product, to the image of this operator has a `C¹`
representative, of period one in `t`, bounded by `C e^{-δ |s|}`. Hence `η` lies in every `Lᵖ` of
the strip, `0 < p ≤ ∞`; in particular in `L^{r'}`, `r' = r / (r - 1)`, for every `r > 2`.

## Main results

* `CylinderFrame.det_shiftedLimitLoopAtTop_add_smul_ne_zero`,
  `CylinderFrame.det_shiftedLimitLoopAtBot_sub_smul_ne_zero`: nondegeneracy of the shifted
  limit loops for the shifts in `[0, δ]` gives that of the loops `S + δ' i` at `+∞` and
  `S - δ' i` at `-∞`, `S` the loop of shift `δ`, `δ' ∈ [0, δ]`: the hypotheses of the general
  decay theorem for annihilators.
* `IsAdmissibleWeight.exists_contDiff_ae_eq_norm_le_mul_exp_abs_of_weightedCoeff`:
  the decay for annihilators of the image of the test sections.
* `IsAdmissibleWeight.exists_contDiff_ae_eq_norm_le_mul_exp_abs_of_weightedOperatorL`:
  the same for annihilators of the image of `H¹`.
* `IsAdmissibleWeight.memLp_of_forall_integral_inner_weightedOperatorL_eq_zero`: such an
  annihilator lies in every `Lᵖ` of the strip.

## Proof

This is
`Floer.exists_contDiff_ae_eq_norm_le_mul_exp_abs_of_forall_integral_inner_jet_eq_zero`
for the field `a = (Φ i).weightedCoeff κ`: it is smooth
(`IsAdmissibleWeight.contDiff_weightedCoeff`),
bounded on the strip, since it is continuous and has uniform limits at both ends
(`CylinderFrame.tendstoUniformlyOn_weightedCoeff_atTop` and `_atBot`, then Tau Ceti's
`TauCeti.exists_forall_norm_le_of_tendstoUniformlyOn`), and its limits are the stationary
fields of the shifted limit loops of shift `δ`. Shifting those once more by `±δ' i` gives the
shifted loops of `δ - δ' ∈ [0, δ]`, which are nondegenerate by admissibility, so the rate
`μ = δ` is allowed. The hypothesis on `H¹` gives the one on test sections: the jet of a test
section is an element of `H¹` (Tau Ceti's `TauCeti.CylinderSobolev.toLp_jet_mem_W1p`) on which
the operator acts pointwise (`CylinderFrame.coeFn_weightedOperatorL`). The `Lᵖ` bound compares
`η` with Tau Ceti's weight `TauCeti.StripSobolev.memLp_exp_neg_mul_abs_fst`.

The exponential decay of solutions of the linearized equation at a nondegenerate end is a
linear version of the decay results of Salamon's lectures [Salamon1999]. No copy of the lectures
that is legally free to read was found, so the statements here were not compared with them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public section

open Set Filter MeasureTheory TauCeti
open ContinuousLinearMap (inl)
open TauCeti.StripSobolev (jet stripMeasure)
open TauCeti.CylinderSobolev (testSection W1p)
open scoped ENNReal NNReal Topology

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace CylinderFrame

variable {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F)

/-- If the shifted limit loops at `+∞` of the shifts in `[0, δ]` are nondegenerate, then so are
the loops `Φ.shiftedLimitLoopAtTop δ + δ' i` for `δ' ∈ [0, δ]`: they are the shifted loops of
`δ - δ'`. This is the hypothesis at `+∞` of the decay of annihilators,
`Floer.exists_contDiff_ae_eq_norm_le_mul_exp_abs_of_forall_integral_inner_jet_eq_zero`. -/
theorem det_shiftedLimitLoopAtTop_add_smul_ne_zero {δ : ℝ}
    (hdet : ∀ δ' ∈ Icc 0 δ, LinearMap.det ((1 - dysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0) :
    ∀ δ' ∈ Icc 0 δ, LinearMap.det (1 - (↑(dysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ t + δ' • Complex.I • ContinuousLinearMap.id ℝ F)
        1) : F →ₗ[ℝ] F)) ≠ 0 := fun δ' hδ' ↦ by
  have hS : (fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop δ t + δ' • Complex.I •
      ContinuousLinearMap.id ℝ F) = fun t : ℝ ↦ Φ.shiftedLimitLoopAtTop (δ - δ') t :=
    funext fun t ↦ by rw [shiftedLimitLoopAtTop_apply, shiftedLimitLoopAtTop_apply, sub_smul,
      sub_sub_eq_add_sub, sub_add_eq_add_sub]
  rw [hS]
  simpa only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one] using
    hdet (δ - δ') ⟨by linarith [hδ'.2], by linarith [hδ'.1]⟩

/-- If the shifted limit loops at `-∞` of the shifts in `[0, δ]` are nondegenerate, then so are
the loops `Φ.shiftedLimitLoopAtBot δ - δ' i` for `δ' ∈ [0, δ]`: they are the shifted loops of
`δ - δ'`. This is the hypothesis at `-∞` of the decay of annihilators,
`Floer.exists_contDiff_ae_eq_norm_le_mul_exp_abs_of_forall_integral_inner_jet_eq_zero`. -/
theorem det_shiftedLimitLoopAtBot_sub_smul_ne_zero {δ : ℝ}
    (hdet : ∀ δ' ∈ Icc 0 δ, LinearMap.det ((1 - dysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ' t) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) ≠ 0) :
    ∀ δ' ∈ Icc 0 δ, LinearMap.det (1 - (↑(dysonSeriesLeft
      (fun t : ℝ ↦ Φ.shiftedLimitLoopAtBot δ t - δ' • Complex.I • ContinuousLinearMap.id ℝ F)
        1) : F →ₗ[ℝ] F)) ≠ 0 := fun δ' hδ' ↦ by
  simp_rw [shiftedLimitLoopAtBot_apply_sub_smul]
  simpa only [ContinuousLinearMap.toLinearMap_sub, ContinuousLinearMap.toLinearMap_one] using
    hdet (δ - δ') ⟨by linarith [hδ'.2], by linarith [hδ'.1]⟩

end CylinderFrame

namespace IsAdmissibleWeight

variable {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ}

/-- **Annihilators of the weighted operator on test sections decay at the rate of the weight.**
Let `κ` be an admissible weight of rate `δ`. If `η` is square integrable on the strip and
`∫ Re ⟪η, (Φ i).weightedCoeff κ (jet ξ)⟫ = 0` for every test section `ξ`, then `η` agrees almost
everywhere on the strip with a `C¹` map `η₀`, `1`-periodic in `t`, such that
`‖η₀ (s, t)‖ ≤ C e^{-δ |s|}` everywhere. -/
theorem exists_contDiff_ae_eq_norm_le_mul_exp_abs_of_weightedCoeff
    (hκ : IsAdmissibleWeight Φ κ δ) (i : Fin (x.domain.length + 1)) {η : ℝ × ℝ → F}
    (hη : MemLp η 2 stripMeasure)
    (h : ∀ ξ ∈ testSection F,
      ∫ z, (inner ℂ (η z) ((Φ i).weightedCoeff κ z (jet ξ z))).re ∂stripMeasure = 0) :
    ∃ η₀ : ℝ × ℝ → F, ContDiff ℝ 1 η₀ ∧ (∀ s t, η₀ (s, t + 1) = η₀ (s, t)) ∧
      η =ᵐ[stripMeasure] η₀ ∧ ∃ C : ℝ, ∀ z, ‖η₀ z‖ ≤ C * Real.exp (-δ * |z.1|) := by
  have := (Φ i).finiteDimensional
  have : FiniteDimensional ℂ F := .of_restrictScalars_finite ℝ ℂ F
  obtain ⟨R, hR⟩ := hκ.exists_deriv_eq
  have htop : Tendsto (deriv κ) atTop (𝓝 δ) := tendsto_const_nhds.congr'
    (eventually_atTop.2 ⟨R, fun s hs ↦ ((hR s).2 hs).symm⟩)
  have hbot : Tendsto (deriv κ) atBot (𝓝 (-δ)) := tendsto_const_nhds.congr'
    (eventually_atBot.2 ⟨-R, fun s hs ↦ ((hR s).1 hs).symm⟩)
  have hlimp := (Φ i).tendstoUniformlyOn_weightedCoeff_atTop htop
  have hlimm := (Φ i).tendstoUniformlyOn_weightedCoeff_atBot hbot
  have hcont := hκ.contDiff_weightedCoeff i
  -- The field is bounded on the strip, hence so is its zero-order part.
  obtain ⟨K, hK⟩ := exists_forall_norm_le_of_tendstoUniformlyOn isCompact_Icc
    (hcont.continuous.continuousOn) hlimm hlimp
  have hBK : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc 0 1,
      ‖((Φ i).weightedCoeff κ z).comp (inl ℝ F (F × F))‖ ≤ K.toNNReal := fun z hz ↦ by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (ContinuousLinearMap.norm_inl_le_one ℝ F (F × F))).trans ?_
    exact (hK z.1 z.2 hz.2).trans (le_max_left _ _)
  exact exists_contDiff_ae_eq_norm_le_mul_exp_abs_of_forall_integral_inner_jet_eq_zero
    ((Φ i).im_inner_shiftedLimitLoopAtTop_add_eq_zero δ)
    ((Φ i).im_inner_shiftedLimitLoopAtBot_add_eq_zero δ) hκ.pos.le
    ((Φ i).det_shiftedLimitLoopAtTop_add_smul_ne_zero (hκ.det_shiftedLimitLoopAtTop_ne_zero i))
    ((Φ i).det_shiftedLimitLoopAtBot_sub_smul_ne_zero (hκ.det_shiftedLimitLoopAtBot_ne_zero i))
    ((Φ i).weightedCoeff_add_one κ) ((Φ i).weightedCoeff_apply_zero_fst κ)
    ((hcont.of_le (by norm_cast)).clm_comp contDiff_const) hBK hlimp hlimm hη h

/-- **Annihilators of the weighted operator on `H¹` decay at the rate of the weight.** Let `κ` be
an admissible weight of rate `δ`. If `η` is square integrable on the strip and
`∫ Re ⟪η, (Φ i).weightedOperatorL κ 2 ξ⟫ = 0` for every `ξ ∈ H¹`, then `η` agrees almost
everywhere on the strip with a `C¹` map `η₀`, `1`-periodic in `t`, such that
`‖η₀ (s, t)‖ ≤ C e^{-δ |s|}` everywhere. -/
theorem exists_contDiff_ae_eq_norm_le_mul_exp_abs_of_weightedOperatorL
    (hκ : IsAdmissibleWeight Φ κ δ) (i : Fin (x.domain.length + 1)) {η : ℝ × ℝ → F}
    (hη : MemLp η 2 stripMeasure)
    (h : ∀ ξ : W1p F 2,
      ∫ z, (inner ℂ (η z) ((Φ i).weightedOperatorL κ 2 ξ z)).re ∂stripMeasure = 0) :
    ∃ η₀ : ℝ × ℝ → F, ContDiff ℝ 1 η₀ ∧ (∀ s t, η₀ (s, t + 1) = η₀ (s, t)) ∧
      η =ᵐ[stripMeasure] η₀ ∧ ∃ C : ℝ, ∀ z, ‖η₀ z‖ ≤ C * Real.exp (-δ * |z.1|) := by
  refine hκ.exists_contDiff_ae_eq_norm_le_mul_exp_abs_of_weightedCoeff i hη
    fun ξ hξ ↦ ?_
  obtain ⟨hξ2, hξper, -⟩ := CylinderSobolev.mem_testSection_iff.1 hξ
  have hj := CylinderSobolev.memLp_jet hξ 2
  obtain ⟨L, hL⟩ := hκ.exists_norm_deriv_le
  set ξ' : W1p F 2 :=
    ⟨hj.toLp _, CylinderSobolev.toLp_jet_mem_W1p ENNReal.ofNat_ne_top hξ2 hξper hj⟩ with hξ'
  rw [← h ξ']
  refine integral_congr_ae ?_
  filter_upwards [(Φ i).coeFn_weightedOperatorL hL 2 ξ', hj.coeFn_toLp] with z h₁ h₂
  rw [h₁, hξ']
  simp only [h₂]

/-- **Annihilators of the weighted operator on `H¹` lie in every `Lʳ`.** Let `κ` be an admissible
weight. If `η` is square integrable on the strip and `∫ Re ⟪η, (Φ i).weightedOperatorL κ 2 ξ⟫ = 0`
for every `ξ ∈ H¹`, then `η ∈ Lʳ` of the strip for every `r ≠ 0`, `r = ∞` included; in particular
for the dual exponent `r' / (r' - 1)` of every `r' > 2`. -/
theorem memLp_of_forall_integral_inner_weightedOperatorL_eq_zero
    (hκ : IsAdmissibleWeight Φ κ δ) (i : Fin (x.domain.length + 1)) {η : ℝ × ℝ → F}
    (hη : MemLp η 2 stripMeasure)
    (h : ∀ ξ : W1p F 2,
      ∫ z, (inner ℂ (η z) ((Φ i).weightedOperatorL κ 2 ξ z)).re ∂stripMeasure = 0)
    {r : ℝ≥0∞} (hr : r ≠ 0) : MemLp η r stripMeasure := by
  obtain ⟨η₀, hη₀, -, hηη₀, C, hC⟩ :=
    hκ.exists_contDiff_ae_eq_norm_le_mul_exp_abs_of_weightedOperatorL i hη h
  refine MemLp.ae_eq hηη₀.symm
    (((StripSobolev.memLp_exp_neg_mul_abs_fst hκ.pos r hr).const_mul C).of_le
      hη₀.continuous.aestronglyMeasurable (.of_forall fun z ↦ (hC z).trans ?_))
  rw [neg_mul, Real.norm_eq_abs]
  exact le_abs_self _

end IsAdmissibleWeight

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
