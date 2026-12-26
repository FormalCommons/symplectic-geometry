/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted
import SymplecticGeometry.Analysis.Sobolev.Cylinder.JetLp
import SymplecticGeometry.Analysis.Sobolev.JetOperator
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Adjoint.Kernel
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Coeff.Continuous
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Frame.Limit.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Kernel elements of the weighted cylinder operator on `H¹` lie in `W^{1,r}`

Let `Φ i : x.CylinderFrame i F` be frames along the cylinders of a thickened Floer trajectory,
`κ` a weight and `2 ≤ r < ∞`. This file shows that an element `ζ` of `H¹ = W^{1,2}(ℝ × S¹, F)`
in the kernel of the weighted operator `(Φ i).weightedOperatorL κ 2` has a smooth representative
of period one in `t`, and that the class of its jet lies in `W^{1,r}` and in the kernel of
`(Φ i).weightedOperatorL κ r`. It is the converse of
`ThickenedTrajectory.IsAdmissibleWeight.exists_mem_H1_of_weightedOperatorL_eq_zero`.

## Main results

* `ThickenedTrajectory.CylinderFrame.exists_mem_W1p_of_weightedOperatorL_eq_zero`: for a weight
  with smooth, bounded derivative, `ζ` has a smooth representative `ζ₀`, of period one in `t`,
  and the class of `jet ζ₀` is an element of `W1p F r` in the kernel of
  `(Φ i).weightedOperatorL κ r`.
* `ThickenedTrajectory.IsAdmissibleWeight.exists_mem_W1p_of_weightedOperatorL_eq_zero`: the same
  for an admissible weight.

## Proof

The weighted coefficient field is smooth (`CylinderFrame.contDiff_weightedCoeff`), essentially
bounded, of period one in `t`, with principal part `∂ₛ + i ∂ₜ`. So `ζ` is the jet of a smooth
periodic map `ζ₀` that solves the equation at every point
(`Floer.exists_contDiff_periodic_ae_eq_jet_of_jetOperator_eq_zero`). Its zeroth-order part is
bounded on the strip, since the frame's coefficient field is continuous and converges uniformly
at both ends (`TauCeti.exists_forall_norm_le_of_tendstoUniformlyOn`). The window estimates then
put the jet of the square-integrable solution `ζ₀` in `Lʳ` and its class in `W1p F r`
(`TauCeti.CylinderSobolev.toLp_jet_mem_W1p_of_memLp_of_jetCoeff_eq_zero`). No decay at the ends
is used.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012]
-/

public section

open Set Filter MeasureTheory TauCeti TauCeti.CylinderSobolev
open TauCeti.StripSobolev (jet stripMeasure)
open scoped ENNReal NNReal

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
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]

namespace CylinderFrame

variable {i : Fin (x.domain.length + 1)} (Φ : x.CylinderFrame i F) {κ : ℝ → ℝ} {C : ℝ}
  {r : ℝ≥0∞} [Fact (1 ≤ r)]

/-- For a weight with bounded derivative, the zeroth-order part `v ↦ Φ.weightedCoeff κ z (v, 0, 0)`
of the weighted coefficient field is bounded on the plane. -/
theorem exists_norm_weightedCoeff_comp_inl_le (hκC : ∀ s, ‖deriv κ s‖ ≤ C) :
    ∃ K : ℝ≥0, ∀ z, ‖(Φ.weightedCoeff κ z).comp (ContinuousLinearMap.inl ℝ F (F × F))‖ ≤ K := by
  obtain ⟨D, hD⟩ := TauCeti.exists_forall_norm_le_of_periodic_of_tendstoUniformlyOn
    Φ.continuous_frameCoeff Φ.frameCoeff_add_one Φ.tendstoUniformlyOn_frameCoeff_atBot
    Φ.tendstoUniformlyOn_frameCoeff_atTop
  refine ⟨(D + C).toNNReal, fun z ↦ ?_⟩
  have hDC : 0 ≤ D + C :=
    add_nonneg ((hD z).trans' (by positivity)) ((norm_nonneg _).trans (hκC z.1))
  calc ‖(Φ.weightedCoeff κ z).comp (ContinuousLinearMap.inl ℝ F (F × F))‖
      ≤ ‖Φ.weightedCoeff κ z‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ F (F × F)))
    _ ≤ D + C := by
      refine ContinuousLinearMap.opNorm_le_bound _ hDC fun v ↦ ?_
      rw [weightedCoeff_apply_apply, add_mul]
      refine (norm_sub_le _ _).trans (add_le_add (((Φ.frameCoeff z).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hD z) (norm_nonneg _))) ?_)
      rw [norm_smul]
      exact mul_le_mul (hκC z.1) (norm_fst_le v) (norm_nonneg _) ((norm_nonneg _).trans (hκC z.1))
    _ ≤ (D + C).toNNReal := Real.le_coe_toNNReal _

/-- **Kernel elements of the weighted operator on `H¹` lie in `W^{1,r}`.** For a weight `κ` with
smooth, bounded derivative and `2 ≤ r < ∞`, if `ζ ∈ H¹ = W^{1,2}(ℝ × S¹, F)` lies in the kernel of
`Φ.weightedOperatorL κ 2`, then `ζ` is almost everywhere on the strip the jet of a smooth map
`ζ₀` of period one in `t`, and the class `ζᵣ` of `jet ζ₀` lies in `W^{1,r}(ℝ × S¹, F)` and in the
kernel of `Φ.weightedOperatorL κ r`. -/
theorem exists_mem_W1p_of_weightedOperatorL_eq_zero
    (hκ : ContDiff ℝ (⊤ : ℕ∞) (deriv κ)) (hκC : ∀ s, ‖deriv κ s‖ ≤ C) (hr : 2 ≤ r)
    (hrt : r ≠ ∞) {ζ : H1 F} (hζ : Φ.weightedOperatorL κ 2 ζ = 0) :
    ∃ ζ₀ : ℝ × ℝ → F, ContDiff ℝ (⊤ : ℕ∞) ζ₀ ∧ (∀ s t, ζ₀ (s, t + 1) = ζ₀ (s, t)) ∧
      (ζ : Lp (F × F × F) 2 stripMeasure) =ᵐ[stripMeasure] jet ζ₀ ∧
      ∃ ζᵣ : W1p F r, Φ.weightedOperatorL κ r ζᵣ = 0 ∧
        (ζᵣ : Lp (F × F × F) r stripMeasure) =ᵐ[stripMeasure] jet ζ₀ := by
  have : FiniteDimensional ℂ F := .of_restrictScalars_finite ℝ ℂ F
  obtain ⟨ζ₀, hζ₀, hper, hae, h0⟩ := exists_contDiff_periodic_ae_eq_jet_of_jetOperator_eq_zero
    (Φ.weightedCoeff_add_one κ) (Φ.weightedCoeff_apply_zero_fst κ) le_top
    (((Φ.contDiff_weightedCoeff hκ).clm_comp contDiff_const))
    (Φ.memLp_weightedCoeff hκC) (by norm_num) ENNReal.ofNat_ne_top ζ.property
    (Φ.weightedOperatorL_apply κ 2 ζ ▸ hζ)
  refine ⟨ζ₀, hζ₀, hper, hae, ?_⟩
  obtain ⟨K, hK⟩ := Φ.exists_norm_weightedCoeff_comp_inl_le hκC
  have hM (z : ℝ × ℝ) (v : F × F × F) : Φ.weightedCoeff κ z v =
      v.2.1 + Complex.I • v.2.2 + (Φ.weightedCoeff κ z).comp (ContinuousLinearMap.inl ℝ F (F × F))
        v.1 := by
    conv_lhs => rw [show v = (0, v.2.1, v.2.2) + (v.1, 0, 0) by simp [Prod.ext_iff]]
    rw [map_add, Φ.weightedCoeff_apply_zero_fst, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, Prod.mk_zero_zero]
  have hj₂ : MemLp (jet ζ₀) 2 stripMeasure := (Lp.memLp _).ae_eq hae
  have hζ₂ : MemLp ζ₀ 2 stripMeasure := by simpa only [StripSobolev.jet_apply] using hj₂.fst
  have hMc := (Φ.contDiff_weightedCoeff hκ).continuous
  have hζ₁ : ContDiff ℝ 2 ζ₀ := hζ₀.of_le (by norm_num)
  have hjr := memLp_jet_of_memLp_of_jetCoeff_eq_zero hMc hM (fun z _ ↦ hK z) hr hrt
    (hζ₁.of_le one_le_two) hper hζ₂ fun z _ ↦ h0 z
  refine ⟨⟨hjr.toLp _, toLp_jet_mem_W1p_of_memLp_of_jetCoeff_eq_zero hMc hM (fun z _ ↦ hK z) hr
    hrt hζ₁ hper hζ₂ fun z _ ↦ h0 z⟩, ?_, hjr.coeFn_toLp⟩
  rw [weightedOperatorL_apply]
  exact jetOperator_toLp_eq_zero hjr (Eventually.of_forall h0)

end CylinderFrame

namespace IsAdmissibleWeight

variable {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsAdmissibleWeight Φ κ δ)
  {i : Fin (x.domain.length + 1)} {r : ℝ≥0∞} [Fact (1 ≤ r)]

include hκ

/-- **Kernel elements of the weighted operator on `H¹` lie in `W^{1,r}`.** For an admissible
weight `κ` and `2 ≤ r < ∞`, if `ζ ∈ H¹ = W^{1,2}(ℝ × S¹, F)` lies in the kernel of
`(Φ i).weightedOperatorL κ 2`, then `ζ` is almost everywhere on the strip the jet of a smooth map
`ζ₀` of period one in `t`, and the class `ζᵣ` of `jet ζ₀` lies in `W^{1,r}(ℝ × S¹, F)` and in the
kernel of `(Φ i).weightedOperatorL κ r`. -/
theorem exists_mem_W1p_of_weightedOperatorL_eq_zero (hr : 2 ≤ r) (hrt : r ≠ ∞) {ζ : H1 F}
    (hζ : (Φ i).weightedOperatorL κ 2 ζ = 0) :
    ∃ ζ₀ : ℝ × ℝ → F, ContDiff ℝ (⊤ : ℕ∞) ζ₀ ∧ (∀ s t, ζ₀ (s, t + 1) = ζ₀ (s, t)) ∧
      (ζ : Lp (F × F × F) 2 stripMeasure) =ᵐ[stripMeasure] jet ζ₀ ∧
      ∃ ζᵣ : W1p F r, (Φ i).weightedOperatorL κ r ζᵣ = 0 ∧
        (ζᵣ : Lp (F × F × F) r stripMeasure) =ᵐ[stripMeasure] jet ζ₀ := by
  obtain ⟨L, hL⟩ := hκ.exists_norm_deriv_le
  exact (Φ i).exists_mem_W1p_of_weightedOperatorL_eq_zero
    (contDiff_infty_iff_deriv.1 hκ.contDiff).2 hL hr hrt hζ

end IsAdmissibleWeight

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
