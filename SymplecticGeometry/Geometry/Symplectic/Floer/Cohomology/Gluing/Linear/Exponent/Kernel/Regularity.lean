/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted
import SymplecticGeometry.Analysis.Sobolev.Cylinder.JetKernel
import SymplecticGeometry.Analysis.Sobolev.Cylinder.JetOfContDiff
import SymplecticGeometry.Analysis.Sobolev.Strip.WindowDecay
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.WeightedDecay
import TauCeti.Analysis.Sobolev.Cylinder.Regularity

/-!
# Kernel elements of the weighted cylinder operator on `W^{1,r}` lie in `H¹`

Let `Φ i : x.CylinderFrame i F` be frames along the cylinders of a thickened Floer trajectory,
`κ` an admissible weight (`ThickenedTrajectory.IsAdmissibleWeight`) and `2 < r < ∞`. This file
shows that an element `ζ` of `W^{1,r}(ℝ × S¹, F)` in the kernel of the weighted operator
`(Φ i).weightedOperatorL κ r` is a smooth solution that decays exponentially along both ends,
and so also lies in the kernel of the same operator on `H¹ = W^{1,2}`.

## Main results

* `ThickenedTrajectory.IsAdmissibleWeight.contDiff_continuousValue_of_weightedOperatorL_eq_zero`:
  the continuous representative `ξ` of `ζ` is smooth.
* `ThickenedTrajectory.IsAdmissibleWeight.weightedCoeff_jet_continuousValue_eq_zero`: the jet of
  `ξ` solves the weighted equation at every point of the plane.
* `ThickenedTrajectory.IsAdmissibleWeight.exists_pos_decay_of_weightedOperatorL_eq_zero`: for
  some `μ > 0`, `‖ξ (s, t)‖ ≤ C e^{-μ |s|}`, and the jet `(ξ, ∂ₛ ξ, ∂ₜ ξ)` of `ξ` lies in `Lᵖ` of
  the strip for every `0 < p < ∞`.
* `ThickenedTrajectory.IsAdmissibleWeight.exists_mem_H1_of_weightedOperatorL_eq_zero`: the class
  of the jet of `ξ` is an element `ζ₂` of `H1 F` in the kernel of `(Φ i).weightedOperatorL κ 2`,
  equal almost everywhere on the strip to the class of `ζ`.

## Proof

The weighted coefficient field is smooth (`IsAdmissibleWeight.contDiff_weightedCoeff`) with
principal part `∂ₛ + i ∂ₜ`, so `ξ` is smooth and solves the equation at every point
(`TauCeti.CylinderSobolev.contDiff_continuousValue_of_jetOperator_eq_zero`,
`TauCeti.CylinderSobolev.apply_jet_continuousValue_eq_zero_of_jetOperator_eq_zero`). It is
bounded, being a bounded continuous function (the Sobolev embedding `W^{1,r} ⊂ C⁰_b`, `r > 2`), so
the decay estimates of `Sobolev/WeightedDecay.lean`, with right-hand side zero and a rate
`μ > 0` that the admissible weight leaves free
(`IsAdmissibleWeight.exists_pos_det_shiftedLimitLoop_ne_zero`), bound `ξ` and the `Lᵖ` norms of
its jet on unit windows by `C e^{-μ |s|}`. Summing the window bounds
(`TauCeti.StripSobolev.memLp_stripMeasure_of_eLpNorm_le_exp`) puts the jet in `L²`, and Tau
Ceti's `TauCeti.CylinderSobolev.toLp_jet_mem_W1p` puts its class in `H1 F`.

The decay of solutions of the linear equation at a nondegenerate end is a linear version of the
decay results of Salamon's lectures [Salamon1999], as in `Sobolev/WeightedDecay.lean`. No copy of
the lectures that is legally free to read was found, so the statements here were not compared with
them.

## References

* [D. Salamon, *Lectures on Floer homology*][Salamon1999]
-/

public section

open Set Filter MeasureTheory TauCeti TauCeti.CylinderSobolev
open TauCeti.StripSobolev (jet stripMeasure)
open scoped ENNReal Topology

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

namespace IsAdmissibleWeight

variable {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsAdmissibleWeight Φ κ δ)
  {i : Fin (x.domain.length + 1)} {r : ℝ≥0∞} [Fact (1 ≤ r)]

include hκ

/-- **Kernel elements of the weighted operator on `W^{1,r}` are smooth.** For an admissible
weight `κ` and `2 < r < ∞`, if `ζ ∈ W^{1,r}(ℝ × S¹, F)` lies in the kernel of
`(Φ i).weightedOperatorL κ r`, then its continuous representative is smooth. -/
theorem contDiff_continuousValue_of_weightedOperatorL_eq_zero (hr : 2 < r) (hrt : r ≠ ∞)
    {ζ : W1p F r} (hζ : (Φ i).weightedOperatorL κ r ζ = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (continuousValue r ζ) := by
  have : FiniteDimensional ℂ F := .of_restrictScalars_finite ℝ ℂ F
  exact contDiff_continuousValue_of_jetOperator_eq_zero hr hrt (by norm_num)
    (hκ.contDiff_weightedCoeff i) ((Φ i).weightedCoeff_add_one κ)
    ((Φ i).weightedCoeff_apply_zero_fst κ)
    ((Φ i).memLp_weightedCoeff hκ.exists_norm_deriv_le.choose_spec) ζ
    ((Φ i).weightedOperatorL_apply κ r ζ ▸ hζ)

/-- **Kernel elements of the weighted operator on `W^{1,r}` solve the equation pointwise.** Under
the hypotheses of `contDiff_continuousValue_of_weightedOperatorL_eq_zero`, the jet of the
continuous representative `ξ` of `ζ` satisfies `(Φ i).weightedCoeff κ z (jet ξ z) = 0` at every
point `z` of the plane. -/
theorem weightedCoeff_jet_continuousValue_eq_zero (hr : 2 < r) (hrt : r ≠ ∞)
    {ζ : W1p F r} (hζ : (Φ i).weightedOperatorL κ r ζ = 0) (z : ℝ × ℝ) :
    (Φ i).weightedCoeff κ z (jet (continuousValue r ζ) z) = 0 := by
  have : FiniteDimensional ℂ F := .of_restrictScalars_finite ℝ ℂ F
  exact apply_jet_continuousValue_eq_zero_of_jetOperator_eq_zero hr hrt (ℓ := ⊤) (by norm_num)
    (hκ.contDiff_weightedCoeff i) ((Φ i).weightedCoeff_add_one κ)
    ((Φ i).weightedCoeff_apply_zero_fst κ)
    ((Φ i).memLp_weightedCoeff hκ.exists_norm_deriv_le.choose_spec) ζ
    ((Φ i).weightedOperatorL_apply κ r ζ ▸ hζ) z

/-- **Kernel elements of the weighted operator on `W^{1,r}` decay exponentially.** For an
admissible weight `κ` and `2 < r < ∞` there is a rate `μ > 0` such that, if `ζ ∈ W^{1,r}` lies in
the kernel of `(Φ i).weightedOperatorL κ r`, its continuous representative `ξ` satisfies
`‖ξ (s, t)‖ ≤ C e^{-μ |s|}` for some `C`, and the jet of `ξ` lies in `Lᵖ` of the strip for every
`0 < p < ∞`. -/
theorem exists_pos_decay_of_weightedOperatorL_eq_zero (hr : 2 < r) (hrt : r ≠ ∞) :
    ∃ μ > 0, ∀ ⦃ζ : W1p F r⦄, (Φ i).weightedOperatorL κ r ζ = 0 →
      (∃ C : ℝ, ∀ z : ℝ × ℝ, ‖continuousValue r ζ z‖ ≤ C * Real.exp (-μ * |z.1|)) ∧
      ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ∞ → MemLp (jet (continuousValue r ζ)) p stripMeasure := by
  obtain ⟨μ, hμ, hbot, htop⟩ := hκ.exists_pos_det_shiftedLimitLoop_ne_zero
  obtain ⟨R₀, hR₀⟩ := hκ.exists_deriv_eq
  have hκt : Tendsto (deriv κ) atTop (𝓝 δ) := tendsto_const_nhds.congr'
    (eventually_atTop.2 ⟨R₀, fun s hs ↦ ((hR₀ s).2 hs).symm⟩)
  have hκb : Tendsto (deriv κ) atBot (𝓝 (-δ)) := tendsto_const_nhds.congr'
    (eventually_atBot.2 ⟨-R₀, fun s hs ↦ ((hR₀ s).1 hs).symm⟩)
  refine ⟨μ, hμ, fun ζ hζ ↦ ?_⟩
  set ξ := continuousValue r ζ
  have hξ : ContDiff ℝ 1 ξ :=
    (hκ.contDiff_continuousValue_of_weightedOperatorL_eq_zero hr hrt hζ).of_le (by norm_num)
  have hper : ∀ s t, ξ (s, t + 1) = ξ (s, t) := continuousValue_add_one hr hrt ζ
  have hM (z : ℝ × ℝ) : ‖ξ z‖ ≤ ‖ξ‖ := ξ.norm_coe_le_norm z
  have h0 (z : ℝ × ℝ) : ‖(Φ i).weightedCoeff κ z (jet ξ z)‖ ≤ 0 * Real.exp (-μ * z.1) := by
    simp [ξ, hκ.weightedCoeff_jet_continuousValue_eq_zero hr hrt hζ z]
  have h0' (z : ℝ × ℝ) : ‖(Φ i).weightedCoeff κ z (jet ξ z)‖ ≤ 0 * Real.exp (μ * z.1) := by
    simp [ξ, hκ.weightedCoeff_jet_continuousValue_eq_zero hr hrt hζ z]
  refine ⟨?_, fun p hp0 hp ↦ ?_⟩
  · obtain ⟨C₁, hC₁⟩ := (Φ i).exists_norm_le_mul_exp_atTop_of_weightedCoeff hκt hμ.le le_rfl
      (htop i) hξ hper (s₀ := 0) (fun z _ ↦ hM z) (fun z _ ↦ h0 z)
    obtain ⟨C₂, hC₂⟩ := (Φ i).exists_norm_le_mul_exp_atBot_of_weightedCoeff hκb hμ.le le_rfl
      (hbot i) hξ hper (s₀ := 0) (fun z _ ↦ hM z) (fun z _ ↦ h0' z)
    refine ⟨max C₁ C₂, fun z ↦ ?_⟩
    rcases le_total 0 z.1 with hz | hz
    · rw [abs_of_nonneg hz]
      exact (hC₁ z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
    · rw [abs_of_nonpos hz, neg_mul_neg]
      exact (hC₂ z hz).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  · obtain ⟨C₁, hC₁⟩ := (Φ i).exists_eLpNorm_jet_le_mul_exp_atTop_of_weightedCoeff hκt hμ.le
      le_rfl (htop i) hξ hper (s₀ := 0) (fun z _ ↦ hM z) (fun z _ ↦ h0 z) hp
    obtain ⟨C₂, hC₂⟩ := (Φ i).exists_eLpNorm_jet_le_mul_exp_atBot_of_weightedCoeff hκb hμ.le
      le_rfl (hbot i) hξ hper (s₀ := 0) (fun z _ ↦ hM z) (fun z _ ↦ h0' z) hp
    exact StripSobolev.memLp_stripMeasure_of_eLpNorm_le_exp hp0 hp
      (StripSobolev.continuous_jet hξ) hμ hC₁ hC₂

/-- **Kernel elements of the weighted operator on `W^{1,r}` lie in `H¹`.** For an admissible
weight `κ` and `2 < r < ∞`, if `ζ ∈ W^{1,r}(ℝ × S¹, F)` lies in the kernel of
`(Φ i).weightedOperatorL κ r`, then the class `ζ₂` of the jet of its continuous representative
lies in `H1 F = W^{1,2}(ℝ × S¹, F)` and in the kernel of `(Φ i).weightedOperatorL κ 2`, and it
agrees almost everywhere on the strip with the class of `ζ`. -/
theorem exists_mem_H1_of_weightedOperatorL_eq_zero (hr : 2 < r) (hrt : r ≠ ∞)
    {ζ : W1p F r} (hζ : (Φ i).weightedOperatorL κ r ζ = 0) :
    ∃ ζ₂ : H1 F, (Φ i).weightedOperatorL κ 2 ζ₂ = 0 ∧
      (ζ₂ : Lp (F × F × F) 2 stripMeasure) =ᵐ[stripMeasure] jet (continuousValue r ζ) ∧
      (ζ₂ : Lp (F × F × F) 2 stripMeasure) =ᵐ[stripMeasure]
        (ζ : Lp (F × F × F) r stripMeasure) := by
  set ξ := continuousValue r ζ
  have hξ := hκ.contDiff_continuousValue_of_weightedOperatorL_eq_zero hr hrt hζ
  obtain ⟨μ, -, hdec⟩ := hκ.exists_pos_decay_of_weightedOperatorL_eq_zero (i := i) hr hrt
  have hj : MemLp (jet ξ) 2 stripMeasure := (hdec hζ).2 2 two_ne_zero ENNReal.ofNat_ne_top
  refine ⟨⟨hj.toLp _, toLp_jet_mem_W1p ENNReal.ofNat_ne_top (hξ.of_le (by norm_num))
    (continuousValue_add_one hr hrt ζ) hj⟩, ?_, hj.coeFn_toLp, ?_⟩
  · refine Lp.ext (((Φ i).coeFn_weightedOperatorL hκ.exists_norm_deriv_le.choose_spec 2 _).trans
      ?_)
    filter_upwards [hj.coeFn_toLp, Lp.coeFn_zero F 2 stripMeasure] with z hz h0
    rw [h0, Pi.zero_apply, hz]
    exact hκ.weightedCoeff_jet_continuousValue_eq_zero hr hrt hζ z
  · exact hj.coeFn_toLp.trans (ae_eq_jet_of_fst_ae_eq ζ.property
      (hξ.of_le (by norm_num)).contDiffOn (fst_ae_eq_continuousValue hr hrt ζ)).symm

end IsAdmissibleWeight

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
