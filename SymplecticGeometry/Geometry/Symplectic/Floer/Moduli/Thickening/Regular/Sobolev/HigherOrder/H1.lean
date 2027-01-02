/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Cylinder
import SymplecticGeometry.Analysis.Sobolev.Cylinder.Bounded
import SymplecticGeometry.Analysis.Sobolev.Cylinder.JetKernel
import SymplecticGeometry.Analysis.Sobolev.JetOperator
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.AdjointDecay
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Cokernel
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.WeightedDecay
import TauCeti.Analysis.Sobolev.Cylinder.Regularity

/-!
# `W^{1,r}` sections with square-integrable image under the weighted operator lie in `H¹`

Let `Φ i : x.CylinderFrame i F` be frames along the cylinders of a thickened Floer trajectory,
`κ` an admissible weight (`ThickenedTrajectory.IsAdmissibleWeight`) and `2 < r < ∞`. This file
shows that an element `ζ` of `W^{1,r}(ℝ × S¹, F)` whose image under the weighted operator
`(Φ i).weightedOperatorL κ r` is square integrable already lies in `H¹ = W^{1,2}`. It is the
inhomogeneous form of `IsAdmissibleWeight.exists_mem_H1_of_weightedOperatorL_eq_zero`
(`Weighted/KernelRegularity.lean`).

## Main results

* `ThickenedTrajectory.IsAdmissibleWeight.exists_mem_H1_of_weightedOperatorL_mem`: if the image of
  `ζ ∈ W^{1,r}` agrees almost everywhere with `η ∈ L²`, then there is `ζ₂ ∈ H1 F` with image `η`
  under `(Φ i).weightedOperatorL κ 2` that agrees almost everywhere with `ζ` on the strip.

## Proof

The image `η` lies in the range of the operator on `H¹`
(`IsAdmissibleWeight.mem_range_weightedOperatorL_two_of_ae_eq`, which uses that the range is
closed and that every annihilator on `L²` of that range also annihilates the range on `Lʳ`). Let
`ζ₁ ∈ H¹` be a preimage. The difference `ζ - ζ₁` is almost everywhere the jet of a smooth
classical solution `ξ` of the homogeneous equation, of period one in `t`
(`TauCeti.CylinderSobolev.exists_contDiff_periodic_sub_ae_eq_jet_of_jetOperator_ae_eq`). The `L²`
norms of `ξ` on the unit windows `[s, s + 1] × [0, 1]` are bounded by `‖ζ‖_{Lʳ} + ‖ζ₁‖_{L²}`, since
a window has measure one, so `ξ` is bounded
(`TauCeti.CylinderSobolev.exists_norm_le_of_eLpNorm_restrict_le_of_jetCoeff_eq_zero`). The decay
estimates of `Sobolev/WeightedDecay.lean` for bounded solutions, at the rate that the admissible
weight leaves free (`IsAdmissibleWeight.exists_pos_decay`), then put the jet of `ξ` in `L²`
(`IsAdmissibleWeight.memLp_jet_of_weightedCoeff_jet_eq_zero`), and
`ζ₂ = ζ₁ + [jet ξ]` is the element sought.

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
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace IsAdmissibleWeight

variable {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsAdmissibleWeight Φ κ δ)
  {i : Fin (x.domain.length + 1)}

include hκ

/-- **`W^{1,r}` sections with square-integrable image lie in `H¹`.** For an admissible weight `κ`
and `2 < r < ∞`, if the image of `ζ ∈ W^{1,r}(ℝ × S¹, F)` under `(Φ i).weightedOperatorL κ r`
agrees almost everywhere on the strip with `η ∈ L²`, then there is `ζ₂ ∈ H1 F = W^{1,2}` whose
image under `(Φ i).weightedOperatorL κ 2` is `η` and which agrees almost everywhere on the strip
with `ζ`. -/
theorem exists_mem_H1_of_weightedOperatorL_mem {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r)
    (hrt : r ≠ ∞) (ζ : W1p F r) {η : Lp F 2 stripMeasure}
    (h : ((Φ i).weightedOperatorL κ r ζ : ℝ × ℝ → F) =ᵐ[stripMeasure] η) :
    ∃ ζ₂ : H1 F, (Φ i).weightedOperatorL κ 2 ζ₂ = η ∧
      (ζ₂ : Lp (F × F × F) 2 stripMeasure) =ᵐ[stripMeasure]
        (ζ : Lp (F × F × F) r stripMeasure) := by
  have := (Φ i).finiteDimensional_complex
  obtain ⟨L, hL⟩ := hκ.exists_norm_deriv_le
  -- A preimage `ζ₁` of `η` in `H¹`.
  obtain ⟨ζ₁, hζ₁⟩ :=
    LinearMap.mem_range.1 (hκ.mem_range_weightedOperatorL_two_of_ae_eq hr hrt ζ h)
  simp only [ContinuousLinearMap.coe_coe] at hζ₁
  set x₁ : Lp (F × F × F) r stripMeasure := (ζ : Lp (F × F × F) r stripMeasure)
  set x₂ : Lp (F × F × F) 2 stripMeasure := (ζ₁ : Lp (F × F × F) 2 stripMeasure)
  -- The difference `x₁ - x₂` is the jet of a smooth classical solution `ξ`.
  have hD : (jetOperator r stripMeasure ((Φ i).weightedCoeff κ) x₁ : ℝ × ℝ → F) =ᵐ[stripMeasure]
      jetOperator 2 stripMeasure ((Φ i).weightedCoeff κ) x₂ := by
    rw [← (Φ i).weightedOperatorL_apply, ← (Φ i).weightedOperatorL_apply, hζ₁]
    exact h
  obtain ⟨ξ, hξ, hper, hae, h0⟩ := exists_contDiff_periodic_sub_ae_eq_jet_of_jetOperator_ae_eq
    ((Φ i).weightedCoeff_add_one κ) ((Φ i).weightedCoeff_apply_zero_fst κ) (ℓ := ⊤) le_top
    ((hκ.contDiff_weightedCoeff i).clm_comp contDiff_const) ((Φ i).memLp_weightedCoeff hL)
    (ENNReal.one_lt_two.trans hr) hrt ENNReal.one_lt_two ENNReal.ofNat_ne_top
    ζ.property ζ₁.property hD
  have hξ₁ : ContDiff ℝ 1 ξ := hξ.of_le (by norm_num)
  -- `ξ` is bounded, since its `L²` norms on unit windows are.
  obtain ⟨K, hK₁⟩ := hκ.exists_norm_weightedCoeff_comp_inl_le i
  have hfin : eLpNorm x₁ r stripMeasure + eLpNorm x₂ 2 stripMeasure ≠ ∞ :=
    ENNReal.add_ne_top.2 ⟨Lp.eLpNorm_ne_top _, Lp.eLpNorm_ne_top _⟩
  have hwin (s : ℝ) : eLpNorm ξ 2 (volume.restrict (Icc s (s + 1) ×ˢ Icc 0 1)) ≤
      ((eLpNorm x₁ r stripMeasure + eLpNorm x₂ 2 stripMeasure).toNNReal : ℝ≥0∞) := by
    set μW := volume.restrict (Icc s (s + 1) ×ˢ Icc (0 : ℝ) 1)
    have hle : μW ≤ stripMeasure :=
      Measure.restrict_mono (prod_mono (subset_univ _) le_rfl) le_rfl
    have : IsProbabilityMeasure μW := ⟨by
      rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        Real.volume_Icc]
      simp⟩
    rw [ENNReal.coe_toNNReal hfin]
    calc eLpNorm ξ 2 μW ≤ eLpNorm (jet ξ) 2 μW :=
          eLpNorm_mono hξ.continuous.aestronglyMeasurable fun z ↦ by
            rw [StripSobolev.jet_apply]
            exact norm_fst_le (ξ z, fderiv ℝ ξ z (1, 0), fderiv ℝ ξ z (0, 1))
      _ = eLpNorm (fun z ↦ x₁ z - x₂ z) 2 μW := (eLpNorm_congr_ae (ae_mono hle hae)).symm
      _ ≤ eLpNorm x₁ 2 μW + eLpNorm x₂ 2 μW :=
          eLpNorm_sub_le one_le_two
      _ ≤ eLpNorm x₁ r μW + eLpNorm x₂ 2 μW :=
          by gcongr; exact eLpNorm_le_eLpNorm_of_exponent_le hr.le
      _ ≤ eLpNorm x₁ r stripMeasure + eLpNorm x₂ 2 stripMeasure :=
          add_le_add (eLpNorm_mono_measure _ hle) (eLpNorm_mono_measure _ hle)
  obtain ⟨C, hC⟩ := exists_norm_le_of_eLpNorm_restrict_le_of_jetCoeff_eq_zero
    (hκ.contDiff_weightedCoeff i).continuous
    ((Φ i).weightedCoeff_apply_eq_add_comp_inl κ) (fun z _ ↦ hK₁ z) hξ₁ hper
    (fun z _ ↦ h0 z) hwin
  -- So the jet of `ξ` is square integrable, and its class lies in `H¹` and in the kernel.
  have hj : MemLp (jet ξ) 2 stripMeasure :=
    hκ.memLp_jet_of_weightedCoeff_jet_eq_zero hξ₁ hper hC h0 two_ne_zero ENNReal.ofNat_ne_top
  let ζξ : H1 F := ⟨hj.toLp _, toLp_jet_mem_W1p ENNReal.ofNat_ne_top (hξ.of_le (by norm_num))
    hper hj⟩
  have hζξ : (Φ i).weightedOperatorL κ 2 ζξ = 0 := by
    rw [(Φ i).weightedOperatorL_apply]
    exact jetOperator_toLp_eq_zero hj (.of_forall h0)
  refine ⟨ζ₁ + ζξ, by rw [map_add, hζ₁, hζξ, add_zero], ?_⟩
  rw [Submodule.coe_add]
  filter_upwards [Lp.coeFn_add x₂ (hj.toLp _), hj.coeFn_toLp, hae] with z hz hzj hzd
  rw [hz, Pi.add_apply, hzj, ← hzd, add_sub_cancel]

end IsAdmissibleWeight

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
