/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import SymplecticGeometry.Analysis.Complex.EquivRealProd
import SymplecticGeometry.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Topology.Algebra.Order.Field

/-!
# Small integrals on annuli about a point of mass concentration

Let `gₖ` be real functions on `ℝ × ℝ`, eventually integrable and almost everywhere nonnegative on
small balls about a point `z`, whose integrals over the balls `B_r(z)` converge, for small `r`, to
a mass `m` plus the integral over `B_r(z) \ {z}` of a function `f` that is integrable near `z`.
This file bounds the integrals of `gₖ` over annuli of `ℂ`, read through `Complex.equivRealProdCLM`,
about centres `sₖ → z`.

## Main results

* `MeasureTheory.eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball`: for every
  `η > 0` and small `r > 0`, the integral of `gₖ` over the annulus `r / 2 ≤ |w - sₖ| ≤ 3 r / 2`
  is eventually less than `η`;
* `MeasureTheory.eventually_setIntegral_annulus_lt_of_setIntegral_ball_eq`: for radii `εₖ → 0`
  such that the integral of `gₖ` over `B_{εₖ}(sₖ)` is eventually `a`, and `m ≤ a + η` with
  `η < δ`: for small `ρ > 0`, the integral of `gₖ` over the annulus `2 εₖ ≤ |w - sₖ| ≤ 2 ρ` is
  eventually less than `δ`.

These are the bounds on the outer collars and on the annulus of a neck in the soft rescaling, for
the identity rescaling as the outer one, as used in
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderRootNeck`.

## Proof

The proofs adapt those of
`TauCeti.SmoothTwoForm.IsBubbleLevel.eventually_setIntegral_annulus_lt_of_tendsto` and
`TauCeti.SmoothTwoForm.IsBubbleLevel.eventually_setIntegral_annulus_lt_of_isBubbleLevel`
(`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/BubbleTreeNeck/Basic.lean`) to the
identity rescaling, with the concentration of the mass `m` at `z` in place of the parent level.
The integral of `f` over small punctured balls about `z` tends to `0`
(`TauCeti.tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero`). The outer collar lies in
`B_{2r}(z) \ B_{r/8}(z)` once `|sₖ - z| < r / 8`, and the annulus lies in `B_{3ρ}(z)` minus
`B_{εₖ}(sₖ)` once `|sₖ - z| < ρ` and `εₖ < ρ`
(`Complex.preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset`), and the integral over such
a part of a difference of nested balls is bounded with
`MeasureTheory.setIntegral_le_sub_of_subset_sdiff`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the soft rescaling).
-/

public section

open Filter Function Metric Set Topology TauCeti

open Complex (equivRealProdCLM preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset
  setIntegral_preimage_equivRealProdCLM_symm)

namespace MeasureTheory

variable {g : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {m : ℝ}

/-- **Small energy on the outer collars about converging centres.** Let `gₖ` be real functions
on `ℝ × ℝ` that, for small `r > 0`, are eventually integrable and almost everywhere nonnegative on
`B_r(z)`, and whose integrals over `B_r(z)` converge, for small `r > 0`, to `m` plus the integral
over `B_r(z) \ {z}` of a function `f` that is integrable near `z`. Let `sₖ → z`. Then for every
`η > 0` and small `r > 0`, the integral of `gₖ` over the annulus `r / 2 ≤ |w - sₖ| ≤ 3 r / 2` of
`ℂ` is eventually less than `η`. -/
theorem eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball
    (hf : IntegrableAtFilter f (𝓝 z))
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z r, g k y) atTop
      (𝓝 (m + ∫ y in ball z r \ {z}, f y)))
    (hloc : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
      IntegrableOn (g k) (ball z r) ∧ 0 ≤ᵐ[volume.restrict (ball z r)] g k)
    {s : ℕ → ℝ × ℝ} (hs : Tendsto s atTop (𝓝 z)) :
    ∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
      ∫ w in {w : ℂ | r / 2 ≤ ‖w - equivRealProdCLM.symm (s k)‖ ∧
          ‖w - equivRealProdCLM.symm (s k)‖ ≤ 3 * r / 2}, g k (equivRealProdCLM w) < η := by
  intro η hη
  obtain ⟨t, ht, hft⟩ := hf
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhds_iff.1 ht
  -- The integral of `f` over small punctured balls about `z` is small, and the integrals of
  -- the `gₖ` over the balls of radii `2 r` and `r / 8` about `z` converge.
  have hL := tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero hr₀
    (hft.mono_set (sdiff_subset.trans hsub))
  have h2 := tendsto_const_mul_nhdsGT_zero (two_pos : (0 : ℝ) < 2)
  have h8 := tendsto_const_mul_nhdsGT_zero (by norm_num : (0 : ℝ) < 8⁻¹)
  filter_upwards [self_mem_nhdsWithin, h2.eventually hm, h8.eventually hm, h2.eventually hloc,
    (hL.comp h2).eventually (Iio_mem_nhds (half_pos hη)),
    (hL.comp h8).eventually (Ioi_mem_nhds (neg_lt_zero.2 (half_pos hη)))]
    with r (hr : 0 < r) hm2 hm8 hloc2 (hL2 : _ < η / 2) (hL8 : -(η / 2) < _)
  simp only [comp_apply] at hL2 hL8
  have hlt : (m + ∫ y in ball z (2 * r) \ {z}, f y) - (m + ∫ y in ball z (8⁻¹ * r) \ {z}, f y) <
      η := by
    linarith
  filter_upwards [hs (ball_mem_nhds z (by positivity : 0 < r / 8)), hloc2,
    (hm2.sub hm8).eventually (gt_mem_nhds hlt)] with k (hsk : dist _ _ < _) ⟨hint, hnn⟩ hEk
  -- The annulus about `sₖ` lies in `B_{2r}(z) \ B_{r/8}(z)`, since `|sₖ - z| < r / 8`.
  have hsz : ‖s k - z‖ < r / 8 := by rwa [← dist_eq_norm]
  rw [← setIntegral_preimage_equivRealProdCLM_symm]
  refine (setIntegral_le_sub_of_subset_sdiff hint hnn measurableSet_ball.nullMeasurableSet
    (ball_subset_ball (by linarith))
    ((preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset hsz).trans
      (sdiff_le_sdiff (ball_subset_ball (by linarith)) (ball_subset_ball' ?_)))).trans_lt hEk
  rw [dist_comm, dist_eq_norm]
  linarith

/-- **Energy below a threshold on the annulus about a unit disc.** Let `gₖ`, `f`, `m` and
`sₖ → z` be as in `MeasureTheory.eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball`,
and let `εₖ → 0` be radii such that the integral of `gₖ` over `B_{εₖ}(sₖ)` is eventually `a`. If
`m ≤ a + η` and `η < δ`, then for small `ρ > 0` the integral of `gₖ` over the annulus
`2 εₖ ≤ |w - sₖ| ≤ 2 ρ` of `ℂ` is eventually less than `δ`.

The inner radius is twice `εₖ`, since the ball `B_{εₖ}(sₖ)` of `ℝ × ℝ` for its sup norm is a
square, which an annulus of `ℂ` of inner radius `εₖ` would meet. -/
theorem eventually_setIntegral_annulus_lt_of_setIntegral_ball_eq
    (hf : IntegrableAtFilter f (𝓝 z))
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball z r, g k y) atTop
      (𝓝 (m + ∫ y in ball z r \ {z}, f y)))
    (hloc : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
      IntegrableOn (g k) (ball z r) ∧ 0 ≤ᵐ[volume.restrict (ball z r)] g k)
    {s : ℕ → ℝ × ℝ} (hs : Tendsto s atTop (𝓝 z)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {a : ℝ} (ha : ∀ᶠ k in atTop, ∫ y in ball (s k) (ε k), g k y = a) {η δ : ℝ}
    (hmη : m ≤ a + η) (hηδ : η < δ) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ k in atTop,
      ∫ w in {w : ℂ | 2 * ε k ≤ ‖w - equivRealProdCLM.symm (s k)‖ ∧
          ‖w - equivRealProdCLM.symm (s k)‖ ≤ 2 * ρ}, g k (equivRealProdCLM w) < δ := by
  obtain ⟨t, ht, hft⟩ := hf
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhds_iff.1 ht
  -- The integrals of the `gₖ` over the balls of radius `3 ρ` about `z` converge to `m` plus an
  -- integral of `f` that is small for small `ρ`.
  have hL := tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero hr₀
    (hft.mono_set (sdiff_subset.trans hsub))
  have h3 := tendsto_const_mul_nhdsGT_zero (three_pos : (0 : ℝ) < 3)
  filter_upwards [self_mem_nhdsWithin, h3.eventually hm, h3.eventually hloc,
    (hL.comp h3).eventually (Iio_mem_nhds (sub_pos.2 hηδ))]
    with ρ (hρ : 0 < ρ) hm3 hloc3 (hL3 : _ < δ - η)
  simp only [comp_apply] at hL3
  have hlt : m + ∫ y in ball z (3 * ρ) \ {z}, f y < a + δ := by linarith
  filter_upwards [hs (ball_mem_nhds z hρ), hε.eventually (gt_mem_nhds hρ), ha, hloc3,
    hm3.eventually (gt_mem_nhds hlt)] with k (hsk : dist _ _ < _) hεk hak ⟨hint, hnn⟩ hEk
  -- The annulus about `sₖ` lies in `B_{3ρ}(z)` minus `B_{εₖ}(sₖ)`, since `|sₖ - z| < ρ`.
  have hsz : ‖s k - z‖ < ρ := by rwa [← dist_eq_norm]
  rw [← setIntegral_preimage_equivRealProdCLM_symm]
  refine (setIntegral_le_sub_of_subset_sdiff hint hnn measurableSet_ball.nullMeasurableSet
    (B' := ball (s k) (ε k)) (ball_subset_ball' ?_)
    ((preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset hsz).trans
      (sdiff_le_sdiff (ball_subset_ball (by linarith))
        (ball_subset_ball (by linarith))))).trans_lt (by rw [hak]; linarith)
  rw [dist_eq_norm]
  linarith

end MeasureTheory

end
