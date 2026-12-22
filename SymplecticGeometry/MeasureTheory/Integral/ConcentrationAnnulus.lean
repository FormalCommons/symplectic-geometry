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

Let `cₖ` be centres in `ℝ × ℝ` and `κₖ` eventually positive scales. Let `gₖ` be real functions on
`ℝ × ℝ`, eventually integrable and almost everywhere nonnegative on the balls
`B_{κₖ r}(cₖ + κₖ z)` for small `r`, whose integrals over these balls converge, for small `r`, to
a mass `m` plus the integral over `B_r(z) \ {z}` of a function `f` that is integrable near `z`.
This file bounds the integrals of `gₖ` over annuli of `ℂ`, read through `Complex.equivRealProdCLM`,
about the centres `cₖ + κₖ sₖ`, for `sₖ → z`, with radii proportional to `κₖ`.

## Main results

* `MeasureTheory.eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball`: for every
  `η > 0` and small `r > 0`, the integral of `gₖ` over the annulus
  `r κₖ / 2 ≤ |w - (cₖ + κₖ sₖ)| ≤ 3 r κₖ / 2` is eventually less than `η`;
* `MeasureTheory.eventually_setIntegral_annulus_lt_of_setIntegral_ball_eq`: for radii `εₖ → 0`
  such that the integral of `gₖ` over `B_{κₖ εₖ}(cₖ + κₖ sₖ)` is eventually `a`, and `m ≤ a + η`
  with `η < δ`: for small `ρ > 0`, the integral of `gₖ` over the annulus
  `2 κₖ εₖ ≤ |w - (cₖ + κₖ sₖ)| ≤ 2 ρ κₖ` is eventually less than `δ`.

These are the bounds on the outer collars and on the annulus of a neck in the soft rescaling.
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeNeck.Basic` uses them for a
level of a bubble tree and a child level, and
`SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.CylinderRootNeck` for the identity
rescaling (`cₖ = 0`, `κₖ = 1`) and the root level of a bubble tree.

## Proof

The integral of `f` over small punctured balls about `z` tends to `0`
(`TauCeti.tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero`). Since
`|(cₖ + κₖ sₖ) - (cₖ + κₖ z)| = κₖ |sₖ - z|`, the outer collar lies in the difference of the balls
of radii `2 r κₖ` and `r κₖ / 8` about `cₖ + κₖ z` once `|sₖ - z| < r / 8`, and the annulus lies
in the ball of radius `3 ρ κₖ` about `cₖ + κₖ z` minus `B_{κₖ εₖ}(cₖ + κₖ sₖ)` once
`|sₖ - z| < ρ` and `εₖ < ρ` (`Complex.preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset`).
The integral over such a part of a difference of nested balls is bounded with
`MeasureTheory.setIntegral_le_sub_of_subset_sdiff`.

The proof of the second bound adapts that of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.eventually_setIntegral_ball_sdiff_ball_lt` (in
`TauCeti/Geometry/Symplectic/Floer/Rescaling/Level.lean`), which bounds the energy of an annulus
about a single bubbling point, to an annulus about converging centres at a scale `κₖ`: choose the
radius so that the mass converges and the integral of `f` is small, bound the integral over the
large ball, fit the annulus inside the large ball minus the small disc, and subtract the integral
`a` over that disc.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.7 (the soft rescaling).
-/

public section

open Filter Function Metric Set Topology TauCeti

open Complex (equivRealProdCLM preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset
  setIntegral_preimage_equivRealProdCLM_symm)

namespace MeasureTheory

variable {g : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} {m : ℝ} {c : ℕ → ℝ × ℝ} {κ : ℕ → ℝ}

/-- **Small integrals on the outer collars about converging centres.** Let `cₖ` be centres and
`κₖ` eventually positive scales. Let `gₖ` be real functions on `ℝ × ℝ` that, for small `r > 0`,
are eventually integrable and almost everywhere nonnegative on `B_{κₖ r}(cₖ + κₖ z)`, and whose
integrals over these balls converge, for small `r > 0`, to `m` plus the integral over
`B_r(z) \ {z}` of a function `f` that is integrable near `z`. Let `sₖ → z`. Then for every
`η > 0` and small `r > 0`, the integral of `gₖ` over the annulus
`r κₖ / 2 ≤ |w - (cₖ + κₖ sₖ)| ≤ 3 r κₖ / 2` of `ℂ` is eventually less than `η`. -/
theorem eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball
    (hκ : ∀ᶠ k in atTop, 0 < κ k) (hf : IntegrableAtFilter f (𝓝 z))
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball (c k + κ k • z) (κ k * r), g k y) atTop
      (𝓝 (m + ∫ y in ball z r \ {z}, f y)))
    (hloc : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
      IntegrableOn (g k) (ball (c k + κ k • z) (κ k * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (c k + κ k • z) (κ k * r))] g k)
    {s : ℕ → ℝ × ℝ} (hs : Tendsto s atTop (𝓝 z)) :
    ∀ η > 0, ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
      ∫ w in {w : ℂ | r * κ k / 2 ≤ ‖w - equivRealProdCLM.symm (c k + κ k • s k)‖ ∧
          ‖w - equivRealProdCLM.symm (c k + κ k • s k)‖ ≤ 3 * (r * κ k) / 2},
        g k (equivRealProdCLM w) < η := by
  intro η hη
  obtain ⟨t, ht, hft⟩ := hf
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhds_iff.1 ht
  -- The integral of `f` over small punctured balls about `z` is small, and the integrals of
  -- the `gₖ` over the balls of radii `2 r κₖ` and `r κₖ / 8` about `cₖ + κₖ z` converge.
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
  filter_upwards [hκ, hs (ball_mem_nhds z (by positivity : 0 < r / 8)), hloc2,
    (hm2.sub hm8).eventually (gt_mem_nhds hlt)] with k hκk (hsk : dist _ _ < _) ⟨hint, hnn⟩ hEk
  -- The annulus about `cₖ + κₖ sₖ` lies in the difference of the balls of radii `2 r κₖ` and
  -- `r κₖ / 8` about `cₖ + κₖ z`, since `|κₖ sₖ - κₖ z| < r κₖ / 8`.
  have hsz : ‖c k + κ k • s k - (c k + κ k • z)‖ < κ k * (r / 8) := by
    rw [← dist_eq_norm, dist_add_left, dist_smul₀, Real.norm_of_nonneg hκk.le]
    exact mul_lt_mul_of_pos_left hsk hκk
  rw [← setIntegral_preimage_equivRealProdCLM_symm]
  refine (setIntegral_le_sub_of_subset_sdiff hint hnn measurableSet_ball.nullMeasurableSet
    (ball_subset_ball (mul_le_mul_of_nonneg_left (by linarith) hκk.le))
    ((preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset hsz).trans
      (sdiff_le_sdiff (ball_subset_ball (by nlinarith)) (ball_subset_ball' ?_)))).trans_lt hEk
  rw [dist_comm, dist_eq_norm]
  linarith

/-- **Integrals below a threshold on the annulus about a small disc.** Let `κₖ`, `cₖ`, `gₖ`, `f`,
`m` and `sₖ → z` be as in
`MeasureTheory.eventually_setIntegral_annulus_lt_of_tendsto_setIntegral_ball`, and let `εₖ → 0`
be radii such that the integral of `gₖ` over `B_{κₖ εₖ}(cₖ + κₖ sₖ)` is eventually `a`. If
`m ≤ a + η` and `η < δ`, then for small `ρ > 0` the integral of `gₖ` over the annulus
`2 κₖ εₖ ≤ |w - (cₖ + κₖ sₖ)| ≤ 2 ρ κₖ` of `ℂ` is eventually less than `δ`.

The inner radius is twice `κₖ εₖ`, since the ball `B_{κₖ εₖ}(cₖ + κₖ sₖ)` of `ℝ × ℝ` for its sup
norm is a square, which an annulus of `ℂ` of inner radius `κₖ εₖ` would meet. -/
theorem eventually_setIntegral_annulus_lt_of_setIntegral_ball_eq
    (hκ : ∀ᶠ k in atTop, 0 < κ k) (hf : IntegrableAtFilter f (𝓝 z))
    (hm : ∀ᶠ r in 𝓝[>] 0, Tendsto (fun k ↦ ∫ y in ball (c k + κ k • z) (κ k * r), g k y) atTop
      (𝓝 (m + ∫ y in ball z r \ {z}, f y)))
    (hloc : ∀ᶠ r in 𝓝[>] 0, ∀ᶠ k in atTop,
      IntegrableOn (g k) (ball (c k + κ k • z) (κ k * r)) ∧
      0 ≤ᵐ[volume.restrict (ball (c k + κ k • z) (κ k * r))] g k)
    {s : ℕ → ℝ × ℝ} (hs : Tendsto s atTop (𝓝 z)) {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0))
    {a : ℝ} (ha : ∀ᶠ k in atTop, ∫ y in ball (c k + κ k • s k) (κ k * ε k), g k y = a)
    {η δ : ℝ} (hmη : m ≤ a + η) (hηδ : η < δ) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ k in atTop,
      ∫ w in {w : ℂ | 2 * (κ k * ε k) ≤ ‖w - equivRealProdCLM.symm (c k + κ k • s k)‖ ∧
          ‖w - equivRealProdCLM.symm (c k + κ k • s k)‖ ≤ 2 * (ρ * κ k)},
        g k (equivRealProdCLM w) < δ := by
  obtain ⟨t, ht, hft⟩ := hf
  obtain ⟨r₀, hr₀, hsub⟩ := Metric.mem_nhds_iff.1 ht
  -- The integrals of the `gₖ` over the balls of radius `3 ρ κₖ` about `cₖ + κₖ z` converge to
  -- `m` plus an integral of `f` that is small for small `ρ`.
  have hL := tendsto_setIntegral_ball_sdiff_singleton_nhdsGT_zero hr₀
    (hft.mono_set (sdiff_subset.trans hsub))
  have h3 := tendsto_const_mul_nhdsGT_zero (three_pos : (0 : ℝ) < 3)
  filter_upwards [self_mem_nhdsWithin, h3.eventually hm, h3.eventually hloc,
    (hL.comp h3).eventually (Iio_mem_nhds (sub_pos.2 hηδ))]
    with ρ (hρ : 0 < ρ) hm3 hloc3 (hL3 : _ < δ - η)
  simp only [comp_apply] at hL3
  have hlt : m + ∫ y in ball z (3 * ρ) \ {z}, f y < a + δ := by linarith
  filter_upwards [hκ, hs (ball_mem_nhds z hρ), hε.eventually (gt_mem_nhds hρ), ha, hloc3,
    hm3.eventually (gt_mem_nhds hlt)] with k hκk (hsk : dist _ _ < _) hεk hak ⟨hint, hnn⟩ hEk
  -- The annulus about `cₖ + κₖ sₖ` lies in the ball of radius `3 ρ κₖ` about `cₖ + κₖ z` minus
  -- `B_{κₖ εₖ}(cₖ + κₖ sₖ)`, since `|κₖ sₖ - κₖ z| < ρ κₖ`.
  have hsz : ‖c k + κ k • s k - (c k + κ k • z)‖ < κ k * ρ := by
    rw [← dist_eq_norm, dist_add_left, dist_smul₀, Real.norm_of_nonneg hκk.le]
    exact mul_lt_mul_of_pos_left hsk hκk
  have hεκ : κ k * ε k < κ k * ρ := mul_lt_mul_of_pos_left hεk hκk
  rw [← setIntegral_preimage_equivRealProdCLM_symm]
  refine (setIntegral_le_sub_of_subset_sdiff hint hnn measurableSet_ball.nullMeasurableSet
    (B' := ball (c k + κ k • s k) (κ k * ε k)) (ball_subset_ball' ?_)
    ((preimage_equivRealProdCLM_symm_setOf_le_norm_sub_le_subset hsz).trans
      (sdiff_le_sdiff (ball_subset_ball (by linarith))
        (ball_subset_ball (by linarith))))).trans_lt (by rw [hak]; linarith)
  rw [dist_eq_norm]
  nlinarith

end MeasureTheory

end
