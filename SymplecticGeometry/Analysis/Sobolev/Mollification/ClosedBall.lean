/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import SymplecticGeometry.MeasureTheory.Function.LpSeminorm.Dilation
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Mollification
import TauCeti.Analysis.Sobolev.WeakDeriv.Dilation
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation.Basic

/-!
# Smooth approximation up to the boundary of a closed ball

Let `E` be a finite-dimensional real normed space with an additive Haar measure `μ`, `F` a real
normed space, and `B = closedBall x₀ ρ` with `ρ > 0`. A map `u : E → F` that is continuous on
`B` and has a weak derivative `D ∈ Lʳ` on the open ball, `r < ∞`, is the limit of maps `v n`
that are smooth on all of `E`, uniformly on `B` and with `D (v n) → D` in `Lʳ(B)`
(`TauCeti.HasWeakFDerivOn.exists_seq_contDiff_tendsto_closedBall`).

Tau Ceti's `TauCeti.MemW1pLoc.exists_seq_contDiff_tendsto` gives such approximations only on sets
whose closure is a compact subset of the open set where `u` is weakly differentiable, so it does
not reach the boundary sphere of `B` by itself. Evans, near the boundary of a domain, first shifts
the function inward and then mollifies; on a ball a dilation does this globally. For
`0 < c < 1`, the map `u (x₀ + c • (· - x₀))` is weakly differentiable on the larger ball of radius
`ρ / c`, which contains the compact set `B`, and it tends to `u` uniformly on `B` as
`c → 1`, by uniform continuity of `u` on the compact set `B`. Its weak derivative
`c • D (x₀ + c • (· - x₀))` tends to `D` in `Lʳ(B)`, by the continuity of dilation in `Lʳ`
(`MeasureTheory.MemLp.tendsto_eLpNorm_smul_comp_smul_sub`) applied to the extension of `D` by
zero off the open ball; this extension agrees with `D` almost everywhere on `B`, since the
boundary sphere is null. Mollifying the dilated map then gives the approximations. The proof is
carried out for `x₀ = 0` and translated.

## Main results

* `TauCeti.HasWeakFDerivOn.exists_seq_contDiff_tendsto_closedBall`: smooth maps approximate `u`
  uniformly on the closed ball, with derivatives converging to `D` in `Lʳ` of the closed ball.

## References

* [L. C. Evans, *Partial differential equations*][Evans2010], §5.3.3, approximation by smooth
  functions up to the boundary: moving the function inward, then mollifying.
-/

public section

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {u : E → F} {D : E → E →L[ℝ] F} {ρ : ℝ} {r : ℝ≥0∞}

namespace TauCeti.HasWeakFDerivOn

/-- The approximation of `exists_seq_contDiff_tendsto_closedBall` to a given accuracy `ε`, for a
ball centred at `0`. -/
private theorem exists_contDiff_approx_closedBall_zero (hρ : 0 < ρ)
    (hD : HasWeakFDerivOn μ ⟨ball 0 ρ, isOpen_ball⟩ u D) (hu : ContinuousOn u (closedBall 0 ρ))
    (hDr : MemLp D r (μ.restrict (ball 0 ρ))) (hr : r ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E → F, ContDiff ℝ (⊤ : ℕ∞) v ∧ (∀ z ∈ closedBall 0 ρ, dist (v z) (u z) < ε) ∧
      eLpNorm (fun z ↦ fderiv ℝ v z - D z) r (μ.restrict (closedBall 0 ρ)) <
        ENNReal.ofReal ε := by
  set B := closedBall (0 : E) ρ
  -- The extension `D'` of `D` by zero is in `Lʳ(μ)`, a weak derivative of `u` on the open ball,
  -- and agrees with `D` almost everywhere on `B`.
  set D' := (ball (0 : E) ρ).indicator D
  have hD'Lp : MemLp D' r μ :=
    (memLp_indicator_iff_restrict isOpen_ball.measurableSet.nullMeasurableSet).2 hDr
  have hD' : HasWeakFDerivOn μ ⟨ball 0 ρ, isOpen_ball⟩ u D' :=
    hD.congr_ae_deriv (indicator_ae_eq_restrict isOpen_ball.measurableSet.nullMeasurableSet).symm
  have hD'ae : D' =ᵐ[μ.restrict B] D := by
    have hsph : ∀ᵐ x ∂μ, x ∉ sphere (0 : E) ρ :=
      measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere_of_ne_zero μ 0 hρ.ne')
    filter_upwards [ae_restrict_of_ae hsph, ae_restrict_mem isClosed_closedBall.measurableSet]
      with x h₁ h₂
    exact indicator_of_mem (mem_ball.2 (lt_of_le_of_ne (mem_closedBall.1 h₂) h₁)) D
  -- The two halves of the final triangle inequality.
  obtain ⟨η₁, hη₁, H₁⟩ := exists_Lp_half (E →L[ℝ] F) (μ.restrict B) r
    (ENNReal.ofReal_pos.2 hε).ne'
  -- Choose the dilation factor `c < 1`.
  obtain ⟨δ, hδ, huδ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : E) ρ).uniformContinuousOn_of_continuous hu) (ε / 2) (half_pos hε)
  have hdil := ENNReal.tendsto_nhds_zero.1 (hD'Lp.tendsto_eLpNorm_smul_comp_smul_sub hr) η₁ hη₁
  have hdist : Tendsto (fun c : ℝ ↦ |c - 1| * ρ) (𝓝 1) (𝓝 0) :=
    Continuous.tendsto' (f := fun c : ℝ ↦ |c - 1| * ρ) (by fun_prop) 1 0 (by simp)
  obtain ⟨c, ⟨hc₁, hc₃⟩, hc0, hc1⟩ :=
    ((hdil.and (hdist.eventually (gt_mem_nhds hδ))).filter_mono nhdsWithin_le_nhds |>.and
      (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  -- The dilated map and its weak derivative on the ball of radius `ρ / c`.
  have hc : c ≠ 0 := hc0.ne'
  set Ω : Opens E := ⟨ball 0 (ρ / c), isOpen_ball⟩
  have hmaps : MapsTo (c • ·) (Ω : Set E) (ball 0 ρ) := fun x hx ↦ by
    have hx : ‖x‖ < ρ / c := mem_ball_zero_iff.1 hx
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hc0.le]
    exact (lt_div_iff₀' hc0).1 hx
  set Dc : E → E →L[ℝ] F := fun x ↦ c • D' (c • x)
  have hDc : HasWeakFDerivOn μ Ω (fun x ↦ u (c • x)) Dc := hD'.comp_smul hc hmaps
  have huc : ContinuousOn (fun x ↦ u (c • x)) Ω :=
    hu.comp (continuous_const_smul c).continuousOn (hmaps.mono_right ball_subset_closedBall)
  have hDcLp : MemLp Dc r μ := by
    have h : MemLp (fun x ↦ D' (c • x)) r μ := by
      refine MemLp.comp_of_map (g := D') (f := (c • ·)) ?_ (measurable_const_smul c).aemeasurable
      rw [Measure.map_addHaar_smul μ hc]
      exact hD'Lp.smul_measure ENNReal.ofReal_ne_top
    exact h.const_smul c
  have hBΩ : B ⊆ Ω := closedBall_subset_ball ((lt_div_iff₀ hc0).2 (by nlinarith))
  -- Mollify the dilated map.
  obtain ⟨w, hw, -, hwD, hwu⟩ := MemW1pLoc.exists_seq_contDiff_tendsto
    (memW1pLoc_iff.2 ⟨huc.memLpLoc, Dc, hDc, (hDcLp.restrict _).memLpLoc⟩) hDc hr
    (by rw [isClosed_closedBall.closure_eq]; exact isCompact_closedBall 0 ρ)
    (by rw [isClosed_closedBall.closure_eq]; exact hBΩ)
  obtain ⟨n, hn₁, hn₂⟩ := ((Metric.tendstoUniformlyOn_iff.1 (hwu huc) (ε / 2) (half_pos hε)).and
    ((ENNReal.tendsto_nhds_zero.1 hwD) η₁ hη₁)).exists
  refine ⟨w n, hw n, fun z hz ↦ ?_, ?_⟩
  · have hcz : dist (c • z) z < δ := by
      rw [dist_eq_norm, show c • z - z = (c - 1) • z by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hz) (abs_nonneg _)).trans_lt hc₃
    have hcB : c • z ∈ B := ball_subset_closedBall (hmaps (hBΩ hz))
    calc dist (w n z) (u z) ≤ dist (w n z) (u (c • z)) + dist (u (c • z)) (u z) :=
          dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
          rw [dist_comm]
          exact add_lt_add (hn₁ z hz) (huδ _ hcB _ hz hcz)
      _ = ε := add_halves ε
  -- The derivative of the dilated map is close to `D` on `B`.
  have hDcD : eLpNorm (fun z ↦ Dc z - D z) r (μ.restrict B) ≤ η₁ := by
    rw [eLpNorm_congr_ae (hD'ae.mono fun z hz ↦ show Dc z - D z = Dc z - D' z by rw [hz])]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hc₁
  refine lt_of_eq_of_lt ?_ (H₁ _ _ hn₂ hDcD)
  congr 1
  ext1 z
  simp only [Pi.add_apply, Pi.sub_apply]
  abel

/-- The approximation of `exists_seq_contDiff_tendsto_closedBall` to a given accuracy `ε`,
obtained from the case of a ball centred at `0` by translation. -/
private theorem exists_contDiff_approx_closedBall {x₀ : E} (hρ : 0 < ρ)
    (hD : HasWeakFDerivOn μ ⟨ball x₀ ρ, isOpen_ball⟩ u D)
    (hu : ContinuousOn u (closedBall x₀ ρ)) (hDr : MemLp D r (μ.restrict (ball x₀ ρ)))
    (hr : r ≠ ∞) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : E → F, ContDiff ℝ (⊤ : ℕ∞) v ∧ (∀ z ∈ closedBall x₀ ρ, dist (v z) (u z) < ε) ∧
      eLpNorm (fun z ↦ fderiv ℝ v z - D z) r (μ.restrict (closedBall x₀ ρ)) <
        ENNReal.ofReal ε := by
  have hmp := measurePreserving_add_right μ x₀
  have hpre : (· + x₀) ⁻¹' ball x₀ ρ = ball 0 ρ := by ext y; simp [dist_eq_norm]
  have hpreB : (· + x₀) ⁻¹' closedBall x₀ ρ = closedBall 0 ρ := by ext y; simp [dist_eq_norm]
  have hmapsB : MapsTo (· + x₀) (closedBall 0 ρ) (closedBall x₀ ρ) := by
    rw [← hpreB]; exact mapsTo_preimage _ _
  have hDr₀ : MemLp (fun y ↦ D (y + x₀)) r (μ.restrict (ball 0 ρ)) := by
    have h := hDr.comp_measurePreserving (hmp.restrict_preimage isOpen_ball.measurableSet)
    rwa [hpre] at h
  obtain ⟨v, hv, hvu, hvD⟩ := exists_contDiff_approx_closedBall_zero (μ := μ) hρ
    (hD.comp_add_right (V := ⟨ball 0 ρ, isOpen_ball⟩) fun y hy ↦ (Set.ext_iff.1 hpre y).2 hy)
    (hu.comp (continuous_id.add continuous_const).continuousOn hmapsB) hDr₀ hr hε
  refine ⟨fun z ↦ v (z - x₀), hv.comp (contDiff_id.sub contDiff_const), fun z hz ↦ ?_, ?_⟩
  · simpa using hvu (z - x₀) (by rw [← hpreB]; simpa [dist_eq_norm] using hz)
  · have hmpB := hmp.restrict_preimage (isClosed_closedBall (x := x₀) (ε := ρ)).measurableSet
    rw [hpreB] at hmpB
    rw [← hmpB.map_eq, (measurableEmbedding_addRight x₀).eLpNorm_map_measure]
    convert hvD using 3 with y
    simp [fderiv_comp_sub]

/-- **Smooth approximation up to the boundary of a closed ball.** Let `E` be a
finite-dimensional real normed space with an additive Haar measure `μ`, `ρ > 0` and `r < ∞`. Let
`u : E → F` be continuous on `closedBall x₀ ρ`, with weak derivative `D` on `ball x₀ ρ` that lies
in `Lʳ` there. Then there are maps `v n : E → F`, smooth on all of `E`, with `v n → u` uniformly
on `closedBall x₀ ρ` and `fderiv ℝ (v n) → D` in `Lʳ` of `closedBall x₀ ρ`. The maps are
mollifications of dilates of `u` towards `x₀`. -/
theorem exists_seq_contDiff_tendsto_closedBall {x₀ : E} (hρ : 0 < ρ)
    (hD : HasWeakFDerivOn μ ⟨ball x₀ ρ, isOpen_ball⟩ u D)
    (hu : ContinuousOn u (closedBall x₀ ρ)) (hDr : MemLp D r (μ.restrict (ball x₀ ρ)))
    (hr : r ≠ ∞) :
    ∃ v : ℕ → E → F, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (v n)) ∧
      TendstoUniformlyOn v u atTop (closedBall x₀ ρ) ∧
      Tendsto (fun n ↦ eLpNorm (fun z ↦ fderiv ℝ (v n) z - D z) r
        (μ.restrict (closedBall x₀ ρ))) atTop (𝓝 0) := by
  choose v hv hvu hvD using fun n : ℕ ↦
    exists_contDiff_approx_closedBall hρ hD hu hDr hr (ε := 1 / ((n : ℝ) + 1))
      Nat.one_div_pos_of_nat
  refine ⟨v, hv, Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop N] with n hn z hz
    rw [dist_comm]
    refine (hvu n z hz).trans (lt_of_le_of_lt ?_ hN)
    gcongr
  · have h : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun n ↦ (hvD n).le

end TauCeti.HasWeakFDerivOn

end
