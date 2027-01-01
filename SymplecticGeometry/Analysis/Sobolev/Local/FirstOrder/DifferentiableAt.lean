/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Local.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
public import TauCeti.MeasureTheory.Function.MemLpLoc
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Data.ENNReal.Inv
import SymplecticGeometry.MeasureTheory.Covering.Differentiation
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Morrey

/-!
# Almost everywhere differentiability of Sobolev maps above the critical exponent

Let `E` be a real normed space of finite dimension `n` with an additive Haar measure `μ`, let
`Ω ⊆ E` be open and let `n < p ≤ ∞`. A map `u : E → F` that is continuous on `Ω` and has a weak
derivative `Du` on `Ω` which is locally `Lᵖ` there is differentiable at almost every point `z` of
`Ω`, with derivative `Du z`.

## Main results

* `TauCeti.HasWeakFDerivOn.ae_hasFDerivAt`: for almost every `z ∈ Ω`, `HasFDerivAt u (Du z) z`.
* `TauCeti.HasWeakFDerivOn.ae_differentiableAt` and `TauCeti.HasWeakFDerivOn.fderiv_ae_eq`:
  `u` is differentiable almost everywhere on `Ω`, and `fderiv ℝ u = Du` almost everywhere on `Ω`.
* `TauCeti.MemWkpLoc.ae_hasFDerivAt`: the same for a continuous map of the planar class
  `TauCeti.MemWkpLoc p Ω 1` with `2 < p ≤ ∞` and any weak derivative.
* `TauCeti.HasWeakFDerivOn.exists_enorm_sub_le_of_continuousOn`: Morrey's oscillation estimate
  for a map that is continuous on `Ω` itself, not only for its precise representative.

The proof is Calderón's. For `p = ∞`, `Du` is also locally `Lᵖ` for `p = n + 1`
(`TauCeti.MemLpLoc.mono_exponent`), so let `p < ∞`. At an `Lᵖ` Lebesgue point `z` of `Du`
(`TauCeti.MemLpLoc.ae_tendsto_lintegral_ball_eNorm_sub_rpow_div`), the map
`v y = u y - Du z y` is continuous on `Ω` with weak derivative `Du - Du z`. Tau Ceti's Morrey
estimate `TauCeti.HasWeakFDerivOn.exists_enorm_preciseRepresentative_sub_le` bounds the
oscillation of the precise representative of `v`, which is `v` on `Ω`
(`TauCeti.MeasureTheory.eqOn_preciseRepresentative_of_continuousOn`). On the ball `B(z, r)`,
`r = 2 ‖y - z‖`, this bounds `‖v y - v z‖` by `C r ^ (1 - n / p) ‖Du - Du z‖_{Lᵖ(B(z, r))}`,
and the Lebesgue point property makes the `Lᵖ` norm `o(r ^ (n / p))`, so that
`‖v y - v z‖ = o(‖y - z‖)`.

## References

* A. P. Calderón, *On the differentiability of absolutely continuous functions*, Riv. Mat. Univ.
  Parma 2 (1951), 203–213
* [L. C. Evans and R. F. Gariepy,
  *Measure theory and fine properties of functions*][EvansGariepy2015], §6.2, Theorem 6.5
-/

public section

open Filter MeasureTheory Metric Module Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Morrey's oscillation estimate for continuous Sobolev maps.** Let `n < p ≤ ∞`, where `n` is
the dimension of `E`. There is a constant `C > 0`, depending only on `E`, `μ` and `p`, such that
for every map `u` that is continuous on `Ω` with weak derivative `Du` on `Ω`, and every ball
`B = ball z r ⊆ Ω`, `‖u x - u y‖ ≤ C r ^ (1 - n / p) ‖Du‖_{Lᵖ(B)}` for all `x, y ∈ B`. This is
`TauCeti.HasWeakFDerivOn.exists_enorm_preciseRepresentative_sub_le` with `u` in place of its
precise representative, which agrees with `u` on `Ω`. -/
theorem HasWeakFDerivOn.exists_enorm_sub_le_of_continuousOn {p : ℝ≥0∞}
    (hp : (finrank ℝ E : ℝ≥0∞) < p) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E}
      {u : E → F} {Du : E → E →L[ℝ] F}, HasWeakFDerivOn μ Ω u Du → ContinuousOn u Ω →
        ∀ {z : E} {r : ℝ}, ball z r ⊆ Ω → ∀ x ∈ ball z r, ∀ y ∈ ball z r,
          ‖u x - u y‖ₑ ≤ C * ENNReal.ofReal (r ^ (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ)) *
            eLpNorm Du p (μ.restrict (ball z r)) := by
  obtain ⟨C, hC, hosc⟩ := HasWeakFDerivOn.exists_enorm_preciseRepresentative_sub_le (μ := μ) hp
  refine ⟨C, hC, fun {F _ _ Ω u Du} h hu {z r} hball x hx y hy => ?_⟩
  have := h.completeSpace
  have heq : EqOn (preciseRepresentative μ u) u Ω :=
    eqOn_preciseRepresentative_of_continuousOn Ω.isOpen h.locallyIntegrableOn
      (ae_of_all _ fun _ => rfl) hu
  simpa only [heq (hball hx), heq (hball hy)] using hosc h hball x hx y hy

/-- The Calderón argument for a finite exponent, where `Du` has `Lᵖ` Lebesgue points almost
everywhere. -/
private theorem HasWeakFDerivOn.ae_hasFDerivAt_of_ne_top {p : ℝ≥0∞}
    (hp : (finrank ℝ E : ℝ≥0∞) < p) (hp' : p ≠ ∞) {Ω : Opens E} {u : E → F}
    {Du : E → E →L[ℝ] F} (h : HasWeakFDerivOn μ Ω u Du) (hDu : MemLpLoc p Ω Du μ)
    (hu : ContinuousOn u Ω) :
    ∀ᵐ z ∂μ.restrict Ω, HasFDerivAt u (Du z) z := by
  have hp0 : p ≠ 0 := (pos_of_gt hp).ne'
  have := h.completeSpace
  obtain ⟨C, hC, hosc⟩ := HasWeakFDerivOn.exists_enorm_sub_le_of_continuousOn (μ := μ) hp
  filter_upwards [hDu.ae_tendsto_lintegral_ball_eNorm_sub_rpow_div hp0 hp' Ω.isOpen,
    ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
  obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.1 Ω.isOpen z hzΩ
  -- `v = u - Du z` is continuous on `Ω`, with weak derivative `Du - Du z`.
  set v : E → F := fun y => u y - Du z y
  have hv : HasWeakFDerivOn μ Ω v (fun y => Du y - Du z) :=
    h.sub (hasWeakFDerivOn_of_eqOn_continuousLinearMap (A := Du z) fun _ _ => rfl)
  have hvc : ContinuousOn v Ω := hu.sub (Du z).continuous.continuousOn
  have hmeas : ∀ᶠ r in 𝓝[>] 0, AEStronglyMeasurable Du (μ.restrict (ball z r)) := by
    filter_upwards [Ioo_mem_nhdsGT hR] with r hr
    exact (hDu.aestronglyMeasurable_restrict Ω.isOpen.isLocallyClosed).mono_measure
      (Measure.restrict_mono ((ball_subset_ball hr.2.le).trans hRΩ) le_rfl)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  set ε : ℝ≥0∞ := ENNReal.ofReal (c / (2 * C))
  have hε : ε ≠ 0 := by simpa [ε] using div_pos hc (by positivity)
  obtain ⟨R', hR', hR'sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    ((eventually_eLpNorm_sub_le_mul_rpow hp0 hp' hmeas hz hε).and (Ioo_mem_nhdsGT hR))
  filter_upwards [ball_mem_nhds z (half_pos hR')] with y hy
  rcases eq_or_ne y z with rfl | hyz
  · simp
  set r := 2 * dist y z
  have hd : 0 < dist y z := dist_pos.2 hyz
  have hr : r ∈ Ioo 0 R' := ⟨by positivity, by
    have := mem_ball.1 hy; simp only [r]; linarith⟩
  obtain ⟨hL, -, hrR⟩ := hR'sub hr
  have hball : ball z r ⊆ Ω := (ball_subset_ball hrR.le).trans hRΩ
  have hyb : y ∈ ball z r := by rw [mem_ball]; simp only [r]; linarith
  -- The Hölder factor `r ^ (1 - n / p)` and the Lebesgue point factor `r ^ (n / p)` give `r`.
  have hexp : ENNReal.ofReal (r ^ (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ)) *
      ENNReal.ofReal r ^ ((finrank ℝ E : ℝ) / p.toReal) = ENNReal.ofReal r := by
    rw [ENNReal.coe_toNNReal_one_sub_div hp.le, ENNReal.toReal_natCast,
      ← ENNReal.ofReal_rpow_of_pos hr.1, ← ENNReal.rpow_add _ _ (by simpa using hr.1)
        ENNReal.ofReal_ne_top, sub_add_cancel, ENNReal.rpow_one]
  have hkey : ‖u y - u z - Du z (y - z)‖ₑ ≤ ENNReal.ofReal (c * ‖y - z‖) := by
    calc ‖u y - u z - Du z (y - z)‖ₑ = ‖v y - v z‖ₑ := by
          simp only [v, map_sub]; congr 1; abel
      _ ≤ C * ENNReal.ofReal (r ^ (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ)) *
            (ε * ENNReal.ofReal r ^ ((finrank ℝ E : ℝ) / p.toReal)) :=
          (hosc hv hvc hball y hyb z (mem_ball_self hr.1)).trans (by gcongr)
      _ = C * ε * (ENNReal.ofReal (r ^ (((1 : ℝ≥0∞) - finrank ℝ E / p).toNNReal : ℝ)) *
            ENNReal.ofReal r ^ ((finrank ℝ E : ℝ) / p.toReal)) := by ring
      _ = C * ε * ENNReal.ofReal r := by rw [hexp]
      _ = ENNReal.ofReal (c * ‖y - z‖) := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          simp only [r, dist_eq_norm]
          field_simp
  rw [← ofReal_norm] at hkey
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hkey

/-- **Calderón's theorem: Sobolev maps above the critical exponent are differentiable almost
everywhere.** Let `μ` be an additive Haar measure on a real normed space `E` of finite dimension
`n`, let `n < p ≤ ∞`, and let `u` be continuous on the open set `Ω`, with a weak derivative `Du`
on `Ω` that is locally `Lᵖ` on `Ω`. Then at almost every `z ∈ Ω`, `u` is differentiable with
derivative `Du z`. -/
theorem HasWeakFDerivOn.ae_hasFDerivAt {p : ℝ≥0∞} (hp : (finrank ℝ E : ℝ≥0∞) < p)
    {Ω : Opens E} {u : E → F} {Du : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u Du) (hDu : MemLpLoc p Ω Du μ) (hu : ContinuousOn u Ω) :
    ∀ᵐ z ∂μ.restrict Ω, HasFDerivAt u (Du z) z := by
  rcases eq_or_ne p ∞ with rfl | hp'
  · -- For `p = ∞`, lower the exponent to `n + 1`.
    exact h.ae_hasFDerivAt_of_ne_top (p := (finrank ℝ E + 1 : ℕ))
      (by exact_mod_cast Nat.lt_succ_self _) (by simp) (hDu.mono_exponent le_top) hu
  · exact h.ae_hasFDerivAt_of_ne_top hp hp' hDu hu

/-- Under the hypotheses of `TauCeti.HasWeakFDerivOn.ae_hasFDerivAt`, `u` is differentiable at
almost every point of `Ω`. -/
theorem HasWeakFDerivOn.ae_differentiableAt {p : ℝ≥0∞} (hp : (finrank ℝ E : ℝ≥0∞) < p)
    {Ω : Opens E} {u : E → F} {Du : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u Du) (hDu : MemLpLoc p Ω Du μ) (hu : ContinuousOn u Ω) :
    ∀ᵐ z ∂μ.restrict Ω, DifferentiableAt ℝ u z := by
  filter_upwards [h.ae_hasFDerivAt hp hDu hu] with z hz using hz.differentiableAt

/-- Under the hypotheses of `TauCeti.HasWeakFDerivOn.ae_hasFDerivAt`, the classical derivative
of `u` agrees with its weak derivative almost everywhere on `Ω`. -/
theorem HasWeakFDerivOn.fderiv_ae_eq {p : ℝ≥0∞} (hp : (finrank ℝ E : ℝ≥0∞) < p)
    {Ω : Opens E} {u : E → F} {Du : E → E →L[ℝ] F}
    (h : HasWeakFDerivOn μ Ω u Du) (hDu : MemLpLoc p Ω Du μ) (hu : ContinuousOn u Ω) :
    fderiv ℝ u =ᵐ[μ.restrict Ω] Du := by
  filter_upwards [h.ae_hasFDerivAt hp hDu hu] with z hz using hz.fderiv

/-- **Calderón's theorem in the plane.** Let `2 < p ≤ ∞`, and let `u : ℂ → F` be continuous on
the open set `Ω`, in the local Sobolev class `W^{1,p}` on `Ω`, with a weak derivative `D` on
`Ω`. Then at almost every `z ∈ Ω`, `u` is differentiable with derivative `D z`. -/
theorem MemWkpLoc.ae_hasFDerivAt {p : ℝ≥0∞} (hp : 2 < p) {Ω : Opens ℂ}
    {u : ℂ → F} {D : ℂ → ℂ →L[ℝ] F} (hu : MemWkpLoc p Ω 1 u)
    (hD : HasWeakFDerivOn volume Ω u D) (hc : ContinuousOn u Ω) :
    ∀ᵐ z ∂volume.restrict Ω, HasFDerivAt u (D z) z :=
  hD.ae_hasFDerivAt (by simpa [Complex.finrank_real_complex] using hp)
    (hu.memLpLoc_of_hasWeakFDerivOn hD) hc

end TauCeti

end
