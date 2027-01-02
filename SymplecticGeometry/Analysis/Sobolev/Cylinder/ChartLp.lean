/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Order.Compact
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm

/-!
# `Lʳ` norms on a compact set of a function on the strip read through a chart of the cylinder

A function `f` on the strip `ℝ × [0, 1]`, extended with period one in the second coordinate, is
a function on the cylinder `ℝ × ℝ / ℤ`. Read it through a map `φ : ℂ → ℝ × ℝ`, such as the
cylinder coordinates `(s, t)` of a point of the cylinder as a function of a complex coordinate
near that point: `w ↦ f ((φ w).1, Int.fract (φ w).2)`. On a compact set `K ⊆ ℂ` on which `φ` is
differentiable, with a continuous and everywhere invertible derivative, and injective, this
reading is controlled by `f`: almost everywhere strong measurability passes from `f`, for
`TauCeti.StripSobolev.stripMeasure`, to the reading on `K`, and the `Lʳ` norm of the reading
on `K` is at most a constant, independent of `f`, times the `Lʳ` norm of `f` on the strip.

The image `φ '' K` is compact, so it lies in `ℝ × [-N, N)` for some `N`. On `K` the pushforward
along `φ` costs at most the inverse of the minimum of `|det Dφ|` on `K`
(`MeasureTheory.map_restrict_le_smul_restrict_image`), and the integral of the periodic extension
over `ℝ × [-N, N)` is `2N` times the integral over `ℝ × [0, 1)`
(`Function.Periodic.setLIntegral_prod_Ico_intCast_add_natCast`). The map is read on `ℂ` through
`measurableEquivRealProd` as in `Complex.lintegral_image_neckExp`. The `Lʳ` bound then follows
from the bound on the pushforward measure by `MeasureTheory.eLpNorm_comp_le_of_map_le_smul`.

## Main results

* `SymplecticGeometry.exists_map_restrict_le_smul_stripMeasure`: the pushforward of Lebesgue
  measure on `K` by `w ↦ ((φ w).1, Int.fract (φ w).2)` is at most a finite multiple of the strip
  measure.
* `SymplecticGeometry.ae_restrict_comp_fract_of_ae_restrict`: a property that holds almost
  everywhere for the strip measure on a set that contains the image of `K` holds at the reading
  of almost every point of `K`.
* `SymplecticGeometry.aestronglyMeasurable_comp_fract`: the reading of an almost everywhere
  strongly measurable function on the strip is almost everywhere strongly measurable on `K`.
* `SymplecticGeometry.exists_eLpNorm_comp_fract_le`: the `Lʳ` norm of the reading on `K` is at
  most a constant, independent of `f`, times the `Lʳ` norm of `f` for the strip measure.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public section

open MeasureTheory Set Complex
open scoped ENNReal

namespace SymplecticGeometry

open TauCeti.StripSobolev

variable {K : Set ℂ} {φ : ℂ → ℝ × ℝ} {φ' : ℂ → ℂ →L[ℝ] ℝ × ℝ}

/-- The reading of the periodic extension through a map continuous on a measurable set `K` is
almost everywhere measurable on `K`. -/
theorem aemeasurable_comp_fract (hK : MeasurableSet K) (hφ : ContinuousOn φ K) :
    AEMeasurable (fun w ↦ ((φ w).1, Int.fract (φ w).2)) (volume.restrict K) :=
  (measurable_fst.prodMk (measurable_fract.comp measurable_snd)).comp_aemeasurable
    (hφ.aemeasurable hK)

/-- **The pushforward of Lebesgue measure on a compact set by a chart of the cylinder.**
Let `φ : ℂ → ℝ × ℝ` be injective on a compact set `K`, with derivative `φ' w` within `K` at each
point of `K`, continuous and invertible on `K`. Then the pushforward of Lebesgue measure on `K`
by `w ↦ ((φ w).1, Int.fract (φ w).2)` is at most a finite multiple of the strip measure. -/
theorem exists_map_restrict_le_smul_stripMeasure (hK : IsCompact K)
    (hφ : ∀ w ∈ K, HasFDerivWithinAt φ (φ' w) K w) (hφ' : ContinuousOn φ' K)
    (hinj : InjOn φ K) (hinv : ∀ w ∈ K, (φ' w).IsInvertible) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      (volume.restrict K).map (fun w ↦ ((φ w).1, Int.fract (φ w).2)) ≤ C • stripMeasure := by
  set e := measurableEquivRealProd
  have he : ∀ z, e z = equivRealProdCLM z := fun z ↦ by
    rw [measurableEquivRealProd_apply, equivRealProdCLM_apply]
  -- Read `φ` as a map of `ℂ` to itself, with the derivative `ψ'`.
  set ψ : ℂ → ℂ := fun w ↦ equivRealProdCLM.symm (φ w)
  set ψ' : ℂ → ℂ →L[ℝ] ℂ := fun w ↦ (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp (φ' w)
  have hψ : ∀ w ∈ K, HasFDerivWithinAt ψ (ψ' w) K w := fun w hw ↦
    (equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasFDerivWithinAt w (hφ w hw)
  have hψinj : InjOn ψ K := fun w hw w' hw' hww' ↦
    hinj hw hw' (equivRealProdCLM.symm.injective hww')
  have hdet₀ : ∀ w ∈ K, (ψ' w).det ≠ 0 := fun w hw ↦ by
    obtain ⟨L, hL⟩ := hinv w hw
    have : ψ' w = ((L.trans equivRealProdCLM.symm : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) := by
      ext1 z
      simp [ψ', ← hL]
    rw [this, ContinuousLinearMap.det]
    exact (LinearEquiv.isUnit_det' _).ne_zero
  have hdetc : ContinuousOn (fun w ↦ |(ψ' w).det|) K :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_const.clm_comp hφ')).abs
  -- A positive lower bound of `|det ψ'|` on `K`.
  obtain ⟨m, hm, hmK⟩ : ∃ m : ℝ, 0 < m ∧ ∀ w ∈ K, m ≤ |(ψ' w).det| := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨w₀, hw₀, hmin⟩ := hK.exists_isMinOn hne hdetc
    exact ⟨_, abs_pos.2 (hdet₀ w₀ hw₀), fun w hw ↦ hmin hw⟩
  have hmap := map_restrict_le_smul_restrict_image volume hK.measurableSet.nullMeasurableSet hψ
    hψinj hm hmK
  -- The image `φ '' K` lies in `ℝ × [-N, N)`.
  have hφc : ContinuousOn φ K := fun w hw ↦ (hφ w hw).continuousWithinAt
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ w ∈ K, |(φ w).2| < N := by
    obtain ⟨R, hR⟩ := (hK.image_of_continuousOn
      (continuous_snd.comp_continuousOn hφc)).isBounded.subset_closedBall 0
    obtain ⟨N, hN⟩ := exists_nat_gt R
    refine ⟨N, fun w hw ↦ ?_⟩
    have := hR (mem_image_of_mem _ hw)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    exact this.trans_lt hN
  have hS : φ '' K ⊆ (univ : Set ℝ) ×ˢ Ico ((-N : ℤ) : ℝ) ((-N : ℤ) + (2 * N : ℕ)) := by
    rintro _ ⟨w, hw, rfl⟩
    have h₁ := hN w hw
    rw [abs_lt] at h₁
    refine ⟨mem_univ _, ?_, ?_⟩ <;> push_cast <;> linarith
  refine ⟨(ENNReal.ofReal m)⁻¹ * (2 * N), ENNReal.mul_ne_top (by simpa using hm)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top N)),
    Measure.le_intro fun A hA _ ↦ ?_⟩
  set P : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, Int.fract p.2)
  have hP : Measurable P := measurable_fst.prodMk (measurable_fract.comp measurable_snd)
  have hB : MeasurableSet (e ⁻¹' (P ⁻¹' A)) := e.measurable (hP hA)
  set h : ℝ × ℝ → ℝ≥0∞ := A.indicator 1
  set g : ℝ × ℝ → ℝ≥0∞ := fun p ↦ h (P p)
  have hψK : ∫⁻ z in ψ '' K, g (e z) = ∫⁻ p in φ '' K, g p := by
    have hpre : e ⁻¹' (φ '' K) = ψ '' K := by
      rw [← e.image_symm, image_image]
      exact image_congr fun w _ ↦ e.injective (by
        rw [e.apply_symm_apply, he, ContinuousLinearEquiv.apply_symm_apply])
    rw [← hpre, volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      e.measurableEmbedding]
  calc (volume.restrict K).map (fun w ↦ ((φ w).1, Int.fract (φ w).2)) A
      = (volume.restrict K).map ψ (e ⁻¹' (P ⁻¹' A)) := by
        rw [Measure.map_apply_of_aemeasurable
            (aemeasurable_comp_fract hK.measurableSet hφc) hA,
          Measure.map_apply_of_aemeasurable
            (ContinuousOn.aemeasurable (f := ψ) (fun w hw ↦ (hψ w hw).continuousWithinAt)
              hK.measurableSet) hB]
        refine congrArg _ (Set.ext fun w ↦ ?_)
        simp only [mem_preimage, P, ψ, he, ContinuousLinearEquiv.apply_symm_apply]
    _ ≤ ((ENNReal.ofReal m)⁻¹ • volume.restrict (ψ '' K)) (e ⁻¹' (P ⁻¹' A)) := hmap _
    _ = (ENNReal.ofReal m)⁻¹ * ∫⁻ z in ψ '' K, g (e z) := by
        rw [smul_apply, smul_eq_mul, ← lintegral_indicator_one hB]
        refine congrArg _ (lintegral_congr fun z ↦ ?_)
        by_cases hz : P (e z) ∈ A <;> simp [g, h, hz]
    _ ≤ (ENNReal.ofReal m)⁻¹ *
          ∫⁻ p in (univ : Set ℝ) ×ˢ Ico ((-N : ℤ) : ℝ) ((-N : ℤ) + (2 * N : ℕ)), g p := by
        rw [hψK]
        exact mul_le_mul_right (lintegral_mono_set hS) _
    _ = (ENNReal.ofReal m)⁻¹ * (2 * N) * ∫⁻ p in (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1, h p := by
        -- The periodic extension `g` of `h` is periodic, and equals `h` on `ℝ × [0, 1)`.
        have hg : Function.Periodic g ((0 : ℝ), (1 : ℝ)) := fun p ↦ by simp [g, P]
        rw [hg.setLIntegral_prod_Ico_intCast_add_natCast MeasurableSet.univ, mul_assoc]
        push_cast
        refine congrArg _ (congrArg _ (setLIntegral_congr_fun
          (MeasurableSet.univ.prod measurableSet_Ico) fun p hp ↦ ?_))
        simp only [g, P, Int.fract_eq_self.2 hp.2]
    _ ≤ (ENNReal.ofReal m)⁻¹ * (2 * N) * ∫⁻ p, h p ∂stripMeasure := by
        exact mul_le_mul_right (lintegral_mono_set (prod_mono subset_rfl Ico_subset_Icc_self)) _
    _ = (((ENNReal.ofReal m)⁻¹ * (2 * N)) • stripMeasure) A := by
        rw [lintegral_indicator_one hA, smul_apply, smul_eq_mul]

/-- **A property almost everywhere on the strip holds almost everywhere on `K` through a chart.**
Under the hypotheses of `exists_map_restrict_le_smul_stripMeasure`, if
`w ↦ ((φ w).1, Int.fract (φ w).2)` sends `K` into a set `S`, then a property that holds almost
everywhere on `S` for the strip measure holds at `((φ w).1, Int.fract (φ w).2)` for almost every
`w ∈ K`. -/
theorem ae_restrict_comp_fract_of_ae_restrict (hK : IsCompact K)
    (hφ : ∀ w ∈ K, HasFDerivWithinAt φ (φ' w) K w) (hφ' : ContinuousOn φ' K)
    (hinj : InjOn φ K) (hinv : ∀ w ∈ K, (φ' w).IsInvertible) {S : Set (ℝ × ℝ)}
    (hS : MapsTo (fun w ↦ ((φ w).1, Int.fract (φ w).2)) K S) {P : ℝ × ℝ → Prop}
    (hP : ∀ᵐ q ∂stripMeasure.restrict S, P q) :
    ∀ᵐ w ∂volume.restrict K, P ((φ w).1, Int.fract (φ w).2) := by
  obtain ⟨C, -, hle⟩ := exists_map_restrict_le_smul_stripMeasure hK hφ hφ' hinj hinv
  have hF := aemeasurable_comp_fract hK.measurableSet fun w hw ↦ (hφ w hw).continuousWithinAt
  -- A measurable null set of the strip measure on `S` that contains the points where `P` fails.
  set N := toMeasurable (stripMeasure.restrict S) {q | ¬P q}
  have hN : stripMeasure (N ∩ S) = 0 := by
    rw [← Measure.restrict_apply (measurableSet_toMeasurable _ _), measure_toMeasurable]
    exact ae_iff.1 hP
  refine ae_iff.2 (nonpos_iff_eq_zero.1 ?_)
  calc volume.restrict K {w | ¬P ((φ w).1, Int.fract (φ w).2)}
      ≤ volume.restrict K ((fun w ↦ ((φ w).1, Int.fract (φ w).2)) ⁻¹' (N ∩ S)) := by
        rw [Measure.restrict_apply' hK.measurableSet, Measure.restrict_apply' hK.measurableSet]
        exact measure_mono fun w hw ↦ ⟨⟨subset_toMeasurable _ _ hw.1, hS hw.2⟩, hw.2⟩
    _ ≤ (volume.restrict K).map (fun w ↦ ((φ w).1, Int.fract (φ w).2)) (N ∩ S) :=
        Measure.le_map_apply hF _
    _ ≤ (C • stripMeasure) (N ∩ S) := hle _
    _ = 0 := by rw [smul_apply, hN, smul_zero]

variable {F : Type*} [TopologicalSpace F]

/-- **Measurability of a function on the cylinder read through a chart.** Under the hypotheses
of `exists_map_restrict_le_smul_stripMeasure`, if `f` is almost everywhere strongly measurable
for the strip measure, then `w ↦ f ((φ w).1, Int.fract (φ w).2)` is almost everywhere strongly
measurable on `K`. -/
theorem aestronglyMeasurable_comp_fract (hK : IsCompact K)
    (hφ : ∀ w ∈ K, HasFDerivWithinAt φ (φ' w) K w) (hφ' : ContinuousOn φ' K)
    (hinj : InjOn φ K) (hinv : ∀ w ∈ K, (φ' w).IsInvertible) {f : ℝ × ℝ → F}
    (hf : AEStronglyMeasurable f stripMeasure) :
    AEStronglyMeasurable (fun w ↦ f ((φ w).1, Int.fract (φ w).2)) (volume.restrict K) := by
  obtain ⟨C, -, hle⟩ := exists_map_restrict_le_smul_stripMeasure hK hφ hφ' hinj hinv
  have hF := aemeasurable_comp_fract hK.measurableSet fun w hw ↦ (hφ w hw).continuousWithinAt
  exact (hf.mono_ac (Measure.absolutelyContinuous_of_le_smul hle)).comp_aemeasurable hF

/-- **The `Lʳ` norm on a compact set of a function on the cylinder read through a chart.** Under
the hypotheses of `exists_map_restrict_le_smul_stripMeasure`, for every `r` there is a finite
constant `C`, depending on `φ`, `K` and `r` but not on `f`, such that the `Lʳ` norm on `K` of
`w ↦ f ((φ w).1, Int.fract (φ w).2)` is at most `C` times the `Lʳ` norm of `f` for the strip
measure, for every `f`. -/
theorem exists_eLpNorm_comp_fract_le [ContinuousENorm F] (hK : IsCompact K)
    (hφ : ∀ w ∈ K, HasFDerivWithinAt φ (φ' w) K w) (hφ' : ContinuousOn φ' K)
    (hinj : InjOn φ K) (hinv : ∀ w ∈ K, (φ' w).IsInvertible) (r : ℝ≥0∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℝ × ℝ → F,
      eLpNorm (fun w ↦ f ((φ w).1, Int.fract (φ w).2)) r (volume.restrict K) ≤
        C * eLpNorm f r stripMeasure := by
  obtain ⟨C, hC, hle⟩ := exists_map_restrict_le_smul_stripMeasure hK hφ hφ' hinj hinv
  have hF := aemeasurable_comp_fract hK.measurableSet fun w hw ↦ (hφ w hw).continuousWithinAt
  exact ⟨C ^ (1 / r).toReal, ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC,
    fun f ↦ eLpNorm_comp_le_of_map_le_smul (g := f) hF hle r⟩

end SymplecticGeometry

end
