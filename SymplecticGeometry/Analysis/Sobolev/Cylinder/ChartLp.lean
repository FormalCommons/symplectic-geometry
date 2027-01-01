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
import SymplecticGeometry.MeasureTheory.Integral.PeriodicStrip
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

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

The image `φ '' K` is compact, so it meets finitely many of the strips `ℝ × [k, k + 1)`. On `K`
the pushforward along `φ` costs at most the inverse of the minimum of `|det Dφ|` on `K`
(`MeasureTheory.map_restrict_le_smul_restrict_image`), and on each strip `ℝ × [k, k + 1)` the
periodic extension is a translate of `f` (`MeasureTheory.setLIntegral_prod_Ico_comp_fract`). The
map is read on `ℂ` through `measurableEquivRealProd` as in `Complex.lintegral_image_neckExp`. The
`Lʳ` bound then follows from the bound on the pushforward measure by
`MeasureTheory.eLpNorm_comp_le_of_map_le_smul`.

## Main results

* `SymplecticGeometry.exists_map_restrict_le_smul_stripMeasure`: the pushforward of Lebesgue
  measure on `K` by `w ↦ ((φ w).1, Int.fract (φ w).2)` is at most a finite multiple of the strip
  measure.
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
  set S : ℤ → Set (ℝ × ℝ) := fun k ↦ (univ : Set ℝ) ×ˢ Ico (k : ℝ) (k + 1)
  have hS : φ '' K ⊆ ⋃ k ∈ Finset.Ico (-(N : ℤ)) N, S k := by
    rintro _ ⟨w, hw, rfl⟩
    have h₁ := hN w hw
    rw [abs_lt] at h₁
    refine mem_biUnion (x := ⌊(φ w).2⌋) ?_ ⟨mem_univ _, Int.floor_le _, Int.lt_floor_add_one _⟩
    rw [Finset.coe_Ico, mem_Ico]
    constructor
    · exact Int.le_floor.2 (by push_cast; linarith)
    · exact Int.floor_lt.2 (by push_cast; linarith)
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
        -- `e (ψ w)` is `φ w` up to eta for pairs, so the two preimages agree.
        congr 1
    _ ≤ ((ENNReal.ofReal m)⁻¹ • volume.restrict (ψ '' K)) (e ⁻¹' (P ⁻¹' A)) := hmap _
    _ = (ENNReal.ofReal m)⁻¹ * ∫⁻ z in ψ '' K, g (e z) := by
        rw [smul_apply, smul_eq_mul, ← lintegral_indicator_one hB]
        refine congrArg _ (lintegral_congr fun z ↦ ?_)
        by_cases hz : P (e z) ∈ A <;> simp [g, h, hz]
    _ ≤ (ENNReal.ofReal m)⁻¹ * ∫⁻ p in ⋃ k ∈ Finset.Ico (-(N : ℤ)) N, S k, g p := by
        rw [hψK]
        exact mul_le_mul_right (lintegral_mono_set hS) _
    _ = (ENNReal.ofReal m)⁻¹ * ∑ k ∈ Finset.Ico (-(N : ℤ)) N, ∫⁻ p in S k, g p := by
        rw [lintegral_biUnion_finset _ (fun k _ ↦ MeasurableSet.univ.prod measurableSet_Ico)]
        intro k _ k' _ hkk'
        refine Set.disjoint_left.2 fun p hp hp' ↦ hkk' ?_
        have h₁ : ⌊p.2⌋ = k := Int.floor_eq_iff.2 ⟨hp.2.1, hp.2.2⟩
        have h₂ : ⌊p.2⌋ = k' := Int.floor_eq_iff.2 ⟨hp'.2.1, hp'.2.2⟩
        exact h₁.symm.trans h₂
    _ = (ENNReal.ofReal m)⁻¹ * (2 * N) * ∫⁻ p in (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1, h p := by
        have hcard : (Finset.Ico (-(N : ℤ)) N).card = 2 * N := by
          rw [Int.card_Ico]
          omega
        simp only [S, g, P, setLIntegral_prod_Ico_comp_fract, Finset.sum_const, hcard,
          nsmul_eq_mul, mul_assoc]
        push_cast
        ring
    _ ≤ (ENNReal.ofReal m)⁻¹ * (2 * N) * ∫⁻ p, h p ∂stripMeasure := by
        exact mul_le_mul_right (lintegral_mono_set (prod_mono subset_rfl Ico_subset_Icc_self)) _
    _ = (((ENNReal.ofReal m)⁻¹ * (2 * N)) • stripMeasure) A := by
        rw [lintegral_indicator_one hA, smul_apply, smul_eq_mul]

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
