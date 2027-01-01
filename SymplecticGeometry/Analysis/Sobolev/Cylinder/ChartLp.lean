/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Analysis.Sobolev.Strip.Jet
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Order.Compact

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
the change of variables along `φ` (`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`)
costs at most the inverse of the minimum of `|det Dφ|` on `K`, and on each strip
`ℝ × [k, k + 1)` the periodic extension is a translate of `f`. The map is read on `ℂ` through
`measurableEquivRealProd` as in `Complex.lintegral_image_neckExp`.

## Main results

* `MeasureTheory.setLIntegral_comp_le_inv_mul_setLIntegral_image`: for an injective map with a
  Jacobian determinant at least `m > 0` on a measurable set `s`, the integral over `s` of
  `g ∘ f` is at most `m⁻¹` times the integral of `g` over `f '' s`.
* `SymplecticGeometry.setLIntegral_comp_fract_le_mul_lintegral_stripMeasure`: the integral over
  `K` of `h` read through `φ` and periodically extended is at most a constant, independent of
  `h`, times the integral of `h` for the strip measure.
* `SymplecticGeometry.map_restrict_le_smul_stripMeasure`: the same as a bound of the
  pushforward of Lebesgue measure on `K` by a multiple of the strip measure.
* `SymplecticGeometry.aestronglyMeasurable_comp_fract`: the reading of an almost everywhere
  strongly measurable function on the strip is almost everywhere strongly measurable on `K`.
* `SymplecticGeometry.eLpNorm_comp_fract_le`: the `Lʳ` norm of the reading on `K` is at most a
  constant, independent of `f`, times the `Lʳ` norm of `f` for the strip measure.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.4 and §C.6.
-/

public section

open MeasureTheory Set Complex
open scoped ENNReal

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **A lower bound on the Jacobian bounds a change of variables.** If `f` is injective on a
measurable set `s`, with derivative `f' x` within `s` at each point of `s` and
`m ≤ |det (f' x)|` there for some `m > 0`, then the integral over `s` of `g ∘ f` is at most
`m⁻¹` times the integral of `g` over `f '' s`, for every `g`. -/
theorem setLIntegral_comp_le_inv_mul_setLIntegral_image {s : Set E} {f : E → E}
    {f' : E → E →L[ℝ] E} (hs : MeasurableSet s) (hf' : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hf : InjOn f s) {m : ℝ} (hm : 0 < m) (hdet : ∀ x ∈ s, m ≤ |(f' x).det|) (g : E → ℝ≥0∞) :
    ∫⁻ x in s, g (f x) ∂μ ≤ (ENNReal.ofReal m)⁻¹ * ∫⁻ x in f '' s, g x ∂μ := by
  have hm₀ : ENNReal.ofReal m ≠ 0 := by simpa using hm
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hf' hf]
  calc ∫⁻ x in s, g (f x) ∂μ
      = (ENNReal.ofReal m)⁻¹ * (ENNReal.ofReal m * ∫⁻ x in s, g (f x) ∂μ) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hm₀ ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right (setLIntegral_mono' hs fun x hx ↦
          mul_le_mul_left (ENNReal.ofReal_le_ofReal (hdet x hx)) _) _

end MeasureTheory

namespace SymplecticGeometry

open TauCeti.StripSobolev

/-- On the strip `ℝ × [k, k + 1)`, the periodic extension of `h` in the second coordinate is the
translate of `h` by `(0, -k)`, so its integral there is that of `h` on `ℝ × [0, 1)`. -/
theorem setLIntegral_prod_Ico_comp_fract (h : ℝ × ℝ → ℝ≥0∞) (k : ℤ) :
    ∫⁻ p in (univ : Set ℝ) ×ˢ Ico (k : ℝ) (k + 1), h (p.1, Int.fract p.2) =
      ∫⁻ p in (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1, h p := by
  have hpre : (· - ((0 : ℝ), (k : ℝ))) ⁻¹' ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1) =
      (univ : Set ℝ) ×ˢ Ico (k : ℝ) (k + 1) := by
    ext p
    simp only [mem_preimage, mem_prod, mem_univ, true_and, mem_Ico, Prod.snd_sub]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hmp : MeasurePreserving (· - ((0 : ℝ), (k : ℝ))) (volume : Measure (ℝ × ℝ)) volume :=
    measurePreserving_sub_right _ _
  have hemb : MeasurableEmbedding (· - ((0 : ℝ), (k : ℝ))) :=
    (MeasurableEquiv.subRight ((0 : ℝ), (k : ℝ))).measurableEmbedding
  rw [← hmp.setLIntegral_comp_preimage_emb hemb h, hpre]
  refine setLIntegral_congr_fun (MeasurableSet.univ.prod measurableSet_Ico) fun p hp ↦ ?_
  have hfract : Int.fract p.2 = p.2 - k :=
    Int.fract_eq_iff.2 ⟨by linarith [hp.2.1], by linarith [hp.2.2], k, by ring⟩
  rw [hfract, Prod.sub_def, sub_zero]

variable {K : Set ℂ} {φ : ℂ → ℝ × ℝ} {φ' : ℂ → ℂ →L[ℝ] ℝ × ℝ}

/-- **The integral over a compact set of a function on the cylinder read through a chart.**
Let `φ : ℂ → ℝ × ℝ` be injective on a compact set `K`, with derivative `φ' w` within `K` at each
point of `K`, continuous and invertible on `K`. Then there is a finite constant `C` such that for
every `h : ℝ × ℝ → ℝ≥0∞`, the integral over `K` of `w ↦ h ((φ w).1, Int.fract (φ w).2)` is at
most `C` times the integral of `h` for the strip measure. -/
theorem setLIntegral_comp_fract_le_mul_lintegral_stripMeasure (hK : IsCompact K)
    (hφ : ∀ w ∈ K, HasFDerivWithinAt φ (φ' w) K w) (hφ' : ContinuousOn φ' K)
    (hinj : InjOn φ K) (hinv : ∀ w ∈ K, (φ' w).IsInvertible) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ h : ℝ × ℝ → ℝ≥0∞,
      ∫⁻ w in K, h ((φ w).1, Int.fract (φ w).2) ≤ C * ∫⁻ p, h p ∂stripMeasure := by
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
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top N)), fun h ↦ ?_⟩
  set g : ℝ × ℝ → ℝ≥0∞ := fun p ↦ h (p.1, Int.fract p.2)
  have hψK : ∫⁻ z in ψ '' K, g (e z) = ∫⁻ p in φ '' K, g p := by
    have hpre : e ⁻¹' (φ '' K) = ψ '' K := by
      rw [← e.image_symm, image_image]
      exact image_congr fun w _ ↦ e.injective (by
        rw [e.apply_symm_apply, he, ContinuousLinearEquiv.apply_symm_apply])
    rw [← hpre, volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      e.measurableEmbedding]
  calc ∫⁻ w in K, h ((φ w).1, Int.fract (φ w).2)
      = ∫⁻ w in K, g (e (ψ w)) := by
        refine lintegral_congr fun w ↦ ?_
        simp only [g, he, ψ, ContinuousLinearEquiv.apply_symm_apply]
    _ ≤ (ENNReal.ofReal m)⁻¹ * ∫⁻ z in ψ '' K, g (e z) :=
        setLIntegral_comp_le_inv_mul_setLIntegral_image volume hK.measurableSet hψ hψinj hm hmK
          fun z ↦ g (e z)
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
        simp only [S, g, setLIntegral_prod_Ico_comp_fract, Finset.sum_const, hcard,
          nsmul_eq_mul, mul_assoc]
        push_cast
        ring
    _ ≤ (ENNReal.ofReal m)⁻¹ * (2 * N) * ∫⁻ p, h p ∂stripMeasure := by
        exact mul_le_mul_right (lintegral_mono_set (prod_mono subset_rfl Ico_subset_Icc_self)) _

/-- The reading of the periodic extension through a map continuous on a measurable set `K` is
almost everywhere measurable on `K`. -/
theorem aemeasurable_comp_fract (hK : MeasurableSet K) (hφ : ContinuousOn φ K) :
    AEMeasurable (fun w ↦ ((φ w).1, Int.fract (φ w).2)) (volume.restrict K) :=
  (measurable_fst.prodMk (measurable_fract.comp measurable_snd)).comp_aemeasurable
    (hφ.aemeasurable hK)

/-- **The pushforward of Lebesgue measure on a compact set by a chart of the cylinder.** Under
the hypotheses of `setLIntegral_comp_fract_le_mul_lintegral_stripMeasure`, the pushforward of
Lebesgue measure on `K` by `w ↦ ((φ w).1, Int.fract (φ w).2)` is at most a finite multiple of the
strip measure. -/
theorem map_restrict_le_smul_stripMeasure (hK : IsCompact K)
    (hφ : ∀ w ∈ K, HasFDerivWithinAt φ (φ' w) K w) (hφ' : ContinuousOn φ' K)
    (hinj : InjOn φ K) (hinv : ∀ w ∈ K, (φ' w).IsInvertible) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧
      (volume.restrict K).map (fun w ↦ ((φ w).1, Int.fract (φ w).2)) ≤ C • stripMeasure := by
  obtain ⟨C, hC, hle⟩ := setLIntegral_comp_fract_le_mul_lintegral_stripMeasure hK hφ hφ' hinj hinv
  have hF := aemeasurable_comp_fract hK.measurableSet fun w hw ↦ (hφ w hw).continuousWithinAt
  refine ⟨C, hC, Measure.le_intro fun A hA _ ↦ ?_⟩
  calc (volume.restrict K).map _ A
      = ∫⁻ p, A.indicator 1 p ∂(volume.restrict K).map _ := (lintegral_indicator_one hA).symm
    _ = ∫⁻ w in K, A.indicator 1 ((φ w).1, Int.fract (φ w).2) :=
        lintegral_map' (aemeasurable_one.indicator hA) hF
    _ ≤ C * ∫⁻ p, A.indicator 1 p ∂stripMeasure := hle _
    _ = (C • stripMeasure) A := by rw [lintegral_indicator_one hA, smul_apply, smul_eq_mul]

variable {F : Type*} [NormedAddCommGroup F]

/-- **Measurability of a function on the cylinder read through a chart.** Under the hypotheses
of `setLIntegral_comp_fract_le_mul_lintegral_stripMeasure`, if `f` is almost everywhere strongly
measurable for the strip measure, then `w ↦ f ((φ w).1, Int.fract (φ w).2)` is almost everywhere
strongly measurable on `K`. -/
theorem aestronglyMeasurable_comp_fract (hK : IsCompact K)
    (hφ : ∀ w ∈ K, HasFDerivWithinAt φ (φ' w) K w) (hφ' : ContinuousOn φ' K)
    (hinj : InjOn φ K) (hinv : ∀ w ∈ K, (φ' w).IsInvertible) {f : ℝ × ℝ → F}
    (hf : AEStronglyMeasurable f stripMeasure) :
    AEStronglyMeasurable (fun w ↦ f ((φ w).1, Int.fract (φ w).2)) (volume.restrict K) := by
  obtain ⟨C, -, hle⟩ := map_restrict_le_smul_stripMeasure hK hφ hφ' hinj hinv
  have hF := aemeasurable_comp_fract hK.measurableSet fun w hw ↦ (hφ w hw).continuousWithinAt
  exact (hf.mono_ac ((Measure.absolutelyContinuous_of_le hle).trans
    (Measure.AbsolutelyContinuous.rfl.smul_left C))).comp_aemeasurable hF

/-- **The `Lʳ` norm on a compact set of a function on the cylinder read through a chart.** Under
the hypotheses of `setLIntegral_comp_fract_le_mul_lintegral_stripMeasure`, for `r ≠ ∞` there is
a constant `C`, depending on `φ`, `K` and `r` but not on `f`, such that the `Lʳ` norm on `K` of
`w ↦ f ((φ w).1, Int.fract (φ w).2)` is at most `C` times the `Lʳ` norm of `f` for the strip
measure, for every `f` that is almost everywhere strongly measurable for the strip measure. -/
theorem eLpNorm_comp_fract_le (hK : IsCompact K)
    (hφ : ∀ w ∈ K, HasFDerivWithinAt φ (φ' w) K w) (hφ' : ContinuousOn φ' K)
    (hinj : InjOn φ K) (hinv : ∀ w ∈ K, (φ' w).IsInvertible) {r : ℝ≥0∞} (hr : r ≠ ∞) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : ℝ × ℝ → F, AEStronglyMeasurable f stripMeasure →
      eLpNorm (fun w ↦ f ((φ w).1, Int.fract (φ w).2)) r (volume.restrict K) ≤
        C * eLpNorm f r stripMeasure := by
  obtain ⟨C, hC, hle⟩ := map_restrict_le_smul_stripMeasure hK hφ hφ' hinj hinv
  have hF := aemeasurable_comp_fract hK.measurableSet fun w hw ↦ (hφ w hw).continuousWithinAt
  refine ⟨C ^ (1 / r).toReal, ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC,
    fun f hf ↦ ?_⟩
  have hfm : AEStronglyMeasurable f ((volume.restrict K).map _) :=
    hf.mono_ac ((Measure.absolutelyContinuous_of_le hle).trans
      (Measure.AbsolutelyContinuous.rfl.smul_left C))
  rw [← Function.comp_def f, ← eLpNorm_map_measure hfm hF, ← smul_eq_mul,
    ← eLpNorm_smul_measure_of_ne_top hr f C hf]
  exact eLpNorm_mono_measure f hle

end SymplecticGeometry

end
