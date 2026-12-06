/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSection.Basic
import SymplecticGeometry.MeasureTheory.Function.LpSection.AeMem

/-!
# Fatou's lemma for `Lᵖ` sections

Let `E → B` be a vector bundle with continuously varying fibre norms. This file transfers Fatou's
lemma to limits in Tau Ceti's spaces `TauCeti.LpSection 𝕜 F E p μ` of `Lᵖ` sections.

`TauCeti.LpSection.lintegral_enorm_pow_mul_le_liminf_of_tendsto`: weighted integrals
`∫⁻ ‖f x‖ₑ ^ q * w x ∂μ` are lower semicontinuous along limits in `Lᵖ`, for any weight `w`, even
one for which these integrals are not continuous in the `Lᵖ` norm. This is Fatou's lemma
(`MeasureTheory.lintegral_liminf_le'`) along a sequence of indices that realizes the lower limit,
refined to a subsequence along which the sections converge almost everywhere
(`TauCeti.LpSection.exists_seq_strictMono_ae_tendsto`).
-/

public section

open Bundle MeasureTheory Filter
open scoped Topology ENNReal

namespace TauCeti.LpSection

variable {𝕜 B F : Type*} [RCLike 𝕜] [TopologicalSpace B] [MeasurableSpace B]
  [OpensMeasurableSpace B] [SecondCountableTopology B] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)] {p : ℝ≥0∞}
  {μ : Measure B} [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace 𝕜 (E x)] [FiberBundle F E]
  [VectorBundle 𝕜 F E] [ContinuousFiberNorm F E] [Fact (1 ≤ p)]

/-- **Fatou's lemma along a limit in `Lᵖ`.** If `f n → g` in `Lᵖ` and `w` is an almost everywhere
measurable weight, then `∫⁻ ‖g x‖ₑ ^ q * w x ∂μ` is at most the lower limit of the integrals
`∫⁻ ‖f n x‖ₑ ^ q * w x ∂μ`. -/
theorem lintegral_enorm_pow_mul_le_liminf_of_tendsto {f : ℕ → LpSection 𝕜 F E p μ}
    {g : LpSection 𝕜 F E p μ} (hf : Tendsto f atTop (𝓝 g)) (q : ℕ) {w : B → ℝ≥0∞}
    (hw : AEMeasurable w μ) :
    ∫⁻ x, ‖g x‖ₑ ^ q * w x ∂μ ≤ liminf (fun n ↦ ∫⁻ x, ‖f n x‖ₑ ^ q * w x ∂μ) atTop := by
  -- A sequence of indices along which the integrals tend to their lower limit, and then a
  -- subsequence of it along which the sections converge almost everywhere.
  obtain ⟨ms, hms, hms'⟩ := exists_seq_tendsto_liminf (f := atTop)
    (u := fun n ↦ ∫⁻ x, ‖f n x‖ₑ ^ q * w x ∂μ)
  obtain ⟨ns, hns, hae⟩ := exists_seq_strictMono_ae_tendsto (hf.comp hms')
  have hm (n : ℕ) : AEMeasurable (fun x ↦ ‖f n x‖ₑ ^ q * w x) μ := by
    simp_rw [← ofReal_norm]
    exact ((f n).aestronglyMeasurable_norm.aemeasurable.ennreal_ofReal.pow_const q).mul hw
  calc ∫⁻ x, ‖g x‖ₑ ^ q * w x ∂μ
      ≤ ∫⁻ x, liminf (fun i ↦ ‖f (ms (ns i)) x‖ₑ ^ q * w x) atTop ∂μ := by
        refine lintegral_mono_ae (hae.mono fun x hx ↦ ?_)
        by_cases h0 : ‖g x‖ₑ ^ q = 0
        · rw [h0, zero_mul]
          exact zero_le
        · exact (ENNReal.Tendsto.mul_const (((ENNReal.continuous_pow q).tendsto _).comp
            hx.eNorm) (Or.inl h0)).liminf_eq.ge
    _ ≤ liminf (fun i ↦ ∫⁻ x, ‖f (ms (ns i)) x‖ₑ ^ q * w x ∂μ) atTop :=
        lintegral_liminf_le' fun i ↦ hm (ms (ns i))
    _ = _ := (hms.comp hns.tendsto_atTop).liminf_eq

end TauCeti.LpSection

end
