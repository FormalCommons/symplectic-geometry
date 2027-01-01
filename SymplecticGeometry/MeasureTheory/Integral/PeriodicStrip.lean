/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Integrals of a function extended periodically in the second coordinate of the plane

For `h : ℝ × ℝ → ℝ≥0∞`, the function `p ↦ h (p.1, Int.fract p.2)` is the extension of the
restriction of `h` to `ℝ × [0, 1)` with period one in the second coordinate. On each strip
`ℝ × [k, k + 1)` with `k : ℤ` this extension is a translate of `h`, so its integral there for
Lebesgue measure equals the integral of `h` over `ℝ × [0, 1)`.

## Main results

* `MeasureTheory.setLIntegral_prod_Ico_comp_fract`: the integral over `ℝ × [k, k + 1)` of
  `p ↦ h (p.1, Int.fract p.2)` is the integral of `h` over `ℝ × [0, 1)`.
-/

public section

open Set
open scoped ENNReal

namespace MeasureTheory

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

end MeasureTheory

end
