/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import SymplecticGeometry.Analysis.Complex.TranslateChart
import TauCeti.Analysis.Sobolev.Local.FirstOrder.Submersion

/-!
# Weak derivatives read through the translated real chart of `ℂ`

Tau Ceti's chart `TauCeti.translateChart c : ℂ → ℝ × ℝ`, `w ↦ (w.re + c, w.im)`, is smooth, and
its derivative at every point is the real coordinates `Complex.equivRealProdCLM` of `ℂ`, a linear
isomorphism. So a weak derivative `D` of `u` on an open set of the plane gives the weak derivative
`w ↦ D (translateChart c w) ∘ Complex.equivRealProdCLM` of `u ∘ translateChart c` on `ℂ`.

## Main results

* `TauCeti.HasWeakFDerivOn.comp_translateChart`: that weak derivative.

The proof specializes Tau Ceti's `TauCeti.HasWeakFDerivOn.comp_contDiffOn_of_surjective_fderiv`
to the chart, with `TauCeti.fderiv_translateChart`.
-/

public section

open MeasureTheory Set TopologicalSpace

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Weak derivatives read through the translated chart.** If `u` has the weak derivative `D` on
an open set `Ω` of the plane, then `u ∘ translateChart c` has the weak derivative
`w ↦ D (translateChart c w) ∘ (w ↦ (w.re, w.im))` on every open set `U` of `ℂ` that
`translateChart c` maps into `Ω`. -/
theorem HasWeakFDerivOn.comp_translateChart {Ω : Opens (ℝ × ℝ)} {u : ℝ × ℝ → V}
    {D : ℝ × ℝ → ℝ × ℝ →L[ℝ] V} (h : HasWeakFDerivOn volume Ω u D) (c : ℝ) {U : Opens ℂ}
    (hU : MapsTo (translateChart c) U Ω) :
    HasWeakFDerivOn volume U (u ∘ translateChart c)
      (fun w ↦ (D (translateChart c w)).comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have h' := h.comp_contDiffOn_of_surjective_fderiv (μ₀ := volume) (Ω₀ := U)
    (contDiff_translateChart c).contDiffOn
    (fun w _ ↦ by rw [fderiv_translateChart]; exact Complex.equivRealProdCLM.surjective) hU
  simp only [fderiv_translateChart] at h'
  -- `h'` differs from the goal by the instance `NormedSpace ℝ ℂ` it was elaborated with, and by
  -- the form `fun w ↦ u (translateChart c w)` of the composite; both agree up to unfolding.
  exact h'

end TauCeti

end
