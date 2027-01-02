/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.MeasureTheory.Integral.Lebesgue.ReProdIm

/-!
# Local `Lᵖ` membership read through the translated real chart of `ℂ`

Tau Ceti's chart `TauCeti.translateChart c : ℂ → ℝ × ℝ`, `w ↦ (w.re + c, w.im)`, is a
measure-preserving homeomorphism. So a map that is locally `Lᵖ` on a set of the plane stays
locally `Lᵖ` when it is read on `ℂ` through the chart, and so does a field of linear maps on
`ℝ × ℝ` composed with the real coordinates `Complex.equivRealProdCLM` of `ℂ`.

## Main results

* `TauCeti.MemLpLoc.comp_translateChart`: local `Lᵖ` membership pulled back to `ℂ` through
  `translateChart c`.
* `TauCeti.MemLpLoc.comp_translateChart_comp_equivRealProdCLM`: the same for a field `D` of linear
  maps on the plane, read as `w ↦ D (translateChart c w) ∘ Complex.equivRealProdCLM`.

The proof applies Tau Ceti's `Homeomorph.memLpLoc_comp_iff` to the chart, with
`TauCeti.measurePreserving_translateChart`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

variable {p : ℝ≥0∞}

/-- **Local `Lᵖ` membership read through the translated chart.** If `f` is locally `Lᵖ` on a set
`Ω` of the plane, then `f ∘ translateChart c` is locally `Lᵖ` on every set `U` of `ℂ` that
`translateChart c` maps into `Ω`. -/
theorem MemLpLoc.comp_translateChart {F : Type*} [NormedAddCommGroup F] {Ω : Set (ℝ × ℝ)}
    {f : ℝ × ℝ → F} (hf : MemLpLoc p Ω f) (c : ℝ) {U : Set ℂ}
    (hU : MapsTo (translateChart c) U Ω) :
    MemLpLoc p U (f ∘ translateChart c) := by
  have h := (translateChart c).memLpLoc_comp_iff (p := p) (U := Ω) (f := f)
    (μ := (volume : Measure ℂ))
  rw [(measurePreserving_translateChart c).map_eq] at h
  exact (h.2 hf).mono_set hU.subset_preimage

/-- **Local `Lᵖ` membership of a field of linear maps read through the translated chart.** If the
field `D` of linear maps on the plane is locally `Lᵖ` on a set `Ω` of the plane, then
`w ↦ D (translateChart c w) ∘ (w ↦ (w.re, w.im))` is locally `Lᵖ` on every set `U` of `ℂ` that
`translateChart c` maps into `Ω`. -/
theorem MemLpLoc.comp_translateChart_comp_equivRealProdCLM {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {Ω : Set (ℝ × ℝ)} {D : ℝ × ℝ → ℝ × ℝ →L[ℝ] V} (hD : MemLpLoc p Ω D) (c : ℝ)
    {U : Set ℂ} (hU : MapsTo (translateChart c) U Ω) :
    MemLpLoc p U
      (fun w ↦ (D (translateChart c w)).comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) :=
  (hD.comp_translateChart c hU).clm_comp
    ((ContinuousLinearMap.compL ℝ ℂ (ℝ × ℝ) V).flip Complex.equivRealProdCLM)

end TauCeti

end
