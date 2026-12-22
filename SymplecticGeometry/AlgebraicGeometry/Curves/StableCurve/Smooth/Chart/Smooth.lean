/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Chart.Homeomorph
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smoothness of the inverse of the cross-ratio chart

Let `C` be a stable tree of spheres with labels in `L`, and `G` the chart of the plumbing of `C`
as a local homeomorphism at `0` (`TreeCurve.plumbChartOpenPartialHomeomorph`). The inverse
`TreeCurve.crossRatioChartInv C hC` of the cross-ratio chart at `C` is the plumbing of `C` at the
parameters `plumbParams (G.symm y)`. This file shows that, near the value of the chart at the
class of `C`, every cross ratio of this inverse, and not only those that the chart reads, is
smooth in `y` where it is finite, as in McDuff–Salamon [McDuffSalamon2012], Appendix D, where the
transition maps of the cross-ratio charts are rational.

The chart of the plumbing is analytic near `0` (`TreeCurve.eventually_contDiffAt_plumbChart`).
Since `G` comes from the inverse function theorem, `G.symm` is analytic wherever the chart of
the plumbing is analytic at its image
(`TreeCurve.contDiffAt_plumbChartOpenPartialHomeomorph_symm`, from Tau Ceti's
`HasStrictFDerivAt.contDiffAt_toOpenPartialHomeomorph_symm`), so `G.symm` is analytic near the
value of the chart at the class of `C`.
Near that value, the cross ratios of the inverse of the chart are the quotients
`TreeCurve.plumbCrossRatios` of polynomials in the parameters
(`TreeCurve.eventually_coe_crossRatioChartInv`), so each of them is, where it is finite, a
quotient of analytic functions of `y` with a nonvanishing denominator.

## Main results

* `TreeCurve.eventually_contDiffAt_plumbChartOpenPartialHomeomorph_symm`:
  the inverse of the chart of the plumbing is analytic near the value of the cross-ratio chart at
  the class of `C`.
* `TreeCurve.eventually_coe_crossRatioChartInv`: near that value,
  the cross ratios of the inverse of the cross-ratio chart are the plumbing cross ratios at the
  parameters `plumbParams (G.symm y)`.
* `TreeCurve.exists_contDiffOn_crossRatio`: a restriction of the
  cross-ratio chart at `C` to an open neighbourhood of the class of `C`, as a local
  homeomorphism, whose inverse has every cross ratio analytic where it is finite.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

namespace SymplecticGeometry

namespace StableCurve

namespace TreeCurve

open Set Filter Topology OnePoint MvPolynomial
open scoped ContDiff

variable {L : Type*} [Fintype L] {C : TreeCurve L} (hC : C.IsStable)

/-- **The inverse of the chart of the plumbing is analytic** near the value of the cross-ratio
chart at the class of `C`. -/
theorem eventually_contDiffAt_plumbChartOpenPartialHomeomorph_symm :
    ∀ᶠ y in 𝓝 (C.crossRatioChart hC (C.toModuli hC)),
      ContDiffAt ℂ ω (C.plumbChartOpenPartialHomeomorph hC).symm y := by
  set G := C.plumbChartOpenPartialHomeomorph hC
  have hT := C.crossRatioChart_toModuli_mem_plumbChartOpenPartialHomeomorph_target hC
  have h0 : Tendsto G.symm (𝓝 (C.crossRatioChart hC (C.toModuli hC))) (𝓝 0) := by
    simpa only [ContinuousAt, G, plumbChartOpenPartialHomeomorph_symm_crossRatioChart_toModuli]
      using G.continuousAt_symm hT
  filter_upwards [h0.eventually (C.eventually_contDiffAt_plumbChart hC ω),
    G.open_target.mem_nhds hT] with y hc hy
  exact C.contDiffAt_plumbChartOpenPartialHomeomorph_symm hC hy hc

/-- **The cross ratios of the inverse of the cross-ratio chart.** Near the value of the chart at
the class of `C`, the cross ratios of `crossRatioChartInv C hC y` are the plumbing cross ratios
`plumbCrossRatios` at the parameters `plumbParams (G.symm y)`, where `G` is the chart of the
plumbing: at each quadruple, the quotient `projDiv` of two polynomials in these parameters. -/
theorem eventually_coe_crossRatioChartInv :
    ∀ᶠ y in 𝓝 (C.crossRatioChart hC (C.toModuli hC)),
      (C.crossRatioChartInv hC y : (Fin 4 ↪ L) → OnePoint ℂ) = C.plumbCrossRatios
        ((C.chartLabels hC).plumbParams ((C.plumbChartOpenPartialHomeomorph hC).symm y)).1
        ((C.chartLabels hC).plumbParams ((C.plumbChartOpenPartialHomeomorph hC).symm y)).2 := by
  set G := C.plumbChartOpenPartialHomeomorph hC
  set P := (C.chartLabels hC).plumbParams
  have hT := C.crossRatioChart_toModuli_mem_plumbChartOpenPartialHomeomorph_target hC
  have h0 : Tendsto (P ∘ G.symm) (𝓝 (C.crossRatioChart hC (C.toModuli hC))) (𝓝 0) := by
    have h := P.continuous.continuousAt.comp (G.continuousAt_symm hT)
    simpa only [ContinuousAt, Function.comp_apply, G,
      plumbChartOpenPartialHomeomorph_symm_crossRatioChart_toModuli, map_zero] using h
  filter_upwards [h0.eventually (C.eventually_coe_plumb hC)] with y hy
  rw [crossRatioChartInv_def]
  exact hy

/-- Near a point where the inverse of the chart of the plumbing is analytic, a polynomial in the
plumbing parameters, evaluated at the parameters `plumbParams (G.symm y)`, is analytic in `y`. -/
private theorem contDiffAt_eval_plumbParams_symm (p : MvPolynomial ((C.Flag × Bool ⊕ L) ⊕ C.Flag) ℂ)
    {y : Fin (Fintype.card L - 3) → ℂ}
    (hy : ContDiffAt ℂ ω (C.plumbChartOpenPartialHomeomorph hC).symm y) :
    ContDiffAt ℂ ω (fun y ↦ eval (Sum.elim
      ((C.chartLabels hC).plumbParams ((C.plumbChartOpenPartialHomeomorph hC).symm y)).1
      ((C.chartLabels hC).plumbParams ((C.plumbChartOpenPartialHomeomorph hC).symm y)).2) p) y :=
  (C.analyticAt_eval_plumbParams hC p _).contDiffAt.comp y hy

/-- At a point `y` near which the inverse of the chart of the plumbing is analytic and the cross
ratios of `crossRatioChartInv C hC` are the plumbing cross ratios, each cross ratio that is finite
at `y` is analytic at `y`, read in `ℂ`. -/
private theorem contDiffAt_affineChart_crossRatioChartInv {y : Fin (Fintype.card L - 3) → ℂ}
    (hG : ContDiffAt ℂ ω (C.plumbChartOpenPartialHomeomorph hC).symm y)
    (hy : ∀ᶠ y' in 𝓝 y, (C.crossRatioChartInv hC y' : (Fin 4 ↪ L) → OnePoint ℂ) =
      C.plumbCrossRatios
        ((C.chartLabels hC).plumbParams ((C.plumbChartOpenPartialHomeomorph hC).symm y')).1
        ((C.chartLabels hC).plumbParams ((C.plumbChartOpenPartialHomeomorph hC).symm y')).2)
    {q : Fin 4 ↪ L}
    (hq : (C.crossRatioChartInv hC y : (Fin 4 ↪ L) → OnePoint ℂ) q ≠ (∞ : OnePoint ℂ)) :
    ContDiffAt ℂ ω
      (fun y ↦ affineChart ((C.crossRatioChartInv hC y : (Fin 4 ↪ L) → OnePoint ℂ) q)) y := by
  set G := C.plumbChartOpenPartialHomeomorph hC
  set P := (C.chartLabels hC).plumbParams
  set N := fun y ↦ eval (Sum.elim (P (G.symm y)).1 (P (G.symm y)).2) (C.plumbNum q)
  set D := fun y ↦ eval (Sum.elim (P (G.symm y)).1 (P (G.symm y)).2) (C.plumbDen q)
  have hN : ContDiffAt ℂ ω N y := C.contDiffAt_eval_plumbParams_symm hC _ hG
  have hD : ContDiffAt ℂ ω D y := C.contDiffAt_eval_plumbParams_symm hC _ hG
  -- The denominator does not vanish at `y`, since the cross ratio is finite there.
  have hD0 : D y ≠ 0 := fun h ↦ hq <| by
    rw [congrFun hy.self_of_nhds q, plumbCrossRatios_def]
    simp only [D] at h
    rw [h, coe_projDiv_coe_zero]
  refine (hN.div hD hD0).congr_of_eventuallyEq ?_
  filter_upwards [hy, hD.continuousAt.eventually_ne hD0] with y' hy' hD'
  rw [congrFun hy' q, plumbCrossRatios_def, coe_projDiv_coe _ hD', affineChart_coe, Pi.div_apply]

variable (C) in
/-- **The cross-ratio chart has a smooth inverse in every cross ratio.** The cross-ratio chart
`C.crossRatioChart hC` at a stable tree `C` restricts to a local homeomorphism `e` whose source is
an open neighbourhood of the class `C.toModuli hC`, inside the set where the cross ratios that
the chart reads are finite, and whose inverse is `crossRatioChartInv C hC`, such that for every
quadruple `q` of labels the cross ratio at `q` of the inverse, read in `ℂ` by the affine chart, is
analytic on the set of points of the target of `e` where it is finite. -/
theorem exists_contDiffOn_crossRatio :
    ∃ e : OpenPartialHomeomorph (Moduli L) (Fin (Fintype.card L - 3) → ℂ),
      C.toModuli hC ∈ e.source ∧ e.source ⊆ C.crossRatioChartSource hC ∧
        ⇑e = C.crossRatioChart hC ∧ ⇑e.symm = C.crossRatioChartInv hC ∧
        ∀ q : Fin 4 ↪ L, ContDiffOn ℂ ω
          (fun y ↦ affineChart ((e.symm y : (Fin 4 ↪ L) → OnePoint ℂ) q))
          (e.target ∩ {y | (e.symm y : (Fin 4 ↪ L) → OnePoint ℂ) q ≠ (∞ : OnePoint ℂ)}) := by
  set e₀ := C.crossRatioChartOpenPartialHomeomorph hC
  -- An open neighbourhood of the value of the chart at the class of `C` on which the inverse of
  -- the chart of the plumbing is analytic and the cross ratios of the inverse of the chart are
  -- the plumbing cross ratios near each point.
  obtain ⟨T, hT, hTo, hT₀⟩ := eventually_nhds_iff.1
    ((C.eventually_contDiffAt_plumbChartOpenPartialHomeomorph_symm hC).and
      (C.eventually_coe_crossRatioChartInv hC).eventually_nhds)
  have hs := e₀.isOpen_inter_preimage hTo
  have h₀ : C.toModuli hC ∈ e₀.source :=
    C.toModuli_mem_crossRatioChartOpenPartialHomeomorph_source hC
  refine ⟨e₀.restrOpen _ hs, ⟨h₀, h₀, ?_⟩, ?_, ?_, ?_, fun q ↦ ?_⟩
  · rw [mem_preimage, coe_crossRatioChartOpenPartialHomeomorph]
    exact hT₀
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_left.trans (C.crossRatioChartOpenPartialHomeomorph_source_subset hC)
  · rw [OpenPartialHomeomorph.coe_restrOpen, coe_crossRatioChartOpenPartialHomeomorph]
  · rw [OpenPartialHomeomorph.coe_restrOpen_symm, coe_crossRatioChartOpenPartialHomeomorph_symm]
  rintro y ⟨hy, hq⟩
  -- The target of the restriction lies in `T`.
  have hyT : y ∈ T := by
    have h := ((e₀.restrOpen _ hs).map_target hy).2.2
    have hr := (e₀.restrOpen _ hs).right_inv hy
    rw [OpenPartialHomeomorph.coe_restrOpen] at hr
    rwa [mem_preimage, hr] at h
  rw [mem_ofPred_eq, OpenPartialHomeomorph.coe_restrOpen_symm,
    coe_crossRatioChartOpenPartialHomeomorph_symm] at hq
  simp only [OpenPartialHomeomorph.coe_restrOpen_symm, e₀,
    coe_crossRatioChartOpenPartialHomeomorph_symm]
  exact (C.contDiffAt_affineChart_crossRatioChartInv hC (hT y hyT).1 (hT y hyT).2
    hq).contDiffWithinAt

end TreeCurve

end StableCurve

end SymplecticGeometry

end
