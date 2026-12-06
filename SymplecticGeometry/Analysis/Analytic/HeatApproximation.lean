/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import SymplecticGeometry.Analysis.PDE.HeatKernel.Analytic
import SymplecticGeometry.Analysis.PDE.HeatKernel.DerivativeApproximation
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Analytic approximation in `C^r` on a compact subset of a Euclidean space

A map `f : EuclideanSpace ℝ ι → F` into a finite-dimensional real normed space that is `C^r` on
an open set `U` can be approximated, on any compact `K ⊆ U`, together with all its derivatives of
order at most `r`, by a map that is real analytic on the whole space.

For `r = 1`, the same holds on any finite-dimensional real normed space in place of the Euclidean
space, with closeness of values and first derivatives: a continuous linear equivalence with a
Euclidean space carries the approximation over, changing the norms by a bounded factor.

The proof has three steps.

* A cutoff equal to `1` near `K` turns `f` into a compactly supported `C^r` map `h` on the whole
  space that agrees with `f` near every point of `K`
  (`ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact`), so that `h` and `f` have the same
  derivatives on `K`.
* For a small time `t > 0`, the derivatives of order at most `r` of the heat kernel smoothing
  `heatKernel t ⋆ h` are uniformly close to those of `h`
  (`TauCeti.exists_pos_norm_iteratedFDeriv_heatKernel_convolution_sub_lt`).
* The smoothing `heatKernel t ⋆ h` is real analytic on the whole space
  (`TauCeti.analyticOnNhd_heatKernel_convolution`).

This is the several-variable, higher-order analogue, on a compact set, of Tau Ceti's
`ContDiff.exists_analyticOnNhd_abs_sub_lt` (`TauCeti/Analysis/Analytic/Approximation.lean`),
which proves the one-variable `C¹` case by heat kernel smoothing. It is the local analytic
approximation step in the proof of Theorem 5.53 of Cieliebak–Eliashberg.

## Main declarations

* `ContDiffOn.exists_analyticOnNhd_near`: the approximation for a map that is `C^r` on an open
  set containing `K`.
* `ContDiff.exists_analyticOnNhd_near`: the same for a map that is `C^r` on the whole space.
* `ContDiffOn.exists_analyticOnNhd_fderiv_near`: the `C¹` case on any finite-dimensional real
  normed space, in terms of values and first derivatives.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Theorem 5.53.
-/

public section

open Set Module TauCeti
open scoped Convolution

variable {ι F : Type*} [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {f : EuclideanSpace ℝ ι → F} {r : ℕ} {K U : Set (EuclideanSpace ℝ ι)}
  {ε : ℝ}

/-- **Analytic approximation on a compact set.** If `f : EuclideanSpace ℝ ι → F`, with `F`
finite-dimensional, is `C^r` on an open set `U`, then for every compact `K ⊆ U` and `ε > 0` there
is a map `g`, real analytic on the whole space, whose derivatives of order at most `r` are within
`ε` of those of `f` at every point of `K`. -/
theorem ContDiffOn.exists_analyticOnNhd_near (hf : ContDiffOn ℝ r f U) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ ι → F, AnalyticOnNhd ℝ g univ ∧
      ∀ x ∈ K, ∀ i ≤ r, ‖iteratedFDeriv ℝ i g x - iteratedFDeriv ℝ i f x‖ < ε := by
  obtain ⟨h, hh, hhc, -, -, hhf⟩ :=
    ContDiffOn.exists_contDiff_eventuallyEq_on_isCompact (n := r) hf hK hU hKU
  obtain ⟨t, -, ht⟩ := exists_pos_norm_iteratedFDeriv_heatKernel_convolution_sub_lt hhc hh hε
  refine ⟨heatKernel t ⋆ h, analyticOnNhd_heatKernel_convolution hh.continuous hhc t,
    fun x hx i hi ↦ ?_⟩
  rw [← ((hhf x hx).iteratedFDeriv ℝ i).eq_of_nhds]
  exact ht i hi x

/-- **Analytic approximation on a compact set.** If `f : EuclideanSpace ℝ ι → F`, with `F`
finite-dimensional, is `C^r`, then for every compact `K` and `ε > 0` there is a map `g`, real
analytic on the whole space, whose derivatives of order at most `r` are within `ε` of those of `f`
at every point of `K`. -/
theorem ContDiff.exists_analyticOnNhd_near (hf : ContDiff ℝ r f) (hK : IsCompact K)
    (hε : 0 < ε) :
    ∃ g : EuclideanSpace ℝ ι → F, AnalyticOnNhd ℝ g univ ∧
      ∀ x ∈ K, ∀ i ≤ r, ‖iteratedFDeriv ℝ i g x - iteratedFDeriv ℝ i f x‖ < ε :=
  hf.contDiffOn.exists_analyticOnNhd_near isOpen_univ hK (subset_univ K) hε

/-- **Analytic approximation in `C¹` on a compact subset of a finite-dimensional space.** If
`f : E → F`, with `E` and `F` finite-dimensional real normed spaces, is `C¹` on an open set `U`,
then for every compact `K ⊆ U` and `ε > 0` there is a map `g`, real analytic on the whole space,
whose values and first derivatives are within `ε` of those of `f` at every point of `K`. -/
theorem ContDiffOn.exists_analyticOnNhd_fderiv_near {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f : E → F} {K U : Set E}
    (hf : ContDiffOn ℝ 1 f U) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hε : 0 < ε) :
    ∃ g : E → F, AnalyticOnNhd ℝ g univ ∧
      ∀ x ∈ K, ‖g x - f x‖ < ε ∧ ‖fderiv ℝ g x - fderiv ℝ f x‖ < ε := by
  set q := (toEuclidean : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))).symm
  set c := ‖(q.symm : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))‖ + 1
  have hc : 0 < c := by positivity
  obtain ⟨g₀, hg₀, hg₀f⟩ := ContDiffOn.exists_analyticOnNhd_near (r := 1)
    (hf.comp_continuousLinearMap (q : EuclideanSpace ℝ (Fin (finrank ℝ E)) →L[ℝ] E))
    (hU.preimage q.continuous) (q.toHomeomorph.isCompact_preimage.2 hK)
    (preimage_mono hKU) (div_pos hε hc)
  have hq (x : E) : q (q.symm x) = x := q.apply_symm_apply x
  refine ⟨g₀ ∘ q.symm, fun x _ ↦ (hg₀ _ (mem_univ _)).comp
    ((q.symm : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))).analyticAt x), fun x hx ↦ ?_⟩
  have hxK : q.symm x ∈ q ⁻¹' K := by simpa [hq] using hx
  have h0 := hg₀f _ hxK 0 (Nat.zero_le 1)
  have h1 := hg₀f _ hxK 1 le_rfl
  have hfq : f = (f ∘ q) ∘ q.symm := by ext x; simp [hq]
  have hcle : 1 ≤ c := by simp [c]
  constructor
  · rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map] at h0
    have : ε / c ≤ ε := div_le_self hε.le hcle
    simpa [hq] using h0.trans_le this
  · rw [hfq, q.symm.comp_right_fderiv, q.symm.comp_right_fderiv, ← ContinuousLinearMap.sub_comp]
    have h1' : ‖fderiv ℝ g₀ (q.symm x) - fderiv ℝ (f ∘ q) (q.symm x)‖ < ε / c := by
      have h1d (h : EuclideanSpace ℝ (Fin (finrank ℝ E)) → F) (y) : iteratedFDeriv ℝ 1 h y =
          (continuousMultilinearCurryFin1 ℝ (EuclideanSpace ℝ (Fin (finrank ℝ E))) F).symm
            (fderiv ℝ h y) := by
        ext m
        simp [iteratedFDeriv_one_apply]
      rwa [h1d, h1d, ← map_sub, LinearIsometryEquiv.norm_map] at h1
    calc _ ≤ ‖fderiv ℝ g₀ (q.symm x) - fderiv ℝ (f ∘ q) (q.symm x)‖ *
          ‖(q.symm : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ε / c * (c - 1) := by gcongr; simp [c]
      _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hc]; nlinarith

end
