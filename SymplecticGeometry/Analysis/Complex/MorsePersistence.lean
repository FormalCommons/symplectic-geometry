/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Calculus.Morse.Basic
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import Mathlib.Topology.MetricSpace.Thickening
import SymplecticGeometry.Analysis.Complex.CauchyEstimate
import TauCeti.Analysis.Calculus.Morse.Persistence
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Persistence of nondegenerate critical points of the real part of a holomorphic function

Let `F` be holomorphic on an open set `W` of a finite-dimensional complex normed space, and `K ⊆ W`
compact, such that every critical point of `Re ∘ F` in `K` is nondegenerate. Then every `G`
holomorphic on `W` that is uniformly close to `F` on a fixed compact neighbourhood `L ⊆ W` of `K`
again has only nondegenerate critical points of `Re ∘ G` in `K`
(`TauCeti.HasNondegenerateCriticalPointsOn.exists_isCompact_forall_re`).

Only a `C⁰` bound is asked of `G - F`. Cauchy's estimate
(`IsCompact.exists_norm_fderiv_le_mul`), applied to `G - F` and then to the difference of the
derivatives on a smaller neighbourhood, turns it into bounds on the first and second complex
derivatives of `G - F` on `K`. These bound the first and second real derivatives of
`Re ∘ G - Re ∘ F` (`DifferentiableAt.norm_fderiv_re_sub_fderiv_re_le`,
`ContDiffAt.norm_fderiv_fderiv_re_sub_fderiv_fderiv_re_le`), and Tau Ceti's persistence theorem
under `C²`-small changes,
`TauCeti.HasNondegenerateCriticalPointsOn.exists_pos_forall_hasNondegenerateCriticalPointsOn`,
concludes.

## References

* [J. Milnor, *Morse Theory*][Milnor1963], Princeton University Press, 1963.
-/

public section

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {G F : E → ℂ} {x : E}

/-- The real derivatives of the real parts of two complex differentiable functions differ by at
most the difference of their complex derivatives. -/
theorem DifferentiableAt.norm_fderiv_re_sub_fderiv_re_le (hG : DifferentiableAt ℂ G x)
    (hF : DifferentiableAt ℂ F x) :
    ‖fderiv ℝ (fun z ↦ (G z).re) x - fderiv ℝ (fun z ↦ (F z).re) x‖ ≤
      ‖fderiv ℂ G x - fderiv ℂ F x‖ := by
  have hre {H : E → ℂ} (hH : DifferentiableAt ℂ H x) :
      fderiv ℝ (fun z ↦ (H z).re) x = Complex.reCLM.comp ((fderiv ℂ H x).restrictScalars ℝ) :=
    (Complex.reCLM.hasFDerivAt.comp x (hH.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [hre hG, hre hF]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  simpa using (Complex.abs_re_le_norm _).trans ((fderiv ℂ G x - fderiv ℂ F x).le_opNorm v)

/-- The real second derivatives of the real parts of two complex `C²` functions differ by at most
the difference of their complex second derivatives. -/
theorem ContDiffAt.norm_fderiv_fderiv_re_sub_fderiv_fderiv_re_le (hG : ContDiffAt ℂ 2 G x)
    (hF : ContDiffAt ℂ 2 F x) :
    ‖fderiv ℝ (fderiv ℝ fun z ↦ (G z).re) x - fderiv ℝ (fderiv ℝ fun z ↦ (F z).re) x‖ ≤
      ‖fderiv ℂ (fderiv ℂ G) x - fderiv ℂ (fderiv ℂ F) x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w ↦ ?_
  have h : (fderiv ℝ (fderiv ℝ fun z ↦ (G z).re) x - fderiv ℝ (fderiv ℝ fun z ↦ (F z).re) x) v w =
      ((fderiv ℂ (fderiv ℂ G) x - fderiv ℂ (fderiv ℂ F) x) v w).re := by
    simp [TauCeti.fderiv_fderiv_re_apply hG, TauCeti.fderiv_fderiv_re_apply hF]
  rw [h, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans
    ((fderiv ℂ (fderiv ℂ G) x - fderiv ℂ (fderiv ℂ F) x).le_opNorm₂ v w)

namespace TauCeti.HasNondegenerateCriticalPointsOn

/-- **Nondegenerate critical points of the real part persist under `C⁰`-small holomorphic
changes.** Let `F` be holomorphic on an open set `W` of a finite-dimensional complex normed space,
and `K ⊆ W` compact, such that every critical point of `z ↦ Re (F z)` in `K` is nondegenerate.
Then there are a compact `L ⊆ W` and `δ > 0` such that for every `G` holomorphic on `W` with
`‖G z - F z‖ < δ` on `L`, every critical point of `z ↦ Re (G z)` in `K` is nondegenerate. -/
theorem exists_isCompact_forall_re [FiniteDimensional ℂ E] {K W : Set E} (hK : IsCompact K)
    (hW : IsOpen W) (hKW : K ⊆ W) (hF : DifferentiableOn ℂ F W)
    (hM : HasNondegenerateCriticalPointsOn (fun z ↦ (F z).re) K) :
    ∃ L, IsCompact L ∧ L ⊆ W ∧ ∃ δ > 0, ∀ G : E → ℂ, DifferentiableOn ℂ G W →
      (∀ z ∈ L, ‖G z - F z‖ < δ) → HasNondegenerateCriticalPointsOn (fun z ↦ (G z).re) K := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨r, hr, hrW⟩ := hK.exists_cthickening_subset_open hW hKW
  have hr2 : 0 < r / 2 := half_pos hr
  -- `K ⊆ thickening (r / 2) K ⊆ cthickening (r / 2) K ⊆ thickening r K ⊆ cthickening r K ⊆ W`.
  have hK₁U : cthickening (r / 2) K ⊆ thickening r K :=
    cthickening_subset_thickening' hr (half_lt_self hr) K
  have hUW : thickening r K ⊆ W := thickening_subset_cthickening r K |>.trans hrW
  obtain ⟨C₁, hC₁, h₁⟩ :=
    (hK.cthickening (r := r / 2)).exists_norm_fderiv_le_mul (F := ℂ) isOpen_thickening hK₁U
  obtain ⟨C₂, hC₂, h₂⟩ := hK.exists_norm_fderiv_le_mul (F := E →L[ℂ] ℂ)
    (isOpen_thickening (δ := r / 2)) (self_subset_thickening hr2 K)
  -- Tau Ceti's tolerance for `C²`-small changes of `Re ∘ F` on `K`.
  have hFc' : ContDiffOn ℂ 2 F W := hF.contDiffOn_of_finiteDimensional hW
  have hFc : ContDiffOn ℝ 2 (fun z ↦ (F z).re) W :=
    Complex.reCLM.contDiff.comp_contDiffOn (hFc'.restrict_scalars ℝ)
  obtain ⟨δ₀, hδ₀, hpert⟩ := hM.exists_pos_forall_hasNondegenerateCriticalPointsOn hK
    ((hFc.continuousOn_fderiv_of_isOpen hW one_le_two).mono hKW)
    (((hFc.fderiv_of_isOpen hW (by norm_num)).continuousOn_fderiv_of_isOpen hW le_rfl).mono hKW)
  set ε := δ₀ / (C₁ + C₂ * C₁ + 1)
  have hε : 0 < ε := div_pos hδ₀ (by positivity)
  have hC₁ε : C₁ * ε ≤ δ₀ := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hC₂ hC₁]
  have hC₂ε : C₂ * (C₁ * ε) ≤ δ₀ := by
    rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨cthickening r K, hK.cthickening, hrW, ε, hε, fun G hG hGF ↦ ?_⟩
  have hGF' : DifferentiableOn ℂ (G - F) W := hG.sub hF
  -- The first Cauchy estimate bounds `G' - F'` by `C₁ * ε` on `cthickening (r / 2) K`.
  have hD₁ : ∀ y ∈ cthickening (r / 2) K, ‖fderiv ℂ G y - fderiv ℂ F y‖ ≤ C₁ * ε := by
    intro y hy
    have hyW : W ∈ nhds y := hW.mem_nhds (hUW (hK₁U hy))
    rw [← fderiv_sub ((hG.differentiableAt hyW)) (hF.differentiableAt hyW)]
    exact h₁ (G - F) ε (hGF'.mono hUW)
      (fun z hz ↦ (hGF z (thickening_subset_cthickening r K hz)).le) y hy
  -- The second Cauchy estimate bounds `G'' - F''` by `C₂ * (C₁ * ε)` on `K`.
  have hGc : ContDiffOn ℂ 2 G W := hG.contDiffOn_of_finiteDimensional hW
  have hGd : DifferentiableOn ℂ (fderiv ℂ G) W :=
    (hGc.fderiv_of_isOpen (m := 1) hW one_add_one_eq_two.le).differentiableOn one_ne_zero
  have hFd : DifferentiableOn ℂ (fderiv ℂ F) W :=
    (hFc'.fderiv_of_isOpen (m := 1) hW one_add_one_eq_two.le).differentiableOn one_ne_zero
  have hD₂ : ∀ y ∈ K, ‖fderiv ℂ (fderiv ℂ G) y - fderiv ℂ (fderiv ℂ F) y‖ ≤ C₂ * (C₁ * ε) := by
    intro y hy
    have hyW : W ∈ nhds y := hW.mem_nhds (hKW hy)
    rw [← fderiv_sub (hGd.differentiableAt hyW) (hFd.differentiableAt hyW)]
    exact h₂ _ (C₁ * ε) ((hGd.sub hFd).mono (hUW.trans' (thickening_mono (half_le_self hr.le) K)))
      (fun z hz ↦ hD₁ z (thickening_subset_cthickening _ K hz)) y hy
  refine hpert (fun z ↦ (G z).re) (fun y hy ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
  · exact Complex.reCLM.contDiff.contDiffAt.comp y
      ((hGc.contDiffAt (hW.mem_nhds (hKW hy))).restrict_scalars ℝ)
  · have hyW : W ∈ nhds y := hW.mem_nhds (hKW hy)
    exact ((hG.differentiableAt hyW).norm_fderiv_re_sub_fderiv_re_le
      (hF.differentiableAt hyW)).trans
        ((hD₁ y (self_subset_cthickening K hy)).trans hC₁ε)
  · have hyW : W ∈ nhds y := hW.mem_nhds (hKW hy)
    exact ((hGc.contDiffAt hyW).norm_fderiv_fderiv_re_sub_fderiv_fderiv_re_le
      (hFc'.contDiffAt hyW)).trans ((hD₂ y hy).trans hC₂ε)

end TauCeti.HasNondegenerateCriticalPointsOn

end
