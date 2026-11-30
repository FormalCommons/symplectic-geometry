/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# The sign of a partial derivative near a compact segment

Let `T : ℝ → ℝ → ℝ` be `C¹` in `(u, s)` on `Icc u₀ u₂ ×ˢ Ioo (-σ) σ`, with `∂T/∂u < 0` along the
segment `s = 0`, its endpoints included. Then `∂T/∂u < 0` on a whole strip
`Ioo u₀ u₂ ×ˢ Ioo (-ε) ε` (`ContDiffOn.exists_pos_forall_deriv_uncurry_neg`). At the endpoints
the derivative in `u` is the one within `Icc u₀ u₂`, which is continuous on the closed rectangle;
compactness of the segment then gives a uniform `ε`.
-/

public section

open Set Filter Topology

/-- If `T` is `C¹` in `(u, s)` on `Icc u₀ u₂ ×ˢ Ioo (-σ) σ` and `∂T/∂u < 0` on the segment
`s = 0`, endpoints included, then `∂T/∂u < 0` on a strip `Ioo u₀ u₂ ×ˢ Ioo (-ε) ε`. -/
theorem ContDiffOn.exists_pos_forall_deriv_uncurry_neg {T : ℝ → ℝ → ℝ} {u₀ u₂ σ : ℝ}
    (hσ : 0 < σ)
    (hT : ContDiffOn ℝ 1 (Function.uncurry T) (Icc u₀ u₂ ×ˢ Ioo (-σ) σ))
    (hneg : ∀ u ∈ Icc u₀ u₂, deriv (fun u' ↦ T u' 0) u < 0) :
    ∃ ε > 0, ∀ u ∈ Ioo u₀ u₂, ∀ s ∈ Ioo (-ε) ε, deriv (fun u' ↦ T u' s) u < 0 := by
  rcases lt_or_ge u₀ u₂ with h | h
  swap
  · exact ⟨1, one_pos, fun u hu ↦ absurd (hu.1.trans hu.2) h.not_gt⟩
  set D := Icc u₀ u₂ ×ˢ Ioo (-σ) σ
  have h0σ : (0 : ℝ) ∈ Ioo (-σ) σ := ⟨neg_lt_zero.2 hσ, hσ⟩
  have hU : UniqueDiffOn ℝ D := (uniqueDiffOn_Icc h).prod isOpen_Ioo.uniqueDiffOn
  set f : ℝ × ℝ → ℝ := fun x ↦ fderivWithin ℝ (Function.uncurry T) D x (1, 0)
  have hf : ContinuousOn f D :=
    (hT.continuousOn_fderivWithin hU le_rfl).clm_apply continuousOn_const
  -- On the segment `s = 0`, `f` is the derivative in `u`, as `Icc u₀ u₂` has unique derivatives.
  have hf0 (u : ℝ) (hu : u ∈ Icc u₀ u₂) : f (u, 0) < 0 := by
    have h1 := ((hT.differentiableOn one_ne_zero) (u, 0) ⟨hu, h0σ⟩).hasFDerivWithinAt
    have h2 : HasDerivWithinAt (fun u' ↦ T u' 0) (f (u, 0)) (Icc u₀ u₂) u := by
      have hl : HasDerivWithinAt (fun u' : ℝ ↦ (u', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) (Icc u₀ u₂) u :=
        (hasDerivWithinAt_id u _).prodMk (hasDerivWithinAt_const u _ (0 : ℝ))
      have := h1.comp_hasDerivWithinAt u hl (fun u' hu' ↦ (⟨hu', h0σ⟩ : (u', (0 : ℝ)) ∈ D))
      exact this
    have h3 := (differentiableAt_of_deriv_ne_zero (hneg u hu).ne).hasDerivAt.hasDerivWithinAt
      (s := Icc u₀ u₂)
    rw [(uniqueDiffOn_Icc h u hu).eq_deriv _ h2 h3]
    exact hneg u hu
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ u ∈ Icc u₀ u₂, u ∈ Ioo u₀ u₂ →
      deriv (fun u' ↦ T u' s) u < 0 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun u hu ↦ ?_
    have h1 : ∀ᶠ y in 𝓝 (u, (0 : ℝ)), y ∈ D → f y < 0 :=
      eventually_nhdsWithin_iff.1 ((hf (u, 0) ⟨hu, h0σ⟩).eventually (gt_mem_nhds (hf0 u hu)))
    have h2 : ∀ᶠ y : ℝ × ℝ in 𝓝 (u, (0 : ℝ)), y.2 ∈ Ioo (-σ) σ :=
      continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h0σ.1 h0σ.2)
    filter_upwards [(continuous_swap.tendsto ((0 : ℝ), u)).eventually (h1.and h2)]
      with z ⟨hz, hzs⟩ hzu
    have hzD : D ∈ 𝓝 (z.2, z.1) :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hzu, hzs⟩)
        (prod_mono Ioo_subset_Icc_self subset_rfl)
    have hd : DifferentiableAt ℝ (Function.uncurry T) (z.2, z.1) :=
      ((hT.differentiableOn one_ne_zero) _ (mem_of_mem_nhds hzD)).differentiableAt hzD
    rw [(TauCeti.hasDerivAt_parameterCurve_uncurry hd).deriv]
    have := hz (mem_of_mem_nhds hzD)
    change f (z.2, z.1) < 0 at this
    simpa [f, fderivWithin_of_mem_nhds hzD] using this
  obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨ε, hε, fun u hu s hs ↦ hεP ?_ u (Ioo_subset_Icc_self hu) hu⟩
  rw [Real.dist_0_eq_abs, abs_lt]
  exact hs

end
