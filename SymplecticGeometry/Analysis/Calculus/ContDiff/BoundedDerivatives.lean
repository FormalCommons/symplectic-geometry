/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.BoundedDerivatives
import Mathlib.Analysis.Calculus.FDeriv.Const
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Normed.Group.Bounded

/-!
# More smooth functions with bounded derivatives

Tau Ceti's `TauCeti.smoothBoundedDerivatives 𝕜 E F` is the subspace of smooth maps `E → F` whose
derivatives of each order are bounded. This file adds three ways to produce its elements.

## Main results

* `TauCeti.comp_continuousLinearMap_mem_smoothBoundedDerivatives`: precomposing with a continuous
  linear map keeps the derivatives bounded, by Tau Ceti's bound
  `ContinuousLinearMap.norm_iteratedFDeriv_comp_right_le`.
* `TauCeti.smul_const_mem_smoothBoundedDerivatives`: a scalar function with bounded derivatives
  times a fixed vector, by the Leibniz rule
  `ContinuousLinearMap.mem_smoothBoundedDerivatives_of_bilinear`.
* `TauCeti.mem_smoothBoundedDerivatives_of_hasCompactSupport_fderiv`: a smooth bounded map whose
  derivative has compact support; its derivatives of positive order are those of a smooth map of
  compact support.
* `TauCeti.mem_smoothBoundedDerivatives_of_eventually_eq`: a smooth map on `ℝ` that is constant
  near `-∞` and near `+∞`, such as the derivative of a function of constant slope at each end.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace TauCeti

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Precomposing a smooth map with bounded derivatives with a continuous linear map gives a smooth
map with bounded derivatives. -/
theorem comp_continuousLinearMap_mem_smoothBoundedDerivatives {f : F → G}
    (hf : f ∈ smoothBoundedDerivatives 𝕜 F G) (L : E →L[𝕜] F) :
    f ∘ L ∈ smoothBoundedDerivatives 𝕜 E G := by
  rw [mem_smoothBoundedDerivatives] at hf ⊢
  refine ⟨hf.1.comp L.contDiff, fun m ↦ ?_⟩
  obtain ⟨C, hC⟩ := hf.2 m
  refine ⟨C * ‖L‖ ^ m, fun x ↦ ?_⟩
  exact (L.norm_iteratedFDeriv_comp_right_le hf.1 x (by simp)).trans
    (mul_le_mul_of_nonneg_right (hC (L x)) (by positivity))

/-- A scalar function with bounded derivatives times a fixed vector has bounded derivatives. -/
theorem smul_const_mem_smoothBoundedDerivatives {g : E → 𝕜}
    (hg : g ∈ smoothBoundedDerivatives 𝕜 E 𝕜) (c : F) :
    (fun x ↦ g x • c) ∈ smoothBoundedDerivatives 𝕜 E F :=
  (ContinuousLinearMap.lsmul 𝕜 𝕜).mem_smoothBoundedDerivatives_of_bilinear hg
    (const_mem_smoothBoundedDerivatives c)

/-- A smooth bounded map whose derivative has compact support has bounded derivatives of every
order. -/
theorem mem_smoothBoundedDerivatives_of_hasCompactSupport_fderiv {f : E → F}
    (hf : ContDiff 𝕜 ∞ f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) (hc : HasCompactSupport (fderiv 𝕜 f)) :
    f ∈ smoothBoundedDerivatives 𝕜 E F := by
  refine (mem_smoothBoundedDerivatives 𝕜 E F).2 ⟨hf, fun m ↦ ?_⟩
  rcases m with _ | m
  · simpa only [norm_iteratedFDeriv_zero] using hb
  · have hf' : ContDiff 𝕜 ∞ (fderiv 𝕜 f) := hf.fderiv_right (by simp)
    obtain ⟨C, hC⟩ := (hf'.continuous_iteratedFDeriv (m := m) (by simp)).norm
      |>.bddAbove_range_of_hasCompactSupport (hc.iteratedFDeriv m).norm
    exact ⟨C, fun x ↦ by simpa only [norm_iteratedFDeriv_fderiv] using hC ⟨x, rfl⟩⟩

/-- A smooth map on `ℝ` that is constant near `-∞` and constant near `+∞` has bounded derivatives
of every order: it is bounded, and its derivative vanishes off a compact interval. -/
theorem mem_smoothBoundedDerivatives_of_eventually_eq [NormedSpace ℝ F] {g : ℝ → F} {a b : F}
    (hg : ContDiff ℝ ∞ g) (hbot : ∀ᶠ s in atBot, g s = a) (htop : ∀ᶠ s in atTop, g s = b) :
    g ∈ smoothBoundedDerivatives ℝ ℝ F := by
  refine mem_smoothBoundedDerivatives_of_hasCompactSupport_fderiv hg
    (hg.continuous.exists_forall_norm_le_of_eventually_eq hbot htop) ?_
  obtain ⟨T₁, hT₁⟩ := eventually_atBot.1 hbot
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 htop
  -- Off `[T₁, T₂]` the map is locally constant, so its derivative vanishes there.
  refine HasCompactSupport.intro (isCompact_Icc (a := T₁) (b := T₂)) fun s hs ↦ ?_
  rcases not_and_or.1 (mem_Icc.not.1 hs) with hs | hs
  · have : g =ᶠ[𝓝 s] fun _ ↦ a :=
      Filter.mem_of_superset (Iio_mem_nhds (not_le.1 hs)) fun u hu ↦ hT₁ u (le_of_lt hu)
    rw [this.fderiv_eq, fderiv_const_apply]
  · have : g =ᶠ[𝓝 s] fun _ ↦ b :=
      Filter.mem_of_superset (Ioi_mem_nhds (not_le.1 hs)) fun u hu ↦ hT₂ u (le_of_lt hu)
    rw [this.fderiv_eq, fderiv_const_apply]

end TauCeti

end
