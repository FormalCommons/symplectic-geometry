/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Topology.UniformSpace.UniformConvergence.Comp

/-!
# Uniform convergence of derivatives of compositions with moving inner maps

Let the derivatives of outer maps `u k` converge uniformly to that of `u₀` on a compact set `L`,
and let inner maps `ε k` and their derivatives converge uniformly to `ε₀` and its derivative on a
compact set `Q` that `ε₀` and eventually every `ε k` map into `L`. If the limit derivatives are continuous, then by the
chain rule the derivatives of `u k ∘ ε k` converge uniformly on `Q` to that of `u₀ ∘ ε₀`
(`TendstoUniformlyOn.fderiv_comp_of_tendstoUniformlyOn`).

Tau Ceti's `TendstoUniformlyOn.fderiv_comp` is the case of one fixed inner map, where neither
compactness nor continuity of the limit derivatives is needed. Here the inner maps move with `k`,
so the outer derivatives are evaluated at moving points: Tau Ceti's
`TendstoUniformlyOn.comp_tendstoUniformlyOn` handles that factor, and
`IsCompact.comp_tendstoUniformlyOn` the composition of the two factors.
-/

public section

open Filter Set

namespace TendstoUniformlyOn

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup G] [NormedSpace 𝕜 G] {ι : Type*} {l : Filter ι}

/-- **Uniform convergence of derivatives of compositions with moving inner maps.** Let `L ⊆ F`
and `Q ⊆ E` be compact. Suppose that `u₀` and eventually every `u k` are differentiable at the
points of `L`, that `fderiv (u k) → fderiv u₀` uniformly on `L`, with `fderiv u₀` continuous on
`L`. Suppose also that `ε₀` and eventually every `ε k` are differentiable at the points of `Q`,
that `ε k → ε₀` and `fderiv (ε k) → fderiv ε₀` uniformly on `Q`, with `fderiv ε₀` continuous on
`Q`, and that `ε₀` and eventually every `ε k` map `Q` into `L`. Then
`fderiv (u k ∘ ε k) → fderiv (u₀ ∘ ε₀)` uniformly on `Q`. -/
theorem fderiv_comp_of_tendstoUniformlyOn {u : ι → F → G} {u₀ : F → G} {ε : ι → E → F}
    {ε₀ : E → F} {L : Set F} {Q : Set E} (hL : IsCompact L) (hQ : IsCompact Q)
    (hu : TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (u k)) (fderiv 𝕜 u₀) l L)
    (hu₀ : ContinuousOn (fderiv 𝕜 u₀) L)
    (hud : ∀ᶠ k in l, ∀ y ∈ L, DifferentiableAt 𝕜 (u k) y)
    (hu₀d : ∀ y ∈ L, DifferentiableAt 𝕜 u₀ y)
    (hε : TendstoUniformlyOn ε ε₀ l Q)
    (hεD : TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (ε k)) (fderiv 𝕜 ε₀) l Q)
    (hε₀ : ContinuousOn (fderiv 𝕜 ε₀) Q)
    (hεd : ∀ᶠ k in l, ∀ x ∈ Q, DifferentiableAt 𝕜 (ε k) x)
    (hε₀d : ∀ x ∈ Q, DifferentiableAt 𝕜 ε₀ x)
    (hεL : ∀ᶠ k in l, MapsTo (ε k) Q L) (hε₀L : MapsTo ε₀ Q L) :
    TendstoUniformlyOn (fun k ↦ fderiv 𝕜 (u k ∘ ε k)) (fderiv 𝕜 (u₀ ∘ ε₀)) l Q := by
  -- The outer derivatives, evaluated along the moving inner maps, converge uniformly on `Q`.
  have hout := hu.comp_tendstoUniformlyOn (hL.uniformContinuousOn_of_continuous hu₀) hε hεL hε₀L
  have hlim : ContinuousOn (fun x ↦ (fderiv 𝕜 u₀ (ε₀ x), fderiv 𝕜 ε₀ x)) Q :=
    (hu₀.comp (fun x hx ↦ (hε₀d x hx).continuousAt.continuousWithinAt) hε₀L).prodMk hε₀
  refine ((hQ.image_of_continuousOn hlim).comp_tendstoUniformlyOn
    (g := fun q : (F →L[𝕜] G) × (E →L[𝕜] F) ↦ q.1.comp q.2)
    (fun _ _ ↦ (continuous_fst.clm_comp continuous_snd).continuousAt)
    (hout.prodMk_same hεD)).congr ?_ |>.congr_right ?_
  · filter_upwards [hud, hεd, hεL] with k hk hk' hkL x hx
    exact (fderiv_comp x (hk _ (hkL hx)) (hk' x hx)).symm
  · exact fun x hx ↦ (fderiv_comp x (hu₀d _ (hε₀L hx)) (hε₀d x hx)).symm

end TendstoUniformlyOn

end
