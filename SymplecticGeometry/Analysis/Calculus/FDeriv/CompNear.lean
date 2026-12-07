/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.FDeriv.Perturbation
import TauCeti.Topology.MetricSpace.Lebesgue

/-!
# Composing a fixed `C¹` map with maps `C¹`-close to a given one

Let `C` be compact, `f₁` differentiable on `C` with derivative continuous there, and `f₂` a map
`C¹` on an open set `W` containing `f₁ '' C`. Every `T` close enough to `f₁` on `C` in value and
derivative then maps `C` into `W`, and `f₂ ∘ T` is as close as we like to `f₂ ∘ f₁` on `C` in
value and derivative (`IsCompact.exists_pos_forall_mem_and_norm_comp_sub_lt`).

This is Tau Ceti's estimate for compositions of `C¹`-close maps,
`IsCompact.exists_pos_forall_differentiableAt_comp_and_norm_sub_le`, with the same outer map on
both sides, together with Tau Ceti's `TauCeti.IsCompact.exists_pos_forall_mem_and_dist_lt`,
which keeps `T` inside `W`, and with strict bounds.
-/

public section

open Set Metric Filter Topology

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Let `C` be compact, `f₁` differentiable at the points of `C` with derivative continuous on
`C` and values there in an open set `W`, and `f₂` a map `C¹` on `W`. For every `ε > 0` there is
`η > 0` such that every `T` differentiable at the points of `C`, within `η` of `f₁` there in
value and derivative, satisfies at every `x ∈ C`: `T x ∈ W`, and `f₂ ∘ T` and its derivative at
`x` are within `ε` of `f₂ ∘ f₁` and its derivative. -/
theorem IsCompact.exists_pos_forall_mem_and_norm_comp_sub_lt {C : Set E} (hC : IsCompact C)
    {f₁ : E → F} (hf₁ : ∀ x ∈ C, DifferentiableAt 𝕜 f₁ x) (hf₁' : ContinuousOn (fderiv 𝕜 f₁) C)
    {W : Set F} (hW : IsOpen W) (hf₁W : MapsTo f₁ C W) {f₂ : F → G} (hf₂ : ContDiffOn 𝕜 1 f₂ W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ T : E → F, (∀ x ∈ C, DifferentiableAt 𝕜 T x) → (∀ x ∈ C, ‖T x - f₁ x‖ < η) →
      (∀ x ∈ C, ‖fderiv 𝕜 T x - fderiv 𝕜 f₁ x‖ < η) → ∀ x ∈ C,
        T x ∈ W ∧ ‖f₂ (T x) - f₂ (f₁ x)‖ < ε ∧
        ‖fderiv 𝕜 (f₂ ∘ T) x - fderiv 𝕜 (f₂ ∘ f₁) x‖ < ε := by
  have hd₂ (y) (hy : y ∈ W) : DifferentiableAt 𝕜 f₂ y :=
    (hf₂.differentiableOn one_ne_zero y hy).differentiableAt (hW.mem_nhds hy)
  have hc₂ (y) (hy : y ∈ W) : ContinuousAt (fderiv 𝕜 f₂) y :=
    (hf₂.continuousOn_fderiv_of_isOpen hW le_rfl).continuousAt (hW.mem_nhds hy)
  have hf₁C : f₁ '' C ⊆ W := image_subset_iff.2 hf₁W
  have hU : W ∈ 𝓝ˢ (f₁ '' C) := hW.mem_nhdsSet.2 hf₁C
  obtain ⟨δ, hδ, H⟩ := hC.exists_pos_forall_differentiableAt_comp_and_norm_sub_le (f₂ := f₂)
    hf₁ hf₁' (fun y hy ↦ hd₂ y (hf₁C hy)) (fun y hy ↦ hc₂ y (hf₁C hy)) (half_pos hε) hU
  obtain ⟨r, hr, hrU⟩ := (hC.image_of_continuousOn fun x hx ↦
    (hf₁ x hx).continuousAt.continuousWithinAt).exists_pos_forall_mem_and_dist_lt hU
    (fun _ _ ↦ continuousAt_id) one_pos
  refine ⟨min δ r, lt_min hδ hr, fun T hT hTf hDTf x hx ↦ ?_⟩
  obtain ⟨-, h0, h1⟩ := H T f₂ hT (fun x hx ↦ (lt_min_iff.1 (hTf x hx)).1.le)
    (fun x hx ↦ (lt_min_iff.1 (hDTf x hx)).1.le) hd₂ (fun _ _ ↦ by simpa using hδ.le)
    (fun _ _ ↦ by simpa using hδ.le) x hx
  refine ⟨(hrU _ (mem_image_of_mem _ hx) _ ?_).1, h0.trans_lt (half_lt_self hε),
    h1.trans_lt (half_lt_self hε)⟩
  rw [dist_eq_norm]
  exact (lt_min_iff.1 (hTf x hx)).2

end
