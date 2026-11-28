/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Icc
public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import SymplecticGeometry.Geometry.Manifold.Morse.LocalCoordinates
import SymplecticGeometry.Geometry.Manifold.Morse.LogCutoff

/-!
# A cut-off family of functions in a chart

Let `X` be gradient-like for a smooth `f : M → ℝ`, and let `f'` be smooth on the source of a
chart `e` of the maximal atlas, with `e p = 0`. Suppose that, read in `e` on a ball `B(0, r₀)` in
its target, the field `X̃` satisfies the gradient-like inequality with the norm of the model space
for both `f̃ = f ∘ e.symm` and `f̃' = f' ∘ e.symm`, and that
`|f̃' - f̃| ≤ A ‖z‖ ‖Df̃(z)‖`. These are the conclusions of
`TauCeti.IsGradientLikeAt.exists_abs_sub_le_mul_norm_mul_norm_fderiv_comp_symm`.

Then for every `r > 0` this file builds a smooth family `F t`, `t ∈ [0, 1]`, of functions on `M`
with `F 0 = f`, each `F t` equal to `f` outside `e.symm '' closedBall 0 r` and to
`(1 - t) f + t f'` near `p`, and `X` gradient-like for every `F t`. In the chart, each `F t` stays
within `A ‖z‖ ‖Df̃(z)‖` of `f`, and `X̃` satisfies the gradient-like inequality for it with the
constant `c / 2`.

The family is `F t = f + t w`, where `w` is `β H ∘ e` on the source of `e` and `0` elsewhere,
with `H = f̃' - f̃` and `β` the logarithmic cut-off of
`SymplecticGeometry.exists_contDiff_tsupport_subset_ball_mul_le_fderiv_add_smul_mul_apply`.
Tau Ceti's `OpenPartialHomeomorph.contMDiff_indicator_comp_extend` makes `w` smooth. Since `F t`
agrees with `f` off a compact set inside `e.symm '' B(0, r₀)`, and satisfies the chart inequality
on that ball, `TauCeti.IsGradientLike.of_eqOn_compl_of_mul_le_fderiv_comp_symm` shows that `X` is
gradient-like for it.

This is the cut-off step of the proof of Proposition 9.23 of [CieliebakEliashberg2012].

## Main results

* `TauCeti.IsGradientLike.exists_family_eventuallyEq_one_sub_smul_add_smul`: the family `F`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 9.23
-/

public section

open Set Metric Filter Function
open scoped ContDiff Manifold Topology
open TauCeti.Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **A cut-off family of functions in a chart.** On a σ-compact Hausdorff manifold, let `X` be
gradient-like for a smooth `f`, let `e` be a chart of the maximal atlas with `e p = 0`, and let
`f'` be smooth on the source of `e`. Write `f̃ = f ∘ e.symm` and
`X̃ z = de_{e.symm z} (X (e.symm z))`. Suppose that the ball `B(0, r₀)` lies in the target of `e`
and that, for some `c > 0` and `A` and every `z` in it,
* `c (‖X̃ z‖² + ‖Df̃(z)‖²) ≤ Df̃(z) (X̃ z)`, and the same for `f' ∘ e.symm`,
* `|f' (e.symm z) - f (e.symm z)| ≤ A ‖z‖ ‖Df̃(z)‖`.

Then for every `r > 0` there is a family `F : [0, 1] → M → ℝ`, smooth on `[0, 1] × M`, with
`F 0 = f`, `F t = f` outside `e.symm '' closedBall 0 r`, `F t = (1 - t) f + t f'` near `p`, and
`X` gradient-like for every `F t`; moreover, for every `t` and every `z` in `B(0, r₀)`,
`|F t (e.symm z) - f (e.symm z)| ≤ A ‖z‖ ‖Df̃(z)‖` and, with `F̃ = F t ∘ e.symm`,
`c / 2 (‖X̃ z‖² + ‖DF̃(z)‖²) ≤ DF̃(z) (X̃ z)`. -/
theorem IsGradientLike.exists_family_eventuallyEq_one_sub_smul_add_smul [T2Space M]
    [SigmaCompactSpace M] {f f' : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX : IsGradientLike f X) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f)
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M)
    (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' e.source) {p : M} (hp : p ∈ e.source)
    (hep : e p = 0) {r₀ c A : ℝ} (hr₀0 : 0 < r₀) (hr₀ : ball (0 : E) r₀ ⊆ e.target) (hc : 0 < c)
    (h₁ : ∀ z ∈ ball (0 : E) r₀,
      c * (‖mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z))‖ ^ 2 +
          ‖fderiv ℝ (f ∘ e.symm) z‖ ^ 2) ≤
        fderiv ℝ (f ∘ e.symm) z (mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z))))
    (h₂ : ∀ z ∈ ball (0 : E) r₀,
      c * (‖mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z))‖ ^ 2 +
          ‖fderiv ℝ (f' ∘ e.symm) z‖ ^ 2) ≤
        fderiv ℝ (f' ∘ e.symm) z (mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z))))
    (h₃ : ∀ z ∈ ball (0 : E) r₀,
      |f' (e.symm z) - f (e.symm z)| ≤ A * ‖z‖ * ‖fderiv ℝ (f ∘ e.symm) z‖)
    {r : ℝ} (hr : 0 < r) :
    ∃ F : unitInterval → M → ℝ,
      ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, E)) 𝓘(ℝ) ∞ (fun q : unitInterval × M ↦ F q.1 q.2) ∧
      F 0 = f ∧ (∀ t, ∀ x ∉ e.symm '' closedBall 0 r, F t x = f x) ∧
      (∀ t : unitInterval, F t =ᶠ[𝓝 p] (1 - (t : ℝ)) • f + (t : ℝ) • f') ∧
      (∀ t, IsGradientLike (F t) X) ∧
      ∀ t, ∀ z ∈ ball (0 : E) r₀,
        |F t (e.symm z) - f (e.symm z)| ≤ A * ‖z‖ * ‖fderiv ℝ (f ∘ e.symm) z‖ ∧
        c / 2 * (‖mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z))‖ ^ 2 +
            ‖fderiv ℝ (F t ∘ e.symm) z‖ ^ 2) ≤
          fderiv ℝ (F t ∘ e.symm) z (mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z))) := by
  -- `f̃` and `f̃'` are smooth on the target of `e`.
  have hsymm : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he
  have hft : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hsymm)
  have hf't : ContDiffOn ℝ ∞ (f' ∘ e.symm) e.target :=
    contMDiffOn_iff_contDiffOn.1 (hf'.comp hsymm fun z hz ↦ e.map_target hz)
  set H : E → ℝ := f' ∘ e.symm - f ∘ e.symm with hH_def
  have hHt : ContDiffOn ℝ ∞ H e.target := hf't.sub hft
  have hfH : f ∘ e.symm + H = f' ∘ e.symm := by rw [hH_def, add_sub_cancel]
  -- The logarithmic cut-off, supported in a ball inside both `B(0, r)` and `B(0, r₀)`.
  obtain ⟨β, hβc, hβI, hβ1, hβs, hβ⟩ :=
    SymplecticGeometry.exists_contDiff_tsupport_subset_ball_mul_le_fderiv_add_smul_mul_apply hc
      ((hft.mono hr₀).differentiableOn (by simp)) ((hHt.mono hr₀).differentiableOn (by simp))
      h₁ (by rwa [hfH]) h₃ (r := min r r₀) (lt_min hr hr₀0)
  have hβr : tsupport β ⊆ ball 0 r := hβs.trans (ball_subset_ball (min_le_left _ _))
  have hβt : tsupport β ⊆ e.target :=
    hβs.trans ((ball_subset_ball (min_le_right _ _)).trans hr₀)
  have hβK : HasCompactSupport β :=
    (isCompact_closedBall (0 : E) r).of_isClosed_subset (isClosed_tsupport β)
      (hβr.trans ball_subset_closedBall)
  -- The correction `w = β H`, read on `M` through `e` and extended by `0`.
  set w : E → ℝ := β * H with hw_def
  have hwc : ContDiff ℝ ∞ w := by
    have := hHt.contDiff_smul_of_tsupport_subset e.open_target hβc.contDiffOn hβt
    rw [hw_def, Pi.mul_def]
    simpa only [smul_eq_mul] using this
  have hwt : tsupport w ⊆ tsupport β := tsupport_mul_subset_left
  set W : M → ℝ := e.source.indicator (w ∘ e.extend 𝓘(ℝ, E)) with hW_def
  have hWc : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ W :=
    e.contMDiff_indicator_comp_extend he hwc hβK.mul_right (by simpa using hwt.trans hβt)
  have hW (x : M) (hx : x ∈ e.source) : W x = β (e x) * H (e x) := by
    simp [hW_def, hw_def, indicator_of_mem hx]
  -- `W` vanishes off the compact set `K = e.symm '' tsupport β`.
  set K := e.symm '' tsupport β
  have hW0 (x : M) (hx : x ∉ K) : W x = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hxW ↦ hx ?_
    have := e.tsupport_indicator_comp_extend_subset (I := 𝓘(ℝ, E)) hβK.mul_right
      (by simpa using hwt.trans hβt) hxW
    have h : x ∈ e.symm '' tsupport w := by simpa using this
    exact image_mono hwt h
  -- In the chart, `F t` is `f̃ + t β H`.
  have hFe (t : ℝ) : EqOn ((fun x ↦ f x + t * W x) ∘ e.symm) (f ∘ e.symm + t • w) e.target := by
    intro z hz
    simp [hW _ (e.map_target hz), e.right_inv hz, hw_def]
  -- The two estimates in the chart.
  have hchart (t : unitInterval) (z : E) (hz : z ∈ ball (0 : E) r₀) :
      |f (e.symm z) + t * W (e.symm z) - f (e.symm z)| ≤ A * ‖z‖ * ‖fderiv ℝ (f ∘ e.symm) z‖ ∧
      c / 2 * (‖mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z))‖ ^ 2 +
          ‖fderiv ℝ ((fun x ↦ f x + t * W x) ∘ e.symm) z‖ ^ 2) ≤
        fderiv ℝ ((fun x ↦ f x + t * W x) ∘ e.symm) z
          (mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z))) := by
    have hzt := hr₀ hz
    rw [(eventuallyEq_of_mem (e.open_target.mem_nhds hzt) (hFe t)).fderiv_eq]
    refine ⟨?_, hβ t t.property z hz⟩
    rw [add_sub_cancel_left, hW _ (e.map_target hzt), e.right_inv hzt]
    calc |(t : ℝ) * (β z * H z)| ≤ 1 * (1 * |H z|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (unitInterval.nonneg t),
            abs_of_nonneg (hβI z).1]
          exact mul_le_mul (unitInterval.le_one t)
            (mul_le_mul_of_nonneg_right (hβI z).2 (abs_nonneg _))
            (mul_nonneg (hβI z).1 (abs_nonneg _)) zero_le_one
      _ ≤ A * ‖z‖ * ‖fderiv ℝ (f ∘ e.symm) z‖ := by
          simpa [hH_def] using h₃ z hz
  have hKc : IsClosed K :=
    (hβK.isCompact.image_of_continuousOn (e.continuousOn_symm.mono hβt)).isClosed
  refine ⟨fun t x ↦ f x + t * W x, ?_, ?_, fun t x hx ↦ ?_, fun t ↦ ?_, fun t ↦ ?_,
    fun t z hz ↦ hchart t z hz⟩
  · exact (hf.comp contMDiff_snd).add <|
      (contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul (hWc.comp contMDiff_snd)
  · funext x
    simp
  · have hxK : x ∉ K := fun h ↦ hx (image_mono (hβr.trans ball_subset_closedBall) h)
    simp [hW0 x hxK]
  · have hβ1' : ∀ᶠ z in 𝓝 (e p), β z = 1 := by rwa [hep]
    filter_upwards [e.open_source.mem_nhds hp, (e.continuousAt hp).preimage_mem_nhds hβ1']
      with x hxs hxβ
    simp only [mem_preimage, mem_ofPred_eq] at hxβ
    simp only [hW x hxs, hxβ, hH_def, Pi.sub_apply, comp_apply, e.left_inv hxs, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  · -- `K` lies in the image of `B(0, r₀)`, and off `K` the function `F t` is `f`.
    refine hX.of_eqOn_compl_of_mul_le_fderiv_comp_symm he hr₀ (half_pos hc) hKc
      (image_mono (hβs.trans (ball_subset_ball (min_le_right _ _)))) (fun x hx ↦ ?_)
      (fun _ _ ↦ rfl) fun z hz ↦ (hchart t z hz).2
    simp [hW0 x hx]

end TauCeti

end
