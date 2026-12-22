/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.IntervalCases
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# `C¹` convergence on open sets and under rescaling of the first factor

Results on Tau Ceti's `C^n` convergence `TauCeti.TendstoContDiffAt` in order one: its comparison
with locally uniform convergence of the maps and of their first derivatives on an open set, and its
behaviour under rescalings `(w, x) ↦ (c i + ε i • w, x)` of a product `E × F`, with centres
`c i → z₀` and scales `ε i → 0`.

## Main results

* `TauCeti.tendstoContDiffAt_one_iff_tendstoLocallyUniformlyOn`: for a limit of class `C¹` on an
  open set `s`, `C¹` convergence at every point of `s` is locally uniform convergence on `s` of
  the maps and of their Fréchet derivatives.
* `TauCeti.tendstoContDiffAt_one_add_smul_prod`: these affine maps converge in `C¹` to the map
  `(w, x) ↦ (z₀, x)`, which freezes the first factor at `z₀`.
* `TauCeti.TendstoContDiffAt.comp_add_smul_prod`: a family `f i` of maps on `E × F` that
  converges in `C¹` to `f₀` gives, after rescaling the first factor, a family that converges in
  `C¹` to the map `(w, x) ↦ f₀ (z₀, x)`.

## Implementation notes

`TauCeti.tendstoLocallyUniformlyOn_iteratedFDeriv_one_iff` is the analogue in order one of Tau
Ceti's `TauCeti.tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff`, with the same proof.
-/

public section

open Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {ι : Type*} {l : Filter ι}

/-- Locally uniform convergence of the derivatives of order `1` is locally uniform convergence of
the Fréchet derivatives. -/
theorem tendstoLocallyUniformlyOn_iteratedFDeriv_one_iff {f : ι → E → F} {f₀ : E → F}
    {s : Set E} :
    TendstoLocallyUniformlyOn (fun i ↦ iteratedFDeriv 𝕜 1 (f i)) (iteratedFDeriv 𝕜 1 f₀) l s ↔
      TendstoLocallyUniformlyOn (fun i ↦ fderiv 𝕜 (f i)) (fderiv 𝕜 f₀) l s := by
  let e := continuousMultilinearCurryFin1 𝕜 E F
  have h (g : E → F) : iteratedFDeriv 𝕜 1 g = e.symm ∘ fderiv 𝕜 g := by
    rw [fderiv_eq_continuousMultilinearCurryFin1_comp, ← Function.comp_assoc]
    simp [e, Function.comp_def]
  simp only [h]
  refine ⟨fun h ↦ ?_, e.symm.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn⟩
  simpa [Function.comp_def, e] using e.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn h

/-- **`C¹` convergence on an open set.** If `f₀` is `C¹` on an open set `s`, then `f i → f₀` in
`C¹` at every point of `s` exactly when `f i → f₀` and `fderiv (f i) → fderiv f₀` locally
uniformly on `s`. -/
theorem tendstoContDiffAt_one_iff_tendstoLocallyUniformlyOn {f : ι → E → F} {f₀ : E → F}
    {s : Set E} (hs : IsOpen s) (hf₀ : ContDiffOn 𝕜 1 f₀ s) :
    (∀ x ∈ s, TendstoContDiffAt 𝕜 1 f f₀ l x) ↔
      TendstoLocallyUniformlyOn f f₀ l s ∧
        TendstoLocallyUniformlyOn (fun i ↦ fderiv 𝕜 (f i)) (fderiv 𝕜 f₀) l s := by
  rw [tendstoContDiffAt_iff_tendstoLocallyUniformlyOn hs fun k hk ↦
    ContinuousOn.continuousOn_iteratedFDeriv hf₀ hs (by exact_mod_cast hk),
    ← tendstoLocallyUniformlyOn_iteratedFDeriv_zero_iff (𝕜 := 𝕜),
    ← tendstoLocallyUniformlyOn_iteratedFDeriv_one_iff]
  refine ⟨fun h ↦ ⟨h 0 zero_le, h 1 le_rfl⟩, fun h k hk ↦ ?_⟩
  have hk1 : k ≤ 1 := by exact_mod_cast hk
  interval_cases k
  exacts [h.1, h.2]

/-- **Rescalings of the first factor converge in `C¹`.** If `c i → z₀` and `ε i → 0`, the affine
maps `(w, x) ↦ (c i + ε i • w, x)` of `E × F` converge in `C¹` to `(w, x) ↦ (z₀, x)` at every
point. -/
theorem tendstoContDiffAt_one_add_smul_prod {c : ι → E} {ε : ι → 𝕜} {z₀ : E}
    (hc : Tendsto c l (𝓝 z₀)) (hε : Tendsto ε l (𝓝 0)) (q₀ : E × F) :
    TendstoContDiffAt 𝕜 1 (fun i (q : E × F) ↦ (c i + ε i • q.1, q.2))
      (fun q ↦ (z₀, q.2)) l q₀ := by
  have hd (a : E) (b : 𝕜) (q : E × F) : HasFDerivAt (fun q : E × F ↦ (a + b • q.1, q.2))
      ((b • ContinuousLinearMap.fst 𝕜 E F).prod (ContinuousLinearMap.snd 𝕜 E F)) q :=
    ((hasFDerivAt_fst.const_smul b).const_add a).prodMk hasFDerivAt_snd
  have hd₀ (q : E × F) : HasFDerivAt (fun q : E × F ↦ (z₀, q.2))
      ((0 : E × F →L[𝕜] E).prod (ContinuousLinearMap.snd 𝕜 E F)) q :=
    (hasFDerivAt_const z₀ q).prodMk hasFDerivAt_snd
  rw [tendstoContDiffAt_iff]
  intro k hk
  have hk1 : k ≤ 1 := by exact_mod_cast hk
  interval_cases k
  · simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def]
    refine ((continuousMultilinearCurryFin0 𝕜 (E × F) (E × F)).symm.continuous.tendsto _).comp ?_
    have h₁ := (hc.comp tendsto_fst).add ((hε.comp tendsto_fst).smul
      ((continuous_fst.tendsto q₀).comp (tendsto_snd (f := l))))
    rw [zero_smul, add_zero] at h₁
    exact h₁.prodMk_nhds ((continuous_snd.tendsto q₀).comp tendsto_snd)
  · have h₁ (f : E × F → E × F) (x : E × F) : iteratedFDeriv 𝕜 1 f x =
        (continuousMultilinearCurryFin1 𝕜 (E × F) (E × F)).symm (fderiv 𝕜 f x) := by
      rw [← continuousMultilinearCurryFin1_iteratedFDeriv_one, LinearIsometryEquiv.symm_apply_apply]
    simp only [h₁, (hd _ _ _).fderiv, (hd₀ _).fderiv]
    refine ((continuousMultilinearCurryFin1 𝕜 _ _).symm.continuous.tendsto _).comp ?_
    have hcont : Continuous fun b : 𝕜 ↦
        (b • ContinuousLinearMap.fst 𝕜 E F).prod (ContinuousLinearMap.snd 𝕜 E F) :=
      (ContinuousLinearMap.prodₗᵢ 𝕜).continuous.comp
        ((continuous_id.smul continuous_const).prodMk continuous_const)
    have h₀ := hcont.tendsto 0
    rw [zero_smul] at h₀
    exact (h₀.comp hε).comp tendsto_fst

/-- **Rescaling the first factor of a family converging in `C¹`.** Let `f i` be maps on `E × F`
that are eventually `C¹` near `(z₀, x₀)` and converge in `C¹` there to `f₀`, with `f₀` of class
`C¹` at `(z₀, x₀)`. If `c i → z₀` and `ε i → 0`, then for every `w₀` the maps
`(w, x) ↦ f i (c i + ε i • w, x)` converge in `C¹` at `(w₀, x₀)` to the map
`(w, x) ↦ f₀ (z₀, x)`. -/
theorem TendstoContDiffAt.comp_add_smul_prod {f : ι → E × F → G} {f₀ : E × F → G}
    {c : ι → E} {ε : ι → 𝕜} {z₀ : E} {x₀ : F} (w₀ : E)
    (hf : ∀ᶠ p in l ×ˢ 𝓝 (z₀, x₀), ContDiffAt 𝕜 1 (f p.1) p.2)
    (hf₀ : ContDiffAt 𝕜 1 f₀ (z₀, x₀)) (h : TendstoContDiffAt 𝕜 1 f f₀ l (z₀, x₀))
    (hc : Tendsto c l (𝓝 z₀)) (hε : Tendsto ε l (𝓝 0)) :
    TendstoContDiffAt 𝕜 1 (fun i (q : E × F) ↦ f i (c i + ε i • q.1, q.2))
      (fun q ↦ f₀ (z₀, q.2)) l (w₀, x₀) := by
  have haff (a : E) (b : 𝕜) : ContDiff 𝕜 1 (fun q : E × F ↦ (a + b • q.1, q.2)) :=
    (contDiff_const.add (contDiff_fst.const_smul b)).prodMk contDiff_snd
  have hA := tendstoContDiffAt_one_add_smul_prod hc hε (w₀, x₀)
  exact h.comp (f := fun i (q : E × F) ↦ (c i + ε i • q.1, q.2)) (f₀ := fun q ↦ (z₀, q.2))
    hA ((tendsto_fst.prodMk hA.tendsto).eventually hf)
    (Eventually.of_forall fun i ↦ (haff (c i.1) (ε i.1)).contDiffAt)
    hf₀ ((contDiff_const.prodMk contDiff_snd).contDiffAt)

end TauCeti

end
