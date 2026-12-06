/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Mollification.Friedrichs
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Friedrichs' lemma on an open set

Tau Ceti's `TauCeti.tendsto_eLpNorm_sum_apply_fderiv_convolution_sub` shows that weak solutions
of a first-order system `∑ⱼ aⱼ ∂_{wⱼ} g = f` on all of `E` are strong: the mollifications
`ρᵢ ⋆ g` by shrinking normalized bumps satisfy `∑ⱼ aⱼ ∂_{wⱼ} (ρᵢ ⋆ g) → f` in `Lᵖ`. It needs
coefficients that are `C¹` and Lipschitz on `E`, and the weak equation tested against every test
function on `E`.

This file proves the local version for an unknown `g` that vanishes off a compact set `K`
inside an open set `D`: the coefficients `aⱼ` need only be `C¹` on `D`, a zeroth-order term `b`
continuous on `D` is allowed, and the weak equation
`∑ⱼ aⱼ ∂_{wⱼ} g + b g = f` is tested only against test functions supported in `D`. Then the
mollifications `ρᵢ ⋆ g` are eventually supported in a fixed compact subset of `D`, converge to
`g` in `Lᵖ`, and `∑ⱼ aⱼ ∂_{wⱼ} (ρᵢ ⋆ g) + b (ρᵢ ⋆ g)` converges to `f` in `Lᵖ(D)`.

The proof reduces to Tau Ceti's lemma. A smooth cut-off `χ`, equal to `1` near a closed
neighbourhood `K'` of `K` and supported in `D`, turns `aⱼ` and `b` into the globally defined
`χ aⱼ` and `χ b`; the first are `C¹` with compact support, hence Lipschitz. A test function `ψ`
on `E` is replaced by `χ ψ`, which is supported in `D` and agrees with `ψ` near `K`, where `g`
lives; the right-hand side becomes `χ f - (χ b) g`. Testing the weak equation against functions
supported in `D \ K` shows that `f` vanishes almost everywhere there
(`IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`), so that `χ f = f` almost everywhere
on `D`.

## Main results

* `SymplecticGeometry.exists_subset_tendsto_eLpNorm_sum_apply_fderiv_convolution_sub`:
  Friedrichs' lemma for a compactly supported weak solution on an open set.
* `SymplecticGeometry.ae_eq_zero_on_sdiff_of_weak_eq`: the right-hand side `f` of such a weak
  equation vanishes almost everywhere on `D \ K`.
* `SymplecticGeometry.weak_eq_smul_cutoff_of_weak_eq_on`: a cut-off `χ` that is `1` near `K` and
  supported in `D` turns the weak equation on `D` into one on all of `E`, with coefficients
  `χ aⱼ` and right-hand side `χ f - (χ b) g`.
* `ContDiffBump.tsupport_normed_convolution_subset_cthickening`: the convolution of a function
  that vanishes almost everywhere off a compact `K` with a normalized bump of outer radius `r` is
  supported in the closed `r`-thickening of `K`.

## References

* K. O. Friedrichs, *The identity of weak and strong extensions of differential operators*,
  Trans. Amer. Math. Soc. 55 (1944), 132–151.
* L. Hörmander, *An introduction to complex analysis in several variables*, 3rd ed.,
  North-Holland, 1990, §5.2.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Metric MeasureTheory Set Topology
open scoped Convolution ENNReal NNReal

variable {E F F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

namespace ContDiffBump

/-- If `g` vanishes almost everywhere off a compact set `K`, then the convolution of `g` with the
normalized bump `ρ` is supported in the closed `ρ.rOut`-thickening of `K`. -/
theorem tsupport_normed_convolution_subset_cthickening [μ.IsAddHaarMeasure]
    (ρ : ContDiffBump (0 : E)) {K : Set E} (hK : IsCompact K) {g : E → F}
    (hgK : ∀ᵐ x ∂μ, x ∉ K → g x = 0) :
    tsupport (ρ.normed μ ⋆[lsmul ℝ ℝ, μ] g) ⊆ cthickening ρ.rOut K := by
  have hgi : g =ᵐ[μ] K.indicator g := by
    filter_upwards [hgK] with y hy
    by_cases hyK : y ∈ K
    · simp [hyK]
    · simp [hyK, hy hyK]
  rw [convolution_congr _ (EventuallyEq.refl _ (ρ.normed μ)) hgi]
  refine ρ.tsupport_normed_convolution_subset.trans ?_
  refine (add_subset_add_left (closure_minimal support_indicator_subset hK.isClosed)).trans ?_
  rw [hK.closedBall_zero_add ρ.rOut_pos.le]

end ContDiffBump

namespace SymplecticGeometry

variable [CompleteSpace F']

/-- If `g` vanishes almost everywhere off a closed set `K`, `f` is locally integrable on the open
set `D`, and `∑ⱼ aⱼ ∂_{wⱼ} g + b g = f` weakly on `D`, then `f` vanishes almost everywhere on
`D \ K`. -/
theorem ae_eq_zero_on_sdiff_of_weak_eq {D K : Set E} (hD : IsOpen D) (hK : IsClosed K)
    {g : E → F} (hgK : ∀ᵐ x ∂μ, x ∉ K → g x = 0) {ι' : Type*} (s : Finset ι')
    (a : ι' → E → F →L[ℝ] F') (w : ι' → E) (b : E → F →L[ℝ] F') {f : E → F'}
    (hfl : LocallyIntegrableOn f D μ)
    (hweak : ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      -∑ j ∈ s, ∫ y, (fderiv ℝ ψ y (w j) • a j y (g y) +
        ψ y • fderiv ℝ (a j) y (w j) (g y)) ∂μ + ∫ y, ψ y • b y (g y) ∂μ =
          ∫ y, ψ y • f y ∂μ) :
    ∀ᵐ x ∂μ, x ∈ D \ K → f x = 0 := by
  refine (hD.sdiff hK).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hfl.mono_set sdiff_subset) fun ψ hψ hψc hψU ↦ ?_
  -- Every integrand on the left vanishes: off `K` because `g` does, on `K` because `ψ` does
  -- near each of its points.
  have h0 {u : E → F'} (hu : ∀ y, g y = 0 → u y = 0) (hu' : ∀ y ∉ tsupport ψ, u y = 0) :
      ∫ y, u y ∂μ = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hgK] with y hy
    by_cases hyK : y ∈ K
    · exact hu' y fun h ↦ (hψU h).2 hyK
    · exact hu y (hy hyK)
  rw [← hweak ψ hψ hψc (hψU.trans sdiff_subset), Finset.sum_eq_zero fun j _ ↦ h0
    (fun y hy ↦ by simp [hy]) fun y hy ↦ by
      simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hy, image_eq_zero_of_notMem_tsupport hy],
    h0 (fun y hy ↦ by simp [hy]) fun y hy ↦ by simp [image_eq_zero_of_notMem_tsupport hy]]
  simp

omit [FiniteDimensional ℝ E] [CompleteSpace F'] in
/-- Let `g` vanish almost everywhere off `K`, and let `∑ⱼ aⱼ ∂_{wⱼ} g + b g = f` weakly on `D`.
Let the smooth `χ` be supported in `D` and equal to `1` near each point of `K`, and let `f` be
locally integrable on `D` and `(χ b) g` locally integrable. Then
`∑ⱼ (χ aⱼ) ∂_{wⱼ} g = χ f - (χ b) g` weakly on all of `E`: for every smooth compactly supported
`ψ`, `-∑ⱼ ∫ (∂_{wⱼ} ψ • (χ aⱼ) g + ψ • (∂_{wⱼ} (χ aⱼ)) g) = ∫ ψ • (χ f - (χ b) g)`. -/
theorem weak_eq_smul_cutoff_of_weak_eq_on {D K : Set E} {g : E → F}
    (hgK : ∀ᵐ x ∂μ, x ∉ K → g x = 0) {ι' : Type*} (s : Finset ι')
    (a : ι' → E → F →L[ℝ] F') (w : ι' → E) (b : E → F →L[ℝ] F') {f : E → F'}
    (hweak : ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      -∑ j ∈ s, ∫ y, (fderiv ℝ ψ y (w j) • a j y (g y) +
        ψ y • fderiv ℝ (a j) y (w j) (g y)) ∂μ + ∫ y, ψ y • b y (g y) ∂μ =
          ∫ y, ψ y • f y ∂μ)
    {χ : E → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχt : tsupport χ ⊆ D)
    (hχ1 : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1) (hfl : LocallyIntegrableOn f D μ)
    (hbg : LocallyIntegrable (fun x ↦ (χ x • b x) (g x)) μ)
    (ψ : E → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψc : HasCompactSupport ψ) :
    -∑ j ∈ s, ∫ y, (fderiv ℝ ψ y (w j) • (χ y • a j y) (g y) +
      ψ y • fderiv ℝ (fun x ↦ χ x • a j x) y (w j) (g y)) ∂μ =
        ∫ y, ψ y • (χ y • f y - (χ y • b y) (g y)) ∂μ := by
  set ψ' : E → ℝ := fun y ↦ χ y * ψ y
  have hψ'K {y : E} (hy : y ∈ K) : ψ' =ᶠ[𝓝 y] ψ := by
    filter_upwards [hχ1 y hy] with z hz
    simp [ψ', hz]
  have haK (j : ι') {y : E} (hy : y ∈ K) : (fun x ↦ χ x • a j x) =ᶠ[𝓝 y] a j := by
    filter_upwards [hχ1 y hy] with z hz
    simp [hz]
  have hψ't : tsupport ψ' ⊆ D := (tsupport_mul_subset_left (f := χ) (g := ψ)).trans hχt
  have hw := hweak ψ' (hχ.mul hψ) hψc.mul_left hψ't
  have hL (j : ι') : ∫ y, (fderiv ℝ ψ y (w j) • (χ y • a j y) (g y) +
      ψ y • fderiv ℝ (fun x ↦ χ x • a j x) y (w j) (g y)) ∂μ =
        ∫ y, (fderiv ℝ ψ' y (w j) • a j y (g y) + ψ' y • fderiv ℝ (a j) y (w j) (g y)) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hgK] with y hy
    by_cases hyK : y ∈ K
    · rw [(hψ'K hyK).fderiv_eq, (haK j hyK).fderiv_eq, (hψ'K hyK).eq_of_nhds,
        (haK j hyK).eq_of_nhds]
    · simp [hy hyK]
  have hint₁ : Integrable (fun y ↦ ψ' y • f y) μ := by
    have hc : IsCompact (tsupport ψ') := hψc.mul_left
    exact ((hfl.integrableOn_compact_subset hψ't hc).continuousOn_smul
      (hχ.continuous.mul hψ.continuous).continuousOn hc).integrable_of_forall_notMem_eq_zero
      fun y hy ↦ smul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hy) _
  have hint₂ : Integrable (fun y ↦ ψ y • (χ y • b y) (g y)) μ :=
    hbg.integrable_smul_left_of_hasCompactSupport hψ.continuous hψc
  have hR₂ : ∫ y, ψ y • (χ y • b y) (g y) ∂μ = ∫ y, ψ' y • b y (g y) ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hgK] with y hy
    by_cases hyK : y ∈ K
    · simp [ψ', (hχ1 y hyK).self_of_nhds]
    · simp [hy hyK]
  calc -∑ j ∈ s, ∫ y, (fderiv ℝ ψ y (w j) • (χ y • a j y) (g y) +
        ψ y • fderiv ℝ (fun x ↦ χ x • a j x) y (w j) (g y)) ∂μ
      = ∫ y, ψ' y • f y ∂μ - ∫ y, ψ' y • b y (g y) ∂μ := by
        simp_rw [hL]
        exact eq_sub_of_add_eq hw
    _ = ∫ y, (ψ' y • f y - ψ y • (χ y • b y) (g y)) ∂μ := by
        rw [integral_sub hint₁ hint₂, hR₂]
    _ = ∫ y, ψ y • (χ y • f y - (χ y • b y) (g y)) ∂μ := by
        congr 1
        ext y
        simp [ψ', smul_sub, smul_smul, mul_comm]

/-- **Friedrichs' lemma on an open set.** Let `D ⊆ E` be open, `K ⊆ D` compact, `1 ≤ p < ∞`,
and `g ∈ Lᵖ` vanish almost everywhere off `K`. Let `aⱼ`, for `j ∈ s`, be `C¹` on `D`, `wⱼ`
directions, `b` continuous on `D` and `f ∈ Lᵖ(D)`, and suppose that `∑ⱼ aⱼ ∂_{wⱼ} g + b g = f`
in the sense of distributions on `D`: for every smooth `ψ` with compact support in `D`,
`-∑ⱼ ∫ (∂_{wⱼ} ψ • aⱼ g + ψ • (∂_{wⱼ} aⱼ) g) + ∫ ψ • b g = ∫ ψ • f`.
Let `ρᵢ = (φ i).normed μ` be normalized bumps with a fixed ratio of radii whose outer radii tend
to zero. Then there is a compact `K' ⊆ D` such that the smooth functions `ρᵢ ⋆ g` are eventually
supported in `K'`, they converge to `g` in `Lᵖ`, and
`∑ⱼ aⱼ ∂_{wⱼ} (ρᵢ ⋆ g) + b (ρᵢ ⋆ g)` converges to `f` in `Lᵖ(D)`. -/
theorem exists_subset_tendsto_eLpNorm_sum_apply_fderiv_convolution_sub [μ.IsAddHaarMeasure]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] [CompleteSpace F] (hp : p ≠ ∞) {D K : Set E} (hD : IsOpen D)
    (hK : IsCompact K) (hKD : K ⊆ D)
    {g : E → F} (hg : MemLp g p μ) (hgK : ∀ᵐ x ∂μ, x ∉ K → g x = 0) {ι' : Type*}
    (s : Finset ι') {a : ι' → E → F →L[ℝ] F'} (ha : ∀ j ∈ s, ContDiffOn ℝ 1 (a j) D)
    (w : ι' → E) {b : E → F →L[ℝ] F'} (hb : ContinuousOn b D) {f : E → F'}
    (hf : MemLp f p (μ.restrict D))
    (hweak : ∀ ψ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ D →
      -∑ j ∈ s, ∫ y, (fderiv ℝ ψ y (w j) • a j y (g y) +
        ψ y • fderiv ℝ (a j) y (w j) (g y)) ∂μ + ∫ y, ψ y • b y (g y) ∂μ =
          ∫ y, ψ y • f y ∂μ)
    {ι : Type*} {l : Filter ι} {φ : ι → ContDiffBump (0 : E)}
    (hφ : Tendsto (fun i ↦ (φ i).rOut) l (𝓝 0)) {R : ℝ} (hR : ∀ i, (φ i).rOut / (φ i).rIn = R) :
    ∃ K', IsCompact K' ∧ K' ⊆ D ∧
      (∀ i, ContDiff ℝ (⊤ : ℕ∞) ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g)) ∧
      (∀ᶠ i in l, tsupport ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) ⊆ K') ∧
      Tendsto (fun i ↦ eLpNorm ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g - g) p μ) l (𝓝 0) ∧
      Tendsto (fun i ↦ eLpNorm ((fun x ↦ ∑ j ∈ s,
        a j x (fderiv ℝ ((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) x (w j)) +
          b x (((φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g) x)) - f) p (μ.restrict D)) l (𝓝 0) := by
  have hfl : LocallyIntegrableOn f D μ :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable Fact.out)
  -- A cut-off `χ`, `1` near each point of `K' = cthickening (δ / 2) K` and supported in `D`.
  obtain ⟨δ, hδ, hδD⟩ := hK.exists_cthickening_subset_open hD hKD
  set K' := cthickening (δ / 2) K
  have hK'D : K' ⊆ D := (cthickening_mono (by linarith) K).trans hδD
  obtain ⟨χ, hχ, hχI, hχ1, hχc, hχt⟩ :=
    (hK.cthickening (r := δ / 2)).exists_contDiff_cutoff_eventuallyEq_one hD hK'D
  have hχle (x : E) : ‖χ x‖ ≤ 1 := by
    have := hχI (mem_range_self x)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [this.1], this.2⟩
  have hχK (x : E) (hx : x ∈ K) : χ x = 1 :=
    (hχ1 x (self_subset_cthickening K hx)).self_of_nhds
  -- The globalized coefficients `χ aⱼ` and `χ b`.
  set a' : ι' → E → F →L[ℝ] F' := fun j x ↦ χ x • a j x
  set b' : E → F →L[ℝ] F' := fun x ↦ χ x • b x
  have ha'V (j : ι') {y : E} (hy : y ∈ K') : a' j =ᶠ[𝓝 y] a j := by
    filter_upwards [hχ1 y hy] with z hz
    simp [a', hz]
  have hb'V {y : E} (hy : y ∈ K') : b' y = b y := by simp [b', (hχ1 y hy).self_of_nhds]
  have ha' (j : ι') (hj : j ∈ s) : ContDiff ℝ 1 (a' j) :=
    (ha j hj).contDiff_smul_of_tsupport_subset hD (hχ.of_le (mod_cast le_top)).contDiffOn hχt
  have ha'K (j : ι') (hj : j ∈ s) : ∃ C, LipschitzWith C (a' j) :=
    ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (hχc.smul_right (f' := a j))
      (ha' j hj) one_ne_zero
  choose! C hC using ha'K
  have hb' : Continuous b' :=
    ((contDiffOn_zero.2 hb).contDiff_smul_of_tsupport_subset hD
      (contDiffOn_zero.2 hχ.continuous.continuousOn) hχt).continuous
  obtain ⟨B, hB⟩ := (hχc.smul_right (f' := b)).exists_bound_of_continuous hb'
  have hb'm {ν : Measure E} {u : E → F} (hu : AEStronglyMeasurable u ν) :
      AEStronglyMeasurable (fun x ↦ b' x (u x)) ν := by
    simpa using (ContinuousLinearMap.id ℝ (F →L[ℝ] F')).aestronglyMeasurable_comp₂
      hb'.aestronglyMeasurable hu
  have hb'le {ν : Measure E} {u : E → F} (hu : AEStronglyMeasurable u ν) :
      eLpNorm (fun x ↦ b' x (u x)) p ν ≤ ENNReal.ofReal B * eLpNorm u p ν :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hb'm hu)
      (Eventually.of_forall fun x ↦ (b' x).le_of_opNorm_le (hB x) (u x)) p
  have hb'g : MemLp (fun x ↦ b' x (g x)) p μ :=
    hg.of_le_mul (hb'm hg.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ (b' x).le_of_opNorm_le (hB x) (g x))
  -- The right-hand side of the global equation.
  set f₀ : E → F' := D.indicator f
  have hf₀ : MemLp f₀ p μ :=
    (memLp_indicator_iff_restrict hD.measurableSet.nullMeasurableSet).2 hf
  have hχf (x : E) : χ x • f x = χ x • f₀ x := by
    by_cases hx : x ∈ D
    · simp [f₀, hx]
    · simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hχt h)]
  set F₀ : E → F' := fun x ↦ χ x • f x - b' x (g x)
  have hF₀ : MemLp F₀ p μ := by
    refine MemLp.sub ?_ hb'g
    simp_rw [hχf]
    refine hf₀.of_le_mul (c := 1)
      (hχ.continuous.aestronglyMeasurable.smul hf₀.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hχle x) (norm_nonneg _)
  -- Tau Ceti's lemma for the globalized system.
  have hlim := TauCeti.tendsto_eLpNorm_sum_apply_fderiv_convolution_sub hp s ha' hC w hg hF₀
    (weak_eq_smul_cutoff_of_weak_eq_on hgK s a w b hweak hχ hχt
      (fun x hx ↦ hχ1 x (self_subset_cthickening K hx)) hfl (hb'g.locallyIntegrable Fact.out))
    hφ hR
  -- `f` vanishes almost everywhere on `D \ K`, so `χ f = f` almost everywhere on `D`.
  have hfK := ae_eq_zero_on_sdiff_of_weak_eq hD hK.isClosed hgK s a w b hfl hweak
  -- The mollifications are eventually supported in `K'`.
  set u : ι → E → F := fun i ↦ (φ i).normed μ ⋆[lsmul ℝ ℝ, μ] g
  have hsupp : ∀ᶠ i in l, tsupport (u i) ⊆ K' := by
    filter_upwards [hφ.eventually (gt_mem_nhds (half_pos hδ))] with i hi
    exact ((φ i).tsupport_normed_convolution_subset_cthickening hK hgK).trans
      (cthickening_mono hi.le K)
  have hu (i : ι) : ContDiff ℝ (⊤ : ℕ∞) (u i) :=
    (φ i).contDiff_normed_convolution (hg.locallyIntegrable Fact.out)
  refine ⟨K', hK.cthickening, hK'D, hu, hsupp,
    TauCeti.tendsto_eLpNorm_normed_convolution_sub hp hφ hg, ?_⟩
  -- On `D`, the error is that of the global system plus `χ b (ρᵢ ⋆ g - g)`.
  set A : ι → E → F' := fun i ↦ (fun x ↦ ∑ j ∈ s, a' j x (fderiv ℝ (u i) x (w j))) - F₀
  have hdec : ∀ᶠ i in l, ((fun x ↦ ∑ j ∈ s, a j x (fderiv ℝ (u i) x (w j)) + b x (u i x)) - f)
      =ᵐ[μ.restrict D] A i + fun x ↦ b' x (u i x - g x) := by
    filter_upwards [hsupp] with i hi
    filter_upwards [ae_restrict_mem hD.measurableSet, ae_restrict_of_ae hfK] with x hxD hxf
    have key : ∑ j ∈ s, a j x (fderiv ℝ (u i) x (w j)) + b x (u i x) =
        ∑ j ∈ s, a' j x (fderiv ℝ (u i) x (w j)) + b' x (u i x) := by
      by_cases hx : x ∈ tsupport (u i)
      · simp only [hb'V (hi hx), fun j ↦ (ha'V j (hi hx)).eq_of_nhds]
      · simp [fderiv_of_notMem_tsupport (𝕜 := ℝ) hx, image_eq_zero_of_notMem_tsupport hx]
    have hχfx : χ x • f x = f x := by
      by_cases hxK : x ∈ K
      · rw [hχK x hxK, one_smul]
      · rw [hxf ⟨hxD, hxK⟩, smul_zero]
    simp only [Pi.sub_apply, Pi.add_apply, A, F₀, key, hχfx, map_sub]
    abel
  -- Both terms tend to zero in `Lᵖ(μ)`, which bounds `Lᵖ(D)`.
  have hbound : Tendsto (fun i ↦ ENNReal.LpAddConst p *
      (eLpNorm (A i) p μ + ENNReal.ofReal B * eLpNorm (u i - g) p μ)) l (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (hlim.add (ENNReal.Tendsto.const_mul
      (TauCeti.tendsto_eLpNorm_normed_convolution_sub hp hφ hg)
      (Or.inr (ENNReal.ofReal_ne_top (r := B))))) (Or.inr (ENNReal.LpAddConst_lt_top p).ne)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hdec] with i hi
  rw [eLpNorm_congr_ae hi]
  refine (eLpNorm_add_le' p).trans ?_
  gcongr
  · exact Measure.restrict_le_self
  · exact (eLpNorm_mono_measure (fun x ↦ b' x (u i x - g x)) Measure.restrict_le_self).trans
      (hb'le ((hu i).continuous.aestronglyMeasurable.sub hg.aestronglyMeasurable))

end SymplecticGeometry
