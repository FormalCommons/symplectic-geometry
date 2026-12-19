/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.SMul
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Multipliers tending to one on order-zero Sobolev sections

Let `A` be a finite bundle atlas of a vector bundle `V` over a manifold `M` modelled on a
nontrivial finite-dimensional inner product space `E`, let `μ` be an additive Haar measure on `E`,
and let `1 ≤ p < ∞`. Tau Ceti's `TauCeti.SobolevSection.contMDiffSMulL` multiplies an element of
`W^{k,p}(V)` by a smooth function. This file shows that at order zero, multiplication by smooth
functions `φ n` that are eventually bounded along the filter, uniformly in `x`, and that tend to
one at every point outside a countable set, converges to the identity pointwise on `L^p(V)`
(`TauCeti.SobolevSection.tendsto_contMDiffSMulL_of_tendsto_one`).

The norm of an element of the Sobolev sections is at most the sum of the norms of its chart
components (`TauCeti.SectionChartData.norm_le_sum_of_norm_le`), and at order zero a component is
an `L^p` function on the chart image. There the components of `φ n • w - w` are those of `w`
multiplied by `φ n ∘ (chart i).symm - 1` (`TauCeti.SobolevSection.value_contMDiffSMulL_ae`), and
Tau Ceti's dominated convergence theorem for multipliers tending to one,
`TauCeti.tendsto_eLpNorm_smul_sub_of_ae_tendsto_one`, applies: the chart image of a countable
set is countable, hence null, since a Haar measure on a nontrivial space has no atoms.

The nontriviality of `E` is needed: on the zero space a Haar measure is a positive multiple of a
point mass, so a single point outside which the `φ n` tend to one carries mass.
-/

public section

open Filter Topology MeasureTheory Module Bundle
open scoped Manifold ContDiff ENNReal

namespace TauCeti

namespace SobolevSection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {A : FiniteBundleAtlas E M F V} {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Multipliers tending to one off a countable set.** Let `E` be nontrivial and `p < ∞`. If
the smooth functions `φ n` are eventually bounded by `C` along `l`, uniformly in `x`, and
`φ n x → 1` for every `x` outside a countable set `Z`, then `φ n • w → w` in `L^p(V)` for every
order-zero Sobolev section `w`. -/
theorem tendsto_contMDiffSMulL_of_tendsto_one [Nontrivial E] (hp : p ≠ ⊤) {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {φ : ι → M → ℝ}
    (hφ : ∀ n, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (φ n)) {C : ℝ} (hC : ∀ᶠ n in l, ∀ x, |φ n x| ≤ C)
    {Z : Set M} (hZ : Z.Countable) (hlim : ∀ x ∉ Z, Tendsto (fun n ↦ φ n x) l (𝓝 1))
    (w : SobolevSection A μ p 0) :
    Tendsto (fun n ↦ contMDiffSMulL A μ p 0 (hφ n) w) l (𝓝 w) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ A.sectionChartData.norm_le_sum_of_norm_le μ p 0 fun i j ↦ le_rfl) ?_
  suffices H : ∀ (i : Fin A.sectionChartData.n) j, Tendsto (fun n ↦
      ‖(contMDiffSMulL A μ p 0 (hφ n) w : A.sectionChartData.SobolevData μ p 0) i j -
        (w : A.sectionChartData.SobolevData μ p 0) i j‖) l (𝓝 0) by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin A.sectionChartData.n)) fun i _ ↦
      tendsto_finsetSum (Finset.univ : Finset (Fin (finrank ℝ F))) fun j _ ↦ H i j
    simp only [Finset.sum_const_zero] at this
    refine this.congr fun n ↦ ?_
    simp only [Submodule.coe_sub, Pi.sub_apply]
  intro i j
  set g := (w : A.sectionChartData.SobolevData μ p 0) i j
  -- The chart image of `Z` is countable, hence null.
  have hnull : μ ((A.chart i) '' Z) = 0 := (hZ.image _).measure_zero μ
  have hae : ∀ᵐ y ∂μ.restrict (A.image i),
      Tendsto (fun n ↦ φ n ((A.chart i).symm y)) l (𝓝 1) := by
    filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull),
      ae_restrict_mem (A.image i).isOpen.measurableSet] with y hyZ hy
    refine hlim _ fun hZy ↦ hyZ ⟨_, hZy, ?_⟩
    exact (A.chart i).right_inv ((A.image_subset_target_inter_preimage_baseSet i hy).1)
  have hmeas : ∀ n, AEStronglyMeasurable (fun y ↦ φ n ((A.chart i).symm y))
      (μ.restrict (A.image i)) := fun n ↦
    ((A.contDiffOn_comp_chart_symm (hφ n) i).continuousOn.mono
      fun _ hy ↦ (A.image_subset_target_inter_preimage_baseSet i hy).1).aestronglyMeasurable
        (A.image i).isOpen.measurableSet
  have h := tendsto_eLpNorm_smul_sub_of_ae_tendsto_one hp (Lp.memLp (Wkp.value 0 g))
    (.of_forall hmeas) (C := C) (hC.mono fun n hn ↦ .of_forall fun y ↦ hn _) hae
  have h' := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  refine h'.congr' (.of_forall fun n ↦ ?_)
  dsimp only [Function.comp_apply]
  -- At order zero a component is its `Lᵖ` value (`Wkp.value_zero`), with the same norm.
  rw [← Wkp.value_zero
    ((_ : A.sectionChartData.SobolevData μ p 0) i j - g), Wkp.value_sub, Lp.norm_def]
  refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
  filter_upwards [Lp.coeFn_sub (Wkp.value 0 _) (Wkp.value 0 g),
    value_contMDiffSMulL_ae (hφ n) w i j] with y h₁ h₂
  rw [h₁, Pi.sub_apply, Pi.sub_apply, h₂, smul_eq_mul]

end SobolevSection

end TauCeti

end
