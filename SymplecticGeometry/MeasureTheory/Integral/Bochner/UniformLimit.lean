/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.MeasureTheory.Integral.Bochner.Convergence

/-!
# Set integrals of uniform and locally uniform limits

If functions converge uniformly on a set of finite measure, their integrals over that set
converge. Unlike Tau Ceti's `TendstoUniformlyOn.tendsto_setIntegral_of_continuousOn`, nothing
here asks for continuity: the functions need only be integrable on the set, and the limit almost
everywhere strongly measurable there. Locally uniform convergence on a set `U` is uniform on each
compact subset of `U`, which gives the same conclusion for sets of finite measure inside such a
compact set. Functions that tend to `0` uniformly on a set of finite measure have set integrals
tending to `0` with no integrability hypothesis at all.

## Main results

* `TendstoUniformlyOn.tendsto_setIntegral`: if `gₙ → f` uniformly on a set `S` of finite measure,
  then `∫ y in S, gₙ y ∂μ → ∫ y in S, f y ∂μ`.
* `TendstoLocallyUniformlyOn.tendsto_setIntegral_of_subset_isCompact`: if `gₙ → f` locally
  uniformly on `U`, the set integrals over a set `S` of finite measure inside a compact subset of
  `U` converge.
* `TendstoUniformlyOn.tendsto_setIntegral_nhds_zero`: if `gₙ → 0` uniformly on a set `S` of finite
  measure, then `∫ y in S, gₙ y ∂μ → 0`.

## Proof

Uniform convergence on `S` sends the lower integrals of `‖gₙ - f‖ₑ` over `S` to `0` (Tau Ceti's
`TendstoUniformlyOn.tendsto_setLIntegral_enorm_sub`), which is `L¹` convergence on `S`, and
Mathlib's `MeasureTheory.tendsto_integral_of_L1` turns it into convergence of the integrals.

For the limit `0`, a bound `‖gₙ‖ ≤ ε` on `S` bounds `‖∫ y in S, gₙ y ∂μ‖` by `ε μ(S)`
(`MeasureTheory.norm_setIntegral_le_of_norm_le_const`), whether or not `gₙ` is integrable. This
adapts the proof of Mathlib's `TendstoUniformlyOn.tendsto_intervalIntegral_nhds_zero` from
interval integrals to set integrals over a set of finite measure.
-/

public section

open Filter MeasureTheory Topology

/-- **Set integrals pass to uniform limits.** If `gₙ → f` uniformly on a set `S` of finite
measure, `f` is almost everywhere strongly measurable on `S` and the `gₙ` are eventually
integrable on `S`, then `∫ y in S, gₙ y ∂μ → ∫ y in S, f y ∂μ`. -/
theorem TendstoUniformlyOn.tendsto_setIntegral {X G ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure X} {l : Filter ι}
    {g : ι → X → G} {f : X → G} {S : Set X} (h : TendstoUniformlyOn g f l S)
    (hS : μ S ≠ ⊤) (hf : AEStronglyMeasurable f (μ.restrict S))
    (hg : ∀ᶠ n in l, IntegrableOn (g n) S μ) :
    Tendsto (fun n ↦ ∫ y in S, g n y ∂μ) l (𝓝 (∫ y in S, f y ∂μ)) :=
  tendsto_integral_of_L1 f hf hg (h.tendsto_setLIntegral_enorm_sub hS)

/-- **Set integrals pass to locally uniform limits on compact sets.** If `gₙ → f` locally
uniformly on a set `U`, and `S` is a set of finite measure contained in a compact set
`K ⊆ U`, such that `f` is almost everywhere strongly measurable on `S` and the `gₙ` are
eventually integrable on `S`, then `∫ y in S, gₙ y ∂μ → ∫ y in S, f y ∂μ`. -/
theorem TendstoLocallyUniformlyOn.tendsto_setIntegral_of_subset_isCompact
    {X G ι : Type*} [TopologicalSpace X] [MeasurableSpace X] [NormedAddCommGroup G]
    [NormedSpace ℝ G] {μ : Measure X} {l : Filter ι} {g : ι → X → G} {f : X → G}
    {U K S : Set X} (h : TendstoLocallyUniformlyOn g f l U) (hKU : K ⊆ U)
    (hK : IsCompact K) (hSK : S ⊆ K) (hS : μ S ≠ ⊤) (hf : AEStronglyMeasurable f (μ.restrict S))
    (hg : ∀ᶠ n in l, IntegrableOn (g n) S μ) :
    Tendsto (fun n ↦ ∫ y in S, g n y ∂μ) l (𝓝 (∫ y in S, f y ∂μ)) :=
  (((h.mono hKU).tendstoUniformlyOn hK).mono hSK).tendsto_setIntegral hS hf hg

/-- **Set integrals of uniformly small functions tend to zero.** If `gₙ → 0` uniformly on a set
`S` of finite measure, then `∫ y in S, gₙ y ∂μ → 0`. The `gₙ` need not be integrable or
measurable. This is the set-integral analogue of Mathlib's
`TendstoUniformlyOn.tendsto_intervalIntegral_nhds_zero`. -/
theorem TendstoUniformlyOn.tendsto_setIntegral_nhds_zero {X G ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {μ : Measure X} {l : Filter ι}
    {g : ι → X → G} {S : Set X} (h : TendstoUniformlyOn g 0 l S) (hS : μ S ≠ ⊤) :
    Tendsto (fun n ↦ ∫ y in S, g n y ∂μ) l (𝓝 0) := by
  set M := μ.real S
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h (ε / (M + 1)) (by positivity)] with n hn
  calc ‖∫ y in S, g n y ∂μ‖
      ≤ ε / (M + 1) * M := norm_setIntegral_le_of_norm_le_const hS.lt_top
        fun y hy ↦ by simpa using (hn y hy).le
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (lt_add_one M) hε

end
