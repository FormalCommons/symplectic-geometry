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
compact set.

## Main results

* `TendstoUniformlyOn.tendsto_setIntegral`: if `gₙ → f` uniformly on a set `S` of finite measure,
  then `∫ y in S, gₙ y ∂μ → ∫ y in S, f y ∂μ`.
* `TendstoLocallyUniformlyOn.tendsto_setIntegral_of_subset_isCompact`: if `gₙ → f` locally
  uniformly on `U`, the set integrals over a set `S` of finite measure inside a compact subset of
  `U` converge.

## Proof

Uniform convergence on `S` sends the lower integrals of `‖gₙ - f‖ₑ` over `S` to `0` (Tau Ceti's
`TendstoUniformlyOn.tendsto_setLIntegral_enorm_sub`), which is `L¹` convergence on `S`, and
Mathlib's `MeasureTheory.tendsto_integral_of_L1` turns it into convergence of the integrals.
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

end
