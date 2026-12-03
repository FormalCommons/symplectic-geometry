/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Convolution
public import TauCeti.Analysis.PDE.HeatKernel.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import SymplecticGeometry.Analysis.Calculus.ContDiff.Convolution

/-!
# Heat-kernel smoothing approximates a compactly supported map in `C^N`

Let `E` be a finite-dimensional real inner product space and `h : E → F` a compactly supported
`C^N` map. For every time `t`, each derivative of order `k ≤ N` of the heat-kernel smoothing
`K_t ⋆ h` is the smoothing of the `k`-th derivative of `h`. Each such derivative of `h` is
continuous with compact support, hence bounded and uniformly continuous, so Tau Ceti's
approximate-identity theorem `TauCeti.tendstoUniformly_heatKernel_convolution` makes
`K_t ⋆ h` converge to `h` as `t → 0⁺`, uniformly on `E` together with all these derivatives.

The argument is that of Tau Ceti's
`HasCompactSupport.tendstoUniformly_iteratedFDeriv_normed_convolution`, for normalized bump
mollifiers, with the heat kernel in their place. The derivative formula is the case of the heat
kernel of `HasCompactSupport.iteratedFDeriv_lsmul_convolution_right`.

## Main results

* `TauCeti.iteratedFDeriv_heatKernel_convolution_right`: `Dᵏ (K_t ⋆ h) = K_t ⋆ Dᵏ h`.
* `TauCeti.tendstoUniformly_iteratedFDeriv_heatKernel_convolution`: `Dᵏ (K_t ⋆ h) → Dᵏ h`
  uniformly on `E` as `t → 0⁺`, for each `k ≤ N`.
* `TauCeti.eventually_norm_iteratedFDeriv_heatKernel_convolution_sub_lt`: for `ε > 0`, every
  `t > 0` close enough to `0` makes all derivatives of order at most `r` `ε`-close everywhere.
* `TauCeti.exists_pos_norm_iteratedFDeriv_heatKernel_convolution_sub_lt`: for `ε > 0` there is
  one `t > 0` at which all derivatives of order at most `r` are `ε`-close everywhere.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
* L. C. Evans, *Partial Differential Equations*, Section 2.3.1, Theorem 1.
-/

public section

noncomputable section

namespace TauCeti

open ContinuousLinearMap Filter MeasureTheory Set Topology
open scoped Convolution

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {h : E → F} {N : ℕ∞}

/-- For a compactly supported `C^N` map `h` and `k ≤ N`, the `k`-th derivative of the heat-kernel
smoothing `K_t ⋆ h` is the smoothing `K_t ⋆ Dᵏ h` of the `k`-th derivative of `h`. -/
theorem iteratedFDeriv_heatKernel_convolution_right (hhc : HasCompactSupport h)
    (hh : ContDiff ℝ N h) (t : ℝ) {k : ℕ} (hk : k ≤ N) :
    iteratedFDeriv ℝ k (heatKernel t ⋆ h) = heatKernel t ⋆ iteratedFDeriv ℝ k h :=
  hhc.iteratedFDeriv_lsmul_convolution_right
    (contDiff_heatKernel (k := 0) t).continuous.locallyIntegrable hh hk

variable [CompleteSpace F]

/-- For a compactly supported `C^N` map `h` and `k ≤ N`, the `k`-th derivative of the heat-kernel
smoothing `K_t ⋆ h` converges to that of `h` uniformly on `E` as `t → 0⁺`. -/
theorem tendstoUniformly_iteratedFDeriv_heatKernel_convolution (hhc : HasCompactSupport h)
    (hh : ContDiff ℝ N h) {k : ℕ} (hk : k ≤ N) :
    TendstoUniformly (fun t ↦ iteratedFDeriv ℝ k (heatKernel t ⋆ h)) (iteratedFDeriv ℝ k h)
      (𝓝[>] 0) := by
  have hc : Continuous (iteratedFDeriv ℝ k h) :=
    hh.continuous_iteratedFDeriv (by exact_mod_cast hk)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support (hhc.iteratedFDeriv k)
  simp_rw [iteratedFDeriv_heatKernel_convolution_right hhc hh _ hk]
  simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup] using
    tendstoUniformly_heatKernel_convolution
      (BoundedContinuousFunction.ofNormedAddCommGroup _ hc C hC)
      ((hhc.iteratedFDeriv k).uniformContinuous_of_continuous hc)

/-- For a compactly supported `C^r` map `h` and `ε > 0`, for every time `t > 0` close enough
to `0`, every derivative of order at most `r` of the heat-kernel smoothing `K_t ⋆ h` is within `ε`
of the corresponding derivative of `h`, at every point of `E`. -/
theorem eventually_norm_iteratedFDeriv_heatKernel_convolution_sub_lt (hhc : HasCompactSupport h)
    {r : ℕ} (hh : ContDiff ℝ r h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ≤ r, ∀ x,
      ‖iteratedFDeriv ℝ i (heatKernel t ⋆ h) x - iteratedFDeriv ℝ i h x‖ < ε := by
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i ∈ Finset.range (r + 1), ∀ x,
      ‖iteratedFDeriv ℝ i (heatKernel t ⋆ h) x - iteratedFDeriv ℝ i h x‖ < ε := by
    refine (Finset.eventually_all _).2 fun i hi ↦ ?_
    have hi : (i : ℕ∞) ≤ r := by exact_mod_cast Finset.mem_range_succ_iff.1 hi
    filter_upwards [Metric.tendstoUniformly_iff.1
      (tendstoUniformly_iteratedFDeriv_heatKernel_convolution hhc hh hi) ε hε] with t ht x
    rw [← dist_eq_norm, dist_comm]
    exact ht x
  filter_upwards [hev] with t ht i hi using ht i (Finset.mem_range_succ_iff.2 hi)

/-- For a compactly supported `C^r` map `h` and `ε > 0`, there is a time `t > 0` at which every
derivative of order at most `r` of the heat-kernel smoothing `K_t ⋆ h` is within `ε` of the
corresponding derivative of `h`, at every point of `E`. -/
theorem exists_pos_norm_iteratedFDeriv_heatKernel_convolution_sub_lt (hhc : HasCompactSupport h)
    {r : ℕ} (hh : ContDiff ℝ r h) {ε : ℝ} (hε : 0 < ε) :
    ∃ t > 0, ∀ i ≤ r, ∀ x,
      ‖iteratedFDeriv ℝ i (heatKernel t ⋆ h) x - iteratedFDeriv ℝ i h x‖ < ε :=
  ((eventually_norm_iteratedFDeriv_heatKernel_convolution_sub_lt hhc hh hε).and
    self_mem_nhdsWithin).exists.imp fun _ h ↦ ⟨h.2, h.1⟩

end TauCeti

end
