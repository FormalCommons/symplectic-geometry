/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.Complement
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Calculus.TangentCone.LevelSet

/-!
# Differences of nearby points and the tangent cone of a regular zero set

Let `N : E → F` be a map between Banach spaces with a strict derivative `L` at `x₀` that is
surjective. Banach's open mapping theorem gives `L` a controlled, possibly nonlinear, right inverse,
and with it every vector `v` lies within `C * ‖L v‖` of the kernel of `L`
(`ContinuousLinearMap.NonlinearRightInverse.infDist_ker_le`). Near `x₀` the map `N` approximates
`L` with an arbitrarily small constant (`HasStrictFDerivAt.approximates_deriv_on_nhds`), so for
every `δ > 0` there are `C` and a neighbourhood `V` of `x₀` such that for all `p, p' ∈ V`
the distance of `p - p'` to `ker L` is at most `C * ‖N p - N p'‖ + δ * ‖p - p'‖`
(`HasStrictFDerivAt.exists_infDist_sub_ker_le`).

If moreover `N x₀ = 0`, the kernel of `L` is complemented, and a set `S` agrees with the zero set
`N ⁻¹' {0}` near `x₀`, then the tangent cone of `S` at `x₀` is `ker L`: this is Tau Ceti's
`HasStrictFDerivAt.tangentConeAt_preimage_singleton` for the zero set, together with Mathlib's
`tangentConeAt_congr`, which says that the tangent cone only depends on the set near the point.
So the same bound holds with the distance to the tangent cone of `S`
(`HasStrictFDerivAt.exists_infDist_sub_tangentConeAt_le`): two nearby points of a level of `N`
differ by a vector that is close to the tangent cone of the level, relative to their distance.
-/

public section

open Filter Set Topology
open scoped NNReal

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- A continuous linear map `f` with a controlled right inverse `fsymm` moves no vector far from
its kernel: the distance of `v` to `ker f` is at most `‖fsymm‖ * ‖f v‖`. -/
theorem ContinuousLinearMap.NonlinearRightInverse.infDist_ker_le {f : E →L[𝕜] F}
    (fsymm : ContinuousLinearMap.NonlinearRightInverse f) (v : E) :
    Metric.infDist v (f.ker : Set E) ≤ fsymm.nnNorm * ‖f v‖ := by
  have hmem : v - fsymm (f v) ∈ f.ker := by
    simp [LinearMap.mem_ker, fsymm.right_inv]
  calc Metric.infDist v (f.ker : Set E) ≤ dist v (v - fsymm (f v)) :=
        Metric.infDist_le_dist_of_mem hmem
    _ = ‖fsymm (f v)‖ := by rw [dist_eq_norm, sub_sub_cancel]
    _ ≤ fsymm.nnNorm * ‖f v‖ := fsymm.bound _

namespace HasStrictFDerivAt

variable [CompleteSpace E] [CompleteSpace F] {N : E → F} {L : E →L[𝕜] F} {x₀ : E}

/-- Let `N` have a surjective strict derivative `L` at `x₀`. For every `δ > 0` there are `C ≥ 0`
and a neighbourhood `V` of `x₀` such that for all `p, p' ∈ V`, the distance of `p - p'` to the
kernel of `L` is at most `C * ‖N p - N p'‖ + δ * ‖p - p'‖`. -/
theorem exists_infDist_sub_ker_le (hN : HasStrictFDerivAt N L x₀) (hL : L.range = ⊤) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ V ∈ 𝓝 x₀, ∀ p ∈ V, ∀ p' ∈ V,
      Metric.infDist (p - p') (L.ker : Set E) ≤
        C * ‖N p - N p'‖ + δ * ‖p - p'‖ := by
  set fsymm := L.nonlinearRightInverseOfSurjective hL
  set C : ℝ := (fsymm.nnNorm : ℝ)
  have hC : 0 ≤ C := fsymm.nnNorm.coe_nonneg
  -- `N` approximates `L` near `x₀` with the constant `c = δ / (C + 1)`, so that `C * c ≤ δ`.
  have hε : 0 < δ / (C + 1) := by positivity
  set c : ℝ≥0 := (δ / (C + 1)).toNNReal
  have hc : (c : ℝ) = δ / (C + 1) := Real.coe_toNNReal _ hε.le
  have hCc : C * c ≤ δ := by
    rw [hc, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨V, hV, happrox⟩ := hN.approximates_deriv_on_nhds (Or.inr (Real.toNNReal_pos.2 hε))
  refine ⟨C, hC, V, hV, fun p hp p' hp' ↦ ?_⟩
  have hLv : ‖L (p - p')‖ ≤ ‖N p - N p'‖ + c * ‖p - p'‖ := by
    calc ‖L (p - p')‖ = ‖(N p - N p') - (N p - N p' - L (p - p'))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖N p - N p'‖ + ‖N p - N p' - L (p - p')‖ := norm_sub_le _ _
      _ ≤ ‖N p - N p'‖ + c * ‖p - p'‖ := by gcongr; exact happrox p hp p' hp'
  calc Metric.infDist (p - p') (L.ker : Set E) ≤ C * ‖L (p - p')‖ :=
        fsymm.infDist_ker_le _
    _ ≤ C * (‖N p - N p'‖ + c * ‖p - p'‖) := by gcongr
    _ = C * ‖N p - N p'‖ + (C * c) * ‖p - p'‖ := by ring
    _ ≤ C * ‖N p - N p'‖ + δ * ‖p - p'‖ := by gcongr

/-- Let `N` have a surjective strict derivative `L` at `x₀` with complemented kernel, let
`N x₀ = 0`, and let `S` agree with the zero set of `N` near `x₀`. For every `δ > 0` there are
`C ≥ 0` and a neighbourhood `V` of `x₀` such that for all `p, p' ∈ V`, the distance of `p - p'` to
the tangent cone of `S` at `x₀` is at most `C * ‖N p - N p'‖ + δ * ‖p - p'‖`.

That tangent cone is `ker L`, by Tau Ceti's `HasStrictFDerivAt.tangentConeAt_preimage_singleton`
and `tangentConeAt_congr`; the bound is then `exists_infDist_sub_ker_le`. The kernel is
complemented when `F` is finite-dimensional
(`ContinuousLinearMap.ker_closedComplemented_of_finiteDimensional_range`). -/
theorem exists_infDist_sub_tangentConeAt_le (hN : HasStrictFDerivAt N L x₀) (hL : L.range = ⊤)
    (hker : L.ker.ClosedComplemented) (hN₀ : N x₀ = 0) {S : Set E}
    (hS : S =ᶠ[𝓝 x₀] N ⁻¹' {0}) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ V ∈ 𝓝 x₀, ∀ p ∈ V, ∀ p' ∈ V,
      Metric.infDist (p - p') (tangentConeAt 𝕜 S x₀) ≤
        C * ‖N p - N p'‖ + δ * ‖p - p'‖ := by
  have hcone : tangentConeAt 𝕜 S x₀ = (L.ker : Set E) := by
    rw [tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEqSet.2 hS), ← hN₀,
      hN.tangentConeAt_preimage_singleton hL hker]
  rw [hcone]
  exact hN.exists_infDist_sub_ker_le hL hδ

end HasStrictFDerivAt
