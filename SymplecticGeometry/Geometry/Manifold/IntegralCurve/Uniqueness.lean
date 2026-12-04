/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# Uniqueness of integral curves of two fields that agree where the curves meet

Let `γ` and `δ` be integral curves on all of `ℝ` of vector fields `v` and `w`, which agree at a
time `t₀`. If, at each time `t` of a preconnected set `s ∋ t₀` at which they agree, the field `w`
is `C¹` at `γ t` and `v = w` near `γ t`, then `γ = δ` on `s`
(`IsMIntegralCurve.eqOn_of_isPreconnected_of_eventuallyEq`). Nothing is asked of `v` and `w` away
from the common points, which need not be known in advance.

The set of times in `s` at which the curves agree is closed in `s`. It is open in `s`: near a time
at which they agree, both are integral curves of `w` on a small interval, so they agree there by
Tau Ceti's `IsMIntegralCurveOn.eventuallyEq_of_isPreconnected`. The proof follows that of Tau
Ceti's `IsMIntegralCurveOn.eqOn_of_isPreconnected`, for a single field.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], for the uniqueness of integral curves.
-/

public section

open Filter Set Topology
open scoped Manifold

namespace IsMIntegralCurve

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v w : (x : M) → TangentSpace I x} {γ δ : ℝ → M}

/-- **Integral curves of fields that agree near their common points.** Let `γ` and `δ` be
integral curves of `v` and `w` that agree at a time `t₀` of a preconnected set `s`. If, at each
time `t ∈ s` with `γ t = δ t`, the field `w` is `C¹` at `γ t` and `v = w` near `γ t`, then `γ`
and `δ` agree on `s`. -/
theorem eqOn_of_isPreconnected_of_eventuallyEq [T2Space M] {s : Set ℝ} {t₀ : ℝ}
    (hγ : IsMIntegralCurve γ v) (hδ : IsMIntegralCurve δ w) (hs : IsPreconnected s)
    (ht₀ : t₀ ∈ s) (heq : γ t₀ = δ t₀)
    (hw : ∀ t ∈ s, γ t = δ t →
      ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)) (γ t) ∧
        v =ᶠ[𝓝 (γ t)] w) :
    EqOn γ δ s := by
  let : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have hopen : IsOpen {t : s | γ t = δ t} := by
    refine isOpen_iff_mem_nhds.2 fun t ht ↦ ?_
    obtain ⟨hwc, hvw⟩ := hw t t.property ht
    -- Near `t`, the curve `γ` is an integral curve of `w` too.
    have hγw : IsMIntegralCurveAt γ w t := by
      filter_upwards [hγ.continuous.continuousAt.eventually hvw] with r hr
      have h := hγ r
      rwa [hr] at h
    obtain ⟨ε, hε, hγε⟩ := isMIntegralCurveAt_iff'.1 hγw
    have he := hγε.eventuallyEq_of_isPreconnected (hδ.isMIntegralCurveOn _)
      (convex_ball t.val ε).isPreconnected (Metric.mem_ball_self hε) hwc ht
    rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds _ hε)] at he
    exact (continuous_subtypeVal.tendsto t).eventually he
  have hall := IsClopen.eq_univ (s := {t : s | γ t = δ t})
    ⟨isClosed_eq (hγ.continuous.comp continuous_subtypeVal)
      (hδ.continuous.comp continuous_subtypeVal), hopen⟩ ⟨⟨t₀, ht₀⟩, heq⟩
  exact fun t ht ↦ eq_univ_iff_forall.mp hall ⟨t, ht⟩

end IsMIntegralCurve

end
