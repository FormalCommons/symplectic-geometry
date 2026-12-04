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

Let `γ` and `δ` be integral curves on a preconnected set `s` of vector fields `v` and `w`, which
agree at a time `t₀ ∈ s`. If, at each time `t ∈ s` at which they agree, the field `w` is `C¹` at
`γ t` and `v = w` near `γ t`, then `γ = δ` on `s`
(`IsMIntegralCurveOn.eqOn_of_isPreconnected_of_eventuallyEq`). Nothing is asked of `v` and `w`
away from the common points, which need not be known in advance.

The set of times in `s` at which the curves agree is closed in `s`. It is open in `s`: near a time
at which they agree, both are integral curves of `w` on a small piece of `s`, so they agree there
by Tau Ceti's `IsMIntegralCurveOn.eventuallyEq_of_isPreconnected`. The proof follows that of Tau
Ceti's `IsMIntegralCurveOn.eqOn_of_isPreconnected`, for a single field.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], for the uniqueness of integral curves.
-/

public section

open Filter Set Topology
open scoped Manifold

namespace IsMIntegralCurveOn

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {v w : (x : M) → TangentSpace I x} {γ δ : ℝ → M}

/-- **Integral curves of fields that agree near their common points.** Let `γ` and `δ` be
integral curves of `v` and `w` on a preconnected set `s` that agree at a time `t₀ ∈ s`. If, at
each time `t ∈ s` with `γ t = δ t`, the field `w` is `C¹` at `γ t` and `v = w` near `γ t`, then
`γ` and `δ` agree on `s`. -/
theorem eqOn_of_isPreconnected_of_eventuallyEq [T2Space M] {s : Set ℝ} {t₀ : ℝ}
    (hγ : IsMIntegralCurveOn γ v s) (hδ : IsMIntegralCurveOn δ w s) (hs : IsPreconnected s)
    (ht₀ : t₀ ∈ s) (heq : γ t₀ = δ t₀)
    (hw : ∀ t ∈ s, γ t = δ t →
      ContMDiffAt I I.tangent 1 (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)) (γ t) ∧
        v =ᶠ[𝓝 (γ t)] w) :
    EqOn γ δ s := by
  let : PreconnectedSpace s := isPreconnected_iff_preconnectedSpace.mp hs
  have hopen : IsOpen {t : s | γ t = δ t} := by
    refine isOpen_iff_mem_nhds.2 fun t ht ↦ ?_
    obtain ⟨hwc, hvw⟩ := hw t t.property ht
    -- Near `t` in `s`, the curve `γ` runs where `v = w`, so it is an integral curve of `w` there.
    obtain ⟨ε, hε, hγε⟩ := Metric.mem_nhdsWithin_iff.1
      ((hγ.continuousWithinAt t.property).tendsto.eventually hvw)
    have hγw : IsMIntegralCurveOn γ w (s ∩ Metric.ball t.val ε) := fun r hr ↦ by
      have h := hγ.mono inter_subset_left r hr
      rwa [show v (γ r) = w (γ r) from hγε ⟨hr.2, hr.1⟩] at h
    have he := hγw.eventuallyEq_of_isPreconnected (hδ.mono inter_subset_left)
      (hs.ordConnected.inter (convex_ball t.val ε).ordConnected).isPreconnected
      ⟨t.property, Metric.mem_ball_self hε⟩ hwc ht
    rw [nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hε))] at he
    rw [nhds_subtype_eq_comap_nhdsWithin]
    exact preimage_mem_comap he
  have hall := IsClopen.eq_univ (s := {t : s | γ t = δ t})
    ⟨isClosed_eq hγ.continuousOn.domRestrict hδ.continuousOn.domRestrict, hopen⟩
    ⟨⟨t₀, ht₀⟩, heq⟩
  exact fun t ht ↦ eq_univ_iff_forall.mp hall ⟨t, ht⟩

end IsMIntegralCurveOn

end
