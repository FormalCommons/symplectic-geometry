/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.Flow.Locality
import TauCeti.Geometry.Manifold.IntegralCurve.Basic

/-!
# Stable sets of the global flows of two fields that agree along one of them

Let `v` and `w` be complete `C¹` vector fields on a Hausdorff boundaryless manifold, with global
flows `φ` and `ψ` (`TauCeti.globalFlow`). This file compares their orbits and stable sets where
the fields agree.

## Main results

* `TauCeti.globalFlow_apply_eq_of_forall_eq`: if `w = v` at every point of the `φ`-orbit of `x`,
  then the `ψ`-orbit of `x` is the `φ`-orbit of `x`, since that orbit is an integral curve of `w`.
* `TauCeti.stableSet_globalFlow_eq_of_eqOn`: if `w = v` on the stable set of `p` for `φ` and on
  a neighbourhood of `p`, then `p` has the same stable set for `ψ` as for `φ`.

## Implementation notes

The `φ`-orbits in the stable set of `p` stay in it, so by the first result they are `ψ`-orbits;
this gives one inclusion, and shows that each point of the stable set has the same orbit for both
flows. Conversely, a `ψ`-orbit that tends to `p` stays, from some time `T` on, in an open set
around `p` on which the fields agree, so from time `T` on it is a `φ`-orbit
(`TauCeti.flowOf_eq_of_eqOn`). Its point at time `T` then lies in the stable set of `p` for `φ`,
where the two orbits agree for all times, so the starting point lies there too.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 9 (uniqueness of integral curves)
-/

public section

open Filter Set
open scoped Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  [BoundarylessManifold I M]
  {v w : (x : M) → TangentSpace I x}
  (hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
  (hvc : IsCompleteVectorField v)
  (hw : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, w y⟩ : TangentBundle I M)))
  (hwc : IsCompleteVectorField w)
include hv hvc hw hwc

/-- **Orbits along which two fields agree.** If the complete field `w` agrees with the complete
field `v` at every point of the orbit of `x` under the flow of `v`, then the orbit of `x` under
the flow of `w` is the same: the two flows agree at `x` at all times. -/
theorem globalFlow_apply_eq_of_forall_eq {x : M}
    (hvw : ∀ t, w (globalFlow v hv hvc t x) = v (globalFlow v hv hvc t x)) (t : ℝ) :
    globalFlow w hw hwc t x = globalFlow v hv hvc t x := by
  have hγ : IsMIntegralCurve (fun s ↦ globalFlow v hv hvc s x) w :=
    (isMIntegralCurve_congr_vectorField fun s ↦ (hvw s).symm).1
      (isMIntegralCurve_globalFlow hv hvc x)
  simpa only [Flow.map_zero_apply] using globalFlow_eq_of_isMIntegralCurve hw hwc hγ t

/-- **Stable sets of two fields that agree along one of them.** Let `v` and `w` be complete `C¹`
fields. If `w = v` at every point of the stable set of `p` under the flow of `v`, and on a
neighbourhood of `p`, then the stable set of `p` under the flow of `w` is that under the flow of
`v`. -/
theorem stableSet_globalFlow_eq_of_eqOn {p : M}
    (hvw : EqOn w v (Flow.stableSet (globalFlow v hv hvc) p)) (hp : w =ᶠ[𝓝 p] v) :
    Flow.stableSet (globalFlow w hw hwc) p = Flow.stableSet (globalFlow v hv hvc) p := by
  set φ := globalFlow v hv hvc
  set ψ := globalFlow w hw hwc
  -- On the stable set of `p` for `φ`, the two flows have the same orbits.
  have horbit : ∀ x ∈ Flow.stableSet φ p, ∀ t, ψ t x = φ t x := fun x hx ↦
    globalFlow_apply_eq_of_forall_eq hv hvc hw hwc fun t ↦
      hvw ((Flow.apply_mem_stableSet_iff φ t).2 hx)
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦
    Flow.mem_stableSet.2 ((Flow.mem_stableSet.1 hx).congr fun t ↦ (horbit x hx t).symm)
  -- From some time `T` on, the `ψ`-orbit of `x` stays in an open set `U` where `w = v`.
  obtain ⟨U, hUvw, hU, hpU⟩ := eventually_nhds_iff.1 hp
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((Flow.mem_stableSet.1 hx).eventually (hU.mem_nhds hpU))
  have hTU : ∀ s, 0 ≤ s → ψ s (ψ T x) ∈ U := fun s hs ↦ by
    rw [← Flow.map_add]
    exact hT _ (by linarith)
  -- So from time `T` on it is a `φ`-orbit.
  have hφψ : ∀ s, 0 ≤ s → φ s (ψ T x) = ψ s (ψ T x) := fun s hs ↦ by
    have hmaps : MapsTo (fun r ↦ flowOf w r (ψ T x)) (uIcc 0 s) U := fun r hr ↦ by
      rw [uIcc_of_le hs] at hr
      rw [flowOf_eq_globalFlow hw hwc]
      exact hTU r hr.1
    have h := (flowOf_eq_of_eqOn hw hv hU (fun z hz ↦ (hUvw z hz).symm)
      (hwc.mem_flowDomain s _) hmaps).2
    rwa [flowOf_eq_globalFlow hv hvc, flowOf_eq_globalFlow hw hwc] at h
  have hy : ψ T x ∈ Flow.stableSet φ p := by
    refine Flow.mem_stableSet.2
      ((Flow.mem_stableSet.1 ((Flow.apply_mem_stableSet_iff ψ T).2 hx)).congr' ?_)
    filter_upwards [eventually_ge_atTop 0] with s hs
    exact (hφψ s hs).symm
  have hxy : φ (-T) (ψ T x) = x := by
    rw [← horbit _ hy, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  rw [← hxy]
  exact (Flow.apply_mem_stableSet_iff φ (-T)).2 hy

end TauCeti
