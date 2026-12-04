/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import SymplecticGeometry.Geometry.Manifold.Flow.Basic

/-!
# Stable sets of the global flows of two fields that agree along one of them

Let `v` and `w` be complete `C¹` vector fields on a Hausdorff boundaryless manifold, with global
flows `φ` and `ψ` (`TauCeti.globalFlow`). This file compares their orbits and stable sets where
the fields agree.

## Main results

* `TauCeti.globalFlow_apply_eq_of_forall_eq`: if `w = v` along the `φ`-orbit of `x` over a
  preconnected set `s` of times containing `0`, then the `ψ`-orbit and the `φ`-orbit of `x` agree
  at the times in `s`, since that piece of the `φ`-orbit is an integral curve of `w` on `s`.
* `TauCeti.stableSet_globalFlow_eq_of_eqOn`: if `w = v` on the stable set of `p` for `φ` and on
  a neighbourhood of `p`, then `p` has the same stable set for `ψ` as for `φ`.

## Implementation notes

The first result is `IsMIntegralCurveOn.globalFlow_sub_eq` for the `φ`-orbit seen as an
integral curve of `w`. The `φ`-orbits in the stable set of `p` stay in it, so by the first result
they are `ψ`-orbits; this gives one inclusion, and shows that each point of the stable set has the
same orbit for both flows. Conversely, a `ψ`-orbit that tends to `p` stays, from some time `T` on,
in a neighbourhood of `p` on which the fields agree, so on `[T, ∞)` it is an integral curve of `v`,
hence a `φ`-orbit (`IsMIntegralCurveOn.globalFlow_sub_eq_Ici`). Its point at time `T` then lies in
the stable set of `p` for `φ` (`Flow.tendsto_atTop_iff_mem_stableSet_of_eqOn`), where the two
orbits agree for all times, so the starting point lies there too.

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

/-- **Orbits along which two fields agree.** Let `s` be a preconnected set of times containing
`0`. If the complete field `w` agrees with the complete field `v` at every point `φ t x`, `t ∈ s`,
of the orbit of `x` under the flow `φ` of `v`, then the flow of `w` agrees with `φ` at `x` at
every time in `s`. -/
theorem globalFlow_apply_eq_of_forall_eq {x : M} {s : Set ℝ} {t : ℝ} (hs : IsPreconnected s)
    (h0 : 0 ∈ s) (hvw : ∀ t ∈ s, w (globalFlow v hv hvc t x) = v (globalFlow v hv hvc t x))
    (ht : t ∈ s) :
    globalFlow w hw hwc t x = globalFlow v hv hvc t x := by
  have hγ : IsMIntegralCurveOn (fun r ↦ globalFlow v hv hvc r x) w s := fun r hr ↦ by
    rw [hvw r hr]
    exact (isMIntegralCurve_globalFlow hv hvc x).isMIntegralCurveOn s r hr
  simpa only [sub_zero, Flow.map_zero_apply] using hγ.globalFlow_sub_eq hw hwc hs h0 ht

/-- **Stable sets of two fields that agree along one of them.** Let `v` and `w` be complete `C¹`
fields. If `w = v` at every point of the stable set of `p` under the flow of `v`, and on a
neighbourhood of `p`, then the stable set of `p` under the flow of `w` is that under the flow of
`v`. -/
theorem stableSet_globalFlow_eq_of_eqOn {p : M}
    (hvw : EqOn w v (Flow.stableSet (globalFlow v hv hvc) p)) (hp : w =ᶠ[𝓝 p] v) :
    Flow.stableSet (globalFlow w hw hwc) p = Flow.stableSet (globalFlow v hv hvc) p := by
  set φ := globalFlow v hv hvc
  set ψ := globalFlow w hw hwc with hψ
  -- On the stable set of `p` for `φ`, the two flows have the same orbits.
  have horbit : ∀ x ∈ Flow.stableSet φ p, ∀ t, ψ t x = φ t x := fun x hx t ↦
    globalFlow_apply_eq_of_forall_eq hv hvc hw hwc isPreconnected_univ (mem_univ 0)
      (fun r _ ↦ hvw ((Flow.apply_mem_stableSet_iff φ r).2 hx)) (mem_univ t)
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦
    Flow.mem_stableSet.2 ((Flow.mem_stableSet.1 hx).congr fun t ↦ (horbit x hx t).symm)
  -- From some time `T` on, the `ψ`-orbit of `x` stays where `w = v`, so it is a `φ`-orbit.
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((Flow.mem_stableSet.1 hx).eventually hp)
  have hγ : IsMIntegralCurveOn (fun s ↦ ψ s x) v (Ici T) := fun s hs ↦ by
    rw [← hT s hs]
    exact (hψ ▸ isMIntegralCurve_globalFlow hw hwc x).isMIntegralCurveOn (Ici T) s hs
  have hy : ψ T x ∈ Flow.stableSet φ p :=
    (Flow.tendsto_atTop_iff_mem_stableSet_of_eqOn fun s hs ↦
      (hγ.globalFlow_sub_eq_Ici hv hvc hs).symm).1 (Flow.mem_stableSet.1 hx)
  rw [← ψ.map_neg_apply_map T x, horbit _ hy]
  exact (Flow.apply_mem_stableSet_iff φ (-T)).2 hy

end TauCeti
