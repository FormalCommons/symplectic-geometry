/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import SymplecticGeometry.Geometry.Manifold.Flow.Basic
import SymplecticGeometry.Geometry.Manifold.IntegralCurve.Uniqueness

/-!
# Stable sets of the flows of two fields that agree on part of the manifold

This file compares the orbits and stable sets of the flows of two vector fields on a Hausdorff
manifold where the fields agree. For complete `C¹` fields `v` and `w` on a boundaryless manifold,
with global flows `φ` and `ψ` (`TauCeti.globalFlow`), it compares these flows. It also compares
any two flows `Φ` and `Ψ` whose orbits are integral curves of fields `Y` and `X`, with `X` of
class `C¹`, when `Y = X` only near part of an open set.

## Main results

* `TauCeti.globalFlow_apply_eq_of_forall_eq`: if `w = v` along the `φ`-orbit of `x` over a
  preconnected set `s` of times containing `0`, then the `ψ`-orbit and the `φ`-orbit of `x` agree
  at the times in `s`, since that piece of the `φ`-orbit is an integral curve of `w` on `s`.
* `TauCeti.stableSet_globalFlow_eq_of_eqOn`: if `w = v` on the stable set of `p` for `φ` and on
  a neighbourhood of `p`, then `p` has the same stable set for `ψ` as for `φ`.
* `Flow.mem_stableSet_of_eventuallyEq`: let `O` be an open set and `K` a set such that `Y = X`
  near each point of `O ∩ K`. If `q ∈ O` and the stable set of `q` for `Ψ` lies in `O`, then
  every point of the stable set of `q` for `Φ` whose forward `Φ`-orbit stays in `K` lies in the
  stable set of `q` for `Ψ`.
* `IsMIntegralCurve.apply_zero_mem_stableSet_of_eventuallyEq`: the same for any integral curve
  `γ` of `Y` that tends to `q` and stays in `K` for `t ≥ 0`, in place of a `Φ`-orbit. It applies
  to an orbit of a flow on an open subset, carried to the manifold.

## Implementation notes

The first result is `IsMIntegralCurveOn.globalFlow_sub_eq` for the `φ`-orbit seen as an
integral curve of `w`. The `φ`-orbits in the stable set of `p` stay in it, so by the first result
they are `ψ`-orbits; this gives one inclusion, and shows that each point of the stable set has the
same orbit for both flows. Conversely, a `ψ`-orbit that tends to `p` stays, from some time `T` on,
in a neighbourhood of `p` on which the fields agree, so on `[T, ∞)` it is an integral curve of `v`,
hence a `φ`-orbit (`IsMIntegralCurveOn.globalFlow_sub_eq_Ici`). Its point at time `T` then lies in
the stable set of `p` for `φ` (`Flow.tendsto_atTop_iff_mem_stableSet_of_eqOn`), where the two
orbits agree for all times, so the starting point lies there too.

For the third result, the `Φ`-orbit of such a point `x` enters `O` and stays there from some time
`t₁ ≥ 0` on. From `y = Φ t₁ x`, the forward `Φ`-orbit runs in `O ∩ K`, where `Y = X` nearby, so it
is the forward `Ψ`-orbit of `y`; hence `y` lies in the stable set of `q` for `Ψ`. That stable set
is invariant and lies in `O`, so the whole `Ψ`-orbit of `y` lies in `O`. Going back from `y` for
the time `t₁`, the two orbits therefore meet only at points of `O ∩ K`, so they agree, and the
`Ψ`-orbit of `y` passes through `x`. Both steps use the uniqueness of integral curves of fields
that agree near their common points
(`IsMIntegralCurveOn.eqOn_of_isPreconnected_of_eventuallyEq`). The fourth result has the same
proof, with the curve `t ↦ γ (t + t₁)` in place of the `Φ`-orbit of `Φ t₁ x`.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Chapter 9 (uniqueness of integral curves)
* [M. W. Hirsch, *Differential Topology*][Hirsch1976], for flows of vector fields and the
  uniqueness of their integral curves.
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

namespace Flow

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [T2Space M] {Φ Ψ : Flow ℝ M} {X Y : (x : M) → TangentSpace I x}

/-- **Stable sets of flows of fields that agree near part of an open set.** Let `Φ` and `Ψ` be
flows whose orbits are integral curves of vector fields `Y` and `X`, with `X` of class `C¹`. Let
`O` be an open set containing `q` and the stable set of `q` for `Ψ`, and `K` a set such that
`Y = X` near each point of `O ∩ K`. Then each point `x` of the stable set of `q` for `Φ` whose
forward `Φ`-orbit stays in `K` lies in the stable set of `q` for `Ψ`. -/
theorem mem_stableSet_of_eventuallyEq
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Y) (hΨ : ∀ x, IsMIntegralCurve (fun t ↦ Ψ t x) X)
    {O K : Set M} (hO : IsOpen O) (hYX : ∀ x ∈ O ∩ K, Y =ᶠ[𝓝 x] X) {q : M} (hq : q ∈ O)
    (hΨq : Ψ.stableSet q ⊆ O) {x : M} (hx : x ∈ Φ.stableSet q) (hxK : ∀ t, 0 ≤ t → Φ t x ∈ K) :
    x ∈ Ψ.stableSet q := by
  have hev : ∀ᶠ t in atTop, Φ t x ∈ O := mem_stableSet.1 hx (hO.mem_nhds hq)
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 0))
  have ht₁0 : 0 ≤ t₁ := (ht₁ t₁ le_rfl).2
  have hy : Φ t₁ x ∈ Φ.stableSet q := (apply_mem_stableSet_iff Φ t₁).2 hx
  have hyK (t : ℝ) (ht : -t₁ ≤ t) : Φ t (Φ t₁ x) ∈ K := by
    rw [← Φ.map_add]
    exact hxK _ (by linarith)
  -- From time `t₁` on, the `Φ`-orbit runs in `O ∩ K`, so it is the `Ψ`-orbit.
  have heq := ((hΦ (Φ t₁ x)).isMIntegralCurveOn _).eqOn_of_isPreconnected_of_eventuallyEq
    ((hΨ (Φ t₁ x)).isMIntegralCurveOn _)
    (isPreconnected_Ici (a := 0)) self_mem_Ici (by simp) fun t (ht : 0 ≤ t) _ ↦
      ⟨hX.contMDiffAt, hYX _ ⟨by rw [← Φ.map_add]; exact (ht₁ _ (le_add_of_nonneg_left ht)).1,
        hyK t (by linarith)⟩⟩
  have hyΨ : Φ t₁ x ∈ Ψ.stableSet q := mem_stableSet.2 <|
    (mem_stableSet.1 hy).congr' (eventuallyEq_of_mem (Ici_mem_atTop 0) heq)
  -- The whole `Ψ`-orbit stays in `O`, so going back for the time `t₁` the orbits meet in `O ∩ K`.
  have horb (t : ℝ) : Ψ t (Φ t₁ x) ∈ O := hΨq ((apply_mem_stableSet_iff Ψ t).2 hyΨ)
  have hall := ((hΦ (Φ t₁ x)).isMIntegralCurveOn _).eqOn_of_isPreconnected_of_eventuallyEq
    ((hΨ (Φ t₁ x)).isMIntegralCurveOn _)
    (isPreconnected_Ici (a := -t₁)) (neg_nonpos.2 ht₁0 : (0 : ℝ) ∈ Ici (-t₁)) (by simp)
    fun t ht h ↦ ⟨hX.contMDiffAt, hYX _ ⟨h ▸ horb t, hyK t ht⟩⟩
  have hx' : Ψ (-t₁) (Φ t₁ x) = x := by
    rw [← show Φ (-t₁) (Φ t₁ x) = Ψ (-t₁) (Φ t₁ x) from hall self_mem_Ici,
      ← Φ.map_add, neg_add_cancel, Φ.map_zero_apply]
  exact hx' ▸ (apply_mem_stableSet_iff Ψ (-t₁)).2 hyΨ

/-- **Integral curves that tend to a point where two fields agree.** Let `Ψ` be a flow whose
orbits are integral curves of a `C¹` field `X`, and `γ` an integral curve of a field `Y`. Let `O`
be an open set containing `q` and the stable set of `q` for `Ψ`, and `K` a set such that `Y = X`
near each point of `O ∩ K`. If `γ` tends to `q` and `γ t ∈ K` for all `t ≥ 0`, then `γ 0` lies in
the stable set of `q` for `Ψ`. -/
theorem _root_.IsMIntegralCurve.apply_zero_mem_stableSet_of_eventuallyEq
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M))) {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ Y) (hΨ : ∀ x, IsMIntegralCurve (fun t ↦ Ψ t x) X)
    {O K : Set M} (hO : IsOpen O) (hYX : ∀ x ∈ O ∩ K, Y =ᶠ[𝓝 x] X) {q : M} (hq : q ∈ O)
    (hΨq : Ψ.stableSet q ⊆ O) (hγq : Tendsto γ atTop (𝓝 q)) (hγK : ∀ t, 0 ≤ t → γ t ∈ K) :
    γ 0 ∈ Ψ.stableSet q := by
  have hev : ∀ᶠ t in atTop, γ t ∈ O := hγq (hO.mem_nhds hq)
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop 0))
  have ht₁0 : 0 ≤ t₁ := (ht₁ t₁ le_rfl).2
  have hδ := hγ.comp_add t₁
  have hyK (t : ℝ) (ht : -t₁ ≤ t) : γ (t + t₁) ∈ K := hγK _ (by linarith)
  -- From time `t₁` on, `γ` runs in `O ∩ K`, so it is the `Ψ`-orbit of `γ t₁`.
  have heq := (hδ.isMIntegralCurveOn _).eqOn_of_isPreconnected_of_eventuallyEq
    ((hΨ (γ t₁)).isMIntegralCurveOn _) (isPreconnected_Ici (a := 0)) self_mem_Ici (by simp)
    fun t (ht : 0 ≤ t) _ ↦ ⟨hX.contMDiffAt, hYX _ ⟨(ht₁ _ (by linarith)).1, hyK t (by linarith)⟩⟩
  have hyΨ : γ t₁ ∈ Ψ.stableSet q := mem_stableSet.2 <|
    (hγq.comp (tendsto_atTop_add_const_right _ t₁ tendsto_id)).congr'
      (eventuallyEq_of_mem (Ici_mem_atTop 0) heq)
  -- The whole `Ψ`-orbit stays in `O`, so going back for the time `t₁` they meet in `O ∩ K`.
  have horb (t : ℝ) : Ψ t (γ t₁) ∈ O := hΨq ((apply_mem_stableSet_iff Ψ t).2 hyΨ)
  have hall := (hδ.isMIntegralCurveOn _).eqOn_of_isPreconnected_of_eventuallyEq
    ((hΨ (γ t₁)).isMIntegralCurveOn _) (isPreconnected_Ici (a := -t₁))
    (neg_nonpos.2 ht₁0 : (0 : ℝ) ∈ Ici (-t₁)) (by simp)
    fun t ht h ↦ ⟨hX.contMDiffAt, hYX _ ⟨h ▸ horb t, hyK t ht⟩⟩
  have hx : Ψ (-t₁) (γ t₁) = γ 0 := by
    simpa using (hall (self_mem_Ici : -t₁ ∈ Ici (-t₁))).symm
  exact hx ▸ (apply_mem_stableSet_iff Ψ (-t₁)).2 hyΨ

end Flow

end
