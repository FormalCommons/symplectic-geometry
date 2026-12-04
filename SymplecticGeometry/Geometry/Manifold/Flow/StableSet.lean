/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Dynamics.Flow.Stable
import SymplecticGeometry.Geometry.Manifold.IntegralCurve.Uniqueness

/-!
# Stable sets of flows of two vector fields that agree near part of an open set

Let `Φ` and `Ψ` be flows on a Hausdorff manifold whose orbits are integral curves of vector fields
`Y` and `X`, with `X` of class `C¹`. Let `O` be an open set and `K` a set such that `Y = X` near
each point of `O ∩ K`. If `q ∈ O` and the stable set of `q` for `Ψ` lies in `O`, then every point
of the stable set of `q` for `Φ` whose forward `Φ`-orbit stays in `K` lies in the stable set of `q`
for `Ψ` (`Flow.mem_stableSet_of_eventuallyEq`).

The `Φ`-orbit of such a point `x` enters `O` and stays there from some time `t₁ ≥ 0` on. From
`y = Φ t₁ x`, the forward `Φ`-orbit runs in `O ∩ K`, where `Y = X` nearby, so it is the forward
`Ψ`-orbit of `y`; hence `y` lies in the stable set of `q` for `Ψ`. That stable set is invariant
and lies in `O`, so the whole `Ψ`-orbit of `y` lies in `O`. Going back from `y` for the time `t₁`,
the two orbits therefore meet only at points of `O ∩ K`, so they agree, and the `Ψ`-orbit of `y`
passes through `x`. Both steps use the uniqueness of integral curves of fields that agree near
their common points (`IsMIntegralCurve.eqOn_of_isPreconnected_of_eventuallyEq`).

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], for flows of vector fields and the
  uniqueness of their integral curves.
-/

public section

open Filter Set Topology
open scoped Manifold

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
  have heq := (hΦ (Φ t₁ x)).eqOn_of_isPreconnected_of_eventuallyEq (hΨ (Φ t₁ x))
    (isPreconnected_Ici (a := 0)) self_mem_Ici (by simp) fun t (ht : 0 ≤ t) _ ↦
      ⟨hX.contMDiffAt, hYX _ ⟨by rw [← Φ.map_add]; exact (ht₁ _ (le_add_of_nonneg_left ht)).1,
        hyK t (by linarith)⟩⟩
  have hyΨ : Φ t₁ x ∈ Ψ.stableSet q := mem_stableSet.2 <|
    (mem_stableSet.1 hy).congr' (eventuallyEq_of_mem (Ici_mem_atTop 0) heq)
  -- The whole `Ψ`-orbit stays in `O`, so going back for the time `t₁` the orbits meet in `O ∩ K`.
  have horb (t : ℝ) : Ψ t (Φ t₁ x) ∈ O := hΨq ((apply_mem_stableSet_iff Ψ t).2 hyΨ)
  have hall := (hΦ (Φ t₁ x)).eqOn_of_isPreconnected_of_eventuallyEq (hΨ (Φ t₁ x))
    (isPreconnected_Ici (a := -t₁)) (neg_nonpos.2 ht₁0 : (0 : ℝ) ∈ Ici (-t₁)) (by simp)
    fun t ht h ↦ ⟨hX.contMDiffAt, hYX _ ⟨h ▸ horb t, hyK t ht⟩⟩
  have hx' : Ψ (-t₁) (Φ t₁ x) = x := by
    rw [← show Φ (-t₁) (Φ t₁ x) = Ψ (-t₁) (Φ t₁ x) from hall self_mem_Ici,
      ← Φ.map_add, neg_add_cancel, Φ.map_zero_apply]
  exact hx' ▸ (apply_mem_stableSet_iff Ψ (-t₁)).2 hyΨ

end Flow

end
