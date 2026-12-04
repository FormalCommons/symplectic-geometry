/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.Basic
public import TauCeti.Dynamics.Flow.Stable
import TauCeti.Geometry.Manifold.IntegralCurve.Interval

/-!
# Stable sets of flows of two vector fields that agree on an open set

Let `Φ` and `Ψ` be flows on a Hausdorff manifold whose orbits are integral curves of vector fields
`Y` and `X`, with `X` of class `C¹`, and let `O` be an open set on which `Y = X`. If `q ∈ O` and
the stable set of `q` for `Ψ` lies in `O`, then every point of the stable set of `q` for `Φ` lies
in that of `q` for `Ψ` (`Flow.stableSet_subset_of_eqOn`).

The `Φ`-orbit of such a point `x` enters `O` and stays there from some time `t₁` on. From
`y = Φ t₁ x`, the forward `Φ`-orbit is an integral curve of `X`, so it is the `Ψ`-orbit of `y`,
by uniqueness of integral curves on `[0, ∞)` (Tau Ceti's
`IsMIntegralCurveOn.eqOn_of_isPreconnected`); hence `y` lies in the stable set of `q` for `Ψ`.
That stable set is invariant and lies in `O`, so the whole `Ψ`-orbit of `y` is an integral curve
of `Y`, along which `Y` is `C¹` since it agrees with `X` near it. By uniqueness again it is the
`Φ`-orbit of `y`, which passes through `x`.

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

/-- **Stable sets of flows of fields that agree on an open set.** Let `Φ` and `Ψ` be flows whose
orbits are integral curves of vector fields `Y` and `X`, with `X` of class `C¹`. If `Y = X` on an
open set `O` containing `q` and the stable set of `q` for `Ψ`, then the stable set of `q` for `Φ`
is contained in that for `Ψ`. -/
theorem stableSet_subset_of_eqOn
    (hX : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle I M)))
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Y) (hΨ : ∀ x, IsMIntegralCurve (fun t ↦ Ψ t x) X)
    {O : Set M} (hO : IsOpen O) (hYX : ∀ x ∈ O, Y x = X x) {q : M} (hq : q ∈ O)
    (hΨq : Ψ.stableSet q ⊆ O) : Φ.stableSet q ⊆ Ψ.stableSet q := by
  intro x hx
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (mem_stableSet.1 hx (hO.mem_nhds hq))
  have hy : Φ t₁ x ∈ Φ.stableSet q := (apply_mem_stableSet_iff Φ t₁).2 hx
  -- From time `t₁` on, the `Φ`-orbit is an integral curve of `X`, hence the `Ψ`-orbit.
  have hfwd : IsMIntegralCurveOn (fun t ↦ Φ t (Φ t₁ x)) X (Ici 0) := fun t ht ↦ by
    have hmem : Φ t (Φ t₁ x) ∈ O := by
      rw [← Φ.map_add]
      exact ht₁ _ (le_add_of_nonneg_left ht)
    have h := ((hΦ (Φ t₁ x)) t).hasMFDerivWithinAt (s := Ici 0)
    rwa [hYX _ hmem] at h
  have heq := ((hΨ (Φ t₁ x)).isMIntegralCurveOn _).eqOn_of_isPreconnected hfwd isPreconnected_Ici
    self_mem_Ici (fun t _ ↦ hX.contMDiffAt) (by simp)
  have hyΨ : Φ t₁ x ∈ Ψ.stableSet q := mem_stableSet.2 <|
    (mem_stableSet.1 hy).congr' (eventuallyEq_of_mem (Ici_mem_atTop 0) heq).symm
  -- The whole `Ψ`-orbit stays in `O`, so it is an integral curve of `Y`, hence the `Φ`-orbit.
  have horb (t : ℝ) : Ψ t (Φ t₁ x) ∈ O := hΨq ((apply_mem_stableSet_iff Ψ t).2 hyΨ)
  have hγ : IsMIntegralCurve (fun t ↦ Ψ t (Φ t₁ x)) Y := fun t ↦ by
    have h := hΨ (Φ t₁ x) t
    rwa [← hYX _ (horb t)] at h
  have hall := (hγ.isMIntegralCurveOn univ).eqOn_of_isPreconnected
    ((hΦ (Φ t₁ x)).isMIntegralCurveOn univ) isPreconnected_univ (mem_univ 0)
    (fun t _ ↦ hX.contMDiffAt.congr_of_eventuallyEq <| by
      filter_upwards [hO.mem_nhds (horb t)] with z hz
      rw [hYX z hz])
    (by simp)
  have hx' : Ψ (-t₁) (Φ t₁ x) = x := by
    rw [show Ψ (-t₁) (Φ t₁ x) = Φ (-t₁) (Φ t₁ x) from hall (mem_univ _), ← Φ.map_add,
      neg_add_cancel, Φ.map_zero_apply]
  exact hx' ▸ (apply_mem_stableSet_iff Ψ (-t₁)).2 hyΨ

end Flow

end
