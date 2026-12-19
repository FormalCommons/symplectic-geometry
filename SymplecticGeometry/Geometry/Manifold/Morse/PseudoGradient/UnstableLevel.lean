/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Closure
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# Compact levels of unstable manifolds, and a short descent through a slab

Let `X` be a pseudo-gradient adapted to a Morse function `f` on a compact boundaryless manifold
`M`, and `p` a critical point of `f`. A limit of points of `W^u(p)` lies on the unstable manifold
of a point reached from `p` by a chain of trajectories
(`TauCeti.IsAdaptedPseudoGradient.closure_unstableSet_subset`), which is `p` itself or a critical
point of value below `f p`. So if no critical value lies in `[c, f p)`, the level
`W^u(p) ∩ {f = c}` is closed in `M`, hence compact, and so is the union of these levels over the
finitely many critical points of one value `v`.

A compact set `C` of regular points on the level `c₃` descends strictly along the flow, and for a
short time it stays above a given level `c < c₃`. So there are a time `T > 0` and a level `c₁`
strictly between `c` and `c₃` such that the flow at time `T` carries `C` into `{c < f < c₁}`.
This is `Flow.exists_pos_exists_forall_apply_mem_Ioo`, for any flow and any continuous function
decreasing strictly along the orbits of `C`.

These are the inputs of the slab step of Smale's induction that chooses its levels and its time.
The proofs of the compactness results follow, on a manifold and for an adapted pseudo-gradient,
those of Tau Ceti's `TauCeti.isCompact_unstableSet_inter_level_of_isCompact_sublevel` and
`TauCeti.isCompact_biUnion_unstableSet_inter_level`
(`TauCeti/Analysis/Calculus/Morse/CompactSublevel.lean`), stated there for the negative gradient
flow of a function on a vector space with compact sublevels.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.isCompact_unstableSet_inter_level`: if no critical value lies
  in `[c, f p)`, then `W^u(p) ∩ {f = c}` is compact.
* `TauCeti.IsAdaptedPseudoGradient.isCompact_biUnion_unstableSet_inter_level`: the union of these
  levels over the critical points of value `v` is compact.
* `TauCeti.IsAdaptedPseudoGradient.exists_pos_exists_forall_apply_flow_mem_Ioo`: a compact set of
  regular points on the level `c₃` is carried by a time `T > 0` into `{c < f < c₁}`, for some
  `c₁ ∈ (c, c₃)`.
* `exists_pos_exists_forall_biUnion_unstableSet_inter_level_apply_flow_mem_Ioo`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`: a time `T > 0` carries the union of the levels `c₃` of the
  unstable manifolds of the critical points of value `v` into `{c < f < c₁}`, for some
  `c₁ ∈ (c, c₃)`, when no critical value lies in `[c, v)`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

/-- **The levels of an unstable manifold are compact.** Let `f` be a Morse function and `p` a
point. If every critical value of `f` below `f p` is below `c`, then the points of `W^u(p)` on the
level `c` form a compact set. -/
theorem isCompact_unstableSet_inter_level (hf : IsMorse 𝓘(ℝ, E) f) {p : M} {c : ℝ}
    (hc : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q < f p → f q < c) :
    IsCompact (hX.flow.unstableSet p ∩ {z | f z = c}) := by
  have hcont := hX.mdifferentiable.continuous
  refine (isClosed_of_closure_subset fun y hy ↦ ?_).isCompact
  have hyc : f y = c := (isClosed_eq hcont continuous_const).closure_subset
    (closure_mono inter_subset_right hy)
  -- The limit `y` lies on `W^u(q)` for a point `q` reached from `p` by a chain of trajectories.
  obtain ⟨q, hpq, hyq⟩ := mem_iUnion₂.1
    (hX.closure_unstableSet_subset hf p (closure_mono inter_subset_left hy))
  refine ⟨?_, hyc⟩
  obtain rfl | hqp := eq_or_ne q p
  · exact hyq
  -- Otherwise `q` is a critical point with `c = f y ≤ f q < f p`, which `hc` rules out.
  have hq : q ∈ criticalPoints 𝓘(ℝ, E) f := mem_criticalPoints_iff_mfderiv_eq_zero.2
    ((eq_or_mfderiv_eq_zero_of_reflTransGen hpq).resolve_left hqp)
  have hyq' : f y ≤ f q :=
    Flow.le_of_mem_unstableSet_of_antitone hyq hcont.continuousAt (hX.antitone_flow y)
  exact absurd (hc q hq (apply_lt_apply_of_reflTransGen hpq hqp)) (hyc ▸ hyq').not_gt

/-- **The levels below a critical value of the unstable manifolds are compact.** Let `f` be a
Morse function and `v` a value. If every critical value of `f` below `v` is below `c₃`, then the
points on the level `c₃` of the unstable manifolds of the critical points of value `v` form a
compact set. -/
theorem isCompact_biUnion_unstableSet_inter_level (hf : IsMorse 𝓘(ℝ, E) f) {c₃ v : ℝ}
    (hv : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q < v → f q < c₃) :
    IsCompact (⋃ p ∈ {p ∈ criticalPoints 𝓘(ℝ, E) f | f p = v},
      hX.flow.unstableSet p ∩ {z | f z = c₃}) :=
  (hf.finite_criticalPoints.subset (sep_subset _ _)).isCompact_biUnion fun _ hp ↦
    hX.isCompact_unstableSet_inter_level hf fun q hq hqp ↦ hv q hq (hp.2 ▸ hqp)

/-- **A compact part of a regular level descends, but not far in a short time.** Let `C` be a
compact set of regular points of `f` on the level `c₃`, and `c < c₃`. There are a time `T > 0` and
a level `c₁` with `c < c₁ < c₃` such that the flow at time `T` carries every point of `C` to a
point with value strictly between `c` and `c₁`. -/
theorem exists_pos_exists_forall_apply_flow_mem_Ioo {C : Set M} (hC : IsCompact C) {c c₃ : ℝ}
    (hc : c < c₃) (hCc : ∀ x ∈ C, f x = c₃)
    (hcrit : ∀ x ∈ C, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0) :
    ∃ T > 0, ∃ c₁, c < c₁ ∧ c₁ < c₃ ∧ ∀ x ∈ C, f (hX.flow T x) ∈ Ioo c c₁ :=
  hX.flow.exists_pos_exists_forall_apply_mem_Ioo hX.mdifferentiable.continuous hC hc hCc
    fun x hx _ ht ↦ by
      simpa [Flow.map_zero_apply] using hX.strictAnti_flow_of_mfderiv_ne_zero (hcrit x hx) ht

/-- **A short time carries the levels below a critical value through a slab.** Let `f` be a Morse
function, `v` a value and `c < c₃ < v` levels such that no critical value of `f` lies in `[c, v)`.
Write `C` for the union of the levels `c₃` of the unstable manifolds of the critical points of
value `v`. There are a time `T > 0` and a level `c₁` with `c < c₁ < c₃` such that the flow at
time `T` carries every point of `C` to a point with value strictly between `c` and `c₁`. -/
theorem exists_pos_exists_forall_biUnion_unstableSet_inter_level_apply_flow_mem_Ioo
    (hf : IsMorse 𝓘(ℝ, E) f) {c c₃ v : ℝ} (hc : c < c₃) (hc₃ : c₃ < v)
    (hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Ico c v) :
    ∃ T > 0, ∃ c₁, c < c₁ ∧ c₁ < c₃ ∧
      ∀ x ∈ ⋃ p ∈ {p ∈ criticalPoints 𝓘(ℝ, E) f | f p = v},
        hX.flow.unstableSet p ∩ {z | f z = c₃}, f (hX.flow T x) ∈ Ioo c c₁ := by
  have hC := hX.isCompact_biUnion_unstableSet_inter_level hf fun q hq hqv ↦
    lt_of_lt_of_le (lt_of_not_ge fun hcq ↦ hgap q hq ⟨hcq, hqv⟩) hc.le
  refine hX.exists_pos_exists_forall_apply_flow_mem_Ioo hC hc (fun x hx ↦ ?_) fun x hx hx0 ↦ ?_
  · obtain ⟨p, -, -, hxc⟩ := mem_iUnion₂.1 hx
    exact hxc
  · obtain ⟨p, -, -, hxc⟩ := mem_iUnion₂.1 hx
    exact hgap x (mem_criticalPoints_iff_mfderiv_eq_zero.2 hx0) ⟨hc.le.trans_eq hxc.symm,
      hxc ▸ hc₃⟩

end IsAdaptedPseudoGradient

end TauCeti

end
