/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Closure
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# The trajectories of two unlinked sets of critical points in a band

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted pseudo-gradient
`X` (`TauCeti.IsAdaptedPseudoGradient f X`), and let `a < b` be regular values of `f`. Split the
critical points of `f` in the open band `f⁻¹(a, b)` into two sets `P` and `Q` that are *unlinked*:
no trajectory runs from a point of `P` to a point of `Q`, nor from a point of `Q` to a point of
`P`. For a set `S` of points, `hX.bandTrajectorySet a b S` is the set of points of the closed band
`f⁻¹[a, b]` that lie on the unstable or the stable set of a point of `S`; we write it `K S`.

This file proves the compactness and separation step of Milnor's rearrangement of critical levels:
the sets `K P` and `K Q` of the trajectories of `P` and of `Q` through the band are closed, hence
compact, and disjoint. Their traces on any level, in particular on the levels `a` and `b`, are
therefore disjoint compact sets.

Closedness does not need the Morse–Smale condition. By Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.closure_unstableSet_subset`, a limit of points of `W^u(p)` lies on
the unstable set of a critical point `q` reached from `p` by a chain of trajectories. When the limit
lies in the band, every point of the chain is a critical point in the open band, since `a` is a
regular value and `f` decreases along the chain; as no trajectory runs from `P` to `Q`, the chain
stays in `P`. The stable sets are treated in the same way, with
`TauCeti.IsAdaptedPseudoGradient.closure_stableSet_subset` and chains ending in `P`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.bandTrajectorySet`: the points of the band `f⁻¹[a, b]` on the
  unstable or stable set of a point of `S`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.apply_le_apply_of_flowsTo`: `f` does not increase along a
  trajectory.
* `TauCeti.IsAdaptedPseudoGradient.mem_of_reflTransGen_of_lt_apply` and
  `TauCeti.IsAdaptedPseudoGradient.mem_of_reflTransGen_of_apply_lt`: a chain of trajectories that
  starts (respectively ends) in `P` and stays above `a` (respectively below `b`) stays in `P`.
* `TauCeti.IsAdaptedPseudoGradient.isClosed_bandTrajectorySet` and
  `TauCeti.IsAdaptedPseudoGradient.isCompact_bandTrajectorySet`: `K P` is closed and compact.
* `TauCeti.IsAdaptedPseudoGradient.isCompact_bandTrajectorySet_inter_preimage_singleton`: the trace
  of `K P` on a level is compact.
* `TauCeti.IsAdaptedPseudoGradient.disjoint_bandTrajectorySet`: `K P` and `K Q` are disjoint.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §4.
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient f X} {a b : ℝ} {P Q S T : Set M} {x p q : M}

variable (hX) in
/-- The points of the band `f⁻¹[a, b]` that lie on the unstable or the stable set of a point of
`S`: the trajectories of the points of `S` through the band. -/
noncomputable def bandTrajectorySet (a b : ℝ) (S : Set M) : Set M :=
  f ⁻¹' Icc a b ∩ ⋃ p ∈ S, (hX.flow.unstableSet p ∪ hX.flow.stableSet p)

/-- The definition of `TauCeti.IsAdaptedPseudoGradient.bandTrajectorySet`. -/
theorem bandTrajectorySet_def (a b : ℝ) (S : Set M) :
    hX.bandTrajectorySet a b S =
      f ⁻¹' Icc a b ∩ ⋃ p ∈ S, (hX.flow.unstableSet p ∪ hX.flow.stableSet p) :=
  (rfl)

/-- A point lies on `K S` when it is in the band and on the unstable or stable set of a point
of `S`. -/
theorem mem_bandTrajectorySet_iff :
    x ∈ hX.bandTrajectorySet a b S ↔
      f x ∈ Icc a b ∧ ∃ p ∈ S, x ∈ hX.flow.unstableSet p ∨ x ∈ hX.flow.stableSet p := by
  simp [bandTrajectorySet_def]

/-- `K S` lies in the band `f⁻¹[a, b]`. -/
theorem bandTrajectorySet_subset_preimage_Icc :
    hX.bandTrajectorySet a b S ⊆ f ⁻¹' Icc a b :=
  fun _ hx ↦ (mem_bandTrajectorySet_iff.1 hx).1

/-- `K S` is monotone in `S`. -/
theorem bandTrajectorySet_mono (h : S ⊆ T) :
    hX.bandTrajectorySet a b S ⊆ hX.bandTrajectorySet a b T := fun _ hx ↦
  let ⟨hx, p, hp, hxp⟩ := mem_bandTrajectorySet_iff.1 hx
  mem_bandTrajectorySet_iff.2 ⟨hx, p, h hp, hxp⟩

/-- **The function does not increase along a trajectory.** If a trajectory runs from `c` to `d`,
then `f d ≤ f c`. -/
theorem apply_le_apply_of_flowsTo {c d : M} (h : hX.FlowsTo c d) : f d ≤ f c := by
  rcases eq_or_ne d c with rfl | hdc
  · exact le_rfl
  · exact (apply_lt_apply_of_reflTransGen (.single h) hdc).le

/-- **A chain of trajectories from `P` that stays above `a` stays in `P`.** Suppose that the
critical points of `f` in `f⁻¹(a, b)` lie in `P ∪ Q`, that `f < b` on `P`, and that no trajectory
runs from a point of `P` to a point of `Q`. Then every point `q` with `a < f q` reached from a point
of `P` by a chain of trajectories lies in `P`. -/
theorem mem_of_reflTransGen_of_lt_apply
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b ⊆ P ∪ Q) (hPb : ∀ p ∈ P, f p < b)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet p) (hX.flow.stableSet q))
    (hp : p ∈ P) (hpq : Relation.ReflTransGen hX.FlowsTo p q) (hq : a < f q) : q ∈ P := by
  induction hpq with
  | refl => exact hp
  | @tail c d _ hcd ih =>
    have hdc := apply_le_apply_of_flowsTo hcd
    have hc : c ∈ P := ih (hq.trans_le hdc)
    obtain ⟨y, hy⟩ := flowsTo_iff.1 hcd
    have hd : d ∈ criticalPoints 𝓘(ℝ, E) f :=
      mem_criticalPoints_iff_mfderiv_eq_zero.2 (hX.mfderiv_eq_zero_of_mem_stableSet hy.2)
    refine (hcrit ⟨hd, hq, hdc.trans_lt (hPb c hc)⟩).resolve_right fun hdQ ↦ ?_
    exact disjoint_left.1 (hPQ c hc d hdQ) hy.1 hy.2

/-- **A chain of trajectories into `P` that stays below `b` stays in `P`.** Suppose that the
critical points of `f` in `f⁻¹(a, b)` lie in `P ∪ Q`, that `a < f` on `P`, and that no trajectory
runs from a point of `Q` to a point of `P`. Then every point `q` with `f q < b` from which a chain
of trajectories runs to a point of `P` lies in `P`. -/
theorem mem_of_reflTransGen_of_apply_lt
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b ⊆ P ∪ Q) (hPa : ∀ p ∈ P, a < f p)
    (hQP : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet q) (hX.flow.stableSet p))
    (hp : p ∈ P) (hqp : Relation.ReflTransGen hX.FlowsTo q p) (hq : f q < b) : q ∈ P := by
  induction hqp using Relation.ReflTransGen.head_induction_on with
  | refl => exact hp
  | @head c d hcd _ ih =>
    have hdc := apply_le_apply_of_flowsTo hcd
    have hd : d ∈ P := ih (hdc.trans_lt hq)
    obtain ⟨y, hy⟩ := flowsTo_iff.1 hcd
    have hc : c ∈ criticalPoints 𝓘(ℝ, E) f :=
      mem_criticalPoints_iff_mfderiv_eq_zero.2 (hX.mfderiv_eq_zero_of_mem_unstableSet hy.1)
    refine (hcrit ⟨hc, (hPa d hd).trans_le hdc, hq⟩).resolve_right fun hcQ ↦ ?_
    exact disjoint_left.1 (hQP d hd c hcQ) hy.1 hy.2

/-- **The trajectories of `P` through the band form a closed set.** Let `a` and `b` be regular
values of a Morse function `f`, let the critical points of `f` in `f⁻¹(a, b)` lie in `P ∪ Q`, with
`P` a set of critical points in `f⁻¹(a, b)`, and suppose that no trajectory runs between a point of
`P` and a point of `Q`, in either direction. Then the points of `f⁻¹[a, b]` on the unstable or
stable sets of the points of `P` form a closed set. The Morse–Smale condition is not needed. -/
theorem isClosed_bandTrajectorySet (hf : IsMorse 𝓘(ℝ, E) f)
    (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b ⊆ P ∪ Q)
    (hP : P ⊆ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet p) (hX.flow.stableSet q))
    (hQP : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet q) (hX.flow.stableSet p)) :
    IsClosed (hX.bandTrajectorySet a b P) := by
  have hcont := hX.mdifferentiable.continuous
  have hPfin : P.Finite := hf.finite_criticalPoints.subset (hP.trans inter_subset_left)
  have hband : IsClosed (f ⁻¹' Icc a b) := isClosed_Icc.preimage hcont
  refine closure_subset_iff_isClosed.1 fun y hy ↦ ?_
  have hyK := closure_inter_subset_inter_closure _ _ (bandTrajectorySet_def (hX := hX) a b P ▸ hy)
  rw [hband.closure_eq, hPfin.closure_biUnion] at hyK
  obtain ⟨hyab, hy⟩ := hyK
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 hy
  rw [closure_union] at hyp
  refine mem_bandTrajectorySet_iff.2 ⟨hyab, ?_⟩
  rcases hyp with hyp | hyp
  · obtain ⟨q, hpq, hyq⟩ := mem_iUnion₂.1 (hX.closure_unstableSet_subset hf p hyp)
    have hqcrit := hX.mfderiv_eq_zero_of_mem_unstableSet hyq
    have hyq' : f y ≤ f q :=
      Flow.le_of_mem_unstableSet_of_antitone hyq hcont.continuousAt (hX.antitone_flow y)
    have haq : a < f q := (hyab.1.trans hyq').lt_of_ne fun h ↦ ha.mfderiv_ne_zero h.symm hqcrit
    exact ⟨q, mem_of_reflTransGen_of_lt_apply hcrit (fun p hp ↦ (hP hp).2.2) hPQ hp hpq haq,
      Or.inl hyq⟩
  · obtain ⟨r, hrp, hyr⟩ := mem_iUnion₂.1 (hX.closure_stableSet_subset hf p hyp)
    have hrcrit := hX.mfderiv_eq_zero_of_mem_stableSet hyr
    have hyr' : f r ≤ f y :=
      Flow.le_of_mem_stableSet_of_antitone hyr hcont.continuousAt (hX.antitone_flow y)
    have hrb : f r < b := (hyr'.trans hyab.2).lt_of_ne fun h ↦ hb.mfderiv_ne_zero h hrcrit
    exact ⟨r, mem_of_reflTransGen_of_apply_lt hcrit (fun p hp ↦ (hP hp).2.1) hQP hp hrp hrb,
      Or.inr hyr⟩

/-- **The trajectories of `P` through the band form a compact set**, under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.isClosed_bandTrajectorySet`. -/
theorem isCompact_bandTrajectorySet (hf : IsMorse 𝓘(ℝ, E) f)
    (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b ⊆ P ∪ Q)
    (hP : P ⊆ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet p) (hX.flow.stableSet q))
    (hQP : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet q) (hX.flow.stableSet p)) :
    IsCompact (hX.bandTrajectorySet a b P) :=
  (isClosed_bandTrajectorySet hf ha hb hcrit hP hPQ hQP).isCompact

/-- **The trace of the trajectories of `P` on a level is compact**, under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.isClosed_bandTrajectorySet`. For `c = a` and `c = b` this is the
trace on the lower and on the upper level of the band. -/
theorem isCompact_bandTrajectorySet_inter_preimage_singleton (hf : IsMorse 𝓘(ℝ, E) f)
    (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b ⊆ P ∪ Q)
    (hP : P ⊆ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet p) (hX.flow.stableSet q))
    (hQP : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet q) (hX.flow.stableSet p)) (c : ℝ) :
    IsCompact (hX.bandTrajectorySet a b P ∩ f ⁻¹' {c}) :=
  ((isClosed_bandTrajectorySet hf ha hb hcrit hP hPQ hQP).inter
    (isClosed_singleton.preimage hX.mdifferentiable.continuous)).isCompact

/-- **The trajectories of `P` and of `Q` through the band are disjoint.** If `P` consists of
critical points and no trajectory runs between a point of `P` and a point of `Q`, in either
direction, then no point lies on the unstable or stable set of a point of `P` and on the unstable
or stable set of a point of `Q`; in particular `K P` and `K Q` are disjoint, and so are their
traces on every level. -/
theorem disjoint_bandTrajectorySet (hP : P ⊆ criticalPoints 𝓘(ℝ, E) f)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet p) (hX.flow.stableSet q))
    (hQP : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet q) (hX.flow.stableSet p)) :
    Disjoint (hX.bandTrajectorySet a b P) (hX.bandTrajectorySet a b Q) := by
  refine disjoint_left.2 fun x hxP hxQ ↦ ?_
  obtain ⟨-, p, hp, hxp⟩ := mem_bandTrajectorySet_iff.1 hxP
  obtain ⟨-, q, hq, hxq⟩ := mem_bandTrajectorySet_iff.1 hxQ
  -- A point of both `P` and `Q` would be a trajectory from `P` to `Q`: it is a rest point.
  have hne : p ≠ q := by
    rintro rfl
    have hfix := hX.flow_apply_of_mfderiv_eq_zero (mem_criticalPoints_iff_mfderiv_eq_zero.1 (hP hp))
    exact disjoint_left.1 (hPQ p hp p hq) (Flow.self_mem_unstableSet_iff.2 hfix)
      (Flow.self_mem_stableSet_iff.2 hfix)
  rcases hxp with hxp | hxp <;> rcases hxq with hxq | hxq
  · exact disjoint_left.1 (Flow.disjoint_unstableSet hne) hxp hxq
  · exact disjoint_left.1 (hPQ p hp q hq) hxp hxq
  · exact disjoint_left.1 (hQP p hp q hq) hxq hxp
  · exact disjoint_left.1 (Flow.disjoint_stableSet hne) hxp hxq

end IsAdaptedPseudoGradient

end TauCeti

end
