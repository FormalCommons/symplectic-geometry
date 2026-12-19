/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.Closure
public import TauCeti.Geometry.Manifold.RegularValue
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.PartitionOfUnity
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothTransition.Shift
import SymplecticGeometry.Dynamics.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.LevelProjection
import SymplecticGeometry.Geometry.Manifold.Morse.PseudoGradient.RegularLevel
import TauCeti.Data.Set.Card
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.Morse.Stable.Breaking

/-!
# The trajectories of two unlinked sets of critical points in a band, and their rearrangement

Let `f` be a Morse function on a compact boundaryless manifold `M`, with an adapted pseudo-gradient
`X` (`TauCeti.IsAdaptedPseudoGradient f X`), and let `a < b` be regular values of `f`. Split the
critical points of `f` in the open band `f⁻¹(a, b)` into two sets `P` and `Q` that are *unlinked*:
no trajectory runs from a point of `P` to a point of `Q`, nor from a point of `Q` to a point of
`P`. For a set `S` of points, `hX.bandTrajectorySet a b S` is the set of points of the closed band
`f⁻¹[a, b]` that lie on the unstable or the stable set of a point of `S`; we write it `K S`.

This file proves the compactness and separation step of Milnor's rearrangement of critical levels,
and builds from it the function `μ` of that construction, constant along the trajectories. First,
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

The file also proves the step of Milnor's construction that makes the function constant along the
trajectories locally constant near the stable sets of `P`. Let `D` be a closed set disjoint from
`K P`, and `S` the set of points whose orbits meet the regular level `{f = a}` at a point of `D`.
If `S` accumulated on `W^s(p)` for some `p ∈ P`, the limit would break at `p` (by Tau Ceti's
`IsAdaptedPseudoGradient.exists_mem_closure_inter_unstableSet_of_mem_closure_inter_stableSet`)
and the closure of `S` would meet `W^u(p)` at a point `z ≠ p` tending to a critical point `r`. If
`f r > a`, then `r ∈ P` and one goes on from `r`; if `f r < a`, the orbit of `z` crosses the level,
so `z ∈ S`, and the level point of `z` lies in `D ∩ K P`. The induction on the number of critical
points below follows the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.reflTransGen_of_mem_closure_stableSet`.

Together, these steps give a function `μ` with values in `[0, 1]`, smooth on an open set `U`
containing the band and with derivative zero along `X` on `U`, that vanishes near `K P` and is
equal to `1` near `K Q`. Take a smooth Urysohn function `φ` on `M` (Mathlib's
`exists_contMDiffMap_zero_one_nhds_of_isClosed`) that is `0` near the trace of `K P` on the level
`a` and `1` near that of `K Q`, and set `μ = φ ∘ hX.levelPoint a` on the open set of orbits that
meet the level. A point of the band whose orbit misses the level lies on the stable set of a point
of `P` or of `Q`; near such points, the previous step shows that `φ ∘ hX.levelPoint a` is already
`0` (respectively `1`), so `μ` is set to that constant there.

Finally, Milnor's rearranged function is `g = f + (1 - μ) · α ∘ f + μ · β ∘ f`, where
`y ↦ y + α y` and `y ↦ y + β y` are smooth with positive derivative, equal to the identity near
the complement of `(a, b)` and to the translations by `s` and by `t` near the values of `f` on `P`
and on `Q` (`SymplecticGeometry.exists_contDiff_eventually_eq_const_neg_one_lt_deriv`). Since `μ`
is constant along `X`, the derivative of `g` along `X` is `df (X)` times a convex combination of
`1 + α' ∘ f` and `1 + β' ∘ f`, hence negative wherever `df ≠ 0`. Then `g` is `f + s` near `P`,
`f + t` near `Q` and `f` near the other critical points, so `g` is Morse with the critical points
of `f` (`TauCeti.IsMorse.of_forall_eventuallyEq_add_const`) and `X` is also adapted to `g`
(`TauCeti.IsAdaptedPseudoGradient.of_forall_eventuallyEq_add_const`).

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.bandTrajectorySet`: the points of the band `f⁻¹[a, b]` on the
  unstable or stable set of a point of `S`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.apply_le_apply_of_reflTransGen`: `f` does not increase along
  a chain of trajectories.
* `TauCeti.IsAdaptedPseudoGradient.mem_of_reflTransGen_of_lt_apply` and
  `TauCeti.IsAdaptedPseudoGradient.mem_of_reflTransGen_of_apply_lt`: a chain of trajectories that
  starts (respectively ends) in `P` and stays above `a` (respectively below `b`) stays in `P`.
* `TauCeti.IsAdaptedPseudoGradient.isClosed_bandTrajectorySet` and
  `TauCeti.IsAdaptedPseudoGradient.isCompact_bandTrajectorySet`: `K P` is closed and compact.
* `TauCeti.IsAdaptedPseudoGradient.isCompact_bandTrajectorySet_inter_preimage_singleton`: the trace
  of `K P` on a level is compact.
* `TauCeti.IsAdaptedPseudoGradient.disjoint_bandTrajectorySet`: `K P` and `K Q` are disjoint.
* `TauCeti.IsAdaptedPseudoGradient.disjoint_closure_inter_preimage_levelPoint_stableSet`: the orbits
  through a closed subset of the level `a` disjoint from `K P` do not accumulate on the stable set
  of a point of `P`.
* `exists_mem_union_mem_stableSet_of_notMem_setOfPred_exists_apply_flow_eq` and
  `preimage_Icc_subset_union_bandTrajectorySet`, both in `TauCeti.IsAdaptedPseudoGradient`: a
  point of the band whose orbit misses the level `a` lies on the stable set of a point of `P ∪ Q`,
  so the band is covered by those orbits that meet the level, `K P` and `K Q`.
* `TauCeti.IsAdaptedPseudoGradient.disjoint_bandTrajectorySet_closure_inter_preimage_levelPoint`:
  the same orbits do not accumulate on any point of `K P`.
* `TauCeti.IsAdaptedPseudoGradient.exists_contMDiffOn_mvfderiv_eq_zero_separating`: a function with
  values in `[0, 1]`, smooth with derivative zero along `X` on an open set containing the band,
  equal to `0` near `K P` and to `1` near `K Q`.
* `TauCeti.IsAdaptedPseudoGradient.exists_contMDiff_eventuallyEq_add_const`: Milnor's
  rearrangement in a band, a smooth `g` equal to `f` near the complement of the open band, to
  `f + s` near `P` and to `f + t` near `Q`, and decreasing along `X` wherever `df ≠ 0`.
* `TauCeti.IsAdaptedPseudoGradient.exists_isAdaptedPseudoGradient_eventuallyEq_add_const`: such a
  `g` that is Morse, has the critical points of `f`, and has `X` as an adapted pseudo-gradient.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §4.
* [M. Audin, M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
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
@[simp]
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

/-- **The function does not increase along a chain of trajectories.** If a chain of trajectories
runs from `c` to `d`, then `f d ≤ f c`. -/
theorem apply_le_apply_of_reflTransGen {c d : M} (h : Relation.ReflTransGen hX.FlowsTo c d) :
    f d ≤ f c := by
  rcases eq_or_ne d c with rfl | hdc
  · exact le_rfl
  · exact (apply_lt_apply_of_reflTransGen h hdc).le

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
    have hdc := apply_le_apply_of_reflTransGen (.single hcd)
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
    have hdc := apply_le_apply_of_reflTransGen (.single hcd)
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
    (isClosed_singleton.preimage hf.contMDiff.continuous)).isCompact

/-- **The trajectories of `P` and of `Q` through the band are disjoint.** If `P` consists of
critical points and no trajectory runs between a point of `P` and a point of `Q`, in either
direction, then `K P` and `K Q` are disjoint. Their traces on any level are then disjoint too, by
`Disjoint.mono`. -/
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

/-- **Orbits through a closed part of the lower level away from `K P` stay away from the stable
sets of `P`.** Let `a` be a regular value of a Morse function `f`, let the critical points of `f`
in `f⁻¹(a, b)` lie in `P ∪ Q`, with `P` a set of critical points in `f⁻¹(a, b)`, and suppose that
no trajectory runs from a point of `P` to a point of `Q`. Let `D` be a closed set disjoint from
`K P`, and `S` the set of points whose orbits meet the level `{f = a}` at a point of `D`. Then the
closure of `S` is disjoint from the stable set of every point of `P`. -/
theorem disjoint_closure_inter_preimage_levelPoint_stableSet (hf : IsMorse 𝓘(ℝ, E) f)
    (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b ⊆ P ∪ Q)
    (hP : P ⊆ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet p) (hX.flow.stableSet q))
    {D : Set M} (hD : IsClosed D) (hDK : Disjoint D (hX.bandTrajectorySet a b P)) (hp : p ∈ P) :
    Disjoint (closure ({x | ∃ t, f (hX.flow t x) = a} ∩ hX.levelPoint a ⁻¹' D))
      (hX.flow.stableSet p) := by
  set O := {x | ∃ t, f (hX.flow t x) = a}
  set S := O ∩ hX.levelPoint a ⁻¹' D
  -- A point of `S` on a trajectory of a point `c` of `P` would have its level point in `D ∩ K P`.
  have hS : ∀ c ∈ P, ∀ x ∈ S, x ∉ hX.flow.unstableSet c ∧ x ∉ hX.flow.stableSet c := by
    intro c hc x hx
    have hab : a ∈ Icc a b := ⟨le_rfl, ((hP hc).2.1.trans (hP hc).2.2).le⟩
    have hmem (h : hX.levelPoint a x ∈ hX.flow.unstableSet c ∨
        hX.levelPoint a x ∈ hX.flow.stableSet c) : False :=
      disjoint_left.1 hDK hx.2 (mem_bandTrajectorySet_iff.2
        ⟨(hX.apply_levelPoint hx.1).symm ▸ hab, c, hc, h⟩)
    refine ⟨fun h ↦ hmem (.inl ((hX.levelPoint_mem_unstableSet_iff a).2 h)), fun h ↦ hmem ?_⟩
    rw [levelPoint_def]
    exact .inr ((Flow.apply_mem_stableSet_iff _ _).2 h)
  have hSinv : IsInvariant hX.flow S := fun t x hx ↦
    ⟨Flow.isInvariant_setOfPred_exists_apply_eq hX.flow f a t hx.1, by
      rw [mem_preimage, hX.levelPoint_flow_of_isRegularValue ha hx.1]; exact hx.2⟩
  -- Induct on the number of critical points below `p`.
  induction hn : {c ∈ criticalPoints 𝓘(ℝ, E) f | f c < f p}.ncard
    using Nat.strong_induction_on generalizing p with
  | _ n ih =>
  refine disjoint_left.2 fun y hyS hyp ↦ ?_
  -- Break the limit at `p` and follow the outgoing orbit to the next critical point `r`.
  obtain ⟨z, hz, hzp⟩ := hX.exists_mem_closure_inter_unstableSet_of_mem_closure_inter_stableSet
    hf hSinv (disjoint_left.2 fun x hxS hx ↦ (hS p hp x hxS).2 hx) ⟨hyS, hyp⟩
  obtain ⟨r, hr, hzr⟩ := hX.exists_tendsto_atTop z
  have hzr : z ∈ hX.flow.stableSet r := Flow.mem_stableSet.2 hzr
  have hpr : p ≠ r := fun hpr ↦ hzp (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hz.2, hpr ▸ hzr⟩)
  have hzI := hX.mem_Ioo_of_mem_unstableSet_inter_stableSet hpr ⟨hz.2, hzr⟩
  rcases lt_or_gt_of_ne (fun h : f r = a ↦ ha.mfderiv_ne_zero h hr) with hra | hra
  · -- The orbit of `z` runs from above `a` near `p` to below `a` near `r`, so `z ∈ O ∩ closure S`,
    -- which is `S`.
    have hzO : z ∈ O := (hX.existsUnique_flow_eq_of_mem_unstableSet_inter_stableSet
      ⟨hz.2, hzr⟩ hra (hP hp).2.1).exists
    have hzS : z ∈ S := (hX.closure_inter_preimage_levelPoint_inter ha hD).subset ⟨hz.1, hzO⟩
    exact (hS p hp z hzS).1 hz.2
  · -- `r` lies in `P`, and has fewer critical points below it.
    have hrP := mem_of_reflTransGen_of_lt_apply hcrit (fun c hc ↦ (hP hc).2.2) hPQ hp
      (.single (flowsTo_iff.2 ⟨z, hz.2, hzr⟩)) hra
    have hlt := Set.ncard_sep_lt_lt_ncard_sep_lt (mem_criticalPoints_iff_mfderiv_eq_zero.2 hr)
      (hzI.1.trans hzI.2) (hf.finite_criticalPoints.subset (sep_subset _ _))
    exact disjoint_left.1 (ih _ (hn ▸ hlt) hrP rfl) hz.1 hzr

/-- **Points of a band whose orbits miss the lower level lie on the stable set of `P` or of `Q`.**
Let `a` and `b` be regular values of `f`, and let `P ∪ Q` contain the critical points of `f` in
`f⁻¹(a, b)`. A point `x` of `f⁻¹[a, b]` whose orbit never meets the level `{f = a}` lies on the
stable set of a point of `P ∪ Q`. -/
theorem exists_mem_union_mem_stableSet_of_notMem_setOfPred_exists_apply_flow_eq
    (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b ⊆ P ∪ Q) (hx : x ∈ f ⁻¹' Icc a b)
    (hxO : x ∉ {x | ∃ t, f (hX.flow t x) = a}) : ∃ r ∈ P ∪ Q, x ∈ hX.flow.stableSet r := by
  obtain ⟨r, hr, hrab, hxr⟩ :=
    hX.exists_mem_stableSet_of_notMem_setOfPred_exists_apply_flow_eq ha hb hx hxO
  exact ⟨r, hcrit ⟨hr, hrab⟩, hxr⟩

/-- **The band is covered by the orbits through the lower level and the trajectories of `P` and
`Q`.** Let `a` and `b` be regular values of `f`, and let `P ∪ Q` contain the critical points of
`f` in `f⁻¹(a, b)`. Every point of `f⁻¹[a, b]` either has an orbit that meets the level `{f = a}`,
or lies in `K P` or in `K Q`. -/
theorem preimage_Icc_subset_union_bandTrajectorySet (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a)
    (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b ⊆ P ∪ Q) :
    f ⁻¹' Icc a b ⊆ {x | ∃ t, f (hX.flow t x) = a} ∪
      (hX.bandTrajectorySet a b P ∪ hX.bandTrajectorySet a b Q) := by
  intro x hx
  by_cases hxO : x ∈ {x | ∃ t, f (hX.flow t x) = a}
  · exact .inl hxO
  obtain ⟨r, hrP | hrQ, hxr⟩ :=
    exists_mem_union_mem_stableSet_of_notMem_setOfPred_exists_apply_flow_eq ha hb hcrit hx hxO
  · exact .inr (.inl (mem_bandTrajectorySet_iff.2 ⟨hx, r, hrP, .inr hxr⟩))
  · exact .inr (.inr (mem_bandTrajectorySet_iff.2 ⟨hx, r, hrQ, .inr hxr⟩))

/-- **The trajectories of `P` stay away from the orbits through a closed part of the lower level
away from them.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.disjoint_closure_inter_preimage_levelPoint_stableSet`, with `b` a
regular value too, let `D` be a closed set disjoint from `K P`, and `S` the set of points whose
orbits meet the level `{f = a}` at a point of `D`. Then `K P` is disjoint from the closure of
`S`. -/
theorem disjoint_bandTrajectorySet_closure_inter_preimage_levelPoint (hf : IsMorse 𝓘(ℝ, E) f)
    (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b ⊆ P ∪ Q)
    (hP : P ⊆ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet p) (hX.flow.stableSet q))
    {D : Set M} (hD : IsClosed D) (hDK : Disjoint D (hX.bandTrajectorySet a b P)) :
    Disjoint (hX.bandTrajectorySet a b P)
      (closure ({x | ∃ t, f (hX.flow t x) = a} ∩ hX.levelPoint a ⁻¹' D)) := by
  refine disjoint_left.2 fun x hxK hxS ↦ ?_
  have hst (r : M) (hr : r ∈ P) (hxr : x ∈ hX.flow.stableSet r) : False :=
    disjoint_left.1 (disjoint_closure_inter_preimage_levelPoint_stableSet hf ha hcrit hP hPQ hD
      hDK hr) hxS hxr
  obtain ⟨hxab, p, hp, hxp | hxp⟩ := mem_bandTrajectorySet_iff.1 hxK
  · by_cases hxO : ∃ t, f (hX.flow t x) = a
    · -- The level point of `x` lies on `W^u(p)` and on the level `a`, so in `K P`, not in `D`.
      have hxS' := (hX.closure_inter_preimage_levelPoint_inter ha hD).subset ⟨hxS, hxO⟩
      refine disjoint_left.1 hDK hxS'.2 (mem_bandTrajectorySet_iff.2 ⟨?_, p, hp, .inl
        ((hX.levelPoint_mem_unstableSet_iff a).2 hxp)⟩)
      rw [hX.apply_levelPoint hxO]
      exact ⟨le_rfl, hxab.1.trans hxab.2⟩
    · -- Otherwise the orbit of `x` ends at a critical point `r` of the band, which lies in `P`.
      obtain ⟨r, hr, hxr⟩ :=
        exists_mem_union_mem_stableSet_of_notMem_setOfPred_exists_apply_flow_eq ha hb hcrit hxab hxO
      refine hst r (hr.resolve_right fun hrQ ↦ ?_) hxr
      exact disjoint_left.1 (hPQ p hp r hrQ) hxp hxr
  · exact hst p hp hxp

/-- **A function constant along the trajectories that separates those of `P` from those of `Q`.**
Let `f` be a Morse function with an adapted pseudo-gradient `X`, let `a` and `b` be regular values
of `f`, and split the critical points of `f` in `f⁻¹(a, b)` into two sets `P` and `Q` such that no
trajectory runs between a point of `P` and a point of `Q`, in either direction. Then there are an
open set `U` containing the band `f⁻¹[a, b]` and a function `μ : M → ℝ` with values in `[0, 1]`,
smooth on `U`, with derivative zero along `X` at every point of `U`, that vanishes on a
neighbourhood of `K P` and is equal to `1` on a neighbourhood of `K Q`.

The construction is that of the function `μ` in Milnor (§4), where the setting is a cobordism with
one critical point in each of `P` and `Q` rather than a band of a closed manifold: a smooth
Urysohn function on the level `{f = a}`, carried along the orbits by the level point, and set to
`0` or `1` near the orbits that do not reach that level. -/
theorem exists_contMDiffOn_mvfderiv_eq_zero_separating (hf : IsMorse 𝓘(ℝ, E) f)
    (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b ⊆ P ∪ Q)
    (hP : P ⊆ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b)
    (hQ : Q ⊆ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet p) (hX.flow.stableSet q))
    (hQP : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet q) (hX.flow.stableSet p)) :
    ∃ U : Set M, IsOpen U ∧ f ⁻¹' Icc a b ⊆ U ∧ ∃ μ : M → ℝ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ μ U ∧ (∀ x, μ x ∈ Icc 0 1) ∧
      (∀ x ∈ U, mvfderiv 𝓘(ℝ, E) μ x (X x) = 0) ∧
      (∀ᶠ x in 𝓝ˢ (hX.bandTrajectorySet a b P), μ x = 0) ∧
      (∀ᶠ x in 𝓝ˢ (hX.bandTrajectorySet a b Q), μ x = 1) := by
  classical
  set O := {x | ∃ t, f (hX.flow t x) = a}
  set L := f ⁻¹' {a}
  have hO : IsOpen O := hX.isOpen_setOfPred_exists_apply_flow_eq ha
  have hL : IsClosed L := isClosed_singleton.preimage hX.mdifferentiable.continuous
  -- The data of the roles of `P` and `Q` swapped.
  have hcrit' : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b ⊆ Q ∪ P := union_comm P Q ▸ hcrit
  have hQP' : ∀ q ∈ Q, ∀ p ∈ P, Disjoint (hX.flow.unstableSet q) (hX.flow.stableSet p) :=
    fun q hq p hp ↦ hQP p hp q hq
  have hPQ' : ∀ q ∈ Q, ∀ p ∈ P, Disjoint (hX.flow.unstableSet p) (hX.flow.stableSet q) :=
    fun q hq p hp ↦ hPQ p hp q hq
  have hKP := isClosed_bandTrajectorySet hf ha hb hcrit hP hPQ hQP
  have hKQ := isClosed_bandTrajectorySet hf ha hb hcrit' hQ hQP' hPQ'
  have hKPQ : Disjoint (hX.bandTrajectorySet a b P) (hX.bandTrajectorySet a b Q) :=
    disjoint_bandTrajectorySet (hP.trans inter_subset_left) hPQ hQP
  -- Disjoint open neighbourhoods `NP`, `NQ` of `K P`, `K Q`.
  obtain ⟨NP, NQ, hNP, hNQ, hKNP, hKNQ, hN⟩ :=
    SeparatedNhds.of_isCompact_isCompact hKP.isCompact hKQ.isCompact hKPQ
  -- A smooth Urysohn function, `0` on an open neighbourhood `VP` of the trace of `K P` on the
  -- level `a`, and `1` on an open neighbourhood `VQ` of that of `K Q`.
  obtain ⟨φ, hφP, hφQ, hφ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, E) (n := ⊤)
    (hKP.inter hL) (hKQ.inter hL) (hKPQ.mono inter_subset_left inter_subset_left)
  obtain ⟨VP, hVP, hKVP, hφVP⟩ := eventually_nhdsSet_iff_exists.1 hφP
  obtain ⟨VQ, hVQ, hKVQ, hφVQ⟩ := eventually_nhdsSet_iff_exists.1 hφQ
  set SP := O ∩ hX.levelPoint a ⁻¹' (L \ VP)
  set SQ := O ∩ hX.levelPoint a ⁻¹' (L \ VQ)
  have hSP : Disjoint (hX.bandTrajectorySet a b P) (closure SP) :=
    disjoint_bandTrajectorySet_closure_inter_preimage_levelPoint hf ha hb hcrit hP hPQ
      (hL.sdiff hVP) (disjoint_left.2 fun x hx hxK ↦ hx.2 (hKVP ⟨hxK, hx.1⟩))
  have hSQ : Disjoint (hX.bandTrajectorySet a b Q) (closure SQ) :=
    disjoint_bandTrajectorySet_closure_inter_preimage_levelPoint hf ha hb hcrit' hQ hQP'
      (hL.sdiff hVQ) (disjoint_left.2 fun x hx hxK ↦ hx.2 (hKVQ ⟨hxK, hx.1⟩))
  -- On `O` the level point lies in `VP` off `SP`, and in `VQ` off `SQ`.
  have hπ {V : Set M} {x : M} (hxO : x ∈ O)
      (hx : x ∉ closure (O ∩ hX.levelPoint a ⁻¹' (L \ V))) : hX.levelPoint a x ∈ V :=
    by_contra fun h ↦ hx (subset_closure ⟨hxO, hX.apply_levelPoint hxO, h⟩)
  set μ : M → ℝ := fun x ↦ if x ∈ O then φ (hX.levelPoint a x) else if x ∈ NQ then 1 else 0
  have hμP : EqOn μ 0 (NP \ closure SP) := fun x hx ↦ by
    by_cases hxO : x ∈ O
    · simpa [μ, hxO] using hφVP _ (hπ hxO hx.2)
    · simp [μ, hxO, disjoint_left.1 hN hx.1]
  have hμQ : EqOn μ 1 (NQ \ closure SQ) := fun x hx ↦ by
    by_cases hxO : x ∈ O
    · simpa [μ, hxO] using hφVQ _ (hπ hxO hx.2)
    · simp [μ, hxO, hx.1]
  have hUP : IsOpen (NP \ closure SP) := hNP.sdiff isClosed_closure
  have hUQ : IsOpen (NQ \ closure SQ) := hNQ.sdiff isClosed_closure
  -- Near each point of `U`, `μ` agrees with a smooth function that is constant along `X`.
  have hloc : ∀ x ∈ O ∪ (NP \ closure SP) ∪ (NQ \ closure SQ), ∃ g : M → ℝ, μ =ᶠ[𝓝 x] g ∧
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ g x ∧ mvfderiv 𝓘(ℝ, E) g x (X x) = 0 := by
    rintro x ((hx | hx) | hx)
    · refine ⟨φ ∘ hX.levelPoint a,
        Filter.eventually_of_mem (hO.mem_nhds hx) fun y hy ↦ by simp [μ, hy],
        (hX.contMDiffOn_comp_levelPoint le_top hf.contMDiff ha
          φ.contMDiff.contMDiffOn).contMDiffAt
          (hO.mem_nhds hx),
        hX.mvfderiv_comp_levelPoint_apply_eq_zero (hf.contMDiff.of_le (by simp)) ha hx
          (φ.contMDiff.mdifferentiableAt (by simp))⟩
    · exact ⟨fun _ ↦ 0, Filter.eventually_of_mem (hUP.mem_nhds hx) hμP, contMDiffAt_const,
        by simp [mvfderiv_const]⟩
    · exact ⟨fun _ ↦ 1, Filter.eventually_of_mem (hUQ.mem_nhds hx) hμQ, contMDiffAt_const,
        by simp [mvfderiv_const]⟩
  refine ⟨O ∪ (NP \ closure SP) ∪ (NQ \ closure SQ), (hO.union hUP).union hUQ, fun x hx ↦ ?_,
    μ, fun x hx ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · -- A point of the band lies in `O`, in `K P` or in `K Q`.
    rcases preimage_Icc_subset_union_bandTrajectorySet ha hb hcrit hx with hxO | hxK | hxK
    · exact .inl (.inl hxO)
    · exact .inl (.inr ⟨hKNP hxK, disjoint_left.1 hSP hxK⟩)
    · exact .inr ⟨hKNQ hxK, disjoint_left.1 hSQ hxK⟩
  · obtain ⟨g, hμg, hg, -⟩ := hloc x hx
    exact (hg.congr_of_eventuallyEq hμg).contMDiffWithinAt
  · by_cases hxO : x ∈ O
    · simpa [μ, hxO] using hφ _
    · by_cases hxQ : x ∈ NQ <;> simp [μ, hxO, hxQ]
  · obtain ⟨g, hμg, -, hg⟩ := hloc x hx
    rw [hμg.mvfderiv_eq, hg]
  · exact Filter.eventually_of_mem
      (hUP.mem_nhdsSet.2 fun x hx ↦ ⟨hKNP hx, disjoint_left.1 hSP hx⟩) hμP
  · exact Filter.eventually_of_mem
      (hUQ.mem_nhdsSet.2 fun x hx ↦ ⟨hKNQ hx, disjoint_left.1 hSQ hx⟩) hμQ


/-- **Milnor's rearrangement of critical levels in a band.** Let `f` be a Morse function with an
adapted pseudo-gradient `X`, let `a < b` be regular values of `f`, and split the critical points in
the open band `f⁻¹(a, b)` into two sets `P` and `Q` such that no trajectory runs between a point of
`P` and a point of `Q`, in either direction. Given reals `s` and `t` that keep the values
`f p + s`, `p ∈ P`, and `f q + t`, `q ∈ Q`, inside `(a, b)`, there is a smooth `g : M → ℝ` equal
to `f` on a neighbourhood of the complement of the open band, equal to `f + s` near each point of
`P` and to `f + t` near each point of `Q`, and strictly decreasing along `X` wherever `df ≠ 0`.

The function is `g = G (f, μ)` for the function `μ` of
`TauCeti.IsAdaptedPseudoGradient.exists_contMDiffOn_mvfderiv_eq_zero_separating` and
`G (y, m) = y + (1 - m) φ y + m ψ y`, where `y ↦ y + φ y` and `y ↦ y + ψ y` have positive
derivative and translate the values of `f` on `P` by `s` and on `Q` by `t`. Milnor (§4) proves
this for a cobordism with one critical point in each of `P` and `Q`; here the setting is a band of
a closed manifold with two finite sets of critical points. -/
theorem exists_contMDiff_eventuallyEq_add_const (hf : IsMorse 𝓘(ℝ, E) f)
    (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b ⊆ P ∪ Q)
    (hP : P ⊆ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b)
    (hQ : Q ⊆ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet p) (hX.flow.stableSet q))
    (hQP : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet q) (hX.flow.stableSet p)) {s t : ℝ}
    (hs : ∀ p ∈ P, f p + s ∈ Ioo a b) (ht : ∀ q ∈ Q, f q + t ∈ Ioo a b) :
    ∃ g : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g ∧ (∀ᶠ x in 𝓝ˢ (f ⁻¹' (Ioo a b)ᶜ), g x = f x) ∧
      (∀ p ∈ P, g =ᶠ[𝓝 p] fun x ↦ f x + s) ∧ (∀ q ∈ Q, g =ᶠ[𝓝 q] fun x ↦ f x + t) ∧
      ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) g x (X x) < 0 := by
  obtain ⟨U, hU, hbandU, μ, hμ, hμ01, hdμ, hμP, hμQ⟩ :=
    exists_contMDiffOn_mvfderiv_eq_zero_separating hf ha hb hcrit hP hQ hPQ hQP
  have hfc : Continuous f := hf.contMDiff.continuous
  have hfin : (criticalPoints 𝓘(ℝ, E) f).Finite := hf.finite_criticalPoints
  obtain ⟨φ, hφ, hφ0, hφP, hφ'⟩ :=
    SymplecticGeometry.exists_contDiff_eventually_eq_const_neg_one_lt_deriv
    ((hfin.subset (hP.trans inter_subset_left)).image f).isCompact
    (by rintro _ ⟨p, hp, rfl⟩; exact ⟨(hP hp).2, hs p hp⟩)
  obtain ⟨ψ, hψ, hψ0, hψQ, hψ'⟩ :=
    SymplecticGeometry.exists_contDiff_eventually_eq_const_neg_one_lt_deriv
    ((hfin.subset (hQ.trans inter_subset_left)).image f).isCompact
    (by rintro _ ⟨q, hq, rfl⟩; exact ⟨(hQ hq).2, ht q hq⟩)
  set g : M → ℝ := fun x ↦ f x + φ (f x) + μ x * (ψ (f x) - φ (f x))
  -- Near the complement of the open band, `φ ∘ f` and `ψ ∘ f` vanish, so `g = f`.
  have hgf : ∀ᶠ x in 𝓝ˢ (f ⁻¹' (Ioo a b)ᶜ), g x = f x := by
    refine ((hfc.tendsto_nhdsSet (mapsTo_preimage f _)).eventually (hφ0.and hψ0)).mono
      fun x hx ↦ ?_
    simp [g, hx.1, hx.2]
  have hgf_nhds {x : M} (hx : f x ∉ Ioo a b) : g =ᶠ[𝓝 x] f :=
    (eventually_nhdsSet_iff_forall.1 hgf) x hx
  have hφd : ∀ y, DifferentiableAt ℝ φ y := hφ.differentiable (by simp)
  have hψd : ∀ y, DifferentiableAt ℝ ψ y := hψ.differentiable (by simp)
  have hfd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f := hf.contMDiff.mdifferentiable (by simp)
  have hband {x : M} (hx : f x ∈ Ioo a b) : U ∈ 𝓝 x :=
    hU.mem_nhds (hbandU (Ioo_subset_Icc_self hx))
  -- Near `K P`, `μ = 0`; near `K Q`, `μ = 1`.
  have hμp {p : M} (hp : p ∈ P) : ∀ᶠ x in 𝓝 p, μ x = 0 :=
    (eventually_nhdsSet_iff_forall.1 hμP) p (mem_bandTrajectorySet_iff.2
      ⟨Ioo_subset_Icc_self (hP hp).2, p, hp, .inl (hX.mem_unstableSet_self (hP hp).1)⟩)
  have hμq {q : M} (hq : q ∈ Q) : ∀ᶠ x in 𝓝 q, μ x = 1 :=
    (eventually_nhdsSet_iff_forall.1 hμQ) q (mem_bandTrajectorySet_iff.2
      ⟨Ioo_subset_Icc_self (hQ hq).2, q, hq, .inl (hX.mem_unstableSet_self (hQ hq).1)⟩)
  refine ⟨g, fun x ↦ ?_, hgf, fun p hp ↦ ?_, fun q hq ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hx : f x ∈ Ioo a b
    · have hμx := hμ.contMDiffAt (hband hx)
      have hfx := hf.contMDiff x
      exact (hfx.add ((hφ.contMDiff (f x)).comp x hfx)).add
        (hμx.mul (((hψ.contMDiff (f x)).comp x hfx).sub ((hφ.contMDiff (f x)).comp x hfx)))
    · exact (hf.contMDiff x).congr_of_eventuallyEq (hgf_nhds hx)
  · filter_upwards [hμp hp, hfc.continuousAt.eventually
      ((eventually_nhdsSet_iff_forall.1 hφP) (f p) (mem_image_of_mem f hp))] with x hx hφx
    simp [g, hx, hφx]
  · filter_upwards [hμq hq, hfc.continuousAt.eventually
      ((eventually_nhdsSet_iff_forall.1 hψQ) (f q) (mem_image_of_mem f hq))] with x hx hψx
    simp [g, hx, hψx]
  · by_cases hxb : f x ∈ Ioo a b
    · have hμx : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) μ x :=
        (hμ.contMDiffAt (hband hxb)).mdifferentiableAt (by simp)
      have hφf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (φ ∘ f) x :=
        (hφd (f x)).comp_mdifferentiableAt (hfd x)
      have hψf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) (ψ ∘ f) x :=
        (hψd (f x)).comp_mdifferentiableAt (hfd x)
      have hg : g = f + φ ∘ f + μ * (ψ ∘ f - φ ∘ f) := rfl
      have hlt := hX.mvfderiv_apply_lt_zero x hx
      rw [hg, mvfderiv_add ((hfd x).add hφf) (hμx.mul (hψf.sub hφf)),
        mvfderiv_add (hfd x) hφf, mvfderiv_mul hμx (hψf.sub hφf), mvfderiv_sub hψf hφf,
        mvfderiv_scalar_comp (hfd x) (hφd (f x)), mvfderiv_scalar_comp (hfd x) (hψd (f x))]
      simp only [Pi.sub_apply, Function.comp_apply, add_apply, smul_apply, smul_eq_mul, sub_apply,
        hdμ x (hbandU (Ioo_subset_Icc_self hxb))]
      obtain ⟨h0, h1⟩ := hμ01 x
      have hA := hφ' (f x)
      have hB := hψ' (f x)
      -- The coefficient of `df (X)` is `(1 - μ) (1 + φ') + μ (1 + ψ') > 0`.
      have hpos : 0 < (1 - μ x) * (1 + deriv φ (f x)) + μ x * (1 + deriv ψ (f x)) := by
        rcases h1.lt_or_eq with h1 | h1
        · nlinarith [mul_pos (sub_pos.2 h1) (show 0 < 1 + deriv φ (f x) by linarith),
            mul_nonneg h0 (show 0 ≤ 1 + deriv ψ (f x) by linarith)]
        · rw [h1]; linarith
      nlinarith [mul_neg_of_pos_of_neg hpos hlt]
    · rw [(hgf_nhds hxb).mvfderiv_eq]
      exact hX.mvfderiv_apply_lt_zero x hx

/-- **The rearranged function keeps the adapted pseudo-gradient.** In the setting of
`TauCeti.IsAdaptedPseudoGradient.exists_contMDiff_eventuallyEq_add_const`, the function `g` can
be chosen Morse, with the same critical points as `f`, and with `X` as an adapted
pseudo-gradient. Since `g` is `f` plus a constant near each critical point of `f`, these critical
points also have equal Morse indices for `f` and `g`
(`TauCeti.manifoldMorseIndex_eq_of_forall_eventuallyEq_add_const`), and `X` keeps the
Morse–Smale condition (`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.congr`). -/
theorem exists_isAdaptedPseudoGradient_eventuallyEq_add_const (hf : IsMorse 𝓘(ℝ, E) f)
    (ha : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f a) (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b)
    (hcrit : criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b ⊆ P ∪ Q)
    (hP : P ⊆ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b)
    (hQ : Q ⊆ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Ioo a b)
    (hPQ : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet p) (hX.flow.stableSet q))
    (hQP : ∀ p ∈ P, ∀ q ∈ Q, Disjoint (hX.flow.unstableSet q) (hX.flow.stableSet p)) {s t : ℝ}
    (hs : ∀ p ∈ P, f p + s ∈ Ioo a b) (ht : ∀ q ∈ Q, f q + t ∈ Ioo a b) :
    ∃ g : M → ℝ, IsMorse 𝓘(ℝ, E) g ∧ criticalPoints 𝓘(ℝ, E) g = criticalPoints 𝓘(ℝ, E) f ∧
      IsAdaptedPseudoGradient g X ∧ (∀ᶠ x in 𝓝ˢ (f ⁻¹' (Ioo a b)ᶜ), g x = f x) ∧
      (∀ p ∈ P, g =ᶠ[𝓝 p] fun x ↦ f x + s) ∧ (∀ q ∈ Q, g =ᶠ[𝓝 q] fun x ↦ f x + t) := by
  obtain ⟨g, hg, hgf, hgP, hgQ, hdg⟩ :=
    exists_contMDiff_eventuallyEq_add_const hf ha hb hcrit hP hQ hPQ hQP hs ht
  have hloc : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → ∃ c, g =ᶠ[𝓝 p] fun x ↦ f x + c := by
    intro p hp
    by_cases hpb : f p ∈ Ioo a b
    · rcases hcrit ⟨mem_criticalPoints_iff_mfderiv_eq_zero.2 hp, hpb⟩ with hpP | hpQ
      · exact ⟨s, hgP p hpP⟩
      · exact ⟨t, hgQ p hpQ⟩
    · exact ⟨0, ((eventually_nhdsSet_iff_forall.1 hgf) p hpb).mono fun x hx ↦ by simp [hx]⟩
  exact ⟨g, hf.of_forall_eventuallyEq_add_const hg hdg hloc,
    criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc,
    hX.of_forall_eventuallyEq_add_const hdg hloc, hgf, hgP, hgQ⟩

end IsAdaptedPseudoGradient

end TauCeti

end
