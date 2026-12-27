/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords
public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Level
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLimits
import SymplecticGeometry.Dynamics.Flow.Orbit.Basic
import SymplecticGeometry.Dynamics.Flow.Stable
import TauCeti.Dynamics.Flow.LevelCrossing
import TauCeti.Topology.Closure

/-!
# The gluing through several boxes: the rest points of the broken trajectory of a chain

A chain `c` of `SymplecticGeometry.BoxChainData` that follows the negative gradient flow `φ`,
whose pieces of nonzero box parameter run along one orbit of `φ` and whose pieces of box
parameter `0` enter in the stable set and leave in the unstable set of the critical point
`D.c (i + 1)` of their box `i`, runs along a broken trajectory of `φ`
(`SymplecticGeometry.BoxChainData.exists_brokenTrajectory_chainOrbits`). This file shows that the
rest points `x 0, …, x k` of any such broken trajectory from `xs` to `ye` are exactly `xs`, `ye`
and the critical points `D.c (i + 1)` of the boxes `i` of parameter `0`.

The inclusion `⊆` holds because every point of the orbits of the chain that is not a rest point
lies in the stable set of one of these points, and a component `z j` of the broken trajectory,
which is not a rest point, lies in the stable set of `x (j + 1)`; limits in a Hausdorff space are
unique. For `⊇`, induct downward over the boxes: each exit point lies in the stable set of a rest
point of the broken trajectory. At a box `i` of parameter `0`, its exit point also lies in the
unstable set of `D.c (i + 1)`; it is either a rest point, and then equal to both limits, or on the
orbit of some `z j`, and then `D.c (i + 1) = x j`. No hypothesis on the values `f (D.c (i + 1))`
is needed.

From this, the broken trajectory that the points of such a chain on a dense family of regular
levels record (`BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_runsAlongBroken`)
passes through the points of the chain: through each point `z` of `BoxChainData.chainOrbits c`
that the flow moves, with `f z` strictly between `f ye'` and `f xs'`, where
`xs' = cond bs (D.c 1) xs` and `ye' = cond be (D.c (n + 1)) ye`, and through the critical point
`D.c (j + 1)` of each box `j` of parameter `0` whose level lies in `[f ye', f xs']`. The critical
point of a box of nonzero parameter lies in `chainOrbits c` too, but the chain only passes near
it; and above `f (D.c 1)` at a broken start, or below `f (D.c (n + 1))` at a broken end, the
orbits of the chain are not part of the record. Hence the two hypotheses on `z`. The proof adapts
that of `BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq` to any box
parameters: apply `Flow.brokenTrajectoryLevelPoint_eq_of_forall_mem_orbit` to the broken
trajectory along the orbits of `D.replaceEnds bs be c` that
`BoxChainData.exists_brokenTrajectory_chainOrbits` gives, whose orbits meet each regular level
once (`BoxChainData.eq_of_mem_chainOrbits_of_apply_eq`). A moved point lies on these orbits
(`BoxChainData.mem_chainOrbits_replaceEnds_of_followsFlow`), and the critical point of a box of
parameter `0` is one of the rest points (`BoxChainData.range_eq_of_brokenTrajectory_replaceEnds`).

## Main results

* `SymplecticGeometry.BoxChainData.exists_mem_stableSet_exit`: if a set `S` contains the end `ye`
  of the chain and the critical point of each box of parameter `0` whose exit point lies in the
  stable set of a point of `S`, then every exit point of the chain lies in the stable set of a
  point of `S`.
* `SymplecticGeometry.BoxChainData.forall_eq_or_exists_mem_stableSet_of_mem_chainOrbits`: every
  point of the orbits of the chain is a rest point or lies in the stable set of `ye` or of the
  critical point of a box of parameter `0`.
* `SymplecticGeometry.BoxChainData.range_eq_of_brokenTrajectory`: the rest points of a broken
  trajectory from `xs` to `ye` along the orbits of the chain are `xs`, `ye` and the critical points
  of the boxes of parameter `0`.
* `SymplecticGeometry.BoxChainData.range_eq_of_brokenTrajectory_replaceEnds`: the same for the
  broken trajectory from `xs' = cond bs (D.c 1) xs` to `ye' = cond be (D.c (n + 1)) ye` along the
  orbits of `D.replaceEnds bs be c`, for a chain under the hypotheses
  of `BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_runsAlongBroken`.
* `SymplecticGeometry.BoxChainData.exists_entrance_mem_unstableSet_inter_stableSet_of_ne_zero`:
  for a chain that runs along a broken trajectory, where the values of `f` at the critical points
  of the boxes strictly decrease and lie strictly below `f xs` and above `f ye` at the ends that
  are not broken, the entrance point into a box of nonzero parameter runs from above the level of
  the critical point of the box to below it, so it is not a rest point.
* `SymplecticGeometry.BoxChainData.RunsAlongBroken.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_eq_of_mem_or_eq_c`: the common step, for a moved
  point of the orbits of `D.replaceEnds bs be c` or the critical point of a box of parameter `0`,
  on a level in `[f ye', f xs']`.
* `SymplecticGeometry.BoxChainData.RunsAlongBroken.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_eq` and
  `SymplecticGeometry.BoxChainData.RunsAlongBroken.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_c_eq`: the broken trajectory recorded by a chain
  that runs along a broken trajectory passes through its moved points and through the critical
  points of its boxes of parameter `0`.
* `SymplecticGeometry.BoxChainData.RunsAlongBroken.`
  `param_eq_zero_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq`: conversely, where the values
  of `f` at the critical points of the boxes strictly decrease, a box whose critical point lies
  strictly between the levels of the ends and on the recorded broken trajectory has parameter `0`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf) {n : ℕ}
  {c : Chains M (n + 1)}

/-- **Every exit point lies in a stable set of `S`.** Let `c` be a chain that follows the flow,
whose pieces of nonzero parameter run along one orbit, whose pieces of parameter `0` enter in the
stable set and leave in the unstable set of the critical point of their box, and whose last exit
point lies in the stable set of `ye`. Let `S` be a set that contains `ye` and, for every box `i`
of parameter `0` whose exit point lies in the stable set of a point of `S`, the critical point
`D.c (i + 1)`. Then every exit point of `c` lies in the stable set of a point of `S`. -/
theorem exists_mem_stableSet_exit (hc : D.FollowsFlow c)
    (hflow : ∀ i : Fin (n + 1), c.2.1 i ≠ 0 →
      ∃ t, negGradientFlow g hf t (c.2.2 i).1 = (c.2.2 i).2)
    (hzero : ∀ i : Fin (n + 1), c.2.1 i = 0 →
      (c.2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        (c.2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)))
    {ye : M} (hye : (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye) {S : Set M}
    (hyeS : ye ∈ S)
    (hS : ∀ i : Fin (n + 1), c.2.1 i = 0 →
      (∃ s ∈ S, (c.2.2 i).2 ∈ (negGradientFlow g hf).stableSet s) → D.c (i + 1) ∈ S)
    (j : Fin (n + 1)) : ∃ s ∈ S, (c.2.2 j).2 ∈ (negGradientFlow g hf).stableSet s := by
  induction j using Fin.reverseInduction with
  | last => exact ⟨ye, hyeS, hye⟩
  | cast j ih =>
    -- The exit point of box `j` and the entrance point of box `j + 1` lie on one orbit.
    have key : ∀ s, (c.2.2 j.castSucc).2 ∈ (negGradientFlow g hf).stableSet s ↔
        (c.2.2 j.succ).1 ∈ (negGradientFlow g hf).stableSet s := fun s ↦ by
      rw [hc.entrance_succ, Flow.apply_mem_stableSet_iff]
    by_cases h0 : c.2.1 j.succ = 0
    · exact ⟨_, hS _ h0 ih, (key _).2 (hzero _ h0).1⟩
    · obtain ⟨s, hs, hm⟩ := ih
      exact ⟨s, hs, (key s).2 ((exit_mem_iff_entrance_mem_of_ne_zero hflow
        (Flow.isInvariant_stableSet _ _) h0).1 hm)⟩

/-- **The limits of the orbits of a chain.** Let `c` be a chain that follows the flow, whose boxes
sit at critical points, whose pieces of nonzero parameter run along one orbit, whose pieces of
parameter `0` enter in the stable set and leave in the unstable set of the critical point of their
box, and whose last exit point lies in the stable set of `ye`. Every point of
`BoxChainData.chainOrbits c` is a rest point of the flow, or lies in the stable set of `ye` or of
the critical point `D.c (i + 1)` of a box `i` of parameter `0`. -/
theorem forall_eq_or_exists_mem_stableSet_of_mem_chainOrbits (hc : D.FollowsFlow c)
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hflow : ∀ i : Fin (n + 1), c.2.1 i ≠ 0 →
      ∃ t, negGradientFlow g hf t (c.2.2 i).1 = (c.2.2 i).2)
    (hzero : ∀ i : Fin (n + 1), c.2.1 i = 0 →
      (c.2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        (c.2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)))
    {ye : M} (hye : (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye) {m : M}
    (hm : m ∈ D.chainOrbits c) :
    (∀ t, negGradientFlow g hf t m = m) ∨
      ∃ s ∈ insert ye {m' | ∃ i, c.2.1 i = 0 ∧ m' = D.c (i + 1)},
        m ∈ (negGradientFlow g hf).stableSet s := by
  set S := insert ye {m' | ∃ i, c.2.1 i = 0 ∧ m' = D.c (i + 1)}
  have hexit := D.exists_mem_stableSet_exit (S := S) hc hflow hzero hye (mem_insert ye _)
    fun i hi _ ↦ mem_insert_of_mem _ ⟨i, hi, rfl⟩
  -- Each entrance point lies in the stable set of a point of `S`.
  have hent : ∀ j : Fin (n + 1), ∃ s ∈ S, (c.2.2 j).1 ∈ (negGradientFlow g hf).stableSet s := by
    intro j
    by_cases h0 : c.2.1 j = 0
    · exact ⟨_, mem_insert_of_mem _ ⟨j, h0, rfl⟩, (hzero j h0).1⟩
    · obtain ⟨s, hs, hm⟩ := hexit j
      exact ⟨s, hs, (exit_mem_iff_entrance_mem_of_ne_zero hflow
        (Flow.isInvariant_stableSet _ _) h0).1 hm⟩
  rcases D.mem_chainOrbits_iff.1 hm with ⟨t, rfl⟩ | ⟨j, ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl⟩
  · obtain ⟨s, hs, h⟩ := hent 0
    exact Or.inr ⟨s, hs, (Flow.apply_mem_stableSet_iff _ t).2
      ((hc.entrance_zero_mem_iff (Flow.isInvariant_stableSet _ _)).1 h)⟩
  · obtain ⟨s, hs, h⟩ := hent j
    exact Or.inr ⟨s, hs, (Flow.apply_mem_stableSet_iff _ t).2 h⟩
  · obtain ⟨s, hs, h⟩ := hexit j
    exact Or.inr ⟨s, hs, (Flow.apply_mem_stableSet_iff _ t).2 h⟩
  · exact Or.inl (negGradientFlow_eq_self g hf (hcrit j))

/-- **The rest points of the broken trajectory of a chain.** Let `c` be a chain that follows the
flow, whose boxes sit at critical points, whose pieces of nonzero parameter run along one orbit,
whose pieces of parameter `0` enter in the stable set and leave in the unstable set of the
critical point of their box, and whose last exit point lies in the stable set of `ye`. Let
`x 0 = xs, …, x k = ye` be the rest points and `z j` the components of a broken trajectory along
the orbits of `c`, as given by `BoxChainData.exists_brokenTrajectory_chainOrbits`. Then the rest
points `x j` are exactly `xs`, `ye` and the critical points `D.c (i + 1)` of the boxes `i` of
parameter `0`. -/
theorem range_eq_of_brokenTrajectory (hc : D.FollowsFlow c)
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hflow : ∀ i : Fin (n + 1), c.2.1 i ≠ 0 →
      ∃ t, negGradientFlow g hf t (c.2.2 i).1 = (c.2.2 i).2)
    (hzero : ∀ i : Fin (n + 1), c.2.1 i = 0 →
      (c.2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        (c.2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)))
    {xs ye : M} (hye : (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye)
    {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M} (hx0 : x 0 = xs) (hxl : x (Fin.last k) = ye)
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ (negGradientFlow g hf).unstableSet (x j.castSucc) ∩
      (negGradientFlow g hf).stableSet (x j.succ))
    (hzc : ∀ j, z j ∈ D.chainOrbits c)
    (hcov : ∀ m ∈ D.chainOrbits c, (∀ t, negGradientFlow g hf t m = m) ∨
      ∃ j t, negGradientFlow g hf t (z j) = m) :
    range x = {xs, ye} ∪ {m | ∃ i, c.2.1 i = 0 ∧ m = D.c (i + 1)} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨j, rfl⟩
    cases j using Fin.cases with
    | zero => exact mem_union_left _ (hx0 ▸ mem_insert _ _)
    | succ j =>
      -- `z j` is not a rest point, so it lies in the stable set of a point of the right side.
      rcases D.forall_eq_or_exists_mem_stableSet_of_mem_chainOrbits hc hcrit hflow hzero hye
        (hzc j) with hr | ⟨s, hs, hzs⟩
      · exact absurd (Flow.eq_of_mem_unstableSet_inter_stableSet_of_forall_eq hr (hz j))
          (hxne j)
      have hxs : x j.succ = s := by
        by_contra hne
        exact disjoint_left.1 (Flow.disjoint_stableSet hne) (hz j).2 hzs
      rw [hxs]
      rcases mem_insert_iff.1 hs with rfl | hs
      · exact mem_union_left _ (mem_insert_of_mem _ (mem_singleton _))
      · exact mem_union_right _ hs
  -- A box of parameter `0` whose exit point lies in the stable set of a rest point of the broken
  -- trajectory has its critical point among them.
  have hK : ∀ i : Fin (n + 1), c.2.1 i = 0 →
      (∃ s ∈ range x, (c.2.2 i).2 ∈ (negGradientFlow g hf).stableSet s) →
        D.c (i + 1) ∈ range x := by
    rintro i hi ⟨_, ⟨l, rfl⟩, hs⟩
    have hu := (hzero i hi).2
    rcases hcov _ (D.exit_mem_chainOrbits c i) with hr | ⟨j, t, ht⟩
    · exact ⟨l, (Flow.eq_of_mem_unstableSet_inter_stableSet_of_forall_eq hr ⟨hu, hs⟩).symm⟩
    · have hxj : (c.2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (x j.castSucc) :=
        ht ▸ (Flow.apply_mem_unstableSet_iff _ t).2 (hz j).1
      refine ⟨j.castSucc, ?_⟩
      by_contra hne
      exact disjoint_left.1 (Flow.disjoint_unstableSet hne) hxj hu
  have hexit := D.exists_mem_stableSet_exit (S := range x) hc hflow hzero hye ⟨Fin.last k, hxl⟩ hK
  rintro m ((rfl | rfl) | ⟨i, hi, rfl⟩)
  · exact ⟨0, hx0⟩
  · exact ⟨Fin.last k, hxl⟩
  · exact hK i hi (hexit i)

/-- **The rest points of the broken trajectory of a chain with replaced ends.** Let `c` be a chain
through `n + 1` boxes that follows the flow (`BoxChainData.FollowsFlow`), whose boxes sit at
critical points, and which runs along a broken trajectory between its ends
(`BoxChainData.RunsAlongBroken`), as in
`BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_runsAlongBroken`. Put
`xs' = cond bs (D.c 1) xs` and `ye' = cond be (D.c (n + 1)) ye`. Let `x 0 = xs', …, x k = ye'` be
the rest points and `z j` the components of a broken trajectory along the orbits of
`D.replaceEnds bs be c`, as given by `BoxChainData.exists_brokenTrajectory_chainOrbits`. Then the
rest points `x j` are exactly `xs'`, `ye'` and the critical points `D.c (i + 1)` of the boxes `i`
of parameter `0`. -/
theorem range_eq_of_brokenTrajectory_replaceEnds [RiemannianBundle
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] (hΦ : D.ReadsFlow)
    (hT : D.FollowsFlow c)
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    {bs be : Bool} {xs ye : M} (hrun : D.RunsAlongBroken c bs be xs ye)
    {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M} (hx0 : x 0 = cond bs (D.c 1) xs)
    (hxl : x (Fin.last k) = cond be (D.c (n + 1)) ye)
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ (negGradientFlow g hf).unstableSet (x j.castSucc) ∩
      (negGradientFlow g hf).stableSet (x j.succ))
    (hzc : ∀ j, z j ∈ D.chainOrbits (D.replaceEnds bs be c))
    (hcov : ∀ m ∈ D.chainOrbits (D.replaceEnds bs be c), (∀ t, negGradientFlow g hf t m = m) ∨
      ∃ j t, negGradientFlow g hf t (z j) = m) :
    range x = {cond bs (D.c 1) xs, cond be (D.c (n + 1)) ye} ∪
      {m | ∃ i, c.2.1 i = 0 ∧ m = D.c (i + 1)} := by
  have hcrit₁ : D.c 1 ∈ criticalPoints 𝓘(ℝ, E) f := by simpa using hcrit 0
  have hcritₙ : D.c (n + 1) ∈ criticalPoints 𝓘(ℝ, E) f := by simpa using hcrit (Fin.last n)
  have hĉ := hrun.replaceEnds_spec hΦ hT hcrit
  have hye' := hĉ.chainEnd_mem_stableSet
  rw [chainEnd_succ] at hye'
  simpa using D.range_eq_of_brokenTrajectory hĉ.followsFlow hcrit
    (fun i hi ↦ D.exists_negGradientFlow_fst_eq_snd_replaceEnds hΦ hrun.exists_mem_segmentPieces
      hrun.param_zero_eq_zero hrun.param_last_eq_zero (D.params_replaceEnds bs be c ▸ hi))
    (fun i hi ↦ D.fst_mem_stableSet_and_snd_mem_unstableSet_replaceEnds hcrit₁ hcritₙ
      hrun.mem_stableSet_unstableSet bs be (D.params_replaceEnds bs be c ▸ hi))
    hye' hx0 hxl hxne hz hzc hcov

/-- **The entrance point into a box of nonzero parameter runs across the level of its critical
point.** Let `c` be a chain through `n + 1` boxes that follows the flow
(`BoxChainData.FollowsFlow`) and runs along a broken trajectory between `xs` and `ye`
(`BoxChainData.RunsAlongBroken`). Let the values `f (D.c (i + 1))` strictly decrease in `i`, with
`f (D.c 1) < f xs` if `bs` is false and `f ye < f (D.c (n + 1))` if `be` is false. If the box
parameter of `c` at box `j` is not `0`, then the entrance point into box `j` lies in the unstable
set of a point `a` and the stable set of a point `b` with `f b < f (D.c (j + 1)) < f a`: the
critical point of the last box before `j`, or the first end `xs`, and the critical point of the
first box after `j`, or the last end `ye`, whichever have box parameter `0`. In particular it is
not a rest point of the flow. -/
theorem exists_entrance_mem_unstableSet_inter_stableSet_of_ne_zero
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] (hΦ : D.ReadsFlow)
    (hfol : D.FollowsFlow c) {bs be : Bool} {xs ye : M}
    (hrun : D.RunsAlongBroken c bs be xs ye)
    (hanti : StrictAnti fun i : Fin (n + 1) ↦ f (D.c (i + 1)))
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    {j : Fin (n + 1)} (hj : c.2.1 j ≠ 0) :
    ∃ a b, f b < f (D.c (j + 1)) ∧ f (D.c (j + 1)) < f a ∧
      (c.2.2 j).1 ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b := by
  have hflow := exists_negGradientFlow_fst_eq_snd_of_mem_segmentPieces hΦ
    hrun.exists_mem_segmentPieces
  have hzero := hrun.mem_stableSet_unstableSet
  -- The unstable set is that of the last box `i < j` of parameter `0`, or of the first end.
  have hu : ∃ a, f (D.c (j + 1)) < f a ∧ (c.2.2 j).1 ∈ (negGradientFlow g hf).unstableSet a := by
    by_cases h : ∃ i, i < j ∧ c.2.1 i = 0
    · obtain ⟨i, ⟨hij, hi⟩, hmax⟩ := wellFounded_gt.has_min {i | i < j ∧ c.2.1 i = 0} h
      exact ⟨_, hanti hij, entrance_mem_unstableSet_of_lt hfol hflow hzero hij hi
        fun l hil hlj h0 ↦ hmax l ⟨hlj, h0⟩ hil⟩
    · push Not at h
      have hb : bs = false := by
        cases hbs : bs with
        | false => rfl
        | true =>
          rcases (Fin.zero_le j).eq_or_lt with h0 | h0
          · exact absurd (h0 ▸ hrun.param_zero_eq_zero hbs) hj
          · exact absurd (hrun.param_zero_eq_zero hbs) (h 0 h0)
      refine ⟨xs, ?_, by
        simpa [hb] using entrance_mem_unstableSet_first hfol hflow hrun.param_zero_eq_zero
          hrun.fst_mem_unstableSet h (by simp [hb])⟩
      have h0 : f (D.c (j + 1)) ≤ f (D.c 1) := by simpa using hanti.antitone (Fin.zero_le j)
      exact h0.trans_lt (hxs hb)
  -- The stable set is that of the first box `i > j` of parameter `0`, or of the last end.
  have hs : ∃ b, f b < f (D.c (j + 1)) ∧ (c.2.2 j).1 ∈ (negGradientFlow g hf).stableSet b := by
    by_cases h : ∃ i, j < i ∧ c.2.1 i = 0
    · obtain ⟨i, ⟨hji, hi⟩, hmin⟩ := wellFounded_lt.has_min {i | j < i ∧ c.2.1 i = 0} h
      refine ⟨_, hanti hji, entrance_mem_stableSet_of_le hfol hflow hzero hji.le hi
        fun l hjl hli h0 ↦ ?_⟩
      rcases hjl.eq_or_lt with rfl | hjl
      · exact hj h0
      · exact hmin l ⟨hjl, h0⟩ hli
    · push Not at h
      have hne : ∀ l, j ≤ l → c.2.1 l ≠ 0 := fun l hjl ↦ by
        rcases hjl.eq_or_lt with rfl | hjl
        · exact hj
        · exact h l hjl
      have hb : be = false := by
        cases hbe : be with
        | false => rfl
        | true => exact absurd (hrun.param_last_eq_zero hbe) (hne _ (Fin.le_last j))
      refine ⟨ye, ?_, by
        simpa [hb] using entrance_mem_stableSet_last hfol hflow hrun.param_last_eq_zero
          hrun.exit_last_mem_stableSet hne⟩
      have h0 : f (D.c (n + 1)) ≤ f (D.c (j + 1)) := by
        simpa using hanti.antitone (Fin.le_last j)
      exact (hye hb).trans_le h0
  obtain ⟨a, ha, hua⟩ := hu
  obtain ⟨b, hb, hsb⟩ := hs
  exact ⟨a, b, hb, ha, hua, hsb⟩

section RunsAlongBroken

variable {D} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] {ι : Type*} {lv : ι → ℝ}

/-- **The broken trajectory recorded by a chain passes through the orbits of the chain with
replaced ends.** Let `c` be a chain through `n + 1` boxes that follows the flow
(`BoxChainData.FollowsFlow`), whose boxes sit at critical points, and which runs along a broken
trajectory between its ends (`BoxChainData.RunsAlongBroken`):
`xs' = cond bs (D.c 1) xs` and `ye' = cond be (D.c (n + 1)) ye`, with `xs' ≠ ye'`. Let the levels
`lv` be dense in `Ioo (f ye') (f xs')`, and none of them in between a critical value of `f`. Let
`z` be a point of the orbits of `D.replaceEnds bs be c` that the flow moves, or the critical point
`D.c (j + 1)` of a box `j` of box parameter `0`, with `f z` in `[f ye', f xs']`. Then the point on
the level `f z` of the broken trajectory that the points of `c` on the levels `lv` record is `z`.
-/
theorem RunsAlongBroken.brokenTrajectoryLevelPoint_chainLevelPoints_eq_of_mem_or_eq_c
    {c : Chains M (n + 1)} {bs be : Bool} {xs ye : M}
    (hrun : D.RunsAlongBroken c bs be xs ye) (hΦ : D.ReadsFlow) (hT : D.FollowsFlow c)
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ lv i)
    {z : M}
    (hz : (z ∈ D.chainOrbits (D.replaceEnds bs be c) ∧
        ∃ s, negGradientFlow g hf s z ≠ z) ∨
      ∃ j : Fin (n + 1), c.2.1 j = 0 ∧ D.c (j + 1) = z)
    (hfz : f z ∈ Icc (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)
        ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
        (D.chainLevelPoints c lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
        (f z) = z := by
  set φ := negGradientFlow g hf
  have hĉ := hrun.replaceEnds_spec hΦ hT hcrit
  have hmem := D.chainLevelPoints_mem_brokenTrajectorySpace_of_runsAlongBroken hΦ hT hcrit hrun
    hne hlv
  obtain ⟨k, x, w, hx0, hxl, hxrest, hxne, hw, hwc, hcov⟩ :=
    D.exists_brokenTrajectory_chainOrbits hĉ
  -- A rest point of the flow lies on no level of `lv` between the ends.
  have hrest : ∀ (m : M) (i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye))
      (f (cond bs (D.c 1) xs))), (∀ t, φ t m = m) → f m ≠ lv i := fun m i hm ↦
    hlv i m ((forall_negGradientFlow_eq_self_iff g hf).1 hm)
  refine Flow.brokenTrajectoryLevelPoint_eq_of_forall_mem_orbit hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf)
    (subset_closure_range_domRestrict_preimage isOpen_Ioo hdense)
    (Flow.mem_brokenTrajectorySpace.1 hmem).2
    (value_lt_of_mem_brokenTrajectorySpace_negGradientFlow g hf hmem)
    (q := x) (x := w) (z₀ := x 0) (zₙ := x (Fin.last k)) hxne
    (Flow.self_mem_stableSet_iff.2 (hxrest 0)) hw
    (Flow.self_mem_unstableSet_iff.2 (hxrest (Fin.last k))) (Or.inl hx0.symm)
    (Or.inl hxl.symm) (fun i m hm hfm ↦ ?_) ?_ hfz
  · -- The record is the point of the broken trajectory on each of its levels.
    have hm' : ∃ j t, φ t (w j) = m := by
      rcases hm with hm | ⟨j, hm⟩ | hm
      · exact absurd hfm (Flow.eq_of_mem_orbit_of_fixed (hxrest 0) hm ▸ hrest _ i (hxrest 0))
      · obtain ⟨t, ht⟩ := (Flow.mem_orbit_iff _).1 hm
        exact ⟨j, t, ht⟩
      · exact absurd hfm (Flow.eq_of_mem_orbit_of_fixed (hxrest _) hm ▸ hrest _ i (hxrest _))
    obtain ⟨j, t, rfl⟩ := hm'
    obtain ⟨hL, hfL⟩ := D.chainLevelPoints_mem_chainOrbits_replaceEnds hΦ hT hcrit hrun (hlv i)
    exact D.eq_of_mem_chainOrbits_of_apply_eq hĉ (hlv i) hL
      (D.isInvariant_chainOrbits hĉ.mem_criticalPoints t (hwc j)) hfL hfm
  · rcases hz with ⟨hzc, hmove⟩ | hz
    · rcases hcov z hzc with hr | ⟨j, t, rfl⟩
      · obtain ⟨s, hs⟩ := hmove
        exact absurd (hr s) hs
      · exact Or.inr (Or.inl ⟨j, (Flow.mem_orbit_iff _).2 ⟨t, rfl⟩⟩)
    · have hr := D.range_eq_of_brokenTrajectory_replaceEnds hΦ hT hcrit hrun hx0 hxl hxne hw hwc
        hcov
      obtain ⟨j, hj, rfl⟩ := hz
      obtain ⟨l, hl⟩ : D.c (j + 1) ∈ range x := hr ▸ Or.inr ⟨j, hj, rfl⟩
      exact Or.inr (Or.inr (Or.inr ⟨l, hl⟩))

/-- **The broken trajectory recorded by a chain passes through its moved points.** Let `c` be a
chain through `n + 1` boxes that follows the flow (`BoxChainData.FollowsFlow`), whose boxes sit at
critical points, and which runs along a broken trajectory between its ends
(`BoxChainData.RunsAlongBroken`), as in
`BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_runsAlongBroken`:
`xs' = cond bs (D.c 1) xs` and `ye' = cond be (D.c (n + 1)) ye`, with `xs' ≠ ye'`. Let the levels
`lv` be dense in `Ioo (f ye') (f xs')`, and none of them in between a critical value of `f`. Then
for every point `z` of `BoxChainData.chainOrbits c` that the flow moves, with `f z` strictly
between `f ye'` and `f xs'`, the point on the level `f z` of the broken trajectory that the points
of `c` on the levels `lv` record is `z`. -/
theorem RunsAlongBroken.brokenTrajectoryLevelPoint_chainLevelPoints_eq
    {c : Chains M (n + 1)} {bs be : Bool} {xs ye : M}
    (hrun : D.RunsAlongBroken c bs be xs ye) (hΦ : D.ReadsFlow) (hT : D.FollowsFlow c)
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ lv i)
    {z : M} (hz : z ∈ D.chainOrbits c) (hmove : ∃ s, negGradientFlow g hf s z ≠ z)
    (hfz : f z ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)
        ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
        (D.chainLevelPoints c lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
        (f z) = z :=
  hrun.brokenTrajectoryLevelPoint_chainLevelPoints_eq_of_mem_or_eq_c hΦ hT hcrit hne hdense hlv
    (Or.inl ⟨D.mem_chainOrbits_replaceEnds_of_followsFlow hT hrun.entrance_zero_mem_stableSet
      hrun.exit_last_mem_unstableSet hz hfz, hmove⟩) (Ioo_subset_Icc_self hfz)

/-- **The broken trajectory recorded by a chain passes through its broken critical points.** Under
the hypotheses of `BoxChainData.RunsAlongBroken.brokenTrajectoryLevelPoint_chainLevelPoints_eq`,
let `j` be a box of box parameter `0` of `c`, with `f (D.c (j + 1))` in `[f ye', f xs']`. Then the
point on the level `f (D.c (j + 1))` of the broken trajectory that the points of `c` on the levels
`lv` record is `D.c (j + 1)`. -/
theorem RunsAlongBroken.brokenTrajectoryLevelPoint_chainLevelPoints_c_eq
    {c : Chains M (n + 1)} {bs be : Bool} {xs ye : M}
    (hrun : D.RunsAlongBroken c bs be xs ye) (hΦ : D.ReadsFlow) (hT : D.FollowsFlow c)
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ lv i)
    {j : Fin (n + 1)} (hj : c.2.1 j = 0)
    (hfj : f (D.c (j + 1)) ∈ Icc (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)
        ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
        (D.chainLevelPoints c lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
        (f (D.c (j + 1))) = D.c (j + 1) :=
  hrun.brokenTrajectoryLevelPoint_chainLevelPoints_eq_of_mem_or_eq_c hΦ hT hcrit hne hdense hlv
    (Or.inr ⟨j, hj, rfl⟩) hfj

/-- **A chain whose record passes through the critical point of a box breaks there.** Under the
hypotheses of `BoxChainData.RunsAlongBroken.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let
the values `f (D.c (i + 1))` strictly decrease in `i`, with `f (D.c 1) < f xs` if `bs` is false
and `f ye < f (D.c (n + 1))` if `be` is false, and let `j` be a box with `f (D.c (j + 1))`
strictly between `f ye'` and `f xs'`. If the point on the level `f (D.c (j + 1))` of the broken
trajectory that the points of `c` on the levels `lv` record is `D.c (j + 1)`, then the box
parameter of `c` at `j` is `0`. This is the converse of
`BoxChainData.RunsAlongBroken.brokenTrajectoryLevelPoint_chainLevelPoints_c_eq`. -/
theorem RunsAlongBroken.param_eq_zero_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq
    {c : Chains M (n + 1)} {bs be : Bool} {xs ye : M}
    (hrun : D.RunsAlongBroken c bs be xs ye) (hΦ : D.ReadsFlow) (hT : D.FollowsFlow c)
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ lv i)
    (hanti : StrictAnti fun i : Fin (n + 1) ↦ f (D.c (i + 1)))
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    {j : Fin (n + 1)}
    (hfj : f (D.c (j + 1)) ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hc : (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)
        ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
        (D.chainLevelPoints c lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
        (f (D.c (j + 1))) = D.c (j + 1)) :
    c.2.1 j = 0 := by
  set φ := negGradientFlow g hf
  by_contra hj
  -- Otherwise the entrance point into box `j` runs across the level of `D.c (j + 1)`, at a point
  -- that the flow moves and through which the record passes.
  obtain ⟨a, b, hb, ha, hab⟩ :=
    D.exists_entrance_mem_unstableSet_inter_stableSet_of_ne_zero hΦ hT hrun hanti hxs hye hj
  obtain ⟨t, ht⟩ := Flow.exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hf.continuous.comp (φ.continuous_eval_const _)) hf.continuous.continuousAt
    hf.continuous.continuousAt hab ⟨hb, ha⟩
  have hmove : ∃ s, φ s (φ t (c.2.2 j).1) ≠ φ t (c.2.2 j).1 :=
    Flow.exists_apply_ne_of_mem_unstableSet_inter_stableSet_of_ne
      ⟨(Flow.apply_mem_unstableSet_iff φ t).2 hab.1, (Flow.apply_mem_stableSet_iff φ t).2 hab.2⟩
      (by rintro rfl; exact lt_irrefl _ (hb.trans ha))
  have hp := hrun.brokenTrajectoryLevelPoint_chainLevelPoints_eq hΦ hT hcrit hne hdense hlv
    (D.isInvariant_chainOrbits hcrit t (D.entrance_mem_chainOrbits c j)) hmove (ht ▸ hfj)
  rw [ht, hc] at hp
  obtain ⟨s, hs⟩ := hmove
  rw [← hp] at hs
  exact hs (negGradientFlow_eq_self g hf (hcrit j) s)

end RunsAlongBroken

end BoxChainData

end SymplecticGeometry

end
