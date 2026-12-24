/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLimits
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords
import SymplecticGeometry.Dynamics.Flow.Stable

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
  orbits of `D.replaceEnds bs be c`, for a chain of `BoxChainData.pieceChains` under the hypotheses
  of `BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_mem_pieceChains`.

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
through `n + 1` boxes along any piece sets (`BoxChainData.pieceChains`), under the hypotheses of
`BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_mem_pieceChains` that concern its
pieces and its last end: its boxes sit at critical points, its pieces of nonzero box parameter are
pieces of their boxes, its pieces of box parameter `0` break at the critical point of their box,
it is broken at its first box only if that box has parameter `0` (`bs`), and it ends in the stable
set of `ye` unless it is broken at its last box (`be`). Put `xs' = cond bs (D.c 1) xs` and
`ye' = cond be (D.c (n + 1)) ye`. Let `x 0 = xs', …, x k = ye'` be the rest points and `z j` the
components of a broken trajectory along the orbits of `D.replaceEnds bs be c`, as given by
`BoxChainData.exists_brokenTrajectory_chainOrbits`. Then the rest points `x j` are exactly `xs'`,
`ye'` and the critical points `D.c (i + 1)` of the boxes `i` of parameter `0`. -/
theorem range_eq_of_brokenTrajectory_replaceEnds [RiemannianBundle
      (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] (hΦ : D.ReadsFlow)
    {P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)} {I : Set ℝ}
    (hc : c ∈ D.pieceChains P I (n + 1))
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hseg : ∀ i : Fin (n + 1), c.2.1 i ≠ 0 → ∃ (γ' : (D.B i).unstable → (D.B i).stable)
      (X : Set ((D.B i).stable × (D.B i).unstable)) (t : ℝ), 0 ≤ t ∧
        c.2.2 i ∈ D.segmentPieces i γ' X t)
    (hzero : ∀ i : Fin (n + 1), c.2.1 i = 0 →
      (c.2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        (c.2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)))
    {bs be : Bool} (hbs : bs = true → c.2.1 0 = 0) (hbe : be = true → c.2.1 (Fin.last n) = 0)
    {xs ye : M} (hye : be = false → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye)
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
  -- The pieces of nonzero parameter of `D.replaceEnds bs be c` are those of `c`, and its pieces of
  -- parameter `0` still break at the critical points of their boxes.
  have hflow : ∀ i : Fin (n + 1), (D.replaceEnds bs be c).2.1 i ≠ 0 →
      ∃ t, negGradientFlow g hf t ((D.replaceEnds bs be c).2.2 i).1 =
        ((D.replaceEnds bs be c).2.2 i).2 := by
    intro i hi
    rw [params_replaceEnds] at hi
    have h0 : ¬(bs = true ∧ i = 0) := fun ⟨h, hi'⟩ ↦ hi (hi' ▸ hbs h)
    have hl : ¬(be = true ∧ i = Fin.last n) := fun ⟨h, hi'⟩ ↦ hi (hi' ▸ hbe h)
    simpa only [entrance_replaceEnds, exit_replaceEnds, h0, hl, ite_false] using
      exists_negGradientFlow_fst_eq_snd_of_mem_segmentPieces hΦ hseg i hi
  have hzero' : ∀ i : Fin (n + 1), (D.replaceEnds bs be c).2.1 i = 0 →
      ((D.replaceEnds bs be c).2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        ((D.replaceEnds bs be c).2.2 i).2 ∈
          (negGradientFlow g hf).unstableSet (D.c (i + 1)) := by
    intro i hi
    rw [params_replaceEnds] at hi
    refine ⟨?_, ?_⟩
    · rw [entrance_replaceEnds]
      split_ifs with h
      · obtain ⟨-, rfl⟩ := h
        simpa using Flow.self_mem_stableSet_iff.2 (negGradientFlow_eq_self g hf hcrit₁)
      · exact (hzero i hi).1
    · rw [exit_replaceEnds]
      split_ifs with h
      · obtain ⟨-, rfl⟩ := h
        simpa using Flow.self_mem_unstableSet_iff.2 (negGradientFlow_eq_self g hf hcritₙ)
      · exact (hzero i hi).2
  have hye' := D.chainEnd_replaceEnds_mem_stableSet hcritₙ bs hye
  rw [chainEnd_succ] at hye'
  simpa using D.range_eq_of_brokenTrajectory (D.followsFlow_replaceEnds
    (D.followsFlow_of_mem_pieceChains hc) hcrit₁ bs be) hcrit hflow hzero' hye' hx0 hxl hxne hz
    hzc hcov

end BoxChainData

end SymplecticGeometry

end
