/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLimits
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRestPoints
import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Unique
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory

/-!
# The gluing through several boxes: chains with the same record

Let `c` and `c'` be chains through `n + 1` boxes that follow the flow
(`SymplecticGeometry.BoxChainData.FollowsFlow`) and run along broken trajectories between the same
ends (`BoxChainData.RunsAlongBroken`, with the same flags `bs`, `be` and the same points `xs`,
`ye`), and put `xs' = cond bs (D.c 1) xs` and `ye' = cond be (D.c (n + 1)) ye`. Their points
`BoxChainData.chainLevelPoints` on levels `lv` strictly between `f ye'` and `f xs'` record broken
trajectories from `xs'` to `ye'`
(`BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_runsAlongBroken`). This file shows
that when the two records agree, on levels that are dense in `Ioo (f ye') (f xs')` and none of
which is a critical value of `f`, the two chains run along the same broken trajectory, and they
break at the same boxes. Chains that run along the same broken trajectory and break at the same
boxes then run along the same orbits, piece by piece.

## Main results

* `SymplecticGeometry.BoxChainData.exists_brokenTrajectory_orbit_eq_of_chainLevelPoints_eq`: if
  the records of `c` and `c'` agree, the broken trajectories along the orbits of
  `D.replaceEnds bs be c` and of `D.replaceEnds bs be c'`, as
  `BoxChainData.exists_brokenTrajectory_chainOrbits` gives them, can be taken with the same chain
  of rest points and with components on the same orbits.
* `SymplecticGeometry.BoxChainData.param_eq_zero_iff_of_chainLevelPoints_eq`: if moreover the
  values of `f` at the critical points of the boxes strictly decrease, and lie strictly below
  `f xs` and above `f ye` at the ends that are not broken, then `c` and `c'` have box
  parameter `0` at the same boxes.
* `SymplecticGeometry.BoxChainData.exists_exit_mem_unstableSet_inter_stableSet` and
  `SymplecticGeometry.BoxChainData.exists_entrance_zero_mem_unstableSet_inter_stableSet`: chains
  with box parameter `0` at the same boxes leave each box, and enter box `0` if `bs` is false,
  with the same limits in both directions of time.
* `SymplecticGeometry.BoxChainData.exists_negGradientFlow_eq_of_orbit_eq`: if `c` and `c'`
  have box parameter `0` at the same boxes and run along broken trajectories with the same rest
  points and components on the same orbits, then times `t` move the points of `c` onto those of
  `c'` under the negative gradient flow, as `BoxChainData.Chains.flowMove` moves them, except at
  the replaced ends.
* `SymplecticGeometry.BoxChainData.exists_negGradientFlow_eq_of_chainLevelPoints_eq`: the two
  together, so that two chains with the same record run along the same orbits, piece by piece.
* `SymplecticGeometry.BoxChainData.IsGluingTower.param_eq_zero_iff_of_chainLevelPoints_eq` and
  `SymplecticGeometry.BoxChainData.IsGluingTower.exists_negGradientFlow_eq_of_chainLevelPoints_eq`:
  the same for two values `e q`, `e q'` of a chart of the chains of the ends
  (`BoxChainData.IsBrokenEndChainsChart`), as `BoxChainData.exists_homeomorph_brokenEndChains`
  gives it, for the chart of the induction (`BoxChainData.IsGluingTower`).
* `SymplecticGeometry.BoxChainData.param_eq_mul_exp_of_negGradientFlow_eq` and
  `SymplecticGeometry.BoxChainData.IsGluingTower.param_eq_mul_exp_of_negGradientFlow_eq`: if
  moreover each piece of nonzero box parameter `τ` is a piece of its box of box time
  `-Real.log τ`, then the box parameters of the two chains differ by the factors
  `Real.exp (t j - t (j + 1))` by which `BoxChainData.Chains.flowMove` multiplies them.
* `SymplecticGeometry.BoxChainData.IsGluingTower.eq_of_chainLevelPoints_eq`: for a chart `e` of
  the chains of the ends whose partners are unique for moves along the orbits, as
  `BoxChainData.exists_homeomorph_brokenEndChains` gives it, two points of the cube whose chains
  have the same record are equal.

The first follows from the uniqueness of a broken trajectory with a given record on dense
levels (`Flow.length_eq_of_chain_of_chain`, `Flow.eq_of_chain_of_chain`,
`Flow.orbit_eq_of_chain_of_chain`). For the boxes of parameter `0`, the rest points of the broken
trajectory are `xs'`, `ye'` and the critical points of the boxes of parameter `0`
(`BoxChainData.range_eq_of_brokenTrajectory_replaceEnds`), for either chain.

In `BoxChainData.exists_negGradientFlow_eq_of_orbit_eq`, each exit point, and the entrance point
into box `0`, lies in an unstable and a stable set that only the boxes of parameter `0` determine
(`BoxChainData.exit_mem_stableSet_of_lt`, `BoxChainData.exit_mem_unstableSet_of_le` and their
companions), and two points with the same limits on the two broken trajectories lie on one orbit
(`Flow.mem_orbit_of_chain_of_orbit_eq`). The entrance points into the later boxes follow, as both
chains follow the flow.

For the box parameters, the exit point of a piece of box parameter `τ > 0` is the image of its
entrance point under the flow for the time `-Real.log τ`. So the exit point of `c'` is reached
from the entrance point of `c` both after the time `t j - Real.log τ'` and after the time
`t (j + 1) - Real.log τ`. That entrance point lies in the unstable set and the stable set of two
points at different levels of `f`, along whose orbit `f` strictly decreases, so the two times
agree.

For two points of the cube of a chart of the chains of the ends, the times of the record move
each point of one chain onto the other, except at an end with a box. There the chains of the
chart share their points
(`BoxChainData.IsGluingTower.fst_eq_and_snd_snd_zero_fst_eq_of_isBrokenEndChainsChart`,
`BoxChainData.IsGluingTower.snd_last_snd_eq_c_of_isBrokenEndChainsChart`), so the time there can
be taken `0`, and the uniqueness of the partner gives the same point.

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
  {f : M → ℝ} [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf) {n : ℕ} {ι : Type*}
  {lv : ι → ℝ}

/-- **Two chains with the same record run along the same broken trajectory.** Let `c` and `c'`
be chains through `n + 1` boxes that follow the flow (`BoxChainData.FollowsFlow`), whose boxes sit
at critical points, and which run along broken trajectories between the same ends
(`BoxChainData.RunsAlongBroken` with the same `bs`, `be`, `xs`, `ye`): `xs' = D.c 1` if `bs` and
`xs' = xs` otherwise, and `ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise. Let the levels of
`lv` strictly between `f ye'` and `f xs'` be dense in `Ioo (f ye') (f xs')`, and none of them a
critical value of `f`. If the points of `c` and of `c'` on these levels are the same, then there
are rest points `xs' = x 0, …, x k = ye'`, consecutive ones distinct, and points `z j`, `z' j` on
the same orbits, such that `x` and `z` form a broken trajectory along the orbits of
`D.replaceEnds bs be c`, and `x` and `z'` one along the orbits of `D.replaceEnds bs be c'`, with
the properties that `BoxChainData.exists_brokenTrajectory_chainOrbits` gives. -/
theorem exists_brokenTrajectory_orbit_eq_of_chainLevelPoints_eq (hΦ : D.ReadsFlow)
    {c c' : Chains M (n + 1)} (hT : D.FollowsFlow c) (hT' : D.FollowsFlow c')
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    {bs be : Bool} {xs ye : M} (hrun : D.RunsAlongBroken c bs be xs ye)
    (hrun' : D.RunsAlongBroken c' bs be xs ye)
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ lv i)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆
      closure (range fun i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ↦
        lv i))
    (heq : D.chainLevelPoints c lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) =
      D.chainLevelPoints c' lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) :
    ∃ (k : ℕ) (x : Fin (k + 1) → M) (z z' : Fin k → M),
      x 0 = cond bs (D.c 1) xs ∧ x (Fin.last k) = cond be (D.c (n + 1)) ye ∧
      (∀ j t, negGradientFlow g hf t (x j) = x j) ∧ (∀ j : Fin k, x j.castSucc ≠ x j.succ) ∧
      ((∀ j : Fin k, z j ∈ (negGradientFlow g hf).unstableSet (x j.castSucc) ∩
          (negGradientFlow g hf).stableSet (x j.succ)) ∧
        (∀ j, z j ∈ D.chainOrbits (D.replaceEnds bs be c)) ∧
        ∀ m ∈ D.chainOrbits (D.replaceEnds bs be c), (∀ t, negGradientFlow g hf t m = m) ∨
          ∃ j t, negGradientFlow g hf t (z j) = m) ∧
      ((∀ j : Fin k, z' j ∈ (negGradientFlow g hf).unstableSet (x j.castSucc) ∩
          (negGradientFlow g hf).stableSet (x j.succ)) ∧
        (∀ j, z' j ∈ D.chainOrbits (D.replaceEnds bs be c')) ∧
        ∀ m ∈ D.chainOrbits (D.replaceEnds bs be c'), (∀ t, negGradientFlow g hf t m = m) ∨
          ∃ j t, negGradientFlow g hf t (z' j) = m) ∧
      ∀ j, (negGradientFlow g hf).orbit (z j) = (negGradientFlow g hf).orbit (z' j) := by
  have hstrict := fun y ↦ strictAnti_negGradientFlow (x := y) g hf
  -- The broken trajectories along the orbits of the two chains with replaced ends.
  obtain ⟨k, x, z, hx0, hxl, hxc, hxne, hz, hzc, hcov⟩ :=
    D.exists_brokenTrajectory_chainOrbits (hrun.replaceEnds_spec hΦ hT hcrit)
  obtain ⟨k', x', z', hx0', hxl', hxc', hxne', hz', hzc', hcov'⟩ :=
    D.exists_brokenTrajectory_chainOrbits (hrun'.replaceEnds_spec hΦ hT' hcrit)
  -- The common record is a point of a component of each broken trajectory on each level: it
  -- lies on the orbits of each chain with replaced ends, and on no rest point.
  have hw : ∀ i, f (D.chainLevelPoints c lv _ _ i) = lv i ∧
      ∃ j t, negGradientFlow g hf t (z j) = D.chainLevelPoints c lv _ _ i := fun i ↦ by
    obtain ⟨hm, hfm⟩ := D.chainLevelPoints_mem_chainOrbits_replaceEnds hΦ hT hcrit hrun (hlv i)
    exact ⟨hfm, (hcov _ hm).resolve_left fun h ↦
      hlv i _ ((forall_negGradientFlow_eq_self_iff g hf).1 h) hfm⟩
  have hw' : ∀ i, f (D.chainLevelPoints c lv _ _ i) = lv i ∧
      ∃ j t, negGradientFlow g hf t (z' j) = D.chainLevelPoints c lv _ _ i := fun i ↦ by
    obtain ⟨hm, hfm⟩ := D.chainLevelPoints_mem_chainOrbits_replaceEnds hΦ hT' hcrit hrun' (hlv i)
    rw [← heq] at hm hfm
    exact ⟨hfm, (hcov' _ hm).resolve_left fun h ↦
      hlv i _ ((forall_negGradientFlow_eq_self_iff g hf).1 h) hfm⟩
  obtain rfl := Flow.length_eq_of_chain_of_chain hf.continuous hstrict hdense hx0 hxl hxc hxne hz
    hw hx0' hxl' hxc' hxne' hz' hw'
  obtain rfl := Flow.eq_of_chain_of_chain hf.continuous hstrict hdense hx0 hxl hxc hxne hz hw hx0'
    hxl' hxc' hxne' hz' hw'
  exact ⟨k, x, z, z', hx0, hxl, hxc, hxne, ⟨hz, hzc, hcov⟩, ⟨hz', hzc', hcov'⟩,
    Flow.orbit_eq_of_chain_of_chain hf.continuous hstrict hdense hx0 hxl hxc hxne hz hw hx0' hxl'
      hxc' hxne' hz' hw'⟩

/-- **Two chains with the same record break at the same boxes.** Let `c` and `c'` be chains
through `n + 1` boxes that follow the flow (`BoxChainData.FollowsFlow`), whose boxes sit at
critical points, and which run along broken trajectories between the same ends
(`BoxChainData.RunsAlongBroken` with the same `bs`, `be`, `xs`, `ye`): `xs' = D.c 1` if `bs` and
`xs' = xs` otherwise, and `ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise. Let the values
`f (D.c (i + 1))` strictly decrease in `i`, with `f (D.c 1) < f xs` if `bs` is false and
`f ye < f (D.c (n + 1))` if `be` is false. Let the levels of `lv` strictly between `f ye'` and
`f xs'` be dense in `Ioo (f ye') (f xs')`, and none of them a critical value of `f`. If the points
of `c` and of `c'` on these levels are the same, then the box parameter of `c` at a box `i` is `0`
if and only if that of `c'` is. -/
theorem param_eq_zero_iff_of_chainLevelPoints_eq (hΦ : D.ReadsFlow)
    {c c' : Chains M (n + 1)} (hT : D.FollowsFlow c) (hT' : D.FollowsFlow c')
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    {bs be : Bool} {xs ye : M} (hrun : D.RunsAlongBroken c bs be xs ye)
    (hrun' : D.RunsAlongBroken c' bs be xs ye)
    (hanti : StrictAnti fun i : Fin (n + 1) ↦ f (D.c (i + 1)))
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ lv i)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆
      closure (range fun i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ↦
        lv i))
    (heq : D.chainLevelPoints c lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) =
      D.chainLevelPoints c' lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (i : Fin (n + 1)) :
    c.2.1 i = 0 ↔ c'.2.1 i = 0 := by
  obtain ⟨k, x, z, z', hx0, hxl, -, hxne, ⟨hz, hzc, hcov⟩, ⟨hz', hzc', hcov'⟩, -⟩ :=
    D.exists_brokenTrajectory_orbit_eq_of_chainLevelPoints_eq hΦ hT hT' hcrit hrun hrun' hlv
      hdense heq
  -- Both chains have the rest points `xs'`, `ye'` and the critical points of their boxes of
  -- parameter `0`, which are those of the common broken trajectory.
  have hr := (D.range_eq_of_brokenTrajectory_replaceEnds hΦ hT hcrit hrun hx0 hxl hxne hz hzc
    hcov).symm.trans
    (D.range_eq_of_brokenTrajectory_replaceEnds hΦ hT' hcrit hrun' hx0 hxl hxne hz' hzc' hcov')
  have hinj : ∀ {i j : Fin (n + 1)}, D.c (i + 1) = D.c (j + 1) → i = j := fun h ↦
    hanti.injective (congrArg f h)
  -- A box of parameter `0` of one chain is one of the other: its critical point is not an end of
  -- the broken trajectory, except at a broken end, where both parameters are `0`.
  have key : ∀ {c c' : Chains M (n + 1)}, D.RunsAlongBroken c' bs be xs ye →
      ({cond bs (D.c 1) xs, cond be (D.c (n + 1)) ye} ∪
        {m | ∃ i, c.2.1 i = 0 ∧ m = D.c (i + 1)} : Set M) =
        {cond bs (D.c 1) xs, cond be (D.c (n + 1)) ye} ∪
          {m | ∃ i, c'.2.1 i = 0 ∧ m = D.c (i + 1)} →
      c.2.1 i = 0 → c'.2.1 i = 0 := by
    intro c c' hrun' h hi
    have hmem : D.c (i + 1) ∈ ({cond bs (D.c 1) xs, cond be (D.c (n + 1)) ye} ∪
        {m | ∃ i, c'.2.1 i = 0 ∧ m = D.c (i + 1)} : Set M) :=
      h ▸ Or.inr ⟨i, hi, rfl⟩
    rcases hmem with (h1 | h1) | ⟨j, hj, h1⟩
    · cases bs with
      | false =>
        have h0 : f (D.c (i + 1)) ≤ f (D.c 1) := by
          simpa using hanti.antitone (Fin.zero_le i)
        exact absurd (congrArg f h1) (h0.trans_lt (hxs rfl)).ne
      | true =>
        obtain rfl : i = 0 := hinj (by simpa using h1)
        exact hrun'.param_zero_eq_zero rfl
    · cases be with
      | false =>
        have h0 : f (D.c (n + 1)) ≤ f (D.c (i + 1)) := by
          simpa using hanti.antitone (Fin.le_last i)
        exact absurd (congrArg f h1) ((hye rfl).trans_le h0).ne'
      | true =>
        obtain rfl : i = Fin.last n := hinj (by simpa using h1)
        exact hrun'.param_last_eq_zero rfl
    · exact hinj h1 ▸ hj
  exact ⟨key hrun' hr, key hrun hr.symm⟩

/-- **Two chains that break at the same boxes leave each box with the same limits.** Let `c` and
`c'` be chains through `n + 1` boxes that follow the flow (`BoxChainData.FollowsFlow`), which run
along broken trajectories between the same ends (`BoxChainData.RunsAlongBroken` with the same
`bs`, `be`, `xs`, `ye`), and which have box parameter `0` at the same boxes. Then their exit points
from a box `j`, other than the last box if `be`, lie in the same unstable set and the same stable
set of the negative gradient flow. -/
theorem exists_exit_mem_unstableSet_inter_stableSet (hΦ : D.ReadsFlow)
    {c c' : Chains M (n + 1)} (hfol : D.FollowsFlow c) (hfol' : D.FollowsFlow c')
    {bs be : Bool} {xs ye : M} (hrun : D.RunsAlongBroken c bs be xs ye)
    (hrun' : D.RunsAlongBroken c' bs be xs ye) (hparam : ∀ i, c.2.1 i = 0 ↔ c'.2.1 i = 0)
    {j : Fin (n + 1)} (hj : ¬(be = true ∧ j = Fin.last n)) :
    ∃ a b, (c.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∧
      (c'.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b := by
  have hflow := exists_negGradientFlow_fst_eq_snd_of_mem_segmentPieces hΦ
    hrun.exists_mem_segmentPieces
  have hflow' := exists_negGradientFlow_fst_eq_snd_of_mem_segmentPieces hΦ
    hrun'.exists_mem_segmentPieces
  have hzero := hrun.mem_stableSet_unstableSet
  have hzero' := hrun'.mem_stableSet_unstableSet
  -- The unstable set is that of the last box `i ≤ j` of parameter `0`, or of the first end.
  have hu : ∃ a, (c.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet a ∧
      (c'.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet a := by
    by_cases h : ∃ i, i ≤ j ∧ c.2.1 i = 0
    · obtain ⟨i, ⟨hij, hi⟩, hmax⟩ := wellFounded_gt.has_min {i | i ≤ j ∧ c.2.1 i = 0} h
      have hne : ∀ l, i < l → l ≤ j → c.2.1 l ≠ 0 := fun l hil hlj h0 ↦ hmax l ⟨hlj, h0⟩ hil
      exact ⟨_, exit_mem_unstableSet_of_le hfol hflow hzero hij hi hne,
        exit_mem_unstableSet_of_le hfol' hflow' hzero' hij ((hparam i).1 hi)
          fun l hil hlj h0 ↦ hne l hil hlj ((hparam l).2 h0)⟩
    · push Not at h
      exact ⟨_, exit_mem_unstableSet_first hfol hflow hrun.param_zero_eq_zero
        hrun.fst_mem_unstableSet h, exit_mem_unstableSet_first hfol' hflow'
          hrun'.param_zero_eq_zero hrun'.fst_mem_unstableSet
          fun l hl h0 ↦ h l hl ((hparam l).2 h0)⟩
  -- The stable set is that of the first box `i > j` of parameter `0`, or of the last end.
  have hs : ∃ b, (c.2.2 j).2 ∈ (negGradientFlow g hf).stableSet b ∧
      (c'.2.2 j).2 ∈ (negGradientFlow g hf).stableSet b := by
    have hj' : be = true → j ≠ Fin.last n := fun hb hl ↦ hj ⟨hb, hl⟩
    by_cases h : ∃ i, j < i ∧ c.2.1 i = 0
    · obtain ⟨i, ⟨hji, hi⟩, hmin⟩ := wellFounded_lt.has_min {i | j < i ∧ c.2.1 i = 0} h
      have hne : ∀ l, j < l → l < i → c.2.1 l ≠ 0 := fun l hjl hli h0 ↦ hmin l ⟨hjl, h0⟩ hli
      exact ⟨_, exit_mem_stableSet_of_lt hfol hflow hzero hji hi hne,
        exit_mem_stableSet_of_lt hfol' hflow' hzero' hji ((hparam i).1 hi)
          fun l hjl hli h0 ↦ hne l hjl hli ((hparam l).2 h0)⟩
    · push Not at h
      exact ⟨_, exit_mem_stableSet_last hfol hflow hrun.param_last_eq_zero
        hrun.exit_last_mem_stableSet h hj', exit_mem_stableSet_last hfol' hflow'
          hrun'.param_last_eq_zero hrun'.exit_last_mem_stableSet
          (fun l hl h0 ↦ h l hl ((hparam l).2 h0)) hj'⟩
  obtain ⟨a, hua, hua'⟩ := hu
  obtain ⟨b, hsb, hsb'⟩ := hs
  exact ⟨a, b, ⟨hua, hsb⟩, hua', hsb'⟩

/-- **Two chains that break at the same boxes enter the first box with the same limits.** Let `c`
and `c'` be chains through `n + 1` boxes that follow the flow (`BoxChainData.FollowsFlow`), which
run along broken trajectories between the same ends (`BoxChainData.RunsAlongBroken` with the same
`bs`, `be`, `xs`, `ye`), and which have box parameter `0` at the same boxes. If `bs` is false, then
their entrance points into box `0` lie in the same unstable set and the same stable set of the
negative gradient flow. -/
theorem exists_entrance_zero_mem_unstableSet_inter_stableSet (hΦ : D.ReadsFlow)
    {c c' : Chains M (n + 1)} (hfol : D.FollowsFlow c) (hfol' : D.FollowsFlow c')
    {bs be : Bool} {xs ye : M} (hrun : D.RunsAlongBroken c bs be xs ye)
    (hrun' : D.RunsAlongBroken c' bs be xs ye) (hparam : ∀ i, c.2.1 i = 0 ↔ c'.2.1 i = 0)
    (hb : bs = false) :
    ∃ a b, (c.2.2 0).1 ∈ (negGradientFlow g hf).unstableSet a ∩
        (negGradientFlow g hf).stableSet b ∧
      (c'.2.2 0).1 ∈ (negGradientFlow g hf).unstableSet a ∩ (negGradientFlow g hf).stableSet b := by
  have hflow := exists_negGradientFlow_fst_eq_snd_of_mem_segmentPieces hΦ
    hrun.exists_mem_segmentPieces
  have hflow' := exists_negGradientFlow_fst_eq_snd_of_mem_segmentPieces hΦ
    hrun'.exists_mem_segmentPieces
  have hj : bs = true → (0 : Fin (n + 1)) ≠ 0 := fun h ↦ absurd (hb ▸ h) Bool.false_ne_true
  -- The stable set is that of the first box of parameter `0`, or of the last end.
  have hs : ∃ b, (c.2.2 0).1 ∈ (negGradientFlow g hf).stableSet b ∧
      (c'.2.2 0).1 ∈ (negGradientFlow g hf).stableSet b := by
    by_cases h : ∃ i, c.2.1 i = 0
    · obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min {i | c.2.1 i = 0} h
      have hne : ∀ l, 0 ≤ l → l < i → c.2.1 l ≠ 0 := fun l _ hli h0 ↦ hmin l h0 hli
      exact ⟨_, entrance_mem_stableSet_of_le hfol hflow hrun.mem_stableSet_unstableSet
        (Fin.zero_le i) hi hne, entrance_mem_stableSet_of_le hfol' hflow'
          hrun'.mem_stableSet_unstableSet (Fin.zero_le i) ((hparam i).1 hi)
          fun l h0l hli h0 ↦ hne l h0l hli ((hparam l).2 h0)⟩
    · push Not at h
      exact ⟨_, entrance_mem_stableSet_last hfol hflow hrun.param_last_eq_zero
        hrun.exit_last_mem_stableSet fun l _ ↦ h l, entrance_mem_stableSet_last hfol' hflow'
          hrun'.param_last_eq_zero hrun'.exit_last_mem_stableSet
          fun l _ h0 ↦ h l ((hparam l).2 h0)⟩
  -- The unstable set is that of the first end.
  obtain ⟨b, hsb, hsb'⟩ := hs
  exact ⟨_, b, ⟨entrance_mem_unstableSet_first hfol hflow hrun.param_zero_eq_zero
    hrun.fst_mem_unstableSet (fun l hl ↦ absurd hl (Fin.not_lt_zero l)) hj, hsb⟩,
    entrance_mem_unstableSet_first hfol' hflow' hrun'.param_zero_eq_zero
      hrun'.fst_mem_unstableSet (fun l hl ↦ absurd hl (Fin.not_lt_zero l)) hj, hsb'⟩

/-- **Two chains along the same broken trajectory run along the same orbits, piece by piece.** Let
`c` and `c'` be chains through `n + 1` boxes that follow the flow (`BoxChainData.FollowsFlow`),
which run along broken trajectories between the same ends (`BoxChainData.RunsAlongBroken` with
the same `bs`, `be`, `xs`, `ye`), and which have box parameter `0` at the same boxes. Let
`x 0, …, x k` be points, consecutive ones distinct, and let the points `z j` and `z' j` on the same
orbits both join `x j` to `x (j + 1)`, such that every point of the orbits of
`D.replaceEnds bs be c` is a rest point or on the orbit of some `z j`, and every point of the
orbits of `D.replaceEnds bs be c'` is a rest point or on the orbit of some `z' j`. Then there are
times `t` that move the points of `c` onto those of `c'` as `BoxChainData.Chains.flowMove` moves
them: the entrance point into box `j` by `t j`, except into box `0` if `bs`, the exit point from
box `j` by `t (j + 1)`, except from the last box if `be`, and the first point by `t 0` if `bs` is
false. At the two exceptions, where the ends are replaced, both chains enter box `0` in the stable
set of `D.c 1` and leave the last box in the unstable set of `D.c (n + 1)`
(`BoxChainData.RunsAlongBroken.entrance_zero_mem_stableSet`,
`BoxChainData.RunsAlongBroken.exit_last_mem_unstableSet`). -/
theorem exists_negGradientFlow_eq_of_orbit_eq (hΦ : D.ReadsFlow)
    {c c' : Chains M (n + 1)} (hfol : D.FollowsFlow c) (hfol' : D.FollowsFlow c')
    {bs be : Bool} {xs ye : M} (hrun : D.RunsAlongBroken c bs be xs ye)
    (hrun' : D.RunsAlongBroken c' bs be xs ye) (hparam : ∀ i, c.2.1 i = 0 ↔ c'.2.1 i = 0)
    {k : ℕ} {x : Fin (k + 1) → M} {z z' : Fin k → M} (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ (negGradientFlow g hf).unstableSet (x j.castSucc) ∩
      (negGradientFlow g hf).stableSet (x j.succ))
    (hcov : ∀ m ∈ D.chainOrbits (D.replaceEnds bs be c), (∀ t, negGradientFlow g hf t m = m) ∨
      ∃ j t, negGradientFlow g hf t (z j) = m)
    (hz' : ∀ j : Fin k, z' j ∈ (negGradientFlow g hf).unstableSet (x j.castSucc) ∩
      (negGradientFlow g hf).stableSet (x j.succ))
    (hcov' : ∀ m ∈ D.chainOrbits (D.replaceEnds bs be c'), (∀ t, negGradientFlow g hf t m = m) ∨
      ∃ j t, negGradientFlow g hf t (z' j) = m)
    (horb : ∀ j, (negGradientFlow g hf).orbit (z j) = (negGradientFlow g hf).orbit (z' j)) :
    ∃ t : ℕ → ℝ, (bs = false → c'.1 = negGradientFlow g hf (t 0) c.1) ∧
      (∀ j : Fin (n + 1), ¬(bs = true ∧ j = 0) →
        (c'.2.2 j).1 = negGradientFlow g hf (t j) (c.2.2 j).1) ∧
      ∀ j : Fin (n + 1), ¬(be = true ∧ j = Fin.last n) →
        (c'.2.2 j).2 = negGradientFlow g hf (t (j + 1)) (c.2.2 j).2 := by
  set φ := negGradientFlow g hf with hφ
  -- Two points, of `c` and of `c'`, with the same limits, lie on one orbit.
  have horbit : ∀ {p p' a b : M}, p ∈ D.chainOrbits (D.replaceEnds bs be c) →
      p' ∈ D.chainOrbits (D.replaceEnds bs be c') → p ∈ φ.unstableSet a ∩ φ.stableSet b →
      p' ∈ φ.unstableSet a ∩ φ.stableSet b → ∃ s, φ s p = p' := fun hp hp' hpab hp'ab ↦
    (Flow.mem_orbit_iff φ).1 (Flow.mem_orbit_of_chain_of_orbit_eq hf.continuous
      (fun y ↦ strictAnti_negGradientFlow g hf) hxne hz hz' horb (hcov _ hp) (hcov' _ hp')
      hpab hp'ab)
  -- The times: that of the entrance point into box `0`, then those of the exit points.
  have htime : ∀ m : ℕ, ∃ s : ℝ, (m = 0 → bs = false → (c'.2.2 0).1 = φ s (c.2.2 0).1) ∧
      ∀ j : Fin (n + 1), (j : ℕ) + 1 = m → ¬(be = true ∧ j = Fin.last n) →
        (c'.2.2 j).2 = φ s (c.2.2 j).2 := by
    rintro (_ | m)
    · cases hb : bs with
      | true => exact ⟨0, fun _ h ↦ absurd h (by decide), fun j h ↦ absurd h (by omega)⟩
      | false =>
        obtain ⟨a, b, hab, hab'⟩ :=
          D.exists_entrance_zero_mem_unstableSet_inter_stableSet hΦ hfol hfol' hrun hrun' hparam hb
        obtain ⟨s, hs⟩ := horbit
          (by simpa [hb] using
            D.negGradientFlow_entrance_mem_chainOrbits (D.replaceEnds bs be c) 0 0)
          (by simpa [hb] using
            D.negGradientFlow_entrance_mem_chainOrbits (D.replaceEnds bs be c') 0 0) hab hab'
        exact ⟨s, fun _ _ ↦ hs.symm, fun j h ↦ absurd h (by omega)⟩
    · by_cases hm : ∃ j : Fin (n + 1), (j : ℕ) = m ∧ ¬(be = true ∧ j = Fin.last n)
      · obtain ⟨j₀, rfl, hj₀⟩ := hm
        obtain ⟨a, b, hab, hab'⟩ :=
          D.exists_exit_mem_unstableSet_inter_stableSet hΦ hfol hfol' hrun hrun' hparam hj₀
        obtain ⟨s, hs⟩ := horbit
          (by simpa [hj₀] using
            D.negGradientFlow_exit_mem_chainOrbits (D.replaceEnds bs be c) j₀ 0)
          (by simpa [hj₀] using
            D.negGradientFlow_exit_mem_chainOrbits (D.replaceEnds bs be c') j₀ 0) hab hab'
        refine ⟨s, fun h ↦ absurd h (Nat.succ_ne_zero _), fun j hj _ ↦ ?_⟩
        obtain rfl : j = j₀ := Fin.ext (by omega)
        exact hs.symm
      · exact ⟨0, fun h ↦ absurd h (Nat.succ_ne_zero m),
          fun j hj hjl ↦ absurd ⟨j, by omega, hjl⟩ hm⟩
  choose t ht0 ht using htime
  -- Entrance points follow from the exit points before them, as both chains follow the flow.
  have hent : ∀ j : Fin (n + 1), ¬(bs = true ∧ j = 0) →
      (c'.2.2 j).1 = φ (t j) (c.2.2 j).1 := by
    intro j hj
    induction j using Fin.cases with
    | zero => exact ht0 0 rfl (by simpa using hj)
    | succ j =>
      have hjl : ¬(be = true ∧ j.castSucc = Fin.last n) := fun h ↦
        Fin.castSucc_ne_last j h.2
      rw [hfol'.entrance_succ, hfol.entrance_succ, ht (j.succ : ℕ) j.castSucc (by simp) hjl,
        ← hφ, ← Flow.map_add, ← Flow.map_add, add_comm]
  refine ⟨t, fun hb ↦ ?_, hent, fun j hj ↦ ht _ j rfl hj⟩
  have h0 := hent 0 (by simp [hb])
  rw [hfol'.entrance_zero, hfol.entrance_zero, ← hφ, ← Flow.map_add, add_comm (t _),
    Flow.map_add, Fin.val_zero] at h0
  rw [← φ.map_neg_apply_map (D.T 0) c'.1, h0, φ.map_neg_apply_map]

/-- **Two chains with the same record run along the same orbits, piece by piece.** Let `c` and
`c'` be chains through `n + 1` boxes that follow the flow (`BoxChainData.FollowsFlow`), whose boxes
sit at critical points, and which run along broken trajectories between the same ends
(`BoxChainData.RunsAlongBroken` with the same `bs`, `be`, `xs`, `ye`): `xs' = D.c 1` if `bs` and
`xs' = xs` otherwise, and `ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise. Let the values
`f (D.c (i + 1))` strictly decrease in `i`, with `f (D.c 1) < f xs` if `bs` is false and
`f ye < f (D.c (n + 1))` if `be` is false. Let the levels of `lv` strictly between `f ye'` and
`f xs'` be dense in `Ioo (f ye') (f xs')`, and none of them a critical value of `f`. If the points
of `c` and of `c'` on these levels are the same, then there are times `t` that move the points of
`c` onto those of `c'` as `BoxChainData.Chains.flowMove` moves them: the entrance point into
box `j` by `t j`, except into box `0` if `bs`, the exit point from box `j` by `t (j + 1)`, except
from the last box if `be`, and the first point by `t 0` if `bs` is false. -/
theorem exists_negGradientFlow_eq_of_chainLevelPoints_eq (hΦ : D.ReadsFlow)
    {c c' : Chains M (n + 1)} (hT : D.FollowsFlow c) (hT' : D.FollowsFlow c')
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    {bs be : Bool} {xs ye : M} (hrun : D.RunsAlongBroken c bs be xs ye)
    (hrun' : D.RunsAlongBroken c' bs be xs ye)
    (hanti : StrictAnti fun i : Fin (n + 1) ↦ f (D.c (i + 1)))
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ lv i)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆
      closure (range fun i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ↦
        lv i))
    (heq : D.chainLevelPoints c lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) =
      D.chainLevelPoints c' lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) :
    ∃ t : ℕ → ℝ, (bs = false → c'.1 = negGradientFlow g hf (t 0) c.1) ∧
      (∀ j : Fin (n + 1), ¬(bs = true ∧ j = 0) →
        (c'.2.2 j).1 = negGradientFlow g hf (t j) (c.2.2 j).1) ∧
      ∀ j : Fin (n + 1), ¬(be = true ∧ j = Fin.last n) →
        (c'.2.2 j).2 = negGradientFlow g hf (t (j + 1)) (c.2.2 j).2 := by
  obtain ⟨k, x, z, z', -, -, -, hxne, ⟨hz, -, hcov⟩, ⟨hz', -, hcov'⟩, horb⟩ :=
    D.exists_brokenTrajectory_orbit_eq_of_chainLevelPoints_eq hΦ hT hT' hcrit hrun hrun' hlv
      hdense heq
  exact D.exists_negGradientFlow_eq_of_orbit_eq hΦ hT hT' hrun hrun'
    (D.param_eq_zero_iff_of_chainLevelPoints_eq hΦ hT hT' hcrit hrun hrun' hanti hxs hye hlv
      hdense heq) hxne hz hcov hz' hcov' horb

/-- **Two chains whose points differ by the times `t` have box parameters that differ by the
`flowMove` factor.** Let `c` be a chain through `n + 1` boxes that follows the flow
(`BoxChainData.FollowsFlow`) and runs along a broken trajectory between `xs` and `ye`
(`BoxChainData.RunsAlongBroken`), where the values `f (D.c (i + 1))` strictly decrease in `i`,
with `f (D.c 1) < f xs` if `bs` is false and `f ye < f (D.c (n + 1))` if `be` is false. Let `c'`
be a chain with box parameter `0` at the same boxes as `c`. Let the box parameters of both chains
lie in `[0, 1]`, and let the piece of either chain at each box `j` of nonzero parameter `τ` be a
piece of box `j` of box time `-Real.log τ` (`BoxChainData.segmentPieces`). If times `t` move the
entrance point of `c` into each box `j` onto that of `c'` by `t j`, except into box `0` if `bs`,
and the exit point from each box `j` by `t (j + 1)`, except from the last box if `be`, then the
box parameters of `c'` are those of `c` times `Real.exp (t j - t (j + 1))`, as
`BoxChainData.Chains.flowMove` moves them. -/
theorem param_eq_mul_exp_of_negGradientFlow_eq (hΦ : D.ReadsFlow)
    {c c' : Chains M (n + 1)} (hfol : D.FollowsFlow c) {bs be : Bool} {xs ye : M}
    (hrun : D.RunsAlongBroken c bs be xs ye)
    (hanti : StrictAnti fun i : Fin (n + 1) ↦ f (D.c (i + 1)))
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    (hτ : ∀ j, c.2.1 j ∈ Icc (0 : ℝ) 1) (hτ' : ∀ j, c'.2.1 j ∈ Icc (0 : ℝ) 1)
    (hseg : ∀ j : Fin (n + 1), c.2.1 j ≠ 0 → ∃ (γ' : (D.B j).unstable → (D.B j).stable)
      (X : Set ((D.B j).stable × (D.B j).unstable)),
        c.2.2 j ∈ D.segmentPieces j γ' X (-Real.log (c.2.1 j)))
    (hseg' : ∀ j : Fin (n + 1), c'.2.1 j ≠ 0 → ∃ (γ' : (D.B j).unstable → (D.B j).stable)
      (X : Set ((D.B j).stable × (D.B j).unstable)),
        c'.2.2 j ∈ D.segmentPieces j γ' X (-Real.log (c'.2.1 j)))
    (hparam : ∀ i, c.2.1 i = 0 ↔ c'.2.1 i = 0) {t : ℕ → ℝ}
    (hent : ∀ j : Fin (n + 1), ¬(bs = true ∧ j = 0) →
      (c'.2.2 j).1 = negGradientFlow g hf (t j) (c.2.2 j).1)
    (hexit : ∀ j : Fin (n + 1), ¬(be = true ∧ j = Fin.last n) →
      (c'.2.2 j).2 = negGradientFlow g hf (t (j + 1)) (c.2.2 j).2)
    (j : Fin (n + 1)) :
    c'.2.1 j = c.2.1 j * Real.exp (t j - t ((j : ℕ) + 1)) := by
  set φ := negGradientFlow g hf
  by_cases h0 : c.2.1 j = 0
  · rw [h0, zero_mul]
    exact (hparam j).1 h0
  have h0' : c'.2.1 j ≠ 0 := mt (hparam j).2 h0
  have hpos : 0 < c.2.1 j := (hτ j).1.lt_of_ne' h0
  have hpos' : 0 < c'.2.1 j := (hτ' j).1.lt_of_ne' h0'
  have hbs : ¬(bs = true ∧ j = 0) := by
    rintro ⟨hb, rfl⟩
    exact h0 (hrun.param_zero_eq_zero hb)
  have hbe : ¬(be = true ∧ j = Fin.last n) := by
    rintro ⟨hb, rfl⟩
    exact h0 (hrun.param_last_eq_zero hb)
  -- Each piece runs along its orbit for the time `-Real.log` of its parameter.
  obtain ⟨γ, X, hq⟩ := hseg j h0
  obtain ⟨γ', X', hq'⟩ := hseg' j h0'
  have hx := D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ
    (neg_nonneg.2 (Real.log_nonpos hpos.le (hτ j).2)) hq
  have hx' := D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ
    (neg_nonneg.2 (Real.log_nonpos hpos'.le (hτ' j).2)) hq'
  -- So the exit point of `c'` is reached from the entrance point of `c` in two ways.
  have key : φ (-Real.log (c'.2.1 j) + t j) (c.2.2 j).1 =
      φ (t (j + 1) + -Real.log (c.2.1 j)) (c.2.2 j).1 := by
    rw [Flow.map_add, Flow.map_add, ← hx, ← hent j hbs, ← hx', hexit j hbe]
  -- The entrance point of `c` is not a rest point, so the two times agree.
  obtain ⟨a, b, hb, ha, hab⟩ :=
    D.exists_entrance_mem_unstableSet_inter_stableSet_of_ne_zero hΦ hfol hrun hanti hxs hye h0
  have htime := (strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf
    (fun h ↦ (hb.trans ha).ne' (congrArg f h)) hab).injective (congrArg f key)
  rw [← Real.exp_log hpos', ← Real.exp_log hpos, ← Real.exp_add]
  congr 1
  linarith

section GluingTower

variable {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ}

/-- **Two chains of the ends with the same record break at the same boxes.** Let `P` be the chart
through `n + 1` boxes of the induction (`BoxChainData.IsGluingTower`), for the data `D'` of `D`
with the fields `ρ₀`, `r` and `T`, where the maps `Φ j` of `D` read the flow in their boxes and
the boxes sit at critical points. Let `e` be a chart of the chains of the ends
`D'.brokenEndChains G bs be a K` (`BoxChainData.IsBrokenEndChainsChart`), for the size `a₀` of
the cube, as `BoxChainData.exists_homeomorph_brokenEndChains` gives it. Put `xs' = D.c 1` if `bs`
and `xs' = xs` otherwise, and `ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise. Let the values
`f (D.c (i + 1))` strictly decrease in `i`, with `f (D.c 1) < f xs` if `bs` is false and
`f ye < f (D.c (n + 1))` if `be` is false. Let the levels of `lv` strictly between `f ye'` and
`f xs'` be dense in `Ioo (f ye') (f xs')`, and none of them a critical value of `f`. If the points
of `e q` and of `e q'` on these levels are the same, then the box parameter of `e q` at a box `i`
is `0` if and only if that of `e q'` is. -/
theorem IsGluingTower.param_eq_zero_iff_of_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hanti : StrictAnti fun i : Fin (n + 1) ↦ f (D.c (i + 1)))
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆
      closure (range fun i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ↦
        lv i))
    {q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (heq : D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs)) =
      D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs)))
    (i : Fin (n + 1)) :
    (e q : Chains M (n + 1)).2.1 i = 0 ↔ (e q' : Chains M (n + 1)).2.1 i = 0 :=
  BoxChainData.param_eq_zero_iff_of_chainLevelPoints_eq
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf) (hΦ.of_le ht.r_le)
    (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q))
    (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q')) (fun j ↦ hcrit j (by omega))
    (he.runsAlongBroken ht.isGluingChart.le_one q) (he.runsAlongBroken ht.isGluingChart.le_one q')
    hanti hxs hye hlv hdense
    ((D.chainLevelPoints_eq_of_c_eq (D' := { D with ρ₀ := ρ₀, r := r, T := T }) rfl _ _ _ _).trans
      (heq.trans (D.chainLevelPoints_eq_of_c_eq (D' := { D with ρ₀ := ρ₀, r := r, T := T }) rfl
        _ _ _ _).symm)) i

/-- **Two chains of the ends with the same record run along the same orbits, piece by piece.**
Let `P` be the chart through `n + 1` boxes of the induction (`BoxChainData.IsGluingTower`), for
the data `D'` of `D` with the fields `ρ₀`, `r` and `T`, where the maps `Φ j` of `D` read the flow
in their boxes and the boxes sit at critical points. Let `e` be a chart of the chains of the ends
`D'.brokenEndChains G bs be a K` (`BoxChainData.IsBrokenEndChainsChart`), for the size `a₀` of
the cube, as `BoxChainData.exists_homeomorph_brokenEndChains` gives it. Put `xs' = D.c 1` if `bs`
and `xs' = xs` otherwise, and `ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise. Let the values
`f (D.c (i + 1))` strictly decrease in `i`, with `f (D.c 1) < f xs` if `bs` is false and
`f ye < f (D.c (n + 1))` if `be` is false. Let the levels of `lv` strictly between `f ye'` and
`f xs'` be dense in `Ioo (f ye') (f xs')`, and none of them a critical value of `f`. If the points
of `e q` and of `e q'` on these levels are the same, then there are times `t` that move the
points of `e q` onto those of `e q'` as `BoxChainData.Chains.flowMove` moves them: the entrance
point into box `j` by `t j`, except into box `0` if `bs`, the exit point from box `j` by
`t (j + 1)`, except from the last box if `be`, and the first point by `t 0` if `bs` is false. -/
theorem IsGluingTower.exists_negGradientFlow_eq_of_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hanti : StrictAnti fun i : Fin (n + 1) ↦ f (D.c (i + 1)))
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆
      closure (range fun i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ↦
        lv i))
    {q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (heq : D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs)) =
      D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs))) :
    ∃ t : ℕ → ℝ,
      (bs = false → (e q' : Chains M (n + 1)).1 =
        negGradientFlow g hf (t 0) (e q : Chains M (n + 1)).1) ∧
      (∀ j : Fin (n + 1), ¬(bs = true ∧ j = 0) →
        ((e q' : Chains M (n + 1)).2.2 j).1 =
          negGradientFlow g hf (t j) ((e q : Chains M (n + 1)).2.2 j).1) ∧
      ∀ j : Fin (n + 1), ¬(be = true ∧ j = Fin.last n) →
        ((e q' : Chains M (n + 1)).2.2 j).2 =
          negGradientFlow g hf (t (j + 1)) ((e q : Chains M (n + 1)).2.2 j).2 :=
  BoxChainData.exists_negGradientFlow_eq_of_chainLevelPoints_eq
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf) (hΦ.of_le ht.r_le)
    (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q))
    (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q')) (fun j ↦ hcrit j (by omega))
    (he.runsAlongBroken ht.isGluingChart.le_one q) (he.runsAlongBroken ht.isGluingChart.le_one q')
    hanti hxs hye hlv hdense
    ((D.chainLevelPoints_eq_of_c_eq (D' := { D with ρ₀ := ρ₀, r := r, T := T }) rfl _ _ _ _).trans
      (heq.trans (D.chainLevelPoints_eq_of_c_eq (D' := { D with ρ₀ := ρ₀, r := r, T := T }) rfl
        _ _ _ _).symm))

/-- **Two chains of the ends whose points differ by the times `t` have box parameters that differ
by the `flowMove` factor.** Let `P` be the chart through `n + 1` boxes of the induction
(`BoxChainData.IsGluingTower`), for the data `D'` of `D` with the fields `ρ₀`, `r` and `T`, where
the maps `Φ j` of `D` read the flow in their boxes and the boxes sit at critical points. Let `e`
be a chart of the chains of the ends `D'.brokenEndChains G bs be a K`
(`BoxChainData.IsBrokenEndChainsChart`), for the size `a₀` of the cube, as
`BoxChainData.exists_homeomorph_brokenEndChains` gives it. Put `xs' = D.c 1` if `bs` and
`xs' = xs` otherwise, and `ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise. Let the values
`f (D.c (i + 1))` strictly decrease in `i`, with `f (D.c 1) < f xs` if `bs` is false and
`f ye < f (D.c (n + 1))` if `be` is false. Let the levels of `lv` strictly between `f ye'` and
`f xs'` be dense in `Ioo (f ye') (f xs')`, and none of them a critical value of `f`, and let the
points of `e q` and of `e q'` on these levels be the same. If times `t` move the entrance point of
`e q` into each box `j` onto that of `e q'` by `t j`, except into box `0` if `bs`, and the exit
point from each box `j` by `t (j + 1)`, except from the last box if `be`, as
`BoxChainData.IsGluingTower.exists_negGradientFlow_eq_of_chainLevelPoints_eq` gives them, then
the box parameters of `e q'` are those of `e q` times `Real.exp (t j - t (j + 1))`, as
`BoxChainData.Chains.flowMove` moves them. -/
theorem IsGluingTower.param_eq_mul_exp_of_negGradientFlow_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hanti : StrictAnti fun i : Fin (n + 1) ↦ f (D.c (i + 1)))
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆
      closure (range fun i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ↦
        lv i))
    {q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (heq : D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs)) =
      D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs)))
    {t : ℕ → ℝ}
    (hent : ∀ j : Fin (n + 1), ¬(bs = true ∧ j = 0) →
      ((e q' : Chains M (n + 1)).2.2 j).1 =
        negGradientFlow g hf (t j) ((e q : Chains M (n + 1)).2.2 j).1)
    (hexit : ∀ j : Fin (n + 1), ¬(be = true ∧ j = Fin.last n) →
      ((e q' : Chains M (n + 1)).2.2 j).2 =
        negGradientFlow g hf (t (j + 1)) ((e q : Chains M (n + 1)).2.2 j).2)
    (j : Fin (n + 1)) :
    (e q' : Chains M (n + 1)).2.1 j =
      (e q : Chains M (n + 1)).2.1 j * Real.exp (t j - t ((j : ℕ) + 1)) :=
  BoxChainData.param_eq_mul_exp_of_negGradientFlow_eq
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf) (hΦ.of_le ht.r_le)
    (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q))
    (he.runsAlongBroken ht.isGluingChart.le_one q) hanti hxs hye
    (he.param_mem_Icc ht.isGluingChart.le_one q)
    (he.param_mem_Icc ht.isGluingChart.le_one q')
    (he.isPadEndsChart.exists_mem_segmentPieces_of_ne_zero q)
    (he.isPadEndsChart.exists_mem_segmentPieces_of_ne_zero q')
    (IsGluingTower.param_eq_zero_iff_of_chainLevelPoints_eq D ht hΦ hcrit he hanti hxs hye hlv
      hdense heq) hent hexit j

/-- **Two chains of the ends with the same record are the same value of the chart.** Let `P` be
the chart through `n + 1` boxes of the induction (`BoxChainData.IsGluingTower`) over the base
set `S₀`, for the data `D'` of `D` with the fields `ρ₀`, `r` and `T`, with the entrance disc
`Γ 0 = D.baseDisc` at box `0`, where the maps `Φ j` of `D` read the flow in their boxes and the
boxes sit at critical points. Let `e` be a chart of the chains of the ends
`D'.brokenEndChains G bs be a K` (`BoxChainData.IsBrokenEndChainsChart`), for the size `a₀` of
the cube, with `S₀ = {y₀}` if `bs` and `K = {0}` if `be`, whose partners are unique: `q' = q`
whenever `e q'` is `e q` with its first point moved by `φ (t 0)` and its pieces moved by
`BoxChainData.Chains.flowMove` for times `t` with `t 0 = 0` if `bs` and `t (n + 1) = 0` if `be`,
`φ` the negative gradient flow. `BoxChainData.exists_homeomorph_brokenEndChains` returns all of
this. Put `xs' = D.c 1` if `bs` and `xs' = xs` otherwise, and `ye' = D.c (n + 1)` if `be` and
`ye' = ye` otherwise. Let the values `f (D.c (i + 1))` strictly decrease in `i`, with
`f (D.c 1) < f xs` if `bs` is false and `f ye < f (D.c (n + 1))` if `be` is false. Let the levels
of `lv` strictly between `f ye'` and `f xs'` be dense in `Ioo (f ye') (f xs')`, and none of them
a critical value of `f`. If the points of `e q` and of `e q'` on these levels are the same, then
`q = q'`. -/
theorem IsGluingTower.eq_of_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀) (hΓ : Γ 0 = D.baseDisc)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {y₀ : (D.B 0).stable} (hS₀ : bs = true → S₀ = {y₀}) (hK : be = true → K = {0})
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (huniq : ∀ q q' (t : ℕ → ℝ), (bs = true → t 0 = 0) → (be = true → t (n + 1) = 0) →
      (e q' : Chains M (n + 1)) =
        (negGradientFlow g hf (t 0) (e q : Chains M (n + 1)).1,
          ((e q : Chains M (n + 1)).flowMove (negGradientFlow g hf) t).2) → q' = q)
    (hanti : StrictAnti fun i : Fin (n + 1) ↦ f (D.c (i + 1)))
    (hxs : bs = false → f (D.c 1) < f xs) (hye : be = false → f ye < f (D.c (n + 1)))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆
      closure (range fun i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ↦
        lv i))
    {q q' : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)}
    (heq : D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs)) =
      D.chainLevelPoints (e q' : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs))) :
    q = q' := by
  set φ := negGradientFlow g hf
  obtain ⟨t, h0, hent, hexit⟩ :=
    IsGluingTower.exists_negGradientFlow_eq_of_chainLevelPoints_eq D ht hΦ hcrit he hanti hxs hye
      hlv hdense heq
  -- At the ends with a box, the two chains share their points, so the time there can be `0`.
  have hstart (hbs : bs = true) : (e q' : Chains M (n + 1)).1 = (e q : Chains M (n + 1)).1 ∧
      ((e q' : Chains M (n + 1)).2.2 0).1 = ((e q : Chains M (n + 1)).2.2 0).1 := by
    obtain rfl := hS₀ hbs
    have h := ht.fst_eq_and_snd_snd_zero_fst_eq_of_isBrokenEndChainsChart hΓ he hbs
    exact ⟨(h q').1.trans (h q).1.symm, (h q').2.trans (h q).2.symm⟩
  have hend (hbe : be = true) : ((e q' : Chains M (n + 1)).2.2 (Fin.last n)).2 =
      ((e q : Chains M (n + 1)).2.2 (Fin.last n)).2 :=
    (ht.snd_last_snd_eq_c_of_isBrokenEndChainsChart he hbe (hK hbe) q').trans
      (ht.snd_last_snd_eq_c_of_isBrokenEndChainsChart he hbe (hK hbe) q).symm
  -- The times of the record, with `0` at the ends with a box.
  obtain ⟨t', ht'0, ht'n, ht'eq⟩ : ∃ t' : ℕ → ℝ, (bs = true → t' 0 = 0) ∧
      (be = true → t' (n + 1) = 0) ∧
      ∀ j, ¬((bs = true ∧ j = 0) ∨ (be = true ∧ j = n + 1)) → t' j = t j :=
    ⟨fun j ↦ if (bs = true ∧ j = 0) ∨ (be = true ∧ j = n + 1) then 0 else t j,
      fun hbs ↦ ite_eq_left_iff.2 fun h ↦ absurd (Or.inl ⟨hbs, rfl⟩) h,
      fun hbe ↦ ite_eq_left_iff.2 fun h ↦ absurd (Or.inr ⟨hbe, rfl⟩) h,
      fun _ hj ↦ ite_eq_right_iff.2 fun h ↦ absurd h hj⟩
  have hent' (j : Fin (n + 1)) (hj : ¬(bs = true ∧ j = 0)) :
      ((e q' : Chains M (n + 1)).2.2 j).1 = φ (t' j) ((e q : Chains M (n + 1)).2.2 j).1 := by
    rw [hent j hj, ht'eq]
    rintro (⟨hb, hj0⟩ | ⟨-, hjn⟩)
    · exact hj ⟨hb, Fin.ext hj0⟩
    · exact absurd j.isLt (by omega)
  have hexit' (j : Fin (n + 1)) (hj : ¬(be = true ∧ j = Fin.last n)) :
      ((e q' : Chains M (n + 1)).2.2 j).2 =
        φ (t' (j + 1)) ((e q : Chains M (n + 1)).2.2 j).2 := by
    rw [hexit j hj, ht'eq]
    rintro (⟨-, hj0⟩ | ⟨hb, hjn⟩)
    · omega
    · exact hj ⟨hb, Fin.ext (by simpa using hjn)⟩
  refine (huniq q q' t' ht'0 ht'n (Prod.ext ?_ (Prod.ext ?_ ?_))).symm
  · -- The first points.
    by_cases hbs : bs = true
    · rw [ht'0 hbs, Flow.map_zero_apply]
      exact (hstart hbs).1
    · rw [h0 (by simpa using hbs), ht'eq 0 (by simp [hbs])]
  · -- The box parameters.
    funext j
    rw [Chains.flowMove_snd_fst]
    exact IsGluingTower.param_eq_mul_exp_of_negGradientFlow_eq D ht hΦ hcrit he hanti hxs hye hlv
      hdense heq hent' hexit' j
  · -- The entrance and exit points.
    funext j
    rw [Chains.flowMove_snd_snd]
    refine Prod.ext ?_ ?_
    · by_cases hj : bs = true ∧ j = 0
      · obtain ⟨hbs, rfl⟩ := hj
        dsimp only
        rw [Fin.val_zero, ht'0 hbs, Flow.map_zero_apply]
        exact (hstart hbs).2
      · exact hent' j hj
    · by_cases hj : be = true ∧ j = Fin.last n
      · obtain ⟨hbe, rfl⟩ := hj
        dsimp only
        rw [Fin.val_last, ht'n hbe, Flow.map_zero_apply]
        exact hend hbe
      · exact hexit' j hj

end GluingTower

end BoxChainData

end SymplecticGeometry

end
