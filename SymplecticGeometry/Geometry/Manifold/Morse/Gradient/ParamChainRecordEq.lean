/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRestPoints
import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Unique

/-!
# The gluing through several boxes: chains with the same record

Let `c` and `c'` be chains of `SymplecticGeometry.BoxChainData.pieceChains` through `n + 1` boxes
that run along broken trajectories between the same ends (`BoxChainData.RunsAlongBroken`, with the
same flags `bs`, `be` and the same points `xs`, `ye`), and put `xs' = cond bs (D.c 1) xs` and
`ye' = cond be (D.c (n + 1)) ye`. Their points `BoxChainData.chainLevelPoints` on levels `lv`
strictly between `f ye'` and `f xs'` record broken trajectories from `xs'` to `ye'`
(`BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_mem_pieceChains`). This file shows
that when the two records agree, on levels that are dense in `Ioo (f ye') (f xs')` and none of
which is a critical value of `f`, the two chains run along the same broken trajectory, and they
break at the same boxes.

## Main results

* `SymplecticGeometry.BoxChainData.chainLevelPoints_mem_chainOrbits_replaceEnds`: the point of
  the record of `c` on a level between `f ye'` and `f xs'` that is not a critical value lies on
  the orbits of `D.replaceEnds bs be c`.
* `SymplecticGeometry.BoxChainData.exists_brokenTrajectory_orbit_eq_of_chainLevelPoints_eq`: if
  the records of `c` and `c'` agree, the broken trajectories along the orbits of
  `D.replaceEnds bs be c` and of `D.replaceEnds bs be c'`, as
  `BoxChainData.exists_brokenTrajectory_chainOrbits` gives them, can be taken with the same chain
  of rest points and with components on the same orbits.
* `SymplecticGeometry.BoxChainData.param_eq_zero_iff_of_chainLevelPoints_eq`: if moreover the
  values of `f` at the critical points of the boxes strictly decrease, and lie strictly below
  `f xs` and above `f ye` at the ends that are not broken, then `c` and `c'` have box
  parameter `0` at the same boxes.

The first two follow from the uniqueness of a broken trajectory with a given record on dense
levels (`Flow.length_eq_of_chain_of_chain`, `Flow.eq_of_chain_of_chain`,
`Flow.orbit_eq_of_chain_of_chain`). For the last, the rest points of the broken trajectory are
`xs'`, `ye'` and the critical points of the boxes of parameter `0`
(`BoxChainData.range_eq_of_brokenTrajectory_replaceEnds`), for either chain.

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

/-- **The record of a chain lies on the orbits of the chain with replaced ends.** Let `c` be a
chain through `n + 1` boxes along any piece sets (`BoxChainData.pieceChains`), whose boxes sit at
critical points, and which runs along a broken trajectory between its ends
(`BoxChainData.RunsAlongBroken`): `xs' = D.c 1` if `bs` and `xs' = xs` otherwise, and
`ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise. On a level `lv i` strictly between `f ye'`
and `f xs'` that is not a critical value of `f`, the point of `c` lies on the orbits of
`D.replaceEnds bs be c` and on the level `lv i`. -/
theorem chainLevelPoints_mem_chainOrbits_replaceEnds (hΦ : D.ReadsFlow)
    {P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)} {I : Set ℝ}
    {c : Chains M (n + 1)} (hc : c ∈ D.pieceChains P I (n + 1))
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    {bs be : Bool} {xs ye : M} (hrun : D.RunsAlongBroken c bs be xs ye)
    {i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))}
    (hi : ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ lv i) :
    D.chainLevelPoints c lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) i ∈
        D.chainOrbits (D.replaceEnds bs be c) ∧
      f (D.chainLevelPoints c lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) i) =
        lv i := by
  have hcrit₁ : D.c 1 ∈ criticalPoints 𝓘(ℝ, E) f := by simpa using hcrit 0
  have hcritₙ : D.c (n + 1) ∈ criticalPoints 𝓘(ℝ, E) f := by simpa using hcrit (Fin.last n)
  -- The chain with replaced ends meets the level, inside the orbits of `c`.
  obtain ⟨m, hm, hfm⟩ := D.exists_mem_chainOrbits_apply_eq
    (D.followsFlow_replaceEnds (D.followsFlow_of_mem_pieceChains hc) hcrit₁ bs be)
    (fun j ↦ hcrit j)
    (D.exists_negGradientFlow_eq_or_mem_replaceEnds hΦ hcrit₁ hcritₙ hrun.exists_mem_segmentPieces
      hrun.mem_stableSet_unstableSet hrun.param_zero_eq_zero hrun.param_last_eq_zero)
    (D.fst_replaceEnds_mem_unstableSet hcrit₁ be hrun.fst_mem_unstableSet)
    (D.chainEnd_replaceEnds_mem_stableSet hcritₙ bs hrun.exit_last_mem_stableSet)
    (Ioo_subset_Icc_self i.property) hi
  obtain ⟨hmem, hfw⟩ := D.chainLevelPoints_spec (a := f (cond be (D.c (n + 1)) ye))
    (b := f (cond bs (D.c 1) xs)) (i := i)
    ⟨m, D.chainOrbits_replaceEnds_subset hcrit₁ hcritₙ bs be c hm, hfm⟩
  exact ⟨D.mem_chainOrbits_replaceEnds_of_mem_pieceChains hc
    hrun.entrance_zero_mem_stableSet hrun.exit_last_mem_unstableSet hmem
    (by rw [hfw]; exact i.property), hfw⟩

/-- **Two chains with the same record run along the same broken trajectory.** Let `c` and `c'`
be chains through `n + 1` boxes along any piece sets (`BoxChainData.pieceChains`), whose boxes sit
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
    {P P' : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)} {I I' : Set ℝ}
    {c c' : Chains M (n + 1)} (hc : c ∈ D.pieceChains P I (n + 1))
    (hc' : c' ∈ D.pieceChains P' I' (n + 1))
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
  have hcrit₁ : D.c 1 ∈ criticalPoints 𝓘(ℝ, E) f := by simpa using hcrit 0
  have hcritₙ : D.c (n + 1) ∈ criticalPoints 𝓘(ℝ, E) f := by simpa using hcrit (Fin.last n)
  have hstrict := fun y ↦ strictAnti_negGradientFlow (x := y) g hf
  -- The broken trajectories along the orbits of the two chains with replaced ends.
  obtain ⟨k, x, z, hx0, hxl, hxc, hxne, hz, hzc, hcov⟩ := D.exists_brokenTrajectory_chainOrbits
    (D.followsFlow_replaceEnds (D.followsFlow_of_mem_pieceChains hc) hcrit₁ bs be)
    (fun j ↦ hcrit j)
    (D.exists_negGradientFlow_eq_or_mem_replaceEnds hΦ hcrit₁ hcritₙ hrun.exists_mem_segmentPieces
      hrun.mem_stableSet_unstableSet hrun.param_zero_eq_zero hrun.param_last_eq_zero)
    (D.fst_replaceEnds_mem_unstableSet hcrit₁ be hrun.fst_mem_unstableSet)
    (D.chainEnd_replaceEnds_mem_stableSet hcritₙ bs hrun.exit_last_mem_stableSet)
  obtain ⟨k', x', z', hx0', hxl', hxc', hxne', hz', hzc', hcov'⟩ :=
    D.exists_brokenTrajectory_chainOrbits
      (D.followsFlow_replaceEnds (D.followsFlow_of_mem_pieceChains hc') hcrit₁ bs be)
      (fun j ↦ hcrit j)
      (D.exists_negGradientFlow_eq_or_mem_replaceEnds hΦ hcrit₁ hcritₙ
        hrun'.exists_mem_segmentPieces hrun'.mem_stableSet_unstableSet hrun'.param_zero_eq_zero
        hrun'.param_last_eq_zero)
      (D.fst_replaceEnds_mem_unstableSet hcrit₁ be hrun'.fst_mem_unstableSet)
      (D.chainEnd_replaceEnds_mem_stableSet hcritₙ bs hrun'.exit_last_mem_stableSet)
  -- The common record is a point of a component of each broken trajectory on each level: it
  -- lies on the orbits of each chain with replaced ends, and on no rest point.
  have hw : ∀ i, f (D.chainLevelPoints c lv _ _ i) = lv i ∧
      ∃ j t, negGradientFlow g hf t (z j) = D.chainLevelPoints c lv _ _ i := fun i ↦ by
    obtain ⟨hm, hfm⟩ := D.chainLevelPoints_mem_chainOrbits_replaceEnds hΦ hc hcrit hrun (hlv i)
    exact ⟨hfm, (hcov _ hm).resolve_left fun h ↦
      hlv i _ ((forall_negGradientFlow_eq_self_iff g hf).1 h) hfm⟩
  have hw' : ∀ i, f (D.chainLevelPoints c lv _ _ i) = lv i ∧
      ∃ j t, negGradientFlow g hf t (z' j) = D.chainLevelPoints c lv _ _ i := fun i ↦ by
    obtain ⟨hm, hfm⟩ := D.chainLevelPoints_mem_chainOrbits_replaceEnds hΦ hc' hcrit hrun' (hlv i)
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
through `n + 1` boxes along any piece sets (`BoxChainData.pieceChains`), whose boxes sit at
critical points, and which run along broken trajectories between the same ends
(`BoxChainData.RunsAlongBroken` with the same `bs`, `be`, `xs`, `ye`): `xs' = D.c 1` if `bs` and
`xs' = xs` otherwise, and `ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise. Let the values
`f (D.c (i + 1))` strictly decrease in `i`, with `f (D.c 1) < f xs` if `bs` is false and
`f ye < f (D.c (n + 1))` if `be` is false. Let the levels of `lv` strictly between `f ye'` and
`f xs'` be dense in `Ioo (f ye') (f xs')`, and none of them a critical value of `f`. If the points
of `c` and of `c'` on these levels are the same, then the box parameter of `c` at a box `i` is `0`
if and only if that of `c'` is. -/
theorem param_eq_zero_iff_of_chainLevelPoints_eq (hΦ : D.ReadsFlow)
    {P P' : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)} {I I' : Set ℝ}
    {c c' : Chains M (n + 1)} (hc : c ∈ D.pieceChains P I (n + 1))
    (hc' : c' ∈ D.pieceChains P' I' (n + 1))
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
    D.exists_brokenTrajectory_orbit_eq_of_chainLevelPoints_eq hΦ hc hc' hcrit hrun hrun' hlv
      hdense heq
  -- Both chains have the rest points `xs'`, `ye'` and the critical points of their boxes of
  -- parameter `0`, which are those of the common broken trajectory.
  have hr := (D.range_eq_of_brokenTrajectory_replaceEnds hΦ hc hcrit hrun hx0 hxl hxne hz hzc
    hcov).symm.trans
    (D.range_eq_of_brokenTrajectory_replaceEnds hΦ hc' hcrit hrun' hx0 hxl hxne hz' hzc' hcov')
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

end BoxChainData

end SymplecticGeometry

end
