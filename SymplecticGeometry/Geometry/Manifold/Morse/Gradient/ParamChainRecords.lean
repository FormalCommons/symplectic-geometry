/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainEnds
public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Space
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import TauCeti.Dynamics.Flow.Lyapunov

/-!
# The gluing through several boxes: the points of a chain on given levels

A chain `c : Chains M n` of `SymplecticGeometry.BoxChainData` runs along orbits of the negative
gradient flow: the orbit of its first point, and in each box the orbits of the entrance and the
exit point of its piece, which are one orbit when the piece does not break and pass near the
critical point of the box otherwise. This file collects these orbits, together with the critical
points of the boxes, into one set of points, and picks on each level of a family of levels a
point of that set. The family has the type of the records of `Flow.brokenTrajectorySpace`; where
the set meets a level in a single point, the value on that level is that point.

When the pieces of the chain either stay on one orbit or break at the critical point of their
box, and the chain starts in the unstable set of a rest point `p` and ends in the stable set of a
rest point `r`, these orbits form a broken trajectory from `p` to `r`: a chain of rest points
joined by trajectories through points of the set, whose orbits contain every point of the set that
the flow moves. It is built box by box, adding the critical point of a box to the chain of rest
points where the piece breaks there, as `Flow.chain_snoc` prolongs a chain.

## Main definitions

* `SymplecticGeometry.BoxChainData.RunsAlongBroken`: a chain whose pieces of nonzero box
  parameter are pieces of their boxes and whose pieces of box parameter `0` break at the critical
  point of their box, with given broken ends `bs`, `be` and ends `xs`, `ye` where it is not broken.
* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart`: a map from a cube to the chains of
  the ends `BoxChainData.brokenEndChains` that is a chart with zeros put at the ends of its box
  parameters, whose chains start in the unstable set of `xs` and end in the stable set of `ye`
  where they are not broken, with the bounds on the cube that the chart of the induction needs.
* `SymplecticGeometry.BoxChainData.chainOrbits`: the points of the orbits that a chain runs
  along, and the critical points of its boxes.
* `SymplecticGeometry.BoxChainData.chainLevelPoints`: for levels `lv : ι → ℝ` and `a b : ℝ`, the
  family on `lv ⁻¹' Ioo a b` whose value at `i` is a point of `chainOrbits` on the level `lv i`,
  chosen by `Classical.epsilon`.

## Main results

* `SymplecticGeometry.BoxChainData.chainLevelPoints_mem_chainOrbits` and
  `SymplecticGeometry.BoxChainData.apply_chainLevelPoints`: if some point of `chainOrbits` lies
  on the level `lv i`, the value at `i` is such a point.
* `SymplecticGeometry.BoxChainData.chainLevelPoints_eq`: if moreover only one point of
  `chainOrbits` lies on that level, the value is that point.
* `SymplecticGeometry.BoxChainData.exists_brokenTrajectory_chainOrbits`: the broken trajectory,
  in the sense of `Flow.brokenTrajectoryRecords`, that a chain runs along.
* `SymplecticGeometry.BoxChainData.chainLevelPoints_eq_of_mem_orbit`: when the chain runs along
  a broken trajectory through the points `D.c 1, …, D.c (n + 1)` of its boxes, with a half-orbit
  into `D.c 1` before it and one out of `D.c (n + 1)` after it, the value at a level that is not
  the value of one of these points is the point of these orbits on that level. Inside, this is
  `Flow.eq_of_value_eq_of_chain_of_mem_stableSet_of_mem_unstableSet`, which says that such a
  broken trajectory with its two half-orbits meets the level at most once;
  `SymplecticGeometry.BoxChainData.chainLevelPoints_eq_of_mem_pieceChains` is the same for a
  chain of `BoxChainData.pieceChains`, whose entrance points follow from its exit points.
* `SymplecticGeometry.BoxChainData.IsGluingTower.chainLevelPoints_eq_of_mem_orbit`: for the chart
  `P` of the induction along a broken trajectory (`BoxChainData.IsGluingTower`), at the chain
  `P (0, s, v₀)` broken along the trajectory, the value of the chain at a level is the point of
  the broken trajectory on that level. This chain is the value of the homeomorphism of
  `BoxChainData.exists_homeomorph_brokenEndChains` at `(0, ι y₀, v₀)`.
* `SymplecticGeometry.BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace`: under the
  hypotheses of `BoxChainData.exists_brokenTrajectory_chainOrbits`, from `p` to `r ≠ p`, if no
  level of `lv` strictly between `f r` and `f p` is a critical value of `f`, the points of the
  chain on these levels lie in `Flow.brokenTrajectorySpace`. The steps are
  `SymplecticGeometry.BoxChainData.exists_mem_chainOrbits_apply_eq` (such a level meets the
  orbits of the chain) and
  `SymplecticGeometry.BoxChainData.mem_brokenTrajectorySpace_of_mem_chainOrbits` (any family of
  points of these orbits on the levels lies in that space).
* `SymplecticGeometry.BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_mem_pieceChains`:
  the same for a chain of `BoxChainData.pieceChains` that runs along a broken trajectory
  (`SymplecticGeometry.BoxChainData.RunsAlongBroken`): its pieces of nonzero box parameter are
  pieces of their boxes and its pieces of box parameter `0` break at the critical point of
  their box, between its ends `xs'` and `ye'`: the critical point of the first box if the chain is
  broken there (`bs`) and a point `xs` whose unstable set it starts in otherwise, and likewise at
  the last box. At a broken end the chain does not start in the unstable set of `xs'`; the proof
  replaces its first point and first entrance point by `D.c 1`, or its last exit point by
  `D.c (n + 1)` (`SymplecticGeometry.BoxChainData.replaceEnds`), which changes the orbits of the
  chain only above `f xs'` or below `f ye'`.
* `SymplecticGeometry.BoxChainData.chainLevelPoints_mem_chainOrbits_replaceEnds`: the step of
  the last proof for one level: for such a chain, the point on a level strictly between `f ye'`
  and `f xs'` that is not a critical value lies on that level and on the orbits of
  `D.replaceEnds bs be c`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.mem_paramChains_and_runsAlongBroken`: the
  chains of such a chart, for the chart of the induction (`BoxChainData.IsGluingTower`), are
  chains of the induction and run along broken trajectories.
* `SymplecticGeometry.BoxChainData.IsGluingTower.chainLevelPoints_mem_brokenTrajectorySpace`:
  the corollary for the values of the homeomorphism of
  `BoxChainData.exists_homeomorph_brokenEndChains`, from the properties that theorem returns.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Set TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf) {n : ℕ}

/-- **The points of the orbits that a chain runs along.** For a chain `c` through `n` boxes, the
orbit of its first point `c.1` under the negative gradient flow, the orbits of the entrance points
`(c.2.2 j).1` and of the exit points `(c.2.2 j).2` of its pieces, and the critical points
`D.c (j + 1)` of its boxes. -/
noncomputable def chainOrbits (c : Chains M n) : Set M :=
  (negGradientFlow g hf).orbit c.1 ∪
    ⋃ j : Fin n, ((negGradientFlow g hf).orbit (c.2.2 j).1 ∪
      (negGradientFlow g hf).orbit (c.2.2 j).2 ∪ {D.c (j + 1)})

theorem chainOrbits_def (c : Chains M n) :
    D.chainOrbits c = (negGradientFlow g hf).orbit c.1 ∪
      ⋃ j : Fin n, ((negGradientFlow g hf).orbit (c.2.2 j).1 ∪
        (negGradientFlow g hf).orbit (c.2.2 j).2 ∪ {D.c (j + 1)}) :=
  (rfl)

/-- A point lies in `BoxChainData.chainOrbits` if and only if it is on the orbit of the first
point of the chain, on the orbit of an entrance or an exit point of one of its pieces, or the
critical point of one of its boxes. -/
theorem mem_chainOrbits_iff {c : Chains M n} {m : M} :
    m ∈ D.chainOrbits c ↔ (∃ t, negGradientFlow g hf t c.1 = m) ∨
      ∃ j : Fin n, (∃ t, negGradientFlow g hf t (c.2.2 j).1 = m) ∨
        (∃ t, negGradientFlow g hf t (c.2.2 j).2 = m) ∨ m = D.c (j + 1) := by
  simp only [chainOrbits_def, mem_union, mem_iUnion, mem_singleton_iff, Flow.mem_orbit_iff,
    or_assoc]

theorem negGradientFlow_fst_mem_chainOrbits (c : Chains M n) (t : ℝ) :
    negGradientFlow g hf t c.1 ∈ D.chainOrbits c :=
  (D.mem_chainOrbits_iff).2 (Or.inl ⟨t, rfl⟩)

theorem negGradientFlow_entrance_mem_chainOrbits (c : Chains M n) (j : Fin n) (t : ℝ) :
    negGradientFlow g hf t (c.2.2 j).1 ∈ D.chainOrbits c :=
  (D.mem_chainOrbits_iff).2 (Or.inr ⟨j, Or.inl ⟨t, rfl⟩⟩)

theorem negGradientFlow_exit_mem_chainOrbits (c : Chains M n) (j : Fin n) (t : ℝ) :
    negGradientFlow g hf t (c.2.2 j).2 ∈ D.chainOrbits c :=
  (D.mem_chainOrbits_iff).2 (Or.inr ⟨j, Or.inr (Or.inl ⟨t, rfl⟩)⟩)

theorem c_mem_chainOrbits (c : Chains M n) (j : Fin n) : D.c (j + 1) ∈ D.chainOrbits c :=
  (D.mem_chainOrbits_iff).2 (Or.inr ⟨j, Or.inr (Or.inr rfl)⟩)

theorem fst_mem_chainOrbits (c : Chains M n) : c.1 ∈ D.chainOrbits c := by
  simpa using D.negGradientFlow_fst_mem_chainOrbits c 0

theorem entrance_mem_chainOrbits (c : Chains M n) (j : Fin n) :
    (c.2.2 j).1 ∈ D.chainOrbits c := by
  simpa using D.negGradientFlow_entrance_mem_chainOrbits c j 0

theorem exit_mem_chainOrbits (c : Chains M n) (j : Fin n) :
    (c.2.2 j).2 ∈ D.chainOrbits c := by
  simpa using D.negGradientFlow_exit_mem_chainOrbits c j 0

theorem orbit_fst_subset_chainOrbits (c : Chains M n) :
    (negGradientFlow g hf).orbit c.1 ⊆ D.chainOrbits c := fun _ hy ↦ by
  obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 hy
  exact D.negGradientFlow_fst_mem_chainOrbits c t

theorem orbit_entrance_subset_chainOrbits (c : Chains M n) (j : Fin n) :
    (negGradientFlow g hf).orbit (c.2.2 j).1 ⊆ D.chainOrbits c := fun _ hy ↦ by
  obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 hy
  exact D.negGradientFlow_entrance_mem_chainOrbits c j t

theorem orbit_exit_subset_chainOrbits (c : Chains M n) (j : Fin n) :
    (negGradientFlow g hf).orbit (c.2.2 j).2 ⊆ D.chainOrbits c := fun _ hy ↦ by
  obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 hy
  exact D.negGradientFlow_exit_mem_chainOrbits c j t

/-- The orbits that a chain runs along are invariant under the negative gradient flow, when the
points `D.c (j + 1)` of its boxes are critical points of `f`. -/
theorem isInvariant_chainOrbits {c : Chains M n}
    (hc : ∀ j : Fin n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) :
    IsInvariant (negGradientFlow g hf) (D.chainOrbits c) := fun t ↦
  ((Flow.isInvariant_orbit _ _ t).union_union <| mapsTo_iUnion_iUnion fun j ↦
    ((Flow.isInvariant_orbit _ _ t).union_union (Flow.isInvariant_orbit _ _ t)).union_union
      (by simp [MapsTo, negGradientFlow_eq_self g hf (hc j)]))

/-- The orbits that a chain through `n + 1` boxes runs along: those of the chain through its
first `n` boxes, the orbits of the entrance and the exit point of its last piece, and the critical
point of its last box. -/
theorem chainOrbits_succ (c : Chains M (n + 1)) :
    D.chainOrbits c = D.chainOrbits (c.1, Fin.init c.2.1, Fin.init c.2.2) ∪
      ((negGradientFlow g hf).orbit (c.2.2 (Fin.last n)).1 ∪
        (negGradientFlow g hf).orbit (c.2.2 (Fin.last n)).2 ∪ {D.c (n + 1)}) := by
  ext m
  simp only [mem_union, D.mem_chainOrbits_iff, Fin.exists_fin_succ', Flow.mem_orbit_iff,
    mem_singleton_iff, Fin.val_last, Fin.val_castSucc, Fin.init, or_assoc]

/-- The orbits that a chain runs along contain those of the chain through its first boxes. -/
theorem chainOrbits_init_subset (c : Chains M (n + 1)) :
    D.chainOrbits (c.1, Fin.init c.2.1, Fin.init c.2.2) ⊆ D.chainOrbits c :=
  (D.chainOrbits_succ c).symm ▸ subset_union_left

/-- **The points of a chain on given levels.** For a chain `c` through `n` boxes, levels
`lv : ι → ℝ` and `a b : ℝ`, the family on the levels in `Ioo a b` (of the type of the points of
`Flow.brokenTrajectorySpace` for `a = f y` and `b = f x`) whose value at `i` is a point of
`BoxChainData.chainOrbits` on the level `lv i`, chosen by `Classical.epsilon`. It is such a point
whenever there is one (`BoxChainData.chainLevelPoints_mem_chainOrbits`,
`BoxChainData.apply_chainLevelPoints`), and it is meaningful only then. -/
noncomputable def chainLevelPoints {ι : Type*} (c : Chains M n) (lv : ι → ℝ) (a b : ℝ) :
    lv ⁻¹' Ioo a b → M :=
  fun i ↦ @Classical.epsilon M ⟨c.1⟩ fun m ↦ m ∈ D.chainOrbits c ∧ f m = lv i

variable {ι : Type*}

theorem chainLevelPoints_def (c : Chains M n) (lv : ι → ℝ) (a b : ℝ) :
    D.chainLevelPoints c lv a b =
      fun i : lv ⁻¹' Ioo a b ↦
        @Classical.epsilon M ⟨c.1⟩ fun m ↦ m ∈ D.chainOrbits c ∧ f m = lv i :=
  (rfl)

variable {c : Chains M n} {lv : ι → ℝ} {a b : ℝ} {i : lv ⁻¹' Ioo a b}

/-- If some point of the orbits that a chain runs along lies on the level `lv i`, the point of the
chain at `i` is a point of those orbits on that level. -/
theorem chainLevelPoints_spec (h : ∃ m ∈ D.chainOrbits c, f m = lv i) :
    D.chainLevelPoints c lv a b i ∈ D.chainOrbits c ∧ f (D.chainLevelPoints c lv a b i) = lv i := by
  rw [chainLevelPoints_def]
  obtain ⟨m, hm, hfm⟩ := h
  exact Classical.epsilon_spec (p := fun m ↦ m ∈ D.chainOrbits c ∧ f m = lv i) ⟨m, hm, hfm⟩

/-- If some point of the orbits that a chain runs along lies on the level `lv i`, the point of the
chain at `i` lies on those orbits. -/
theorem chainLevelPoints_mem_chainOrbits (h : ∃ m ∈ D.chainOrbits c, f m = lv i) :
    D.chainLevelPoints c lv a b i ∈ D.chainOrbits c :=
  (D.chainLevelPoints_spec h).1

/-- If some point of the orbits that a chain runs along lies on the level `lv i`, the point of the
chain at `i` lies on that level. -/
theorem apply_chainLevelPoints (h : ∃ m ∈ D.chainOrbits c, f m = lv i) :
    f (D.chainLevelPoints c lv a b i) = lv i :=
  (D.chainLevelPoints_spec h).2

/-- If `m` is the only point of the orbits that a chain runs along on the level `lv i`, the point
of the chain at `i` is `m`. -/
theorem chainLevelPoints_eq {m : M} (hm : m ∈ D.chainOrbits c) (hfm : f m = lv i)
    (huniq : ∀ m' ∈ D.chainOrbits c, f m' = lv i → m' = m) :
    D.chainLevelPoints c lv a b i = m :=
  huniq _ (D.chainLevelPoints_mem_chainOrbits ⟨m, hm, hfm⟩)
    (D.apply_chainLevelPoints ⟨m, hm, hfm⟩)

/-- The last point of a chain lies on the orbits that it runs along. -/
theorem chainEnd_mem_chainOrbits : ∀ {n : ℕ} (c : Chains M n), chainEnd c.1 c.2.2 ∈ D.chainOrbits c
  | 0, c => by simpa only [chainEnd_zero] using D.fst_mem_chainOrbits c
  | _ + 1, c => by simpa only [chainEnd_succ] using D.exit_mem_chainOrbits c _

/-- The step of `BoxChainData.exists_brokenTrajectory_chainOrbits`: a broken trajectory from `p`
through components in `chainOrbits c`, whose last rest point is the start of a trajectory through
the last point of `c`, such that every point of `chainOrbits c` is a rest point, on the orbit of a
component, or on the orbit of the last point of `c`. -/
private theorem exists_brokenTrajectory_chainEnd {p : M} :
    ∀ {n : ℕ} (c : Chains M n),
      D.FollowsFlow c →
      (∀ j : Fin n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) →
      (∀ j : Fin n, (∃ t, negGradientFlow g hf t (c.2.2 j).1 = (c.2.2 j).2) ∨
        (c.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
          (c.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1))) →
      c.1 ∈ (negGradientFlow g hf).unstableSet p →
      ∃ (k : ℕ) (x : Fin (k + 1) → M) (z : Fin k → M), x 0 = p ∧
        (∀ j t, negGradientFlow g hf t (x j) = x j) ∧ (∀ j : Fin k, x j.castSucc ≠ x j.succ) ∧
        (∀ j : Fin k, z j ∈ (negGradientFlow g hf).unstableSet (x j.castSucc) ∩
          (negGradientFlow g hf).stableSet (x j.succ)) ∧
        (∀ j, z j ∈ D.chainOrbits c) ∧
        chainEnd c.1 c.2.2 ∈ (negGradientFlow g hf).unstableSet (x (Fin.last k)) ∧
        ∀ m ∈ D.chainOrbits c, (∀ t, negGradientFlow g hf t m = m) ∨
          (∃ j t, negGradientFlow g hf t (z j) = m) ∨
            ∃ t, negGradientFlow g hf t (chainEnd c.1 c.2.2) = m
  | 0, c, _, _, _, hp =>
    ⟨0, fun _ ↦ p, Fin.elim0, rfl, fun _ ↦ Flow.fixed_of_mem_unstableSet hp, fun j ↦ j.elim0,
      fun j ↦ j.elim0, fun j ↦ j.elim0, by simpa only [chainEnd_zero] using hp, fun m hm ↦ by
        rcases (D.mem_chainOrbits_iff).1 hm with h | ⟨j, -⟩
        · exact Or.inr (Or.inr (by simpa only [chainEnd_zero] using h))
        · exact j.elim0⟩
  | n + 1, c, hT, hcrit, hpiece, hp => by
    set φ := negGradientFlow g hf
    obtain ⟨k, x, z, hx0, hxrest, hxne, hz, hzc, he, hcov⟩ :=
      exists_brokenTrajectory_chainEnd (c.1, Fin.init c.2.1, Fin.init c.2.2)
        hT.init (fun j ↦ hcrit j.castSucc) (fun j ↦ hpiece j.castSucc) hp
    -- The last piece runs from `a = φ (T n) e` to `b`, the last point of `c`.
    set e := chainEnd c.1 (Fin.init c.2.2)
    have ha : φ (D.T n) e = (c.2.2 (Fin.last n)).1 := by
      rw [D.followsFlow_def.1 hT (Fin.last n)]
      -- `Fin.init q l = q l.castSucc` and `l.castSucc = Fin.castLE _ l` hold by definition.
      rfl
    have hb : chainEnd c.1 c.2.2 = (c.2.2 (Fin.last n)).2 := chainEnd_succ _ _
    have hsrest : ∀ t, φ t (D.c (n + 1)) = D.c (n + 1) :=
      fun t ↦ negGradientFlow_eq_self g hf (by simpa using hcrit (Fin.last n)) t
    have hau : (c.2.2 (Fin.last n)).1 ∈ φ.unstableSet (x (Fin.last k)) :=
      ha ▸ Flow.isInvariant_unstableSet _ _ _ he
    have hsub := D.chainOrbits_init_subset c
    have hmem : ∀ m ∈ D.chainOrbits c, m ∈ D.chainOrbits (c.1, Fin.init c.2.1, Fin.init c.2.2) ∨
        (∃ t, φ t (c.2.2 (Fin.last n)).1 = m) ∨ (∃ t, φ t (c.2.2 (Fin.last n)).2 = m) ∨
          m = D.c (n + 1) := fun m hm ↦ by
      simpa only [D.chainOrbits_succ c, mem_union, Flow.mem_orbit_iff, mem_singleton_iff,
        or_assoc] using hm
    rcases hpiece (Fin.last n) with ⟨s, hs⟩ | ⟨has, hbu⟩
    · -- The last piece does not break: the orbit of `e` goes on through `b`.
      have heb : φ (s + D.T n) e = chainEnd c.1 c.2.2 := by rw [Flow.map_add, ha, hs, hb]
      refine ⟨k, x, z, hx0, hxrest, hxne, hz, fun j ↦ hsub (hzc j),
        heb ▸ Flow.isInvariant_unstableSet _ _ _ he, fun m hm ↦ ?_⟩
      rcases hmem m hm with hm | hm | hm | rfl
      · rcases hcov m hm with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ((φ.mem_orbit_iff).1 (by
            rw [← heb, Flow.orbit_apply]; exact (φ.mem_orbit_iff).2 h)))
      · exact Or.inr (Or.inr ((φ.mem_orbit_iff).1 (by
          rw [hb, ← hs, Flow.orbit_apply]; exact (φ.mem_orbit_iff).2 hm)))
      · exact Or.inr (Or.inr (hb ▸ hm))
      · exact Or.inl hsrest
    -- The last piece breaks at the critical point of its box: end the broken trajectory there.
    simp only [Fin.val_last] at has hbu
    obtain ⟨k', x', z', hx0', hxl', hxrest', hxne', hz', hzc', hcov'⟩ :=
      Flow.exists_chain_snoc_or_eq (eq_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf)
        hxrest hxne hz ⟨hau, has⟩
    refine ⟨k', x', z', hx0'.trans hx0, hxrest', hxne', hz', fun j ↦ ?_, by rwa [hxl', hb],
      fun m hm ↦ ?_⟩
    · rcases hzc' (mem_range_self j) with hi | ⟨i, hi⟩
      · exact hi ▸ D.entrance_mem_chainOrbits c (Fin.last n)
      · exact hi ▸ hsub (hzc i)
    rcases hmem m hm with hm | hm | hm | rfl
    · rcases hcov m hm with h | h | h
      · exact Or.inl h
      · exact (hcov' m (Or.inl h)).imp_right Or.inl
      · refine (hcov' m (Or.inr ((φ.mem_orbit_iff).1 ?_))).imp_right Or.inl
        rw [← ha, Flow.orbit_apply]
        exact (φ.mem_orbit_iff).2 h
    · exact (hcov' m (Or.inr hm)).imp_right Or.inl
    · exact Or.inr (Or.inr (hb ▸ hm))
    · exact Or.inl hsrest

/-- **The broken trajectory that a chain runs along.** Let `c` be a chain through `n` boxes whose
entrance points are the images under the transitions `negGradientFlow g hf (D.T j)` of the last
points of the shorter chains (`BoxChainData.FollowsFlow`), whose boxes sit at critical points
`D.c (j + 1)`, and each of whose pieces either runs along one orbit or enters the box in the
stable set and leaves it in the unstable set of `D.c (j + 1)`. If `c` starts in the unstable set
of `p` and ends in the stable set of `r`, there is a broken trajectory from `p` to `r`, as in
`Flow.brokenTrajectoryRecords`: a chain of rest points `p = x 0, …, x k = r`, consecutive ones
distinct, joined by trajectories through points `z j`. Its components `z j` lie in
`BoxChainData.chainOrbits c`, and every point of `chainOrbits c` is a rest point or lies on the
orbit of some `z j`. -/
theorem exists_brokenTrajectory_chainOrbits {c : Chains M n}
    (hT : D.FollowsFlow c)
    (hcrit : ∀ j : Fin n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hpiece : ∀ j : Fin n, (∃ t, negGradientFlow g hf t (c.2.2 j).1 = (c.2.2 j).2) ∨
      (c.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
        (c.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    {p r : M} (hp : c.1 ∈ (negGradientFlow g hf).unstableSet p)
    (hr : chainEnd c.1 c.2.2 ∈ (negGradientFlow g hf).stableSet r) :
    ∃ (k : ℕ) (x : Fin (k + 1) → M) (z : Fin k → M), x 0 = p ∧ x (Fin.last k) = r ∧
      (∀ j t, negGradientFlow g hf t (x j) = x j) ∧ (∀ j : Fin k, x j.castSucc ≠ x j.succ) ∧
      (∀ j : Fin k, z j ∈ (negGradientFlow g hf).unstableSet (x j.castSucc) ∩
        (negGradientFlow g hf).stableSet (x j.succ)) ∧
      (∀ j, z j ∈ D.chainOrbits c) ∧
      ∀ m ∈ D.chainOrbits c, (∀ t, negGradientFlow g hf t m = m) ∨
        ∃ j t, negGradientFlow g hf t (z j) = m := by
  obtain ⟨k, x, z, hx0, hxrest, hxne, hz, hzc, he, hcov⟩ :=
    D.exists_brokenTrajectory_chainEnd c hT hcrit hpiece hp
  obtain ⟨k', x', z', hx0', hxr', hxrest', hxne', hz', hzc', hcov'⟩ :=
    Flow.exists_chain_snoc_or_eq (eq_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf)
      hxrest hxne hz ⟨he, hr⟩
  refine ⟨k', x', z', hx0'.trans hx0, hxr', hxrest', hxne', hz', fun j ↦ ?_, fun m hm ↦ ?_⟩
  · rcases hzc' (mem_range_self j) with hi | ⟨i, hi⟩
    · exact hi ▸ D.chainEnd_mem_chainOrbits c
    · exact hi ▸ hzc i
  rcases hcov m hm with h | h | h
  · exact Or.inl h
  · exact hcov' m (Or.inl h)
  · exact hcov' m (Or.inr h)

/-- **The point of a chain on a level, along a broken trajectory.** Let the first point of a chain
`c` through `n + 1` boxes and its entrance point into box `0` lie on the orbit of a point `z₀`
that tends to `D.c 1` in forward time; for `j < n`, its exit point from box `j` and its entrance
point into box `j + 1` on the orbit of `x j`, which runs from `D.c (j + 1)` to
`D.c (j + 2) ≠ D.c (j + 1)`; and its last exit point on the orbit of a point `zₙ` that comes from
`D.c (n + 1)` in backward time. Then on a level `lv i` that is none of the values
`f (D.c (j + 1))`, `j ≤ n`, the point of the chain at `i` is the point `m` of any of these orbits
on that level. -/
theorem chainLevelPoints_eq_of_mem_orbit {c : Chains M (n + 1)} {z₀ zₙ : M} {x : ℕ → M}
    (hfst : c.1 ∈ (negGradientFlow g hf).orbit z₀)
    (hent₀ : (c.2.2 0).1 ∈ (negGradientFlow g hf).orbit z₀)
    (hent : ∀ j : Fin n, (c.2.2 j.succ).1 ∈ (negGradientFlow g hf).orbit (x j))
    (hexit : ∀ j : Fin n, (c.2.2 j.castSucc).2 ∈ (negGradientFlow g hf).orbit (x j))
    (hlast : (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).orbit zₙ)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).stableSet (D.c 1))
    (hx : ∀ j < n, x j ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) ∩
      (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)))
    (hzₙ : zₙ ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)))
    (hcc : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1))
    (hlv : ∀ j ≤ n, lv i ≠ f (D.c (j + 1))) {m : M}
    (hm : m ∈ (negGradientFlow g hf).orbit z₀ ∨ (∃ j < n, m ∈ (negGradientFlow g hf).orbit (x j)) ∨
      m ∈ (negGradientFlow g hf).orbit zₙ)
    (hfm : f m = lv i) :
    D.chainLevelPoints c lv a b i = m := by
  set φ := negGradientFlow g hf
  -- The broken trajectory through `D.c 1, …, D.c (n + 1)` along the orbits of the `x j`.
  have hxc : ∀ j : Fin n, x j ∈ φ.unstableSet (D.c (j.castSucc + 1)) ∩
      φ.stableSet (D.c (j.succ + 1)) := fun j ↦ by simpa using hx j j.isLt
  have hxne : ∀ j : Fin n, D.c (j.castSucc + 1) ≠ D.c (j.succ + 1) := fun j ↦ by
    simpa using hcc j j.isLt
  -- The three kinds of points: on the orbit of `z₀`, on the broken trajectory, on that of `zₙ`.
  let Q : M → Prop := fun p ↦ p ∈ φ.orbit z₀ ∨
    ((∃ l : Fin (n + 1), D.c (l + 1) = p) ∨ ∃ (j : Fin n) (t : ℝ), φ t (x j) = p) ∨
    p ∈ φ.orbit zₙ
  -- Every point of the chain's orbits on the level is of one of the three kinds.
  have hclass : ∀ p ∈ D.chainOrbits c, f p = lv i → Q p := by
    intro p hp hfp
    rcases D.mem_chainOrbits_iff.1 hp with ⟨t, rfl⟩ | ⟨j, ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl⟩
    · exact Or.inl (Flow.isInvariant_orbit _ _ t hfst)
    · induction j using Fin.cases with
      | zero => exact Or.inl (Flow.isInvariant_orbit _ _ t hent₀)
      | succ j =>
        obtain ⟨s, hs⟩ := (Flow.mem_orbit_iff _).1 (Flow.isInvariant_orbit _ _ t (hent j))
        exact Or.inr (Or.inl (Or.inr ⟨j, s, hs⟩))
    · induction j using Fin.lastCases with
      | last => exact Or.inr (Or.inr (Flow.isInvariant_orbit _ _ t hlast))
      | cast j =>
        obtain ⟨s, hs⟩ := (Flow.mem_orbit_iff _).1 (Flow.isInvariant_orbit _ _ t (hexit j))
        exact Or.inr (Or.inl (Or.inr ⟨j, s, hs⟩))
    · exact (hlv j (by omega) hfp.symm).elim
  have hQm : Q m := by
    rcases hm with hm | ⟨j, hj, hm⟩ | hm
    · exact Or.inl hm
    · obtain ⟨t, ht⟩ := (Flow.mem_orbit_iff _).1 hm
      exact Or.inr (Or.inl (Or.inr ⟨⟨j, hj⟩, t, ht⟩))
    · exact Or.inr (Or.inr hm)
  have hmc : m ∈ D.chainOrbits c := by
    rcases hm with hm | ⟨j, hj, hm⟩ | hm
    · obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 ((φ.orbit_eq_iff.2 hent₀) ▸ hm)
      exact D.negGradientFlow_entrance_mem_chainOrbits c _ t
    · obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 ((φ.orbit_eq_iff.2 (hexit ⟨j, hj⟩)) ▸ hm)
      exact D.negGradientFlow_exit_mem_chainOrbits c _ t
    · obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 ((φ.orbit_eq_iff.2 hlast) ▸ hm)
      exact D.negGradientFlow_exit_mem_chainOrbits c _ t
  refine D.chainLevelPoints_eq hmc hfm fun m' hm' hfm' ↦ ?_
  exact (Flow.eq_of_value_eq_of_chain_of_mem_stableSet_of_mem_unstableSet
    (x := fun l : Fin (n + 1) ↦ D.c (l + 1)) hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf) hxne hxc (by simpa using hz₀) (by simpa using hzₙ)
    hQm (hclass m' hm' hfm') (fun l e ↦ hlv l (by omega) (hfm ▸ e).symm)
    (hfm.trans hfm'.symm)).symm

/-- **A chain meets every level between its ends.** Under the hypotheses of
`BoxChainData.exists_brokenTrajectory_chainOrbits`, from `p` to `r`, every value `v` between
`f r` and `f p` that is not a critical value of `f` is the value of a point of
`BoxChainData.chainOrbits c`. -/
theorem exists_mem_chainOrbits_apply_eq {c : Chains M n}
    (hT : D.FollowsFlow c)
    (hcrit : ∀ j : Fin n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hpiece : ∀ j : Fin n, (∃ t, negGradientFlow g hf t (c.2.2 j).1 = (c.2.2 j).2) ∨
      (c.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
        (c.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    {p r : M} (hp : c.1 ∈ (negGradientFlow g hf).unstableSet p)
    (hr : chainEnd c.1 c.2.2 ∈ (negGradientFlow g hf).stableSet r) {v : ℝ}
    (hv : v ∈ Icc (f r) (f p)) (hvc : ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ v) :
    ∃ m ∈ D.chainOrbits c, f m = v := by
  obtain ⟨k, x, z, hx0, hxr, hxrest, -, hz, hzc, -⟩ :=
    D.exists_brokenTrajectory_chainOrbits hT hcrit hpiece hp hr
  obtain ⟨m, ⟨l, rfl⟩ | ⟨j, t, rfl⟩, hfm⟩ :=
    Flow.exists_value_eq_of_chain hf.continuous hz (by rwa [hx0, hxr])
  · exact absurd hfm (hvc _ ((forall_negGradientFlow_eq_self_iff g hf).1 (hxrest l)))
  · exact ⟨_, D.isInvariant_chainOrbits hcrit t (hzc j), hfm⟩

/-- **A chain meets every level between its ends at most once.** Under the hypotheses of
`BoxChainData.exists_brokenTrajectory_chainOrbits`, from `p` to `r`, two points of
`BoxChainData.chainOrbits c` on a level `v` that is not a critical value of `f` are equal. -/
theorem eq_of_mem_chainOrbits_of_apply_eq {c : Chains M n}
    (hT : D.FollowsFlow c)
    (hcrit : ∀ j : Fin n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hpiece : ∀ j : Fin n, (∃ t, negGradientFlow g hf t (c.2.2 j).1 = (c.2.2 j).2) ∨
      (c.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
        (c.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    {p r : M} (hp : c.1 ∈ (negGradientFlow g hf).unstableSet p)
    (hr : chainEnd c.1 c.2.2 ∈ (negGradientFlow g hf).stableSet r) {v : ℝ}
    (hvc : ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ v) {m m' : M} (hm : m ∈ D.chainOrbits c)
    (hm' : m' ∈ D.chainOrbits c) (hfm : f m = v) (hfm' : f m' = v) :
    m = m' := by
  obtain ⟨k, x, z, -, -, -, hxne, hz, -, hcov⟩ :=
    D.exists_brokenTrajectory_chainOrbits hT hcrit hpiece hp hr
  -- A point of the orbits on the level `v` is not a rest point, so it lies on a component.
  have hon : ∀ q ∈ D.chainOrbits c, f q = v → ∃ j t, negGradientFlow g hf t (z j) = q :=
    fun q hq hfq ↦ (hcov q hq).resolve_left fun hrest ↦
      hvc q ((forall_negGradientFlow_eq_self_iff g hf).1 hrest) hfq
  exact Flow.eq_of_value_eq_of_chain hf.continuous (fun _ ↦ strictAnti_negGradientFlow g hf)
    hxne hz (Or.inr (hon m hm hfm)) (Or.inr (hon m' hm' hfm')) (hfm.trans hfm'.symm)

/-- **Points of a chain on the levels record a broken trajectory.** Under the hypotheses of
`BoxChainData.exists_brokenTrajectory_chainOrbits`, from `p` to `r ≠ p`, let no level of `lv`
strictly between `f r` and `f p` be a critical value of `f`. Then every family of points of
`BoxChainData.chainOrbits c` on these levels lies in the space of broken trajectories from `p`
to `r`. -/
theorem mem_brokenTrajectorySpace_of_mem_chainOrbits {c : Chains M n}
    (hT : D.FollowsFlow c)
    (hcrit : ∀ j : Fin n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hpiece : ∀ j : Fin n, (∃ t, negGradientFlow g hf t (c.2.2 j).1 = (c.2.2 j).2) ∨
      (c.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
        (c.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    {p r : M} (hp : c.1 ∈ (negGradientFlow g hf).unstableSet p)
    (hr : chainEnd c.1 c.2.2 ∈ (negGradientFlow g hf).stableSet r) (hpr : p ≠ r)
    (hlv : ∀ i : lv ⁻¹' Ioo (f r) (f p), ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ lv i)
    {w : lv ⁻¹' Ioo (f r) (f p) → M} (hw : ∀ i, w i ∈ D.chainOrbits c ∧ f (w i) = lv i) :
    w ∈ (negGradientFlow g hf).brokenTrajectorySpace f lv p r := by
  obtain ⟨k, x, z, hx0, hxr, hxrest, hxne, hz, -, hcov⟩ :=
    D.exists_brokenTrajectory_chainOrbits hT hcrit hpiece hp hr
  refine Flow.mem_brokenTrajectorySpace.2
    ⟨hpr, Flow.mem_brokenTrajectoryRecords.2
      ⟨k, x, z, hx0, hxr, hxrest, hxne, hz, fun i ↦ ⟨(hw i).2, ?_⟩⟩⟩
  rcases hcov _ (hw i).1 with hrest | h
  · exact absurd (hw i).2 (hlv i _ ((forall_negGradientFlow_eq_self_iff g hf).1 hrest))
  · exact h

/-- **The points of a chain on the levels record a broken trajectory.** Under the hypotheses of
`BoxChainData.exists_brokenTrajectory_chainOrbits`, from `p` to `r ≠ p`, if no level of `lv`
strictly between `f r` and `f p` is a critical value of `f`, the points
`BoxChainData.chainLevelPoints c lv (f r) (f p)` of the chain on these levels lie in the space of
broken trajectories from `p` to `r`. -/
theorem chainLevelPoints_mem_brokenTrajectorySpace {c : Chains M n}
    (hT : D.FollowsFlow c)
    (hcrit : ∀ j : Fin n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hpiece : ∀ j : Fin n, (∃ t, negGradientFlow g hf t (c.2.2 j).1 = (c.2.2 j).2) ∨
      (c.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
        (c.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)))
    {p r : M} (hp : c.1 ∈ (negGradientFlow g hf).unstableSet p)
    (hr : chainEnd c.1 c.2.2 ∈ (negGradientFlow g hf).stableSet r) (hpr : p ≠ r)
    (hlv : ∀ i : lv ⁻¹' Ioo (f r) (f p), ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ lv i) :
    D.chainLevelPoints c lv (f r) (f p) ∈
      (negGradientFlow g hf).brokenTrajectorySpace f lv p r :=
  D.mem_brokenTrajectorySpace_of_mem_chainOrbits hT hcrit hpiece hp hr hpr hlv fun i ↦
    D.chainLevelPoints_spec (D.exists_mem_chainOrbits_apply_eq hT hcrit hpiece hp hr
      (Ioo_subset_Icc_self i.property) (hlv i))

/-- **The point on a level of a chain along a broken trajectory.** Let `c` be a chain through
`n + 1` boxes along any piece sets (`BoxChainData.pieceChains`), so that each entrance point is the
image under the flow of the previous exit point. Let its first point and its entrance point into
box `0` lie on the orbit of a point `z₀` that tends to `D.c 1` in forward time, its exit point
from box `j < n` on the orbit of `x j`, which runs from `D.c (j + 1)` to
`D.c (j + 2) ≠ D.c (j + 1)`, and its last exit point on the orbit of a point `zₙ` that comes from
`D.c (n + 1)` in backward time. Then on a level `lv i` that is none of the values
`f (D.c (j + 1))`, `j ≤ n`, the point of the chain at `i` is the point `m` of any of these orbits
on that level. -/
theorem chainLevelPoints_eq_of_mem_pieceChains
    {P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)} {I : Set ℝ}
    {c : Chains M (n + 1)} (hc : c ∈ D.pieceChains P I (n + 1)) {z₀ zₙ : M} {x : ℕ → M}
    (hfst : c.1 ∈ (negGradientFlow g hf).orbit z₀)
    (hent₀ : (c.2.2 0).1 ∈ (negGradientFlow g hf).orbit z₀)
    (hexit : ∀ j : Fin n, (c.2.2 j.castSucc).2 ∈ (negGradientFlow g hf).orbit (x j))
    (hlast : (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).orbit zₙ)
    (hz₀ : z₀ ∈ (negGradientFlow g hf).stableSet (D.c 1))
    (hx : ∀ j < n, x j ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) ∩
      (negGradientFlow g hf).stableSet (D.c (j + 1 + 1)))
    (hzₙ : zₙ ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)))
    (hcc : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1))
    (hlv : ∀ j ≤ n, lv i ≠ f (D.c (j + 1))) {m : M}
    (hm : m ∈ (negGradientFlow g hf).orbit z₀ ∨ (∃ j < n, m ∈ (negGradientFlow g hf).orbit (x j)) ∨
      m ∈ (negGradientFlow g hf).orbit zₙ)
    (hfm : f m = lv i) :
    D.chainLevelPoints c lv a b i = m := by
  refine D.chainLevelPoints_eq_of_mem_orbit hfst hent₀ (fun j ↦ ?_) hexit hlast hz₀ hx hzₙ hcc
    hlv hm hfm
  -- The entrance point into box `j + 1` is the image under the flow of the exit point of box `j`.
  rw [(D.followsFlow_of_mem_pieceChains hc).entrance_succ j]
  exact Flow.isInvariant_orbit _ _ _ (hexit j)

/-- **A chain with its broken ends at the critical points.** For a chain `c` through `n + 1`
boxes, the chain with the same box parameters whose first point and entrance point into box `0`
are `D.c 1` if `bs`, and whose exit point from the last box is `D.c (n + 1)` if `be`; its other
points are those of `c`. -/
def replaceEnds (bs be : Bool) (c : Chains M (n + 1)) : Chains M (n + 1) :=
  (cond bs (D.c 1) c.1, c.2.1, fun i ↦
    (if bs = true ∧ i = 0 then D.c 1 else (c.2.2 i).1,
      if be = true ∧ i = Fin.last n then D.c (n + 1) else (c.2.2 i).2))

@[simp]
theorem fst_replaceEnds (bs be : Bool) (c : Chains M (n + 1)) :
    (D.replaceEnds bs be c).1 = cond bs (D.c 1) c.1 :=
  (rfl)

@[simp]
theorem params_replaceEnds (bs be : Bool) (c : Chains M (n + 1)) :
    (D.replaceEnds bs be c).2.1 = c.2.1 :=
  (rfl)

@[simp]
theorem entrance_replaceEnds (bs be : Bool) (c : Chains M (n + 1)) (i : Fin (n + 1)) :
    ((D.replaceEnds bs be c).2.2 i).1 = if bs = true ∧ i = 0 then D.c 1 else (c.2.2 i).1 :=
  (rfl)

@[simp]
theorem exit_replaceEnds (bs be : Bool) (c : Chains M (n + 1)) (i : Fin (n + 1)) :
    ((D.replaceEnds bs be c).2.2 i).2 =
      if be = true ∧ i = Fin.last n then D.c (n + 1) else (c.2.2 i).2 :=
  (rfl)

/-- **A chain with replaced ends follows the flow** if `c` does and `D.c 1` is a critical point
of `f`: each entrance point of `D.replaceEnds bs be c` is the image under the flow, for the time
`D.T j`, of the last point of the chain through the boxes before it. -/
theorem followsFlow_replaceEnds {c : Chains M (n + 1)} (hc : D.FollowsFlow c)
    (hcrit : D.c 1 ∈ criticalPoints 𝓘(ℝ, E) f) (bs be : Bool) :
    D.FollowsFlow (D.replaceEnds bs be c) := by
  refine D.followsFlow_succ_iff.2 ⟨?_, fun j ↦ ?_⟩
  · cases bs with
    | false => simpa using hc.entrance_zero
    | true => simpa using (negGradientFlow_eq_self g hf hcrit _).symm
  · simpa [Fin.succ_ne_zero, (Fin.castSucc_lt_last j).ne] using hc.entrance_succ j

/-- A chain with replaced ends starts in the unstable set of `D.c 1` if `bs`, and in that of `xs`
otherwise if `c` does. -/
theorem fst_replaceEnds_mem_unstableSet (hcrit : D.c 1 ∈ criticalPoints 𝓘(ℝ, E) f)
    {bs : Bool} (be : Bool) {c : Chains M (n + 1)} {xs : M}
    (hxs : bs = false → c.1 ∈ (negGradientFlow g hf).unstableSet xs) :
    (D.replaceEnds bs be c).1 ∈ (negGradientFlow g hf).unstableSet (cond bs (D.c 1) xs) := by
  cases bs with
  | false => simpa using hxs rfl
  | true => simpa using Flow.self_mem_unstableSet_iff.2 (negGradientFlow_eq_self g hf hcrit)

/-- A chain with replaced ends ends in the stable set of `D.c (n + 1)` if `be`, and in that of
`ye` otherwise if the last exit point of `c` lies there. -/
theorem chainEnd_replaceEnds_mem_stableSet (hcrit : D.c (n + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    (bs : Bool) {be : Bool} {c : Chains M (n + 1)} {ye : M}
    (hye : be = false → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye) :
    chainEnd (D.replaceEnds bs be c).1 (D.replaceEnds bs be c).2.2 ∈
      (negGradientFlow g hf).stableSet (cond be (D.c (n + 1)) ye) := by
  rw [chainEnd_succ]
  cases be with
  | false => simpa using hye rfl
  | true => simpa using Flow.self_mem_stableSet_iff.2 (negGradientFlow_eq_self g hf hcrit)

/-- **The orbits of a chain with replaced ends are among those of the chain**, if `D.c 1` and
`D.c (n + 1)` are critical points of `f`. -/
theorem chainOrbits_replaceEnds_subset (hcrit₁ : D.c 1 ∈ criticalPoints 𝓘(ℝ, E) f)
    (hcritₙ : D.c (n + 1) ∈ criticalPoints 𝓘(ℝ, E) f) (bs be : Bool) (c : Chains M (n + 1)) :
    D.chainOrbits (D.replaceEnds bs be c) ⊆ D.chainOrbits c := by
  have h₁ : D.c 1 ∈ D.chainOrbits c := by simpa using D.c_mem_chainOrbits c 0
  have hₙ : D.c (n + 1) ∈ D.chainOrbits c := by simpa using D.c_mem_chainOrbits c (Fin.last n)
  intro m hm
  rcases D.mem_chainOrbits_iff.1 hm with ⟨t, rfl⟩ | ⟨j, ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl⟩
  · cases bs with
    | false => simpa using D.negGradientFlow_fst_mem_chainOrbits c t
    | true => simpa [negGradientFlow_eq_self g hf hcrit₁] using h₁
  · by_cases h : bs = true ∧ j = 0
    · simpa [h, negGradientFlow_eq_self g hf hcrit₁] using h₁
    · simpa [h] using D.negGradientFlow_entrance_mem_chainOrbits c j t
  · by_cases h : be = true ∧ j = Fin.last n
    · simpa [h, negGradientFlow_eq_self g hf hcritₙ] using hₙ
    · simpa [h] using D.negGradientFlow_exit_mem_chainOrbits c j t
  · exact D.c_mem_chainOrbits c j

/-- **The orbits of a chain between the levels of its broken ends.** Let the first point and the
first entrance point of `c` lie in the stable set of `D.c 1` if `bs`, and its last exit point in
the unstable set of `D.c (n + 1)` if `be`. Then a point of `BoxChainData.chainOrbits c` below
`f (D.c 1)` if `bs` and above `f (D.c (n + 1))` if `be` lies in the orbits of
`D.replaceEnds bs be c`. -/
theorem mem_chainOrbits_replaceEnds {bs be : Bool} {c : Chains M (n + 1)}
    (hfst : bs = true → c.1 ∈ (negGradientFlow g hf).stableSet (D.c 1))
    (hent : bs = true → (c.2.2 0).1 ∈ (negGradientFlow g hf).stableSet (D.c 1))
    (hexit : be = true → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)))
    {m : M} (hm : m ∈ D.chainOrbits c) (hm₁ : bs = true → f m < f (D.c 1))
    (hmₙ : be = true → f (D.c (n + 1)) < f m) :
    m ∈ D.chainOrbits (D.replaceEnds bs be c) := by
  -- `f` is at least `f (D.c 1)` on the stable set of `D.c 1`, and at most `f (D.c (n + 1))` on
  -- the unstable set of `D.c (n + 1)`.
  have hs : ∀ x ∈ (negGradientFlow g hf).stableSet (D.c 1), ∀ t,
      negGradientFlow g hf t x = m → bs = false := fun x hx t ht ↦ by
    by_contra hb
    have := Flow.le_of_mem_stableSet_of_antitone (ht ▸ Flow.isInvariant_stableSet _ _ t hx)
      hf.continuous.continuousAt (antitone_negGradientFlow g hf m)
    exact (hm₁ (by simpa using hb)).not_ge this
  have hu : ∀ x ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)), ∀ t,
      negGradientFlow g hf t x = m → be = false := fun x hx t ht ↦ by
    by_contra hb
    have := Flow.le_of_mem_unstableSet_of_antitone (ht ▸ Flow.isInvariant_unstableSet _ _ t hx)
      hf.continuous.continuousAt (antitone_negGradientFlow g hf m)
    exact (hmₙ (by simpa using hb)).not_ge this
  rcases D.mem_chainOrbits_iff.1 hm with ⟨t, ht⟩ | ⟨j, ⟨t, ht⟩ | ⟨t, ht⟩ | h⟩
  · cases bs with
    | false => simpa [ht] using D.negGradientFlow_fst_mem_chainOrbits (D.replaceEnds false be c) t
    | true => exact absurd (hs _ (hfst rfl) t ht) (by simp)
  · by_cases h : bs = true ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h
      exact absurd (hs _ (hent rfl) t ht) (by simp)
    · simpa [h, ht] using D.negGradientFlow_entrance_mem_chainOrbits (D.replaceEnds bs be c) j t
  · by_cases h : be = true ∧ j = Fin.last n
    · obtain ⟨rfl, rfl⟩ := h
      exact absurd (hu _ (hexit rfl) t ht) (by simp)
    · simpa [h, ht] using D.negGradientFlow_exit_mem_chainOrbits (D.replaceEnds bs be c) j t
  · exact h ▸ D.c_mem_chainOrbits _ j

/-- **The orbits of a chain of `BoxChainData.pieceChains` between its ends.** Let `c` be a chain
of `BoxChainData.pieceChains` that enters box `0` in the stable set of `D.c 1` if `bs`, and leaves
its last box in the unstable set of `D.c (n + 1)` if `be`. Put `xs' = D.c 1` if `bs` and
`xs' = xs` otherwise, and `ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise. Then a point of
`BoxChainData.chainOrbits c` whose value lies strictly between `f ye'` and `f xs'` lies in the
orbits of `D.replaceEnds bs be c`. A chain that runs along a broken trajectory
(`BoxChainData.RunsAlongBroken`) satisfies both hypotheses, by
`BoxChainData.RunsAlongBroken.entrance_zero_mem_stableSet` and
`BoxChainData.RunsAlongBroken.exit_last_mem_unstableSet`. -/
theorem mem_chainOrbits_replaceEnds_of_mem_pieceChains
    {P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)} {I : Set ℝ}
    {c : Chains M (n + 1)} (hc : c ∈ D.pieceChains P I (n + 1)) {bs be : Bool}
    (hent : bs = true → (c.2.2 0).1 ∈ (negGradientFlow g hf).stableSet (D.c 1))
    (hexit : be = true → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)))
    {xs ye m : M} (hm : m ∈ D.chainOrbits c)
    (hfm : f m ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) :
    m ∈ D.chainOrbits (D.replaceEnds bs be c) := by
  refine D.mem_chainOrbits_replaceEnds (fun h ↦ ((D.followsFlow_of_mem_pieceChains hc)
      |>.entrance_zero_mem_iff (Flow.isInvariant_stableSet _ _)).1 (hent h)) hent hexit hm
    (fun h ↦ ?_) (fun h ↦ ?_)
  · simpa [h] using hfm.2
  · simpa [h] using hfm.1

/-- **The broken pieces of a chain with replaced ends.** Let the boxes of `c` at its ends sit at
critical points, and let each piece of `c` of box parameter `0` enter in the stable set and leave
in the unstable set of the critical point of its box. Then each piece of box parameter `0` of
`D.replaceEnds bs be c` does the same. -/
theorem fst_mem_stableSet_and_snd_mem_unstableSet_replaceEnds
    (hcrit₁ : D.c 1 ∈ criticalPoints 𝓘(ℝ, E) f)
    (hcritₙ : D.c (n + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {c : Chains M (n + 1)}
    (hzero : ∀ i : Fin (n + 1), c.2.1 i = 0 →
      (c.2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        (c.2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)))
    (bs be : Bool) {i : Fin (n + 1)} (hi : c.2.1 i = 0) :
    ((D.replaceEnds bs be c).2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
      ((D.replaceEnds bs be c).2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)) := by
  obtain ⟨hs, hu⟩ := hzero i hi
  refine ⟨?_, ?_⟩
  · rw [entrance_replaceEnds]
    split_ifs with h
    · obtain ⟨-, rfl⟩ := h
      simpa using Flow.self_mem_stableSet_iff.2 (negGradientFlow_eq_self g hf hcrit₁)
    · exact hs
  · rw [exit_replaceEnds]
    split_ifs with h
    · obtain ⟨-, rfl⟩ := h
      simpa using Flow.self_mem_unstableSet_iff.2 (negGradientFlow_eq_self g hf hcritₙ)
    · exact hu

section ReadsFlow

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

/-- **The unbroken pieces of a chain with replaced ends.** Let each piece of `c` of nonzero box
parameter be a piece of its box (`BoxChainData.segmentPieces`) of some box time `t ≥ 0`, and let
the box parameter of the first box be `0` if `bs`, and that of the last box if `be`. If the
maps `Φ j` read the flow in their boxes, each piece of nonzero box parameter of
`D.replaceEnds bs be c` stays on one orbit. -/
theorem exists_negGradientFlow_fst_eq_snd_replaceEnds (hΦ : D.ReadsFlow) {c : Chains M (n + 1)}
    (hseg : ∀ i : Fin (n + 1), c.2.1 i ≠ 0 → ∃ (γ' : (D.B i).unstable → (D.B i).stable)
      (X : Set ((D.B i).stable × (D.B i).unstable)) (t : ℝ), 0 ≤ t ∧
        c.2.2 i ∈ D.segmentPieces i γ' X t)
    {bs be : Bool} (hbs : bs = true → c.2.1 0 = 0) (hbe : be = true → c.2.1 (Fin.last n) = 0)
    {i : Fin (n + 1)} (hi : c.2.1 i ≠ 0) :
    ∃ t, negGradientFlow g hf t ((D.replaceEnds bs be c).2.2 i).1 =
      ((D.replaceEnds bs be c).2.2 i).2 := by
  have h0 : ¬(bs = true ∧ i = 0) := fun ⟨h, hi'⟩ ↦ hi (hi' ▸ hbs h)
  have hl : ¬(be = true ∧ i = Fin.last n) := fun ⟨h, hi'⟩ ↦ hi (hi' ▸ hbe h)
  obtain ⟨γ', X, t, ht, hq⟩ := hseg i hi
  refine ⟨t, ?_⟩
  simp only [entrance_replaceEnds, exit_replaceEnds, h0, hl, ite_false]
  exact (D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ ht hq).symm

/-- **A chain that runs along a broken trajectory between its ends.** The chain `c` through
`n + 1` boxes, with the flags `bs`, `be` and the points `xs`, `ye`, satisfies:
* at each box `i` of nonzero parameter, the piece of `c` is a piece of the box
  (`BoxChainData.segmentPieces`) of some box time `t ≥ 0`;
* at each box `i` of parameter `0`, the piece enters in the stable set and leaves in the unstable
  set of the critical point `D.c (i + 1)` of the box;
* the parameter of the first box is `0` if `bs`, and that of the last box is `0` if `be`;
* `c` starts in the unstable set of `xs` if `bs` is false, and leaves the last box in the stable
  set of `ye` if `be` is false.

Its ends are `xs' = D.c 1` if `bs` and `xs' = xs` otherwise, and `ye' = D.c (n + 1)` if `be` and
`ye' = ye` otherwise. Under the further hypotheses of
`BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_mem_pieceChains` (among them, that
the chain is one of `BoxChainData.pieceChains`, that its boxes sit at critical points and that
`xs' ≠ ye'`), its points on the levels between `f ye'` and `f xs'` lie in the space of broken
trajectories from `xs'` to `ye'`. -/
structure RunsAlongBroken (c : Chains M (n + 1)) (bs be : Bool) (xs ye : M) : Prop where
  exists_mem_segmentPieces : ∀ i : Fin (n + 1), c.2.1 i ≠ 0 →
    ∃ (γ' : (D.B i).unstable → (D.B i).stable) (X : Set ((D.B i).stable × (D.B i).unstable))
      (t : ℝ), 0 ≤ t ∧ c.2.2 i ∈ D.segmentPieces i γ' X t
  mem_stableSet_unstableSet : ∀ i : Fin (n + 1), c.2.1 i = 0 →
    (c.2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
      (c.2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1))
  param_zero_eq_zero : bs = true → c.2.1 0 = 0
  param_last_eq_zero : be = true → c.2.1 (Fin.last n) = 0
  fst_mem_unstableSet : bs = false → c.1 ∈ (negGradientFlow g hf).unstableSet xs
  exit_last_mem_stableSet :
    be = false → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye

variable {D}

/-- A chain that runs along a broken trajectory (`BoxChainData.RunsAlongBroken`) and is broken at
its first box enters box `0` in the stable set of `D.c 1`. -/
theorem RunsAlongBroken.entrance_zero_mem_stableSet {c : Chains M (n + 1)} {bs be : Bool}
    {xs ye : M} (h : D.RunsAlongBroken c bs be xs ye) (hb : bs = true) :
    (c.2.2 0).1 ∈ (negGradientFlow g hf).stableSet (D.c 1) := by
  simpa using (h.mem_stableSet_unstableSet 0 (h.param_zero_eq_zero hb)).1

/-- A chain that runs along a broken trajectory (`BoxChainData.RunsAlongBroken`) and is broken at
its last box leaves it in the unstable set of `D.c (n + 1)`. -/
theorem RunsAlongBroken.exit_last_mem_unstableSet {c : Chains M (n + 1)} {bs be : Bool}
    {xs ye : M} (h : D.RunsAlongBroken c bs be xs ye) (hb : be = true) :
    (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)) := by
  simpa using (h.mem_stableSet_unstableSet (Fin.last n) (h.param_last_eq_zero hb)).2

variable (D)

/-- **The pieces of a chain with replaced ends.** Let the boxes of `c` at its ends sit at critical
points, let each piece of `c` of nonzero box parameter be a piece of its box
(`BoxChainData.segmentPieces`) of some box time `t ≥ 0`, and each piece of box parameter `0`
enter in the stable set and leave in the unstable set of the critical point of its box. Let the
box parameter of the first box be `0` if `bs`, and that of the last box if `be`. If the maps `Φ j`
read the flow in their boxes, each piece of `D.replaceEnds bs be c` stays on one orbit or breaks
at the critical point of its box. -/
theorem exists_negGradientFlow_eq_or_mem_replaceEnds (hΦ : D.ReadsFlow)
    (hcrit₁ : D.c 1 ∈ criticalPoints 𝓘(ℝ, E) f)
    (hcritₙ : D.c (n + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {c : Chains M (n + 1)}
    (hseg : ∀ i : Fin (n + 1), c.2.1 i ≠ 0 → ∃ (γ' : (D.B i).unstable → (D.B i).stable)
      (X : Set ((D.B i).stable × (D.B i).unstable)) (t : ℝ), 0 ≤ t ∧
        c.2.2 i ∈ D.segmentPieces i γ' X t)
    (hzero : ∀ i : Fin (n + 1), c.2.1 i = 0 →
      (c.2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        (c.2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)))
    {bs be : Bool} (hbs : bs = true → c.2.1 0 = 0) (hbe : be = true → c.2.1 (Fin.last n) = 0)
    (i : Fin (n + 1)) :
    (∃ t, negGradientFlow g hf t ((D.replaceEnds bs be c).2.2 i).1 =
        ((D.replaceEnds bs be c).2.2 i).2) ∨
      ((D.replaceEnds bs be c).2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
        ((D.replaceEnds bs be c).2.2 i).2 ∈
          (negGradientFlow g hf).unstableSet (D.c (i + 1)) :=
  (em (c.2.1 i = 0)).symm.imp (D.exists_negGradientFlow_fst_eq_snd_replaceEnds hΦ hseg hbs hbe)
    (D.fst_mem_stableSet_and_snd_mem_unstableSet_replaceEnds hcrit₁ hcritₙ hzero bs be)

variable {D} in
/-- **A chain with replaced ends runs from `xs'` to `ye'`.** Let `c` be a chain through `n + 1`
boxes that follows the flow, whose first and last boxes sit at the critical points `D.c 1` and
`D.c (n + 1)`, and which runs along a broken trajectory between its ends
(`BoxChainData.RunsAlongBroken`): `xs' = D.c 1` if `bs` and `xs' = xs` otherwise, and
`ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise. If the maps `Φ j` read the flow in their
boxes, then `D.replaceEnds bs be c` follows the flow, each of its pieces stays on one orbit or
breaks at the critical point of its box, it starts in the unstable set of `xs'`, and it ends in
the stable set of `ye'`. When every box sits at a critical point, these are the remaining
hypotheses of `BoxChainData.exists_brokenTrajectory_chainOrbits` for `D.replaceEnds bs be c`,
from `xs'` to `ye'`. -/
theorem RunsAlongBroken.replaceEnds_spec {c : Chains M (n + 1)} {bs be : Bool} {xs ye : M}
    (hrun : D.RunsAlongBroken c bs be xs ye) (hΦ : D.ReadsFlow) (hT : D.FollowsFlow c)
    (hcrit₁ : D.c 1 ∈ criticalPoints 𝓘(ℝ, E) f)
    (hcritₙ : D.c (n + 1) ∈ criticalPoints 𝓘(ℝ, E) f) :
    D.FollowsFlow (D.replaceEnds bs be c) ∧
      (∀ i : Fin (n + 1), (∃ t, negGradientFlow g hf t ((D.replaceEnds bs be c).2.2 i).1 =
          ((D.replaceEnds bs be c).2.2 i).2) ∨
        ((D.replaceEnds bs be c).2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
          ((D.replaceEnds bs be c).2.2 i).2 ∈
            (negGradientFlow g hf).unstableSet (D.c (i + 1))) ∧
      (D.replaceEnds bs be c).1 ∈ (negGradientFlow g hf).unstableSet (cond bs (D.c 1) xs) ∧
      chainEnd (D.replaceEnds bs be c).1 (D.replaceEnds bs be c).2.2 ∈
        (negGradientFlow g hf).stableSet (cond be (D.c (n + 1)) ye) :=
  ⟨D.followsFlow_replaceEnds hT hcrit₁ bs be,
    D.exists_negGradientFlow_eq_or_mem_replaceEnds hΦ hcrit₁ hcritₙ hrun.exists_mem_segmentPieces
      hrun.mem_stableSet_unstableSet hrun.param_zero_eq_zero hrun.param_last_eq_zero,
    D.fst_replaceEnds_mem_unstableSet hcrit₁ be hrun.fst_mem_unstableSet,
    D.chainEnd_replaceEnds_mem_stableSet hcritₙ bs hrun.exit_last_mem_stableSet⟩

/-- **The orbits of a chain meet every regular level between its ends.** Let `c` be a chain
through `n + 1` boxes along any piece sets (`BoxChainData.pieceChains`), whose boxes sit at
critical points `D.c (j + 1)`, and which runs along a broken trajectory between its ends
(`BoxChainData.RunsAlongBroken`): `xs' = D.c 1` if `bs` and `xs' = xs` otherwise, and
`ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise. Then every level `v` in `[f ye', f xs']`
that is not a critical value of `f` contains a point of `BoxChainData.chainOrbits c`. Unlike
`BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_mem_pieceChains`, this needs no
`xs' ≠ ye'`. -/
theorem exists_mem_chainOrbits_apply_eq_of_mem_pieceChains (hΦ : D.ReadsFlow)
    {P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)} {I : Set ℝ}
    {c : Chains M (n + 1)} (hc : c ∈ D.pieceChains P I (n + 1))
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    {bs be : Bool} {xs ye : M} (hrun : D.RunsAlongBroken c bs be xs ye) {v : ℝ}
    (hv : v ∈ Icc (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)))
    (hvc : ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ v) :
    ∃ m ∈ D.chainOrbits c, f m = v := by
  -- The chain with its broken ends replaced runs from `xs'` to `ye'`, and its orbits lie in
  -- those of `c`.
  have hcrit₁ : D.c 1 ∈ criticalPoints 𝓘(ℝ, E) f := by simpa using hcrit 0
  have hcritₙ : D.c (n + 1) ∈ criticalPoints 𝓘(ℝ, E) f := by simpa using hcrit (Fin.last n)
  obtain ⟨hĉT, hĉpiece, hĉp, hĉr⟩ :=
    hrun.replaceEnds_spec hΦ (D.followsFlow_of_mem_pieceChains hc) hcrit₁ hcritₙ
  obtain ⟨m, hm, hfm⟩ :=
    D.exists_mem_chainOrbits_apply_eq hĉT (fun j ↦ hcrit j) hĉpiece hĉp hĉr hv hvc
  exact ⟨m, D.chainOrbits_replaceEnds_subset hcrit₁ hcritₙ bs be c hm, hfm⟩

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
  obtain ⟨hmem, hfw⟩ := D.chainLevelPoints_spec (a := f (cond be (D.c (n + 1)) ye))
    (b := f (cond bs (D.c 1) xs)) (i := i)
    (D.exists_mem_chainOrbits_apply_eq_of_mem_pieceChains hΦ hc hcrit hrun
      (Ioo_subset_Icc_self i.property) hi)
  exact ⟨D.mem_chainOrbits_replaceEnds_of_mem_pieceChains hc
    hrun.entrance_zero_mem_stableSet hrun.exit_last_mem_unstableSet hmem
    (by rw [hfw]; exact i.property), hfw⟩

/-- **The points of a chain on the levels between its ends record a broken trajectory.** Let `c`
be a chain through `n + 1` boxes along any piece sets (`BoxChainData.pieceChains`), whose boxes sit
at critical points `D.c (j + 1)`, and which runs along a broken trajectory between its ends
(`BoxChainData.RunsAlongBroken`): `xs' = D.c 1` if `bs` and `xs' = xs` otherwise, and
`ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise. If `xs' ≠ ye'`, and if no level of `lv`
strictly between `f ye'` and `f xs'` is a critical value of `f`, then the points of `c` on these
levels lie in the space of broken trajectories from `xs'` to `ye'`. The maps `Φ j` must read the
flow in their boxes (`BoxChainData.ReadsFlow`), so that a piece of nonzero parameter runs along
one orbit. -/
theorem chainLevelPoints_mem_brokenTrajectorySpace_of_mem_pieceChains (hΦ : D.ReadsFlow)
    {P : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → Set (M × M)} {I : Set ℝ}
    {c : Chains M (n + 1)} (hc : c ∈ D.pieceChains P I (n + 1))
    (hcrit : ∀ j : Fin (n + 1), D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f)
    {bs be : Bool} {xs ye : M} (hrun : D.RunsAlongBroken c bs be xs ye)
    (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye)
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ m ∈ criticalPoints 𝓘(ℝ, E) f, f m ≠ lv i) :
    D.chainLevelPoints c lv (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ∈
      (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye) := by
  obtain ⟨hĉT, hĉpiece, hĉp, hĉr⟩ := hrun.replaceEnds_spec hΦ (D.followsFlow_of_mem_pieceChains hc)
    (by simpa using hcrit 0) (by simpa using hcrit (Fin.last n))
  refine D.mem_brokenTrajectorySpace_of_mem_chainOrbits hĉT (fun j ↦ hcrit j) hĉpiece hĉp hĉr hne
    hlv fun i ↦ D.chainLevelPoints_mem_chainOrbits_replaceEnds hΦ hc hcrit hrun (hlv i)

end ReadsFlow

section GluingTower

open Filter Metric Topology

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ}

/-- **At the broken chain, the points on the levels are those of the broken trajectory.** Let `P`
be the chart through `n + 1` boxes of the induction along the points `x j`
(`BoxChainData.IsGluingTower`), and `P (0, s, v₀)` a chain broken along the trajectory, as
`BoxChainData.exists_isParamChart_of_brokenChain` gives it for a stable vector `y₀` of box `0`:
its first point on the orbit of `(D.B 0).read (y₀, 0)`, which it enters box `0` at, its exit
point from box `j < n` the exit point `w j` of the induction, and its last exit point
`(D.B n).read (0, v₀)`. Let `(D.B 0).read (y₀, 0)` tend to `D.c 1` in forward time, `x j` run from
`D.c (j + 1)` to `D.c (j + 2) ≠ D.c (j + 1)` for `j < n`, and `(D.B n).read (0, v₀)` come from
`D.c (n + 1)` in backward time. Then on a level `lv i` that is none of the values `f (D.c (j + 1))`,
`j ≤ n`, the point of `P (0, s, v₀)` at `i` is the point `p` on that level of the orbit of
`(D.B 0).read (y₀, 0)`, of one of the orbits of the points `x j`, `j < n`, or of the orbit of
`(D.B n).read (0, v₀)`.

The chain `P (0, s, v₀)` is the value at `(0, s, v₀)` of the homeomorphism of
`BoxChainData.exists_homeomorph_brokenEndChains` (by `Fin.padEnds_zero`). -/
theorem IsGluingTower.chainLevelPoints_eq_of_mem_orbit
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀) {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} (hs : s ∈ S) (hv₀r : v₀ ∈ closedBall 0 (r n)) {t : ℝ}
    (hfst : (P (0, s, v₀)).1 = negGradientFlow g hf t ((D.B 0).read (y₀, 0)))
    (hent₀ : ((P (0, s, v₀)).2.2 0).1 = (D.B 0).read (y₀, 0))
    (hexit : ∀ j : Fin n, ((P (0, s, v₀)).2.2 j.castSucc).2 = w j)
    (hlast : ((P (0, s, v₀)).2.2 (Fin.last n)).2 = (D.B n).read (0, v₀))
    (hy₀ : (D.B 0).read (y₀, 0) ∈ (negGradientFlow g hf).stableSet (D.c 1))
    (hx : ∀ j < n, x j ∈ Flow.unstableSet (negGradientFlow g hf) (D.c (j + 1)))
    (hx' : ∀ j < n, Tendsto (fun t ↦ negGradientFlow g hf t (x j)) atTop (𝓝 (D.c (j + 1 + 1))))
    (hcc : ∀ j < n, D.c (j + 1) ≠ D.c (j + 1 + 1))
    (hv₀ : (D.B n).read (0, v₀) ∈ (negGradientFlow g hf).unstableSet (D.c (n + 1)))
    (hlv : ∀ j ≤ n, lv i ≠ f (D.c (j + 1))) {p : M}
    (hp : p ∈ (negGradientFlow g hf).orbit ((D.B 0).read (y₀, 0)) ∨
      (∃ j < n, p ∈ (negGradientFlow g hf).orbit (x j)) ∨
      p ∈ (negGradientFlow g hf).orbit ((D.B n).read (0, v₀)))
    (hfp : f p = lv i) :
    D.chainLevelPoints (P (0, s, v₀)) lv a b i = p := by
  have hq : ((0 : Fin (n + 1) → ℝ), s, v₀) ∈
      (univ.pi fun _ ↦ Icc 0 a₀) ×ˢ (S ×ˢ closedBall 0 (r n)) :=
    ⟨fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩, hs, hv₀r⟩
  have hc := ht.isGluingChart.isParamChart.mem_paramChains _ hq
  -- The data with the fields of the tower has the critical points `D.c` of `D`, so its points of
  -- the chain on the levels are those of `D`.
  exact BoxChainData.chainLevelPoints_eq_of_mem_pieceChains
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf) hc
    (z₀ := (D.B 0).read (y₀, 0)) (zₙ := (D.B n).read (0, v₀)) (x := x)
    ((Flow.mem_orbit_iff _).2 ⟨t, hfst.symm⟩) (hent₀ ▸ Flow.mem_orbit_self _ _)
    (fun j ↦ by
      obtain ⟨t, ht'⟩ := ht.exists_eq_negGradientFlow j.isLt
      rw [hexit j, ht']
      exact Flow.isInvariant_orbit _ _ t (Flow.mem_orbit_self _ _))
    (hlast ▸ Flow.mem_orbit_self _ _) hy₀ (fun j hj ↦ ⟨hx j hj, Flow.mem_stableSet.2 (hx' j hj)⟩)
    hv₀ hcc hlv hp hfp

omit [TopologicalSpace Y] in
variable {D} in
/-- **The pieces of positive parameter of a chain of the ends.** Let `e` be a map to the chains
of the ends `D.brokenEndChains G bs be a K` that is a chart with zeros put at the ends of its box
parameters (`BoxChainData.IsPadEndsChart`). If the parameter of box `i` of the chain `e q` is not
`0`, then its piece `i` is a piece of box `i` (`BoxChainData.segmentPieces`) of box time
`-Real.log` of that parameter. -/
theorem IsPadEndsChart.exists_mem_segmentPieces_of_ne_zero {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable}
    {Q : Set ((Fin k → ℝ) × Y × (D.B n).unstable)} {e : Q → D.brokenEndChains G bs be a K}
    (he : D.IsPadEndsChart Γ P hk e) (q : Q) (i : Fin (n + 1))
    (hi : (e q : Chains M (n + 1)).2.1 i ≠ 0) :
    ∃ (γ' : (D.B i).unstable → (D.B i).stable) (X : Set ((D.B i).stable × (D.B i).unstable)),
      (e q : Chains M (n + 1)).2.2 i ∈
        D.segmentPieces i γ' X (-Real.log ((e q : Chains M (n + 1)).2.1 i)) := by
  obtain ⟨-, hpar, hseg, -⟩ := isPadEndsChart_def.1 he q
  have hpos : 0 < (e q : Chains M (n + 1)).2.1 i :=
    lt_of_le_of_ne (((mem_brokenEndChains_iff _).1 (e q).property).2.1 i (mem_univ i)).1 hi.symm
  rw [hpar] at hpos ⊢
  exact ⟨_, univ, hseg i hpos⟩

omit [TopologicalSpace Y] in
variable {D} in
/-- **The chains of the ends run along broken trajectories.** Let `e` be a map to the chains of
the ends `D.brokenEndChains G bs be a K`, with `a ≤ 1`, that is a chart with zeros put at the ends
of its box parameters (`BoxChainData.IsPadEndsChart`), and let these chains start in the unstable
set of `xs` when `bs` is false and leave the last box in the stable set of `ye` when `be` is
false. Then each chain `e q` runs along a broken trajectory between its ends
(`BoxChainData.RunsAlongBroken`). -/
theorem IsPadEndsChart.runsAlongBroken {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} (ha : a ≤ 1) {K : Set (D.B n).unstable}
    {xs ye : M}
    (hends : ∀ c ∈ D.brokenEndChains G bs be a K,
      (bs = false → c.1 ∈ (negGradientFlow g hf).unstableSet xs) ∧
      (be = false → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye))
    {Q : Set ((Fin k → ℝ) × Y × (D.B n).unstable)} {e : Q → D.brokenEndChains G bs be a K}
    (he : D.IsPadEndsChart Γ P hk e) (q : Q) :
    D.RunsAlongBroken (e q : Chains M (n + 1)) bs be xs ye := by
  obtain ⟨-, hpar, -, hzero⟩ := isPadEndsChart_def.1 he q
  obtain ⟨-, hτ, hbs, hbe, -⟩ := (mem_brokenEndChains_iff _).1 (e q).property
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ (hzero i).1 (hpar ▸ hi), hbs, hbe,
    (hends _ (e q).property).1, (hends _ (e q).property).2⟩
  obtain ⟨γ', X, hseg⟩ := he.exists_mem_segmentPieces_of_ne_zero q i hi
  exact ⟨γ', X, _, neg_nonneg.2 (Real.log_nonpos (hτ i (mem_univ i)).1
    ((hτ i (mem_univ i)).2.trans ha)), hseg⟩

variable {D} in
/-- **The chains of the ends are chains of the chart.** Let `P` be the chart through `n + 1`
boxes of the induction (`BoxChainData.IsGluingTower`), for the data `D'` of `D` with the fields
`ρ₀`, `r` and `T`, and let `e` be a map from `[0, a] ^ k × (S × K)`, with `a` at most the size
`a₀` of the cube and `K` in the closed ball of radius `r n`, to the chains of the ends
`D'.brokenEndChains G bs be a K` that is a chart `P` with zeros put at the ends of its box
parameters (`BoxChainData.IsPadEndsChart`). Then each chain `e q` lies in
`D'.paramChains Γ (Icc 0 a₀) (n + 1)`. -/
theorem IsGluingTower.mem_paramChains_of_isPadEndsChart
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} (ha : a ≤ a₀) {K : Set (D.B n).unstable}
    (hK : K ⊆ closedBall 0 (r n))
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsPadEndsChart Γ P hk e)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) :
    (e q : Chains M (n + 1)) ∈
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a₀)
        (n + 1) := by
  obtain ⟨hP, hpar, -, -⟩ := isPadEndsChart_def.1 he q
  have hτ' : ∀ i, Fin.padEnds (Nat.le.intro hk.symm) q.val.1 i ∈ Icc 0 a := fun i ↦
    hpar ▸ ((mem_brokenEndChains_iff _).1 (e q).property).2.1 i (mem_univ i)
  rw [hP]
  exact ht.isGluingChart.isParamChart.mem_paramChains _
    ⟨fun i _ ↦ ⟨(hτ' i).1, (hτ' i).2.trans ha⟩, q.property.2.1, hK q.property.2.2⟩

omit [TopologicalSpace Y] in
variable (Γ P) in
/-- **A chart of the chains of the ends.** For a set `K` of exit vectors of the last box, booleans
`bs`, `be` with `n + 1 = bs.toNat + k + be.toNat`, and points `xs`, `ye`, a map `e` from the cube
`[0, a] ^ k × (S × K)` to the chains of the ends `D.brokenEndChains G bs be a K` has this property
when:
* `a ≤ a₀`;
* `K` lies in the closed ball of radius `D.r n`;
* every chain of `D.brokenEndChains G bs be a K` starts in the unstable set of `xs` if `bs` is
  false, and leaves the last box in the stable set of `ye` if `be` is false;
* `e` is a chart `P` with zeros put at the ends of its box parameters
  (`BoxChainData.IsPadEndsChart`).

These are the properties that `BoxChainData.exists_homeomorph_brokenEndChains` gives its
homeomorphism, for `D` the data with the new fields `ρ₀`, `r` and `T` and `a₀` the size `b` of the
cube of the induction, so that the anonymous constructor builds this structure from them. -/
structure IsBrokenEndChainsChart {bs be : Bool} {k : ℕ} (hk : n + 1 = bs.toNat + k + be.toNat)
    (a₀ : ℝ) {a : ℝ} {K : Set (D.B n).unstable} (xs ye : M)
    (e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      D.brokenEndChains G bs be a K) : Prop where
  le_size : a ≤ a₀
  subset_closedBall : K ⊆ closedBall 0 (D.r n)
  ends : ∀ c ∈ D.brokenEndChains G bs be a K,
    (bs = false → c.1 ∈ (negGradientFlow g hf).unstableSet xs) ∧
    (be = false → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye)
  isPadEndsChart : D.IsPadEndsChart Γ P hk e

variable {D} in
/-- **The chains of a chart of the chains of the ends run along broken trajectories.** Let `P` be
the chart through `n + 1` boxes of the induction (`BoxChainData.IsGluingTower`), for the data `D'`
of `D` with the fields `ρ₀`, `r` and `T`, and let `e` be a chart of the chains of the ends of `D'`
(`BoxChainData.IsBrokenEndChainsChart`), for the size `a₀` of the cube. Then each chain `e q`
lies in `D'.paramChains Γ (Icc 0 a₀) (n + 1)` and runs along a broken trajectory between its ends
(`BoxChainData.RunsAlongBroken`). -/
theorem IsGluingTower.mem_paramChains_and_runsAlongBroken
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) :
    (e q : Chains M (n + 1)) ∈
        ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a₀)
          (n + 1) ∧
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).RunsAlongBroken
        (e q : Chains M (n + 1)) bs be xs ye :=
  ⟨ht.mem_paramChains_of_isPadEndsChart he.le_size he.subset_closedBall he.isPadEndsChart q,
    he.isPadEndsChart.runsAlongBroken (he.le_size.trans ht.isGluingChart.le_one) he.ends q⟩

/-- **The chains of the ends record broken trajectories between the ends.** Let `P` be the chart
through `n + 1` boxes of the induction (`BoxChainData.IsGluingTower`), for the data `D'` of `D`
with the fields `ρ₀`, `r` and `T`, where the maps `Φ j` of `D` read the flow in their boxes and
the boxes sit at critical points. Let `e` be a chart of the chains of the ends
`D'.brokenEndChains G bs be a K` (`BoxChainData.IsBrokenEndChainsChart`), for the size `a₀` of
the cube: its chains start in the unstable set of `xs` when `bs` is false and leave the last box
in the stable set of `ye` when `be` is false. Put `xs' = D.c 1` if `bs` and `xs' = xs` otherwise,
`ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise, and let `xs' ≠ ye'`. If no level of `lv`
strictly between `f ye'` and `f xs'` is a critical value of `f`, then for every `q` the points of
the chain `e q` on these levels lie in the space of broken trajectories from `xs'` to `ye'`. -/
theorem IsGluingTower.chainLevelPoints_mem_brokenTrajectorySpace
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye)
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) :
    D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
        (f (cond bs (D.c 1) xs)) ∈
      (negGradientFlow g hf).brokenTrajectorySpace f lv (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye) :=
  BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_mem_pieceChains
    ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf) (hΦ.of_le ht.r_le)
    (ht.mem_paramChains_and_runsAlongBroken he q).1 (fun j ↦ hcrit j (by omega))
    (ht.mem_paramChains_and_runsAlongBroken he q).2 hne hlv

end GluingTower

end BoxChainData

end SymplecticGeometry

end
