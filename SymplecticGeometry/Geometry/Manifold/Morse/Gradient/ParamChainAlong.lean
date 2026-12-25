/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Topology.Closure

/-!
# The gluing through several boxes: chains along the orbits of a broken trajectory

Let `u` be a broken trajectory from `p` to `q`, given by its points on levels `lv` dense between
`f q` and `f p` (a point of `Flow.brokenTrajectorySpace`). A chain `c` through `k` boxes runs
along the orbits of `u`, against a reference chain `b` through as many boxes, when each of its
points lies on the orbit of the point of `u` on the level of the matching point of `b`
(`Flow.brokenTrajectoryLevelPoint`), and when, in each box through which `u` takes the time `∞`
from the level of the entrance point of `b` to that of its exit point
(`Flow.brokenTrajectoryTransitTime`), `c` enters the box on the stable set and leaves it on the
unstable set of the critical point of the box, through which `u` passes. In the uses, `b` is the
chain `P (0, s, v₀)` broken along the trajectory of a gluing tower, or its restriction to its
first boxes.

Each condition is asked only where the levels of `b` that it reads lie between `f q` and `f p`:
outside these levels, the point of `u` is `p` or `q`, whose orbit is a single point.

## Main results

* `SymplecticGeometry.BoxChainData.RunsAlongBrokenTrajectory`: a chain runs along the orbits of a
  broken trajectory, against a reference chain.
* `SymplecticGeometry.BoxChainData.IsGluingTower.runsAlongBrokenTrajectory_chainLevelPoints`: the
  chain broken along the trajectory of a gluing tower runs along the orbits of the broken
  trajectory that it records, against itself.
* `SymplecticGeometry.BoxChainData.IsGluingTower.mem_chainOrbits_of_runsAlongBrokenTrajectory`:
  a chain that runs along the orbits of a broken trajectory `u` against the broken chain has
  every point of `u` on its orbits (`BoxChainData.chainOrbits`), provided that `u` rests, strictly
  between `f q` and `f p`, only at critical points of the boxes. This is the hypothesis of
  `BoxChainData.chainLevelPoints_eq_of_mem_brokenTrajectorySpace`.

The proof of the last result does not follow the boxes one by one. A point of `u` on a recorded
level is not a rest point, so it lies on an orbit of `u` between two rest points `q₁` and `q₂`,
and `u` contains that whole orbit. Each of `q₁` and `q₂` is `p`, `q` or the critical point of a
box, and since the levels of these critical points strictly decrease along the broken chain, an
entrance or exit point of the broken chain has its level strictly between `f q₂` and `f q₁`. The
point of `u` on that level is on the orbit of `q₁` to `q₂`, and on the orbit of the matching
point of `c`.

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

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} (D : BoxChainData g hf) {k : ℕ} {ι : Type*}

/-- **A chain along the orbits of a broken trajectory.** Let `u` be the family of points, on the
levels `lv` between `f q` and `f p`, of a broken trajectory from `p` to `q`, and write `L a` for
its point on the level `a` (`Flow.brokenTrajectoryLevelPoint`) and `T a a'` for its transit time
from the level `a` to the level `a'` (`Flow.brokenTrajectoryTransitTime`).
`D.RunsAlongBrokenTrajectory b lv p q u c` says, for chains `b` and `c` through `k` boxes:
* if `f b.1 ∈ [f q, f p]`, then `c.1` lies on the orbit of `L (f b.1)`;
* for each box `j`, if the level `a` of the entrance point of `b` lies in `[f q, f p]`, then the
  entrance point of `c` lies on the orbit of `L a`, and likewise for the exit points;
* for each box `j`, if the entrance point `e` of `b` has `f e ≤ f p`, its exit point `o` has
  `f q ≤ f o`, and `T (f e) (f o) = ∞`, then the entrance point of `c` lies in the stable set and
  its exit point in the unstable set of `D.c (j + 1)`, and `L (f (D.c (j + 1))) = D.c (j + 1)`. -/
structure RunsAlongBrokenTrajectory (b : Chains M k) (lv : ι → ℝ) (p q : M)
    (u : lv ⁻¹' Ioo (f q) (f p) → M) (c : Chains M k) : Prop where
  /-- The first point lies on the orbit of the point of `u` on the level of `b.1`. -/
  fst_mem_orbit : f b.1 ∈ Icc (f q) (f p) →
    c.1 ∈ (negGradientFlow g hf).orbit ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f b.1))
  /-- Each entrance point lies on the orbit of the point of `u` on the level of the matching
  entrance point of `b`. -/
  entrance_mem_orbit : ∀ j : Fin k, f (b.2.2 j).1 ∈ Icc (f q) (f p) →
    (c.2.2 j).1 ∈ (negGradientFlow g hf).orbit
      ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
        ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (b.2.2 j).1))
  /-- Each exit point lies on the orbit of the point of `u` on the level of the matching exit
  point of `b`. -/
  exit_mem_orbit : ∀ j : Fin k, f (b.2.2 j).2 ∈ Icc (f q) (f p) →
    (c.2.2 j).2 ∈ (negGradientFlow g hf).orbit
      ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
        ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (b.2.2 j).2))
  /-- Through a box where `u` takes the time `∞`, the chain enters on the stable set and leaves
  on the unstable set of the critical point of the box, through which `u` passes. -/
  of_transitTime_eq_top : ∀ j : Fin k, f (b.2.2 j).1 ≤ f p → f q ≤ f (b.2.2 j).2 →
    (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
      ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (b.2.2 j).1) (f (b.2.2 j).2) = ⊤ →
    (c.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (j + 1)) ∧
      (c.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (j + 1)) ∧
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
        ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (D.c (j + 1))) = D.c (j + 1)

variable {D} {n : ℕ}
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {lv : ι → ℝ}

/-- **The broken chain runs along the orbits of the broken trajectory that it records.** Let `P`
be the chart through `n + 1` boxes of the induction along the points `x j`
(`BoxChainData.IsGluingTower`), and let `P (0, s, v₀)` be the chain broken along that trajectory,
whose points on the levels `lv` record a broken trajectory `u₀` from `p` to `q`
(`BoxChainData.IsGluingTower.IsBrokenChainRecord`). Then `P (0, s, v₀)` runs along the orbits of
`u₀`, against itself: each of its points on a level in `[f q, f p]` lies on the orbit of the
point of `u₀` on that level, and in each box `j` whose entrance point `e` and exit point `o` have
`f e ≤ f p`, `f q ≤ f o` and transit time `∞` from `f e` to `f o`, the chain enters on the stable
set and leaves on the unstable set of `D.c (j + 1)`, through which `u₀` passes. That point of `u₀`
is in fact the point of the chain itself (`brokenTrajectoryLevelPoint_chainLevelPoints_eq` and its
`_entrance_eq` and `_exit_eq` forms), and the chain enters and leaves each box on these sets
whatever the transit time (`IsGluingTower.IsBrokenChain.entrance_mem_stableSet`,
`IsGluingTower.IsBrokenChain.exit_mem_unstableSet`). -/
theorem IsGluingTower.runsAlongBrokenTrajectory_chainLevelPoints
    {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} {p q : M} (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q) :
    D.RunsAlongBrokenTrajectory (P (0, s, v₀)) lv p q
      (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (P (0, s, v₀)) where
  fst_mem_orbit hfz := by
    rw [IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq hb
      (Or.inl hb.fst_mem_orbit) hfz]
    exact Flow.mem_orbit_self _ _
  entrance_mem_orbit j he := by
    rw [IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_entrance_eq hb j he]
    exact Flow.mem_orbit_self _ _
  exit_mem_orbit j ho := by
    rw [IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_exit_eq hb j ho]
    exact Flow.mem_orbit_self _ _
  of_transitTime_eq_top j he ho _ :=
    ⟨hb.entrance_mem_stableSet j, hb.exit_mem_unstableSet j,
      IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq hb
        (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩)))
        ⟨ho.trans (hb.exit_le_c j), (hb.c_le_entrance j).trans he⟩⟩

namespace IsGluingTower.IsBrokenChain

variable {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable}
  {s : Y} {v₀ : (D.B n).unstable}

/-- The orbit of `x j`, `j < n`, lies strictly between the levels of `D.c (j + 2)` and
`D.c (j + 1)`. -/
theorem apply_mem_Ioo_of_mem_orbit_x (hb : ht.IsBrokenChain y₀ s v₀) {j : ℕ} (hj : j < n) {z : M}
    (hz : z ∈ (negGradientFlow g hf).orbit (x j)) :
    f z ∈ Ioo (f (D.c (j + 1 + 1))) (f (D.c (j + 1))) := by
  obtain ⟨t, rfl⟩ := hz
  exact mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf (hb.c_ne j hj)
    (Flow.isInvariant_unstableSet_inter_stableSet _ _ _ t (hb.x_mem_unstableSet_inter_stableSet hj))

/-- The levels of the critical points `D.c (j + 1)`, `j ≤ n`, of the boxes of the broken chain
strictly decrease with `j`. -/
theorem apply_c_lt_apply_c (hb : ht.IsBrokenChain y₀ s v₀) {j j' : ℕ} (hjj' : j < j')
    (hj' : j' ≤ n) : f (D.c (j' + 1)) < f (D.c (j + 1)) := by
  induction j', hjj' using Nat.le_induction with
  | base =>
    have h := hb.apply_mem_Ioo_of_mem_orbit_x (by omega) (Flow.mem_orbit_self _ (x j))
    exact h.1.trans h.2
  | succ j' _ ih =>
    have h := hb.apply_mem_Ioo_of_mem_orbit_x (by omega) (Flow.mem_orbit_self _ (x j'))
    exact (h.1.trans h.2).trans (ih (by omega))

/-- The level of the exit point of the broken chain from box `j < n` lies strictly between the
levels of `D.c (j + 2)` and `D.c (j + 1)`. -/
theorem apply_exit_castSucc_mem_Ioo (hb : ht.IsBrokenChain y₀ s v₀) (j : Fin n) :
    f ((P (0, s, v₀)).2.2 j.castSucc).2 ∈ Ioo (f (D.c (j + 1 + 1))) (f (D.c (j + 1))) :=
  hb.apply_mem_Ioo_of_mem_orbit_x j.isLt (hb.exit_castSucc_mem_orbit j)

/-- The level of the entrance point of the broken chain into box `j + 1`, `j < n`, lies strictly
between the levels of `D.c (j + 2)` and `D.c (j + 1)`. -/
theorem apply_entrance_succ_mem_Ioo (hb : ht.IsBrokenChain y₀ s v₀) (j : Fin n) :
    f ((P (0, s, v₀)).2.2 j.succ).1 ∈ Ioo (f (D.c (j + 1 + 1))) (f (D.c (j + 1))) :=
  hb.apply_mem_Ioo_of_mem_orbit_x j.isLt (hb.entrance_succ_mem_orbit j)

end IsGluingTower.IsBrokenChain

namespace IsGluingTower.IsBrokenChainRecord

variable {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable}
  {s : Y} {v₀ : (D.B n).unstable} {p q : M}

/-- The level of the critical point `D.c 1` of the first box is at most that of `p`. -/
theorem apply_c_zero_le (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q) : f (D.c 1) ≤ f p := by
  rcases hb.p_eq_or with rfl | hp
  · exact le_rfl
  · exact (Flow.le_of_mem_stableSet_of_antitone hb.read_mem_stableSet hf.continuous.continuousAt
      (antitone_negGradientFlow g hf _)).trans
      (Flow.le_of_mem_unstableSet_of_antitone hp hf.continuous.continuousAt
        (antitone_negGradientFlow g hf _))

/-- The level of `q` is at most that of the critical point `D.c (n + 1)` of the last box. -/
theorem apply_le_c_last (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q) : f q ≤ f (D.c (n + 1)) := by
  rcases hb.q_eq_or with rfl | hq
  · exact le_rfl
  · exact (Flow.le_of_mem_stableSet_of_antitone hq hf.continuous.continuousAt
      (antitone_negGradientFlow g hf _)).trans
      (Flow.le_of_mem_unstableSet_of_antitone hb.read_mem_unstableSet
        hf.continuous.continuousAt (antitone_negGradientFlow g hf _))

/-- If `p ≠ D.c 1`, the level of the entrance point of the broken chain into box `0` lies strictly
between the levels of `D.c 1` and `p`. -/
theorem apply_entrance_zero_mem_Ioo (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hp : p ≠ D.c 1) : f ((P (0, s, v₀)).2.2 0).1 ∈ Ioo (f (D.c 1)) (f p) := by
  obtain ⟨t, ht⟩ := hb.entrance_zero_mem_orbit
  rw [← ht]
  exact mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hp
    (Flow.isInvariant_unstableSet_inter_stableSet _ _ _ t
      ⟨hb.p_eq_or.resolve_left hp, hb.read_mem_stableSet⟩)

/-- If `q ≠ D.c (n + 1)`, the level of the exit point of the broken chain from its last box lies
strictly between the levels of `q` and `D.c (n + 1)`. -/
theorem apply_exit_last_mem_Ioo (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hq : q ≠ D.c (n + 1)) :
    f ((P (0, s, v₀)).2.2 (Fin.last n)).2 ∈ Ioo (f q) (f (D.c (n + 1))) := by
  rw [hb.exit_last_eq]
  exact mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf (Ne.symm hq)
    ⟨hb.read_mem_unstableSet, hb.q_eq_or.resolve_left hq⟩

end IsGluingTower.IsBrokenChainRecord

/-- **A chain along the orbits of a broken trajectory passes through all of its points.** Let
`P (0, s, v₀)` be the chain broken along the trajectory of a gluing tower, whose points on the
levels `lv` record a broken trajectory from `p` to `q`
(`BoxChainData.IsGluingTower.IsBrokenChainRecord`). Let `u` be a broken trajectory from `p` to `q`
on the same levels that rests, strictly between the levels of `q` and `p`, only at the critical
points `D.c (j + 1)`, `j ≤ n`, of the boxes, and let `c` be a chain that runs along the orbits of
`u` against `P (0, s, v₀)` (`BoxChainData.RunsAlongBrokenTrajectory`). Then every point `u i` of
`u` lies in `BoxChainData.chainOrbits c`. The chain `c` need not follow the flow. -/
theorem IsGluingTower.mem_chainOrbits_of_runsAlongBrokenTrajectory
    {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} {p q : M} (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    {u : lv ⁻¹' Ioo (f q) (f p) → M}
    (hu : u ∈ (negGradientFlow g hf).brokenTrajectorySpace f lv p q) {c : Chains M (n + 1)}
    (hc : D.RunsAlongBrokenTrajectory (P (0, s, v₀)) lv p q u c)
    (hrest : ∀ z ∈ criticalPoints 𝓘(ℝ, E) f, f z ∈ Ioo (f q) (f p) →
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
        ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f z) = z → ∃ j ≤ n, z = D.c (j + 1))
    (i : lv ⁻¹' Ioo (f q) (f p)) : u i ∈ D.chainOrbits c := by
  set φ := negGradientFlow g hf
  set L := φ.brokenTrajectoryLevelPoint f p q ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u
  have hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y) :=
    fun _ ↦ strictAnti_negGradientFlow g hf
  have hrec := (Flow.mem_brokenTrajectorySpace.1 hu).2
  have hdense := subset_closure_range_domRestrict_preimage isOpen_Ioo hb.dense
  have ha : lv i ∈ Ioo (f q) (f p) := i.property
  have hLi : L (lv i) = u i :=
    Flow.brokenTrajectoryLevelPoint_apply_level hf.continuous hstrict hdense hrec i
  have hfu : f (u i) = lv i := Flow.value_apply_eq_of_mem_brokenTrajectoryRecords hrec i
  -- The point `u i` is not a rest point, since `lv i` is not a critical value.
  have hmove : ∃ t, φ t (L (lv i)) ≠ L (lv i) := by
    by_contra! hfix
    exact hb.lv_ne i _ ((forall_negGradientFlow_eq_self_iff g hf).1 (hLi ▸ hfix)) hfu
  -- So it lies on an orbit of `u` from a rest point `q₁` to a rest point `q₂`.
  obtain ⟨q₁, q₂, hne, hq₁, hq₂, hL₁, hL₂, hy⟩ :=
    Flow.exists_brokenTrajectoryLevelPoint_mem_unstableSet_inter_stableSet hf.continuous hstrict
      hdense hrec hmove
  have hyI := mem_Ioo_of_mem_unstableSet_inter_stableSet_negGradientFlow g hf hne hy.1
  -- The lemma states the point of `u` unfolded; fold it back into the abbreviation `L`.
  change f (L (lv i)) ∈ _ at hyI
  rw [hLi, hfu] at hyI
  -- It suffices to find a level strictly between `f q₂` and `f q₁` on which the point of `u`
  -- lies on an orbit of `c`: that point lies on the orbit of `u i`.
  suffices key : ∃ β ∈ Ioo (f q₂) (f q₁), ∃ z ∈ D.chainOrbits c, z ∈ φ.orbit (L β) by
    obtain ⟨β, hβ, z, hz, hzo⟩ := key
    obtain ⟨t', rfl⟩ := (Flow.mem_orbit_iff _).1 hzo
    obtain ⟨t, ht⟩ := (existsUnique_negGradientFlow_eq_of_mem_unstableSet_inter_stableSet g hf hne
      hy.1 hβ).exists
    have hLβ : L β = φ t (L (lv i)) := by
      rw [← ht]
      exact Flow.brokenTrajectoryLevelPoint_apply_flow hf.continuous hstrict hdense hrec hmove t
    have hz' := D.isInvariant_chainOrbits (fun j ↦ hb.c_mem_criticalPoints j (by omega))
      (-(t' + t)) hz
    rwa [hLβ, ← φ.map_add t' t, Flow.map_neg_apply_map, hLi] at hz'
  -- The rest points of `u` are `p`, `q` and critical points of boxes.
  have hcls : ∀ z, (∀ t, φ t z = z) → L (f z) = z →
      z = p ∨ z = q ∨ ∃ j ≤ n, z = D.c (j + 1) := by
    intro z hz hLz
    by_cases hzp : f p ≤ f z
    · exact Or.inl (hLz ▸ Flow.brokenTrajectoryLevelPoint_of_apply_le hzp)
    by_cases hzq : f z ≤ f q
    · exact Or.inr (Or.inl
        (hLz ▸ Flow.brokenTrajectoryLevelPoint_of_le_apply hf.continuous hstrict hrec hzq))
    exact Or.inr (Or.inr (hrest z ((forall_negGradientFlow_eq_self_iff g hf).1 hz)
      ⟨not_le.1 hzq, not_le.1 hzp⟩ hLz))
  -- The levels of the broken chain that give points of `c` on the orbits of `u`.
  have hE : ∀ j : Fin (n + 1), f ((P (0, s, v₀)).2.2 j).1 ∈ Ioo (f q₂) (f q₁) →
      f ((P (0, s, v₀)).2.2 j).1 ∈ Icc (f q) (f p) →
      ∃ β ∈ Ioo (f q₂) (f q₁), ∃ z ∈ D.chainOrbits c, z ∈ φ.orbit (L β) :=
    fun j h₁ h₂ ↦ ⟨_, h₁, _, D.entrance_mem_chainOrbits c j, hc.entrance_mem_orbit j h₂⟩
  have hO : ∀ j : Fin (n + 1), f ((P (0, s, v₀)).2.2 j).2 ∈ Ioo (f q₂) (f q₁) →
      f ((P (0, s, v₀)).2.2 j).2 ∈ Icc (f q) (f p) →
      ∃ β ∈ Ioo (f q₂) (f q₁), ∃ z ∈ D.chainOrbits c, z ∈ φ.orbit (L β) :=
    fun j h₁ h₂ ↦ ⟨_, h₁, _, D.exit_mem_chainOrbits c j, hc.exit_mem_orbit j h₂⟩
  -- The levels of the critical points of the boxes decrease, between `f p` and `f q`.
  have hCle : ∀ {j j' : ℕ}, j ≤ j' → j' ≤ n → f (D.c (j' + 1)) ≤ f (D.c (j + 1)) := by
    intro j j' hjj' hj'
    rcases hjj'.lt_or_eq with hlt | rfl
    · exact (hb.apply_c_lt_apply_c hlt hj').le
    · exact le_rfl
  have hClt : ∀ {j j' : ℕ}, j ≤ n → f (D.c (j' + 1)) < f (D.c (j + 1)) → j < j' :=
    fun hj hlt ↦ lt_of_not_ge fun h ↦ (hCle h hj).not_gt hlt
  have hq0 : f q ≤ f (D.c 1) := hb.apply_le_c_last.trans (hCle (Nat.zero_le n) le_rfl)
  have hpn : f (D.c (n + 1)) ≤ f p := (hCle (Nat.zero_le n) le_rfl).trans hb.apply_c_zero_le
  rcases hcls q₁ hq₁ hL₁ with rfl | rfl | ⟨j₁, hj₁, rfl⟩
  · rcases hcls q₂ hq₂ hL₂ with rfl | rfl | ⟨j₂, hj₂, rfl⟩
    · exact absurd hyI.1 ha.2.not_gt
    · -- `u` runs from `p` to `q` without breaking.
      by_cases hp : q₁ = D.c 1
      · by_cases hq : q₂ = D.c (n + 1)
        · rcases Nat.eq_zero_or_pos n with rfl | hn
          · exact absurd (hp.trans hq.symm) hne
          have hO0 := hb.apply_exit_castSucc_mem_Ioo ⟨0, hn⟩
          have h₁ : f q₂ < f ((P (0, s, v₀)).2.2 (Fin.castSucc ⟨0, hn⟩)).2 := by
            rw [hq]
            exact (hCle (j := 1) (j' := n) (by omega) le_rfl).trans_lt hO0.1
          have h₂ : f ((P (0, s, v₀)).2.2 (Fin.castSucc ⟨0, hn⟩)).2 < f q₁ := by
            rw [hp]
            exact hO0.2
          exact hO _ ⟨h₁, h₂⟩ ⟨h₁.le, h₂.le⟩
        · have hOl := hb.apply_exit_last_mem_Ioo hq
          exact hO _ ⟨hOl.1, hOl.2.trans_le hpn⟩ ⟨hOl.1.le, (hOl.2.trans_le hpn).le⟩
      · have hE0 := hb.apply_entrance_zero_mem_Ioo hp
        exact hE _ ⟨hq0.trans_lt hE0.1, hE0.2⟩ ⟨(hq0.trans_lt hE0.1).le, hE0.2.le⟩
    · rcases j₂ with _ | j
      · -- `u` breaks first at the critical point of box `0`.
        have hE0 := hb.apply_entrance_zero_mem_Ioo hne
        exact hE _ hE0 ⟨hq0.trans (hE0.1.le), hE0.2.le⟩
      · -- `u` breaks first at the critical point of box `j + 1`.
        have hEj := hb.apply_entrance_succ_mem_Ioo ⟨j, hj₂⟩
        have hup : f (D.c (j + 1)) ≤ f q₁ := (hCle (Nat.zero_le j) (by omega)).trans
          hb.apply_c_zero_le
        refine hE _ ⟨hEj.1, hEj.2.trans_le hup⟩ ⟨?_, (hEj.2.trans_le hup).le⟩
        exact (hb.apply_le_c_last.trans (hCle (by omega) le_rfl)).trans hEj.1.le
  · exact absurd hyI.2 ha.1.not_gt
  · rcases hj₁.lt_or_eq with hj₁ | rfl
    · -- `u` comes from the critical point of box `j₁ < n`.
      have hOj := hb.apply_exit_castSucc_mem_Ioo ⟨j₁, hj₁⟩
      have hlow : f q₂ ≤ f (D.c (j₁ + 1 + 1)) := by
        rcases hcls q₂ hq₂ hL₂ with rfl | rfl | ⟨j₂, hj₂, rfl⟩
        · exact absurd (hyI.1.trans ha.2) (lt_irrefl _)
        · exact hb.apply_le_c_last.trans (hCle (by omega) le_rfl)
        · exact hCle (hClt hj₁.le (hyI.1.trans hyI.2)) hj₂
      refine hO _ ⟨hlow.trans_lt hOj.1, hOj.2⟩ ⟨?_, ?_⟩
      · exact (hb.apply_le_c_last.trans (hCle (by omega) le_rfl)).trans hOj.1.le
      · exact hOj.2.le.trans ((hCle (Nat.zero_le j₁) hj₁.le).trans hb.apply_c_zero_le)
    · -- `u` comes from the critical point of the last box, and runs into `q`.
      rcases hcls q₂ hq₂ hL₂ with rfl | rfl | ⟨j₂, hj₂, rfl⟩
      · exact absurd (hyI.1.trans ha.2) (lt_irrefl _)
      · have hOl := hb.apply_exit_last_mem_Ioo (Ne.symm hne)
        exact hO _ hOl ⟨hOl.1.le, hOl.2.le.trans hpn⟩
      · exact absurd (hClt le_rfl (hyI.1.trans hyI.2)) (by omega)

end BoxChainData

end SymplecticGeometry

end
