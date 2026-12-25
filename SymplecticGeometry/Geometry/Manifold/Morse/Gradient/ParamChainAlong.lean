/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints
import SymplecticGeometry.Dynamics.Flow.Orbit.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Level
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory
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
* `SymplecticGeometry.BoxChainData.RunsAlongBrokenTrajectory.flowMove`,
  `SymplecticGeometry.BoxChainData.RunsAlongBrokenTrajectory.init`: the condition is kept when the
  chain is moved along its orbits and when it is restricted to its first boxes;
  `SymplecticGeometry.BoxChainData.RunsAlongBrokenTrajectory.of_init` extends it by one box.
* `SymplecticGeometry.BoxChainData.IsGluingTower.mem_chainOrbits_of_runsAlongBrokenTrajectory`:
  a chain that runs along the orbits of a broken trajectory `u` against the broken chain has
  every point of `u` on its orbits (`BoxChainData.chainOrbits`), provided that `u` rests, strictly
  between `f q` and `f p`, only at critical points of the boxes. This is the hypothesis of
  `BoxChainData.chainLevelPoints_eq_of_mem_brokenTrajectorySpace`.
* `SymplecticGeometry.BoxChainData.IsGluingTower.exit_last_eq_c_of_runsAlongBrokenTrajectory`:
  when the broken chain leaves its last box at its critical point `q`, so does every chain that
  runs along the orbits of a broken trajectory to `q` against it.
* `BoxChainData.IsGluingTower.eventually_exists_eq_c_of_brokenTrajectoryLevelPoint_eq`:
  when the critical points of `f` are isolated, every broken trajectory near the one that the
  broken chain records satisfies that proviso
  (`SymplecticGeometry.eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp`).

The proof of `IsGluingTower.mem_chainOrbits_of_runsAlongBrokenTrajectory` does not follow the
boxes one by one. A point of `u` on a recorded level is not a rest point, so it lies on an orbit
of `u` between two rest points `q₁` and `q₂`, and `u` contains that whole orbit. Each of `q₁` and
`q₂` is `p`, `q` or the critical point of a box, and since the levels of these critical points
strictly decrease along the broken chain, an entrance or exit point of the broken chain has its
level strictly between `f q₂` and `f q₁`. The point of `u` on that level is on the orbit of `q₁`
to `q₂`, and on the orbit of the matching point of `c`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Filter Set TauCeti TauCeti.Manifold Topology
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

namespace RunsAlongBrokenTrajectory

variable {D} {lv : ι → ℝ} {p q : M} {u : lv ⁻¹' Ioo (f q) (f p) → M}

/-- **Moving a chain along its orbits.** If a chain `c` runs along the orbits of a broken
trajectory `u` against `b`, then so does `c` moved along the flow by any times `t`
(`BoxChainData.Chains.flowMove`): each of its points moves along its own orbit, and the stable and
unstable sets of a point are invariant under the flow. With `t = Pi.single (k' + 1) τ`, for a
chain through `k' + 1` boxes, only the last exit point and the last box parameter move
(`BoxChainData.Chains.flowMove_single_last`). -/
theorem flowMove {b c : Chains M k} (hc : D.RunsAlongBrokenTrajectory b lv p q u c)
    (t : ℕ → ℝ) : D.RunsAlongBrokenTrajectory b lv p q u (c.flowMove (negGradientFlow g hf) t) where
  fst_mem_orbit hb := by
    rw [Chains.flowMove_fst]
    exact hc.fst_mem_orbit hb
  entrance_mem_orbit j hb := by
    rw [Chains.flowMove_snd_snd]
    exact Flow.mem_orbit_of_mem_orbit _ _ (hc.entrance_mem_orbit j hb)
  exit_mem_orbit j hb := by
    rw [Chains.flowMove_snd_snd]
    exact Flow.mem_orbit_of_mem_orbit _ _ (hc.exit_mem_orbit j hb)
  of_transitTime_eq_top j he ho hT := by
    obtain ⟨hs, hu, hL⟩ := hc.of_transitTime_eq_top j he ho hT
    rw [Chains.flowMove_snd_snd]
    exact ⟨Flow.isInvariant_stableSet _ _ _ hs, Flow.isInvariant_unstableSet _ _ _ hu, hL⟩

/-- **Restricting a chain to its first boxes.** If a chain `c` through `k + 1` boxes runs along
the orbits of a broken trajectory `u` against `b`, then its restriction to its first `k` boxes
runs along them against the restriction of `b`. -/
theorem init {b c : Chains M (k + 1)} (hc : D.RunsAlongBrokenTrajectory b lv p q u c) :
    D.RunsAlongBrokenTrajectory b.init lv p q u c.init where
  fst_mem_orbit hb := by
    simpa only [Chains.init_fst] using hc.fst_mem_orbit (by simpa only [Chains.init_fst] using hb)
  entrance_mem_orbit j := by
    simpa only [Chains.init_snd_snd, Fin.init_def] using hc.entrance_mem_orbit j.castSucc
  exit_mem_orbit j := by
    simpa only [Chains.init_snd_snd, Fin.init_def] using hc.exit_mem_orbit j.castSucc
  of_transitTime_eq_top j := by
    simpa only [Chains.init_snd_snd, Fin.init_def, Fin.val_castSucc] using
      hc.of_transitTime_eq_top j.castSucc

/-- **Extending a chain by one box.** A chain `c` through `k + 1` boxes runs along the orbits of
a broken trajectory `u` against `b` if its restriction to its first `k` boxes runs along them
against the restriction of `b`, and its last entrance and exit points satisfy the conditions of
`BoxChainData.RunsAlongBrokenTrajectory` for the last box. This is the converse of
`BoxChainData.RunsAlongBrokenTrajectory.init`. -/
theorem of_init {b c : Chains M (k + 1)} (hc : D.RunsAlongBrokenTrajectory b.init lv p q u c.init)
    (he : f (b.2.2 (Fin.last k)).1 ∈ Icc (f q) (f p) →
      (c.2.2 (Fin.last k)).1 ∈ (negGradientFlow g hf).orbit
        ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (b.2.2 (Fin.last k)).1)))
    (ho : f (b.2.2 (Fin.last k)).2 ∈ Icc (f q) (f p) →
      (c.2.2 (Fin.last k)).2 ∈ (negGradientFlow g hf).orbit
        ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (b.2.2 (Fin.last k)).2)))
    (htop : f (b.2.2 (Fin.last k)).1 ≤ f p → f q ≤ f (b.2.2 (Fin.last k)).2 →
      (negGradientFlow g hf).brokenTrajectoryTransitTime f p q
        ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (b.2.2 (Fin.last k)).1)
          (f (b.2.2 (Fin.last k)).2) = ⊤ →
      (c.2.2 (Fin.last k)).1 ∈ (negGradientFlow g hf).stableSet (D.c (k + 1)) ∧
        (c.2.2 (Fin.last k)).2 ∈ (negGradientFlow g hf).unstableSet (D.c (k + 1)) ∧
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (D.c (k + 1))) = D.c (k + 1)) :
    D.RunsAlongBrokenTrajectory b lv p q u c where
  fst_mem_orbit hb := by
    simpa only [Chains.init_fst] using hc.fst_mem_orbit (by simpa only [Chains.init_fst] using hb)
  entrance_mem_orbit j := by
    induction j using Fin.lastCases with
    | last => exact he
    | cast i => simpa only [Chains.init_snd_snd, Fin.init_def] using hc.entrance_mem_orbit i
  exit_mem_orbit j := by
    induction j using Fin.lastCases with
    | last => exact ho
    | cast i => simpa only [Chains.init_snd_snd, Fin.init_def] using hc.exit_mem_orbit i
  of_transitTime_eq_top j := by
    induction j using Fin.lastCases with
    | last => simpa only [Fin.val_last] using htop
    | cast i =>
      simpa only [Chains.init_snd_snd, Fin.init_def, Fin.val_castSucc] using
        hc.of_transitTime_eq_top i

end RunsAlongBrokenTrajectory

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
    rw [IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_entrance_eq hb j he.2]
    exact Flow.mem_orbit_self _ _
  exit_mem_orbit j ho := by
    rw [IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_exit_eq hb j ho]
    exact Flow.mem_orbit_self _ _
  of_transitTime_eq_top j he ho _ :=
    ⟨hb.entrance_mem_stableSet j, hb.exit_mem_unstableSet j,
      IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq hb
        (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩)))
        ⟨ho.trans (hb.exit_le_c j), (hb.c_le_entrance j).trans he⟩⟩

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
  -- The levels of the critical points of the boxes decrease.
  have hCle : ∀ {j j' : ℕ}, j ≤ j' → j' ≤ n → f (D.c (j' + 1)) ≤ f (D.c (j + 1)) :=
    fun {j j'} hjj' hj' ↦
      hb.strictAnti_c.antitone (a := ⟨j, by omega⟩) (b := ⟨j', by omega⟩) hjj'
  have hClt : ∀ {j j' : ℕ}, j ≤ n → j' ≤ n → f (D.c (j' + 1)) < f (D.c (j + 1)) → j < j' :=
    fun {j j'} hj hj' hlt ↦
      (hb.strictAnti_c.lt_iff_gt (a := ⟨j', by omega⟩) (b := ⟨j, by omega⟩)).1 hlt
  -- An exit level of the broken chain below the critical point of a box `j < n`.
  have hexit : ∀ j, j < n → f q₂ ≤ f (D.c (j + 1 + 1)) → f (D.c (j + 1)) ≤ f q₁ →
      ∃ β ∈ Ioo (f q₂) (f q₁), ∃ z ∈ D.chainOrbits c, z ∈ φ.orbit (L β) := by
    intro j hj hlow hup
    have hOj := hb.exit_castSucc_mem_Ioo ⟨j, hj⟩
    refine hO _ ⟨hlow.trans_lt hOj.1, hOj.2.trans_le hup⟩ ⟨?_, ?_⟩
    · exact hb.le_exit_castSucc ⟨j, hj⟩
    · exact hOj.2.le.trans (hb.c_le ⟨j, by omega⟩)
  have h₂ := hcls q₂ hq₂ hL₂
  rcases hcls q₁ hq₁ hL₁ with rfl | rfl | ⟨j₁, hj₁, rfl⟩
  · -- The entrance level of box `0`, if `u` does not come from its critical point.
    have hE0 : q₁ ≠ D.c 1 → f q₂ ≤ f (D.c 1) →
        ∃ β ∈ Ioo (f q₂) (f q₁), ∃ z ∈ D.chainOrbits c, z ∈ φ.orbit (L β) := fun hp hlow ↦
      have hE0 := hb.entrance_zero_mem_Ioo hp
      hE _ ⟨hlow.trans_lt hE0.1, hE0.2⟩ ⟨((hb.le_c 0).trans_lt hE0.1).le, hE0.2.le⟩
    rcases h₂ with rfl | rfl | ⟨j₂, hj₂, rfl⟩
    · exact absurd hyI.1 ha.2.not_gt
    · -- `u` runs from `p` to `q` without breaking.
      by_cases hp : q₁ = D.c 1
      · by_cases hq : q₂ = D.c (n + 1)
        · rcases Nat.eq_zero_or_pos n with rfl | hn
          · exact absurd (hp.trans hq.symm) hne
          exact hexit 0 hn (hq ▸ hCle (by omega) le_rfl) (congrArg f hp).ge
        · have hOl := hb.exit_last_mem_Ioo hq
          exact hO _ ⟨hOl.1, hOl.2.trans_le hb.c_last_le⟩
            ⟨hOl.1.le, (hOl.2.trans_le hb.c_last_le).le⟩
      · exact hE0 hp (hb.le_c 0)
    · rcases j₂ with _ | j
      · -- `u` breaks first at the critical point of box `0`.
        exact hE0 hne le_rfl
      · -- `u` breaks first at the critical point of box `j + 1`.
        have hEj := hb.entrance_succ_mem_Ioo ⟨j, hj₂⟩
        have hup : f (D.c (j + 1)) ≤ f q₁ := hb.c_le ⟨j, by omega⟩
        exact hE _ ⟨hEj.1, hEj.2.trans_le hup⟩ ⟨hb.le_entrance _, (hEj.2.trans_le hup).le⟩
  · exact absurd hyI.2 ha.1.not_gt
  · rcases h₂ with rfl | rfl | ⟨j₂, hj₂, rfl⟩
    · exact absurd (hyI.1.trans ha.2) (lt_irrefl _)
    · rcases hj₁.lt_or_eq with hj₁ | rfl
      · -- `u` comes from the critical point of box `j₁ < n`, and runs into `q`.
        exact hexit j₁ hj₁ (hb.le_c ⟨j₁ + 1, by omega⟩) le_rfl
      · -- `u` comes from the critical point of the last box, and runs into `q`.
        have hOl := hb.exit_last_mem_Ioo (Ne.symm hne)
        exact hO _ hOl ⟨hOl.1.le, hOl.2.le.trans hb.c_last_le⟩
    · -- `u` runs from the critical point of box `j₁` to that of box `j₂ > j₁`.
      have hj := hClt hj₁ hj₂ (hyI.1.trans hyI.2)
      exact hexit j₁ (by omega) (hCle (by omega) hj₂) le_rfl

/-- **A chain along a broken trajectory that ends at the critical point of the last box leaves
that box at it.** Let `P (0, s, v₀)` be the chain broken along the trajectory of a gluing tower
`ht` through `n + 1` boxes, whose points on the levels `lv` record a broken trajectory from `p` to
`q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`), and let `q = D.c (n + 1)` be the critical
point of the last box, at which `P (0, s, v₀)` leaves it: `(D.B n).read (0, v₀) = D.c (n + 1)`.
Then every chain `c` that runs along the orbits of a broken trajectory `u` from `p` to `q` against
`P (0, s, v₀)` (`BoxChainData.RunsAlongBrokenTrajectory`) leaves its last box at `D.c (n + 1)`:
the point of `u` on the level of `q` is `q`, whose orbit is `{q}`. -/
theorem IsGluingTower.exit_last_eq_c_of_runsAlongBrokenTrajectory
    {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} {p q : M} (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hq : q = D.c (n + 1))
    (hv₀ : (D.B n).read (0, v₀) = D.c (n + 1)) {u : lv ⁻¹' Ioo (f q) (f p) → M}
    (hu : u ∈ (negGradientFlow g hf).brokenTrajectorySpace f lv p q) {c : Chains M (n + 1)}
    (hcu : D.RunsAlongBrokenTrajectory (P (0, s, v₀)) lv p q u c) :
    (c.2.2 (Fin.last n)).2 = D.c (n + 1) := by
  have ho : ((P (0, s, v₀)).2.2 (Fin.last n)).2 = q := hb.exit_last_eq.trans (hv₀.trans hq.symm)
  have h := hcu.exit_mem_orbit (Fin.last n) (by rw [ho]; exact ⟨le_rfl, hq ▸ hb.c_last_le⟩)
  rw [ho, Flow.brokenTrajectoryLevelPoint_of_le_apply hf.continuous
    (fun _ ↦ strictAnti_negGradientFlow g hf) (Flow.mem_brokenTrajectorySpace.1 hu).2 le_rfl] at h
  subst hq
  exact Flow.eq_of_mem_orbit_of_fixed
    (negGradientFlow_eq_self g hf (hb.c_mem_criticalPoints n le_rfl)) h

/-- **Near the record of the broken chain, broken trajectories rest only at the critical points of
the boxes.** Let the critical points of `f` be isolated, and let `P (0, s, v₀)` be the chain broken
along the trajectory of a gluing tower, whose points on the levels `lv` record a broken trajectory
`u₀` from `p` to `q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`). Then every broken
trajectory `u` near `u₀`, in the space of broken trajectories from `p` to `q`, rests, strictly
between the levels of `q` and `p`, only at the critical points `D.c (j + 1)`, `j ≤ n`: this is the
hypothesis `hrest` of `IsGluingTower.mem_chainOrbits_of_runsAlongBrokenTrajectory`. -/
theorem IsGluingTower.eventually_exists_eq_c_of_brokenTrajectoryLevelPoint_eq
    (hisol : ∀ z ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 z, y ∈ criticalPoints 𝓘(ℝ, E) f → y = z)
    {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
    {v₀ : (D.B n).unstable} {p q : M} (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ∀ z ∈ criticalPoints 𝓘(ℝ, E) f, f z ∈ Ioo (f q) (f p) →
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f z) = z → ∃ j ≤ n, z = D.c (j + 1) := by
  filter_upwards [eventually_brokenTrajectoryLevelPoint_negGradientFlow_eq_imp g hf hisol
    hb.dense hb.mem_brokenTrajectorySpace] with u hu z hz hfz hL
  exact IsGluingTower.exists_eq_c_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq hb hz hfz
    (hu z hz hL)

end BoxChainData

end SymplecticGeometry

end
