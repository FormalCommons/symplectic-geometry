/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainLevelPoints
import TauCeti.Dynamics.Flow.Lyapunov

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
`u₀`, against itself: each of its points on a level in `[f q, f p]` is the point of `u₀` on that
level, and in each box `j` whose entrance point `e` and exit point `o` have `f e ≤ f p` and
`f q ≤ f o`, the chain enters on the stable set and leaves on the unstable set of `D.c (j + 1)`,
through which `u₀` passes. -/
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
  of_transitTime_eq_top j he ho _ := by
    -- Piece `j` of the chain at parameter `0` enters on the stable set of `D.c (j + 1)` and
    -- leaves on its unstable set.
    obtain ⟨hes, hos⟩ := (ht.isGluingChart.isParamChart.eq_zero_iff 0
      (fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩) s hb.s_mem v₀
        hb.v₀_mem_closedBall j).1 rfl
    have hce := Flow.le_of_mem_stableSet_of_antitone hes hf.continuous.continuousAt
      (antitone_negGradientFlow g hf _)
    have hoc := Flow.le_of_mem_unstableSet_of_antitone hos hf.continuous.continuousAt
      (antitone_negGradientFlow g hf _)
    exact ⟨hes, hos, IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq hb
      (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩))) ⟨ho.trans hoc, hce.trans he⟩⟩

end BoxChainData

end SymplecticGeometry

end
