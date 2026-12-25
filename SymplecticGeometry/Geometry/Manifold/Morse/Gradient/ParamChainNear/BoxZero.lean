/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainAlong
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainBase
import SymplecticGeometry.Dynamics.Flow.SuperlevelExit
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Level
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Entrance
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Piece
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Trajectory

/-!
# The gluing through several boxes: the chain through box `0` near the broken chain

Let `P` be the chart through `n + 1` boxes of the induction along a broken trajectory
(`SymplecticGeometry.BoxChainData.IsGluingTower`), `P (0, s, v₀)` the chain broken along that
trajectory, `u₀` the broken trajectory from `p` to `q` that it records, and let the entrance
point `e` of `P (0, s, v₀)` into box `0` be `(D.B 0).read (y₀, 0)`, with `p ≠ D.c 1`, so that the
broken trajectory starts above box `0`, and let `n > 0` or `q ≠ D.c 1`. Let the entrance disc of
box `0` be `SymplecticGeometry.BoxChainData.baseDisc`.

This file shows that every broken trajectory `u` near `u₀` gives a chain through box `0` alone, a
chain of `BoxChainData.paramChains` for the data of the tower, with a small box parameter, whose
entrance point is read in the base set `S₀` of the tower near `y₀` and whose exit point lies near
the exit point of `P (0, s, v₀)`, and which runs along the orbits of `u` against the piece of box
`0` of `P (0, s, v₀)` (`SymplecticGeometry.BoxChainData.RunsAlongBrokenTrajectory`).

The file also treats the case `p = D.c 1`, where the broken trajectory starts at the critical
point of box `0`. The first point and the entrance point of `P (0, s, v₀)` then lie at levels at
least `f p`, so the conditions on them are met by the chain with box parameter `0` that enters
box `0` at `(D.B 0).read (y₀, 0)`. Its exit point is the point of `u` on the level of the exit
point of `P (0, s, v₀)`, which lies in the unstable set of `D.c 1`, moved back a little along
its orbit so that box `0` reads it on its unstable factor
(`BoxChainData.exists_read_zero_eq_negGradientFlow_neg_mem_interior`,
`NegGradientBoxChart.eventually_exists_read_zero_eq_of_mem_unstableSet`).

The proof puts together:
* the entrance of `u` into box `0` on the slice of the tower
  (`BoxChainData.IsGluingTower.eventually_exists_brokenTrajectoryLevelPoint_readStable_mem`),
  stated for this file as
  `BoxChainData.IsGluingTower.eventually_exists_read_mem_orbit_entrance_zero`;
* the piece of box `0` from that entrance point with a small parameter, which is `0` exactly when
  `u` takes the time `∞` from the level of `e` to that of the exit point
  (`BoxChainData.IsGluingTower.exists_nhds_eventually_exists_mem_boxPieces`), and which is also a
  piece for the data of the tower (`BoxChainData.IsGluingTower.boxPieces_zero`);
* the first point of `P (0, s, v₀)` and its entrance point into box `0` lie on one orbit, and so
  do the points of `u` on their levels
  (`BoxChainData.IsGluingTower.eventually_brokenTrajectoryLevelPoint_fst_mem_orbit`).

## Main results

* `BoxChainData.IsGluingTower.eventually_brokenTrajectoryLevelPoint_fst_mem_orbit`: near `u₀`,
  the point of `u` on the level of the first point of `P (0, s, v₀)` lies on the orbit of its
  point on the level of the entrance point into box `0`.
* `BoxChainData.IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory`:
  near `u₀`, a chain through box `0` along the orbits of `u`.
* `BoxChainData.IsGluingTower.eventually_exists_read_mem_orbit_entrance_zero`: near `u₀`, a point
  of box `0` near `e`, on the orbit of the point of `u` on the level of `e`, read from a point of
  the base set `S₀` near `y₀`.
* `BoxChainData.IsGluingTower.eventually_exists_read_zero_mem_orbit_exit_zero`: when
  `p = D.c 1`, near `u₀`, a point of the unstable factor of box `0` near the exit point of
  `P (0, s, v₀)`, in the unstable set of `D.c 1` and on the orbit of the point of `u` on its level.
* `IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory_of_eq_c`:
  when `p = D.c 1`, near `u₀`, a chain through box `0` with box parameter `0` along the orbits
  of `u`.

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

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}

open Filter Metric Topology

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ} {ι : Type*} {lv : ι → ℝ}
  {ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀} {y₀ : (D.B 0).stable} {s : Y}
  {v₀ : (D.B n).unstable} {p q : M}

/-- **Near the broken chain, the first point and the entrance into box `0` stay on one orbit.**
Let the critical points of `f` be isolated, let `P (0, s, v₀)` be the chain broken along the
trajectory of a gluing tower, whose points on the levels `lv` record a broken trajectory `u₀`
from `p` to `q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`), and let `p ≠ D.c 1`. Then for
every broken trajectory `u` from `p` to `q` near `u₀` such that the level of the first point of
`P (0, s, v₀)` lies in `[f q, f p]`, the point of `u` on that level lies on the orbit of the point
of `u` on the level of the entrance point of `P (0, s, v₀)` into box `0`. -/
theorem IsGluingTower.eventually_brokenTrajectoryLevelPoint_fst_mem_orbit
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hp : p ≠ D.c 1) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      f (P (0, s, v₀)).1 ∈ Icc (f q) (f p) →
        (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (P (0, s, v₀)).1) ∈
          (negGradientFlow g hf).orbit ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 0).1)) := by
  set φ := negGradientFlow g hf
  -- The flow moves every point of the orbit of `(D.B 0).read (y₀, 0)`, which runs from `p` to
  -- `D.c 1`.
  have hanti : ∀ z ∈ φ.orbit ((D.B 0).read (y₀, 0)), StrictAnti fun t ↦ f (φ t z) := by
    intro z hz
    obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 hz
    exact strictAnti_negGradientFlow_of_mem_unstableSet_inter_stableSet g hf hp
      (Flow.isInvariant_unstableSet_inter_stableSet φ _ _ t
        ⟨hb.p_eq_or.resolve_left hp, hb.read_mem_stableSet⟩)
  -- For two points `z₁` and `φ τ z₁` of that orbit, the transit time of `u₀` between their levels
  -- is finite, hence so is that of `u`, and the points of `u` on these levels lie on one orbit.
  have key : ∀ z₁ ∈ φ.orbit ((D.B 0).read (y₀, 0)), ∀ τ : ℝ, f z₁ ∈ Icc (f q) (f p) →
      f (φ τ z₁) < f z₁ →
      ∀ᶠ u in 𝓝[φ.brokenTrajectorySpace f lv p q]
          D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
        φ.brokenTrajectoryLevelPoint f p q ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u
            (f (φ τ z₁)) ∈
          φ.orbit (φ.brokenTrajectoryLevelPoint f p q ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u
            (f z₁)) := by
    intro z₁ hz₁ τ hI hlt
    have hval : φ.brokenTrajectoryTransitTime f p q ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv)
        (D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p)) (f z₁) (f (φ τ z₁)) =
        ENNReal.ofReal τ := by
      rw [Flow.brokenTrajectoryTransitTime_def,
        IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq hb (Or.inl hz₁) hI]
      exact Flow.exitTime_preimage_Ici_apply_flow (hanti z₁ hz₁) τ
    have hcont := continuousOn_brokenTrajectoryTransitTime_negGradientFlow g hf hisol hb.dense hI
      hlt _ hb.mem_brokenTrajectorySpace
    rw [ContinuousWithinAt, hval] at hcont
    filter_upwards [hcont.eventually_ne ENNReal.ofReal_ne_top, self_mem_nhdsWithin] with u hT hu
    rw [brokenTrajectoryLevelPoint_negGradientFlow_eq_flow_transitTime g hf hb.dense hu hI hlt.le
      hT]
    exact (Flow.mem_orbit_iff _).2 ⟨_, rfl⟩
  by_cases hI : f (P (0, s, v₀)).1 ∈ Icc (f q) (f p)
  swap
  · exact Eventually.of_forall fun _ h ↦ absurd h hI
  have hτ := hb.followsFlow.entrance_zero
  have hfeI : f ((P (0, s, v₀)).2.2 0).1 ∈ Icc (f q) (f p) :=
    ⟨hb.le_entrance 0, (hb.entrance_zero_mem_Ioo hp).2.le⟩
  rcases lt_trichotomy (f ((P (0, s, v₀)).2.2 0).1) (f (P (0, s, v₀)).1) with hlt | heq | hgt
  · filter_upwards [key _ hb.fst_mem_orbit _ hI (by rwa [← hτ])] with u hu _
    rw [← hτ, ← Flow.orbit_eq_iff] at hu
    rw [hu]
    exact Flow.mem_orbit_self _ _
  · rw [heq]
    exact Eventually.of_forall fun _ _ ↦ Flow.mem_orbit_self _ _
  · have hx₁ : φ (-({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).T 0)
        ((P (0, s, v₀)).2.2 0).1 = (P (0, s, v₀)).1 := by
      rw [hτ, Flow.map_neg_apply_map]
    filter_upwards [key _ hb.entrance_zero_mem_orbit _ hfeI (by rwa [hx₁])] with u hu _
    rwa [hx₁] at hu

/-- **Near the broken chain, an entrance point into box `0` on the slice of the tower.** Let the
critical points of `f` be isolated, let `P (0, s, v₀)` be the chain broken along the trajectory
of a gluing tower, whose points on the levels `lv` record a broken trajectory `u₀` from `p` to `q`
(`BoxChainData.IsGluingTower.IsBrokenChainRecord`), with `p ≠ D.c 1` and the entrance point `e` of
`P (0, s, v₀)` into box `0` equal to `(D.B 0).read (y₀, 0)`. Let the velocity of the stable
coordinate along the orbit of `e` be nonzero at `e`, `H₀` a complement of its line, the base set
`S₀` of the tower a neighbourhood of `y₀` in the slice `y₀ + H₀` contained in the closed ball of
radius `D.r 0`, and `0 < D.ρ₀ 0 ≤ D.r 0`.

Then for every neighbourhood `N'` of `e` and every neighbourhood `N` of `y₀`, every broken
trajectory `u` from `p` to `q` near `u₀` has, on the orbit of its point on the level of `e`, a
point `(D.B 0).read z` in `N'`, with `z` in the box of radius `D.r 0`, `‖z.2‖ ≤ D.ρ₀ 0` and
`z.1 ∈ S₀ ∩ N`. -/
theorem IsGluingTower.eventually_exists_read_mem_orbit_entrance_zero
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hp : p ≠ D.c 1) (he₀ : ((P (0, s, v₀)).2.2 0).1 = (D.B 0).read (y₀, 0))
    (hd : deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠
      0)
    {H₀ : Submodule ℝ (D.B 0).stable}
    (hH₀ : IsCompl (ℝ ∙ deriv (fun t ↦
      (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀)
    (hS₀ : S₀ ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀) (hS₀r : S₀ ⊆ closedBall 0 (D.r 0))
    (hρ₀ : 0 < D.ρ₀ 0) (hρ₀r : D.ρ₀ 0 ≤ D.r 0) {N' : Set M}
    (hN' : N' ∈ 𝓝 ((P (0, s, v₀)).2.2 0).1) {N : Set (D.B 0).stable} (hN : N ∈ 𝓝 y₀) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ∃ z ∈ closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ closedBall (0 : (D.B 0).unstable) (D.r 0),
        ‖z.2‖ ≤ D.ρ₀ 0 ∧ (D.B 0).read z ∈ N' ∧
        (D.B 0).read z ∈ (negGradientFlow g hf).orbit
          ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 0).1)) ∧
        z.1 ∈ S₀ ∩ N := by
  have hr : 0 < D.r 0 := hρ₀.trans_le hρ₀r
  have hread : MapsTo (D.B 0).addL
      (closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ closedBall (0 : (D.B 0).unstable) (D.r 0))
      (D.B 0).q.target :=
    ht.r_zero ▸ ht.mapsTo_addL (Nat.zero_le n)
  have hy₀ : y₀ ∈ S₀ := mem_of_mem_nhdsWithin (by simp) hS₀
  have hy₀t : (D.B 0).addL (y₀, 0) ∈ (D.B 0).q.target :=
    hread ⟨hS₀r hy₀, mem_closedBall_self hr.le⟩
  -- Near `e`, the points are in `N'` and their unstable coordinate is small.
  have h2 : Tendsto (D.B 0).readUnstable (𝓝 ((D.B 0).read (y₀, 0))) (𝓝 0) := by
    have h := (continuous_snd.tendsto _).comp ((D.B 0).tendsto_addLEquiv_symm_q_read hy₀t)
    simpa only [Function.comp_def, NegGradientBoxChart.addLEquiv_symm_q] using h
  have hU : ∀ᶠ z in 𝓝 ((D.B 0).read (y₀, 0)), z ∈ N' ∧ ‖(D.B 0).readUnstable z‖ < D.ρ₀ 0 :=
    (eventually_mem_set.2 (he₀ ▸ hN')).and
      (h2.norm.eventually (gt_mem_nhds (by rwa [norm_zero])))
  filter_upwards [IsGluingTower.eventually_exists_brokenTrajectoryLevelPoint_readStable_mem hb
    hisol (he₀ ▸ (hb.entrance_zero_mem_Ioo hp).2.le) hy₀t hd hH₀ hS₀ one_pos hU hN] with u hσ
  rw [← he₀] at hσ
  obtain ⟨σ, -, ⟨hxN, hxρ⟩, hxsrc, hxS⟩ := hσ
  set φ := negGradientFlow g hf
  set pe := φ.brokenTrajectoryLevelPoint f p q ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u
    (f ((P (0, s, v₀)).2.2 0).1)
  -- The point `φ σ pe` of the orbit of the point `pe` of `u` on the level of `e`, read from `z`.
  have hreadz := (D.B 0).read_readStable_readUnstable hxsrc
  refine ⟨((D.B 0).readStable (φ σ pe), (D.B 0).readUnstable (φ σ pe)),
    ⟨hS₀r hxS.1, mem_closedBall_zero_iff.2 (hxρ.le.trans hρ₀r)⟩, hxρ.le, ?_, ?_, hxS⟩
  · rw [hreadz]
    exact hxN
  · rw [hreadz]
    exact (Flow.mem_orbit_iff _).2 ⟨σ, rfl⟩

/-- **Near the broken chain, a chain through box `0` along a broken trajectory that starts above
box `0`.** Let the critical points of `f` be isolated, let `P (0, s, v₀)` be the chain broken
along the trajectory of a gluing tower `ht`, whose points on the levels `lv` record a broken
trajectory `u₀` from `p` to `q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`), and let
`D'` be the data `D` with the fields `ρ₀`, `r`, `T` of the tower. Assume:
* `p ≠ D.c 1`, and the entrance point `e` of `P (0, s, v₀)` into box `0` is
  `(D.B 0).read (y₀, 0)`, as `BoxChainData.exists_isParamChart_of_brokenChain` gives it;
* the chain passes through more than one box, or `q ≠ D.c 1`; the case `n = 0`, `q = D.c 1`,
  where the exit point of `P (0, s, v₀)` lies below `f q`, is left to issue #26399;
* the entrance disc of box `0` is `BoxChainData.baseDisc`;
* the velocity of the stable coordinate along the orbit of `e` is nonzero at `e`, `H₀` is a
  complement of its line, and the base set `S₀` of the tower is a neighbourhood of `y₀` in the
  slice `y₀ + H₀`, contained in the closed ball of radius `D.r 0`;
* `D.Φ` reads the flow in the boxes (`BoxChainData.ReadsFlow`), `0 < D.ρ₀ 0 ≤ D.r 0`, `D.c 1` is
  a nondegenerate critical point, and the points of the box of radius `D.r 0` whose reading lies
  in the stable, resp. unstable, set of `D.c 1` lie on the stable, resp. unstable, factor.

Then for all `a, δ > 0`, every neighbourhood `V` of the exit point `o` of `P (0, s, v₀)` from
box `0` and every neighbourhood `N` of `y₀`, every broken trajectory `u` from `p` to `q` near `u₀`
has a chain `c` through box `0` in `D'.paramChains Γ (Icc 0 a) 1` with box parameter `< δ`, whose
entrance point is read in `S₀ ∩ N`, whose exit point lies in `V`, and which runs along the orbits
of `u` against the piece of box `0` of `P (0, s, v₀)` (`BoxChainData.RunsAlongBrokenTrajectory`).
-/
theorem IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hp : p ≠ D.c 1) (he₀ : ((P (0, s, v₀)).2.2 0).1 = (D.B 0).read (y₀, 0))
    (hnq : 0 < n ∨ q ≠ D.c 1) (hΓ : Γ 0 = D.baseDisc)
    (hd : deriv (fun t ↦ (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0 ≠
      0)
    {H₀ : Submodule ℝ (D.B 0).stable}
    (hH₀ : IsCompl (ℝ ∙ deriv (fun t ↦
      (D.B 0).readStable (negGradientFlow g hf t ((D.B 0).read (y₀, 0)))) 0) H₀)
    (hS₀ : S₀ ∈ 𝓝[{y | y - y₀ ∈ H₀}] y₀) (hS₀r : S₀ ⊆ closedBall 0 (D.r 0))
    (hΦ : D.ReadsFlow) (hρ₀ : 0 < D.ρ₀ 0) (hρ₀r : D.ρ₀ 0 ≤ D.r 0)
    (hnd : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f (D.c 1))
    (hSt : ∀ y ∈ closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ
        closedBall (0 : (D.B 0).unstable) (D.r 0),
      (D.B 0).read y ∈ (negGradientFlow g hf).stableSet (D.c 1) → y.2 = 0)
    (hUn : ∀ y ∈ closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ
        closedBall (0 : (D.B 0).unstable) (D.r 0),
      (D.B 0).read y ∈ (negGradientFlow g hf).unstableSet (D.c 1) → y.1 = 0)
    {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) {V : Set M} (hV : V ∈ 𝓝 ((P (0, s, v₀)).2.2 0).2)
    {N : Set (D.B 0).stable} (hN : N ∈ 𝓝 y₀) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ∃ c : Chains M 1,
        c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a) 1 ∧
        c.2.1 0 < δ ∧ (D.B 0).readStable (c.2.2 0).1 ∈ S₀ ∩ N ∧ (c.2.2 0).2 ∈ V ∧
        D.RunsAlongBrokenTrajectory
          (((P (0, s, v₀)).1, fun _ ↦ (P (0, s, v₀)).2.1 0, fun _ ↦ (P (0, s, v₀)).2.2 0) :
            Chains M 1) lv p q u c := by
  set φ := negGradientFlow g hf
  have hr : 0 < D.r 0 := hρ₀.trans_le hρ₀r
  have hread : MapsTo (D.B 0).addL
      (closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ closedBall (0 : (D.B 0).unstable) (D.r 0))
      (D.B 0).q.target :=
    ht.r_zero ▸ ht.mapsTo_addL (Nat.zero_le n)
  have hy₀r : ‖y₀‖ ≤ D.r 0 :=
    mem_closedBall_zero_iff.1 (hS₀r (mem_of_mem_nhdsWithin (by simp) hS₀))
  -- The broken chain leaves box `0` at a point read on the unstable factor.
  have hmem0 : ((0 : Fin (n + 1) → ℝ), s, v₀) ∈ (univ.pi fun _ ↦ Icc 0 a₀) ×ˢ
      (S ×ˢ closedBall (0 : (D.B n).unstable)
        (({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).r n)) :=
    ⟨fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩, hb.s_mem, hb.v₀_mem_closedBall⟩
  have hτP : (P (0, s, v₀)).2.1 = 0 := ht.isGluingChart.isParamChart.snd_fst _ hmem0
  obtain ⟨v₁, hv₁, hP0⟩ := BoxChainData.exists_apply_eq_of_mem_paramChains _
    (ht.isGluingChart.isParamChart.mem_paramChains _ hmem0) (j := 0) (by rw [hτP, Pi.zero_apply])
  have hfe := hb.entrance_zero_mem_Ioo hp
  have hoq := hb.exit_zero_mem_Ico hnq
  have hc : f (D.c 1) ∈ Ioo (f ((P (0, s, v₀)).2.2 0).2) (f ((P (0, s, v₀)).2.2 0).1) :=
    ⟨hoq.2, hfe.1⟩
  obtain ⟨N', hN', hpiece⟩ := ht.exists_nhds_eventually_exists_mem_boxPieces hb hisol hΦ 0 hr
    (ht.r_zero ▸ ht.isBoxFlow (Nat.zero_le n)) hread hnd hSt hUn hfe.2.le hoq.1 hc hy₀r he₀
    (hb.entrance_mem_stableSet 0) ((mem_closedBall_zero_iff.1 hv₁).trans (ht.r_le 0))
    (congrArg Prod.snd hP0) (hb.exit_mem_unstableSet 0) (lt_min ha hδ) hV
  filter_upwards [ht.eventually_exists_read_mem_orbit_entrance_zero hb hisol hp he₀ hd hH₀ hS₀
      hS₀r hρ₀ hρ₀r hN' hN, hpiece,
    IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff hb hisol 0
      hfe.2.le hoq.1 hc,
    IsGluingTower.eventually_brokenTrajectoryLevelPoint_fst_mem_orbit hb hisol hp]
    with u ⟨z, hzK, hzρ, hzN, hzo, hzS⟩ hpiece hiff hfst
  obtain ⟨b, y, hb0, hbδ, hbT, hyV, hyo, hb0S, hp'⟩ := hpiece z hzK hzρ hzN hzo (fun _ ↦ z.1) rfl
  -- The first point of the chain, and its entrance disc of box `0`, the constant disc `z.1`.
  set x₀ := φ (-T 0) ((D.B 0).read z) with hx₀
  have hx₀e : φ (T 0) x₀ = (D.B 0).read z := Flow.map_apply_map_neg _ _ _
  have hγ : ∀ (τ : Fin 0 → ℝ) (p' : Fin 0 → M × M) (t : ℝ),
      Γ 0 x₀ τ p' t = fun _ ↦ z.1 := by
    intro τ p' t
    rw [hΓ, D.baseDisc_eq_of_negGradientFlow_eq_read (hread hzK) (by rw [← ht.T_zero, hx₀e])]
  refine ⟨(x₀, fun _ ↦ b, fun _ ↦ ((D.B 0).read z, y)), (mem_pieceChains_succ _).2
      ⟨mem_pieceChains_zero _ _, ⟨hb0, (hbδ.trans_le (min_le_left _ _)).le⟩, ?_,
        by rw [chainEnd_zero]; exact hx₀e.symm⟩,
      hbδ.trans_le (min_le_right _ _), by rwa [(D.B 0).readStable_read (hread hzK)], hyV,
      ⟨fun hI ↦ ?_, fun _ _ ↦ hzo, fun _ _ ↦ hyo, fun j _ _ hT ↦ ?_⟩⟩
  · dsimp only
    rw [hγ, ht.boxPieces_zero]
    exact hp'
  · -- The first point lies on the orbit of the point of `u` on the level of that of the chain.
    have h1 := hfst hI
    rw [← Flow.orbit_eq_iff] at h1
    rw [h1, ← (Flow.orbit_eq_iff _).2 hzo, hx₀]
    exact (Flow.mem_orbit_iff _).2 ⟨_, rfl⟩
  · obtain rfl := Subsingleton.elim j 0
    exact ⟨(hb0S (hbT.2 hT)).1, (hb0S (hbT.2 hT)).2, hiff.1 hT⟩

/-- **Near the broken chain, a broken trajectory from the critical point of box `0` leaves the box
on its unstable factor.** Let the critical points of `f` be isolated, and let `P (0, s, v₀)` be
the chain broken along the trajectory of a gluing tower, whose points on the levels `lv` record a
broken trajectory `u₀` from `p = D.c 1` to `q`
(`BoxChainData.IsGluingTower.IsBrokenChainRecord`). Let `D.Φ` read the flow in the boxes
(`BoxChainData.ReadsFlow`), `0 < D.r 0`, and let the points of the box of radius `D.r 0` whose
reading lies in the unstable set of `D.c 1` lie on the unstable factor.

Then for every neighbourhood `V` of the exit point `o` of `P (0, s, v₀)` from box `0`, every
broken trajectory `u` from `p` to `q` near `u₀` has a point `(D.B 0).read (0, w)`, `‖w‖ ≤ D.r 0`,
in `V` and in the unstable set of `D.c 1`, which lies on the orbit of the point of `u` on the
level of `o` when that level lies in `[f q, f p]`. -/
theorem IsGluingTower.eventually_exists_read_zero_mem_orbit_exit_zero
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hp : p = D.c 1) (hΦ : D.ReadsFlow) (hr : 0 < D.r 0)
    (hUn : ∀ y ∈ closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ
        closedBall (0 : (D.B 0).unstable) (D.r 0),
      (D.B 0).read y ∈ (negGradientFlow g hf).unstableSet (D.c 1) → y.1 = 0)
    {V : Set M} (hV : V ∈ 𝓝 ((P (0, s, v₀)).2.2 0).2) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ∃ w ∈ closedBall (0 : (D.B 0).unstable) (D.r 0), (D.B 0).read (0, w) ∈ V ∧
        (D.B 0).read (0, w) ∈ (negGradientFlow g hf).unstableSet (D.c 1) ∧
        (f ((P (0, s, v₀)).2.2 0).2 ∈ Icc (f q) (f p) →
          (D.B 0).read (0, w) ∈ (negGradientFlow g hf).orbit
            ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
              ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f ((P (0, s, v₀)).2.2 0).2))) := by
  subst hp
  set φ := negGradientFlow g hf
  have hread : MapsTo (D.B 0).addL
      (closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ closedBall (0 : (D.B 0).unstable) (D.r 0))
      (D.B 0).q.target :=
    ht.r_zero ▸ ht.mapsTo_addL (Nat.zero_le n)
  have hcrit : D.c 1 ∈ criticalPoints 𝓘(ℝ, E) f := hb.c_mem_criticalPoints 0 (Nat.zero_le n)
  -- The broken chain leaves box `0` at a point `(D.B 0).read (0, v₁)` of the unstable factor.
  have hmem0 : ((0 : Fin (n + 1) → ℝ), s, v₀) ∈ (univ.pi fun _ ↦ Icc 0 a₀) ×ˢ
      (S ×ˢ closedBall (0 : (D.B n).unstable)
        (({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).r n)) :=
    ⟨fun _ _ ↦ ⟨le_rfl, ht.isGluingChart.isParamChart.pos.le⟩, hb.s_mem, hb.v₀_mem_closedBall⟩
  have hτP : (P (0, s, v₀)).2.1 = 0 := ht.isGluingChart.isParamChart.snd_fst _ hmem0
  obtain ⟨v₁, hv₁, hP0⟩ := BoxChainData.exists_apply_eq_of_mem_paramChains _
    (ht.isGluingChart.isParamChart.mem_paramChains _ hmem0) (j := 0) (by rw [hτP, Pi.zero_apply])
  have ho : ((P (0, s, v₀)).2.2 0).2 = (D.B 0).read (0, v₁) := congrArg Prod.snd hP0
  have hv₁r : ‖v₁‖ ≤ r 0 := mem_closedBall_zero_iff.1 hv₁
  -- Flowing back a little, a point `(D.B 0).read (0, v')` with `‖v'‖ < D.r 0` on the orbit of the
  -- exit point, with `V` still a neighbourhood of it.
  obtain ⟨σ, v', hv'r, hv'eq, hv'V⟩ : ∃ σ : ℝ, ∃ v' : (D.B 0).unstable, ‖v'‖ < D.r 0 ∧
      (D.B 0).read (0, v') = φ (-σ) ((P (0, s, v₀)).2.2 0).2 ∧ V ∈ 𝓝 ((D.B 0).read (0, v')) := by
    by_cases hv0 : v₁ = 0
    · refine ⟨0, v₁, lt_of_eq_of_lt (norm_eq_zero.2 hv0) hr,
        by rw [neg_zero, Flow.map_zero_apply, ho], ho ▸ hV⟩
    · obtain ⟨σ, -, v', hlt, heq, hint⟩ := D.exists_read_zero_eq_negGradientFlow_neg_mem_interior
        hΦ (ht.r_le 0) (ht.isBoxFlow (Nat.zero_le n)) hv₁r hv0 (ho ▸ hV)
      exact ⟨σ, v', hlt.trans_le (hv₁r.trans (ht.r_le 0)), by rw [heq, ho],
        mem_interior_iff_mem_nhds.1 hint⟩
  have hov : φ (-σ) ((P (0, s, v₀)).2.2 0).2 ∈ φ.unstableSet (D.c 1) :=
    Flow.isInvariant_unstableSet _ _ (-σ) (hb.exit_mem_unstableSet 0)
  have hL : ∀ u, φ.brokenTrajectoryLevelPoint f (D.c 1) q
      ((lv ⁻¹' Ioo (f q) (f (D.c 1))).domRestrict lv) u (f (D.c 1)) = D.c 1 :=
    fun _ ↦ Flow.brokenTrajectoryLevelPoint_of_apply_le le_rfl
  by_cases hnq : 0 < n ∨ q ≠ D.c 1
  · -- The point of `u` on the level of the exit point comes from `D.c 1` and tends to the exit
    -- point; flowed back by `σ`, it is read on the unstable factor.
    have hqo := hb.lt_exit_zero hnq
    have hoc := (hb.exit_zero_mem_Ico hnq).2
    have hoI : f ((P (0, s, v₀)).2.2 0).2 ∈ Icc (f q) (f (D.c 1)) := ⟨hqo.le, hoc.le⟩
    have hz : ((P (0, s, v₀)).2.2 0).2 ∈ φ.orbit ((D.B 0).read (y₀, 0)) ∨
        (∃ j < n, ((P (0, s, v₀)).2.2 0).2 ∈ φ.orbit (x j)) ∨
        ((P (0, s, v₀)).2.2 0).2 ∈ φ.orbit ((D.B n).read (0, v₀)) ∨
        ∃ j ≤ n, D.c (j + 1) = ((P (0, s, v₀)).2.2 0).2 := by
      rcases hb.exit_zero_mem_orbit with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
    have htend := ((φ.continuous (continuous_const (y := -σ)) continuous_id).tendsto
      ((P (0, s, v₀)).2.2 0).2).comp
      (IsGluingTower.tendsto_brokenTrajectoryLevelPoint_chainLevelPoints hb hisol hz hoI)
    rw [id, ← hv'eq] at htend
    have hunst := eventually_brokenTrajectoryLevelPoint_negGradientFlow_mem_unstableSet g hf hisol
      hb.dense hb.mem_brokenTrajectorySpace hcrit hoI hoc fun q' hq'c hq' hfq' ↦ by
        obtain ⟨j, hj, rfl⟩ :=
          IsGluingTower.exists_eq_c_of_brokenTrajectoryLevelPoint_chainLevelPoints_eq hb hq'c
            ⟨hqo.trans_le hfq'.1, hfq'.2⟩ hq'
        rcases Nat.eq_zero_or_pos j with rfl | hj0
        · exact lt_irrefl _ hfq'.2
        · exact (hb.c_lt_exit_zero hj hj0).not_ge hfq'.1
    filter_upwards [hunst, htend.eventually hv'V,
      htend.eventually ((D.B 0).eventually_exists_read_zero_eq_of_mem_unstableSet hread hUn hv'r)]
      with u hu hV' hR
    have hyu := Flow.isInvariant_unstableSet _ _ (-σ) (hu (hL u))
    obtain ⟨w, hw, hweq⟩ := hR hyu
    exact ⟨w, hw, hweq ▸ hV', hweq ▸ hyu, fun _ ↦ hweq ▸ (Flow.mem_orbit_iff _).2 ⟨-σ, rfl⟩⟩
  · -- A chain through box `0` alone that ends at `D.c 1 = q`: the exit level lies in
    -- `[f q, f p]` only if the exit point is `D.c 1`.
    push Not at hnq
    obtain ⟨-, rfl⟩ := hnq
    refine Eventually.of_forall fun u ↦ ⟨v', mem_closedBall_zero_iff.2 hv'r.le,
      mem_of_mem_nhds hv'V, hv'eq ▸ hov, fun hoI ↦ ?_⟩
    have hoe : ((P (0, s, v₀)).2.2 0).2 = D.c 1 :=
      eq_of_mem_unstableSet_of_le_negGradientFlow g hf (hb.exit_mem_unstableSet 0) hoI.1
    rw [hv'eq, hoe, negGradientFlow_eq_self g hf hcrit, hL u]
    exact Flow.mem_orbit_self _ _

/-- **Near the broken chain, a chain through box `0` along a broken trajectory that starts at the
critical point of box `0`.** Let the critical points of `f` be isolated, let `P (0, s, v₀)` be the
chain broken along the trajectory of a gluing tower `ht`, whose points on the levels `lv` record a
broken trajectory `u₀` from `p` to `q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`), and
let `D'` be the data `D` with the fields `ρ₀`, `r`, `T` of the tower. Assume:
* `p = D.c 1`, so that the broken trajectory starts at the critical point of box `0`, and the
  entrance disc of box `0` is `BoxChainData.baseDisc`, with `‖y₀‖ ≤ D.r 0`;
* `D.Φ` reads the flow in the boxes (`BoxChainData.ReadsFlow`), `0 < D.r 0`, and the points of
  the box of radius `D.r 0` whose reading lies in the unstable set of `D.c 1` lie on the unstable
  factor.

Then for all `a ≥ 0` and every neighbourhood `V` of the exit point `o` of `P (0, s, v₀)` from
box `0`, every broken trajectory `u` from `p` to `q` near `u₀` has a chain `c` through box `0` in
`D'.paramChains Γ (Icc 0 a) 1` with box parameter `0`, whose entrance point is
`(D.B 0).read (y₀, 0)`, whose exit point lies in `V` and in the unstable set of `D.c 1`, and
which runs along the orbits of `u` against the piece of box `0` of `P (0, s, v₀)`
(`BoxChainData.RunsAlongBrokenTrajectory`). The entrance point of `P (0, s, v₀)` need not be
`(D.B 0).read (y₀, 0)`: it lies on its orbit, at a level at least `f p`. -/
theorem IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory_of_eq_c
    (hb : ht.IsBrokenChainRecord y₀ s v₀ lv p q)
    (hisol : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, ∀ᶠ y in 𝓝 q, y ∈ criticalPoints 𝓘(ℝ, E) f → y = q)
    (hp : p = D.c 1) (hΓ : Γ 0 = D.baseDisc) (hy₀ : ‖y₀‖ ≤ D.r 0) (hΦ : D.ReadsFlow)
    (hr : 0 < D.r 0)
    (hUn : ∀ y ∈ closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ
        closedBall (0 : (D.B 0).unstable) (D.r 0),
      (D.B 0).read y ∈ (negGradientFlow g hf).unstableSet (D.c 1) → y.1 = 0)
    {a : ℝ} (ha : 0 ≤ a) {V : Set M} (hV : V ∈ 𝓝 ((P (0, s, v₀)).2.2 0).2) :
    ∀ᶠ u in 𝓝[(negGradientFlow g hf).brokenTrajectorySpace f lv p q]
        D.chainLevelPoints (P (0, s, v₀)) lv (f q) (f p),
      ∃ c : Chains M 1,
        c ∈ ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ (Icc 0 a) 1 ∧
        c.2.1 0 = 0 ∧ (c.2.2 0).1 = (D.B 0).read (y₀, 0) ∧ (c.2.2 0).2 ∈ V ∧
        (c.2.2 0).2 ∈ (negGradientFlow g hf).unstableSet (D.c 1) ∧
        D.RunsAlongBrokenTrajectory
          (((P (0, s, v₀)).1, fun _ ↦ (P (0, s, v₀)).2.1 0, fun _ ↦ (P (0, s, v₀)).2.2 0) :
            Chains M 1) lv p q u c := by
  filter_upwards [ht.eventually_exists_read_zero_mem_orbit_exit_zero hb hisol hp hΦ hr hUn hV]
    with u ⟨w, hw, hwV, hwU, hwo⟩
  subst hp
  set φ := negGradientFlow g hf
  set z := (D.B 0).read (y₀, 0)
  have hread : MapsTo (D.B 0).addL
      (closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ closedBall (0 : (D.B 0).unstable) (D.r 0))
      (D.B 0).q.target :=
    ht.r_zero ▸ ht.mapsTo_addL (Nat.zero_le n)
  have hzK : (y₀, (0 : (D.B 0).unstable)) ∈
      closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ closedBall (0 : (D.B 0).unstable) (D.r 0) :=
    ⟨mem_closedBall_zero_iff.2 hy₀, mem_closedBall_self hr.le⟩
  -- A point of the orbit of `z` at a level at most `f (D.c 1)` is `D.c 1`, and so is the point
  -- of `u` on its level: then the orbit of `z` is that of the point of `u`.
  have horb : ∀ y ∈ φ.orbit z, f y ≤ f (D.c 1) →
      φ.orbit z = φ.orbit (φ.brokenTrajectoryLevelPoint f (D.c 1) q
        ((lv ⁻¹' Ioo (f q) (f (D.c 1))).domRestrict lv) u (f y)) := by
    intro y hy hle
    obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 hy
    have hyc := eq_of_mem_stableSet_of_le_negGradientFlow g hf
      (Flow.isInvariant_stableSet _ _ t hb.read_mem_stableSet) hle
    rw [hyc, Flow.brokenTrajectoryLevelPoint_of_apply_le le_rfl, ← hyc, Flow.orbit_eq_iff]
    exact (Flow.mem_orbit_iff _).2 ⟨-t, Flow.map_neg_apply_map _ _ _⟩
  -- The first point of the chain, and its entrance disc of box `0`, the constant disc `y₀`.
  set x₀ := φ (-T 0) z with hx₀
  have hx₀e : φ (T 0) x₀ = z := Flow.map_apply_map_neg _ _ _
  have hγ : ∀ (τ : Fin 0 → ℝ) (p' : Fin 0 → M × M) (t : ℝ),
      Γ 0 x₀ τ p' t = fun _ ↦ y₀ := by
    intro τ p' t
    rw [hΓ, D.baseDisc_eq_of_negGradientFlow_eq_read (hread hzK) (by rw [← ht.T_zero, hx₀e])]
  refine ⟨(x₀, fun _ ↦ 0, fun _ ↦ (z, (D.B 0).read (0, w))), (mem_pieceChains_succ _).2
      ⟨mem_pieceChains_zero _ _, ⟨le_rfl, ha⟩, ?_, by rw [chainEnd_zero]; exact hx₀e.symm⟩,
      rfl, rfl, hwV, hwU,
      ⟨fun hI ↦ ?_, fun _ hI ↦ ?_, fun _ hI ↦ hwo hI, fun j _ _ _ ↦ ?_⟩⟩
  · dsimp only
    rw [hγ, ht.boxPieces_zero, D.boxPieces_of_nonpos le_rfl]
    exact ⟨w, hw, mem_univ _, rfl⟩
  · -- The first point of `P (0, s, v₀)` lies on the orbit of `z`, at a level at least `f p`.
    rw [← horb _ hb.fst_mem_orbit hI.2, hx₀]
    exact (Flow.mem_orbit_iff _).2 ⟨_, rfl⟩
  · -- So does its entrance point into box `0`.
    rw [← horb _ hb.entrance_zero_mem_orbit hI.2]
    exact Flow.mem_orbit_self _ _
  · obtain rfl := Subsingleton.elim j 0
    exact ⟨hb.read_mem_stableSet, hwU, Flow.brokenTrajectoryLevelPoint_of_apply_le le_rfl⟩

end BoxChainData

end SymplecticGeometry

end
