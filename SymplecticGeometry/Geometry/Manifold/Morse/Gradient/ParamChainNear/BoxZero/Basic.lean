/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainAlong
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainBase
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Entrance
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainNear.Piece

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

The case `p = D.c 1`, where the broken trajectory starts at the critical point of box `0`, is in
`BoxZero/Start.lean`, and the case `n = 0`, `q = D.c 1`, where it ends there, in
`BoxZero/End.lean`.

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
* `BoxChainData.IsGluingTower.mem_paramChains_one_and_fst_mem_orbit`: the chain through box `0`
  from a piece of box `0` along `BoxChainData.baseDisc`, with its first point on the orbit of the
  point of `u` on the level of the first point of `P (0, s, v₀)`; all the chains of this file, of
  `BoxZero/Start.lean` and of `BoxZero/End.lean` are built this way.
* `BoxChainData.IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory`:
  near `u₀`, a chain through box `0` along the orbits of `u`.
* `BoxChainData.IsGluingTower.eventually_exists_read_mem_orbit_entrance_zero`: near `u₀`, a point
  of box `0` near `e`, on the orbit of the point of `u` on the level of `e`, read from a point of
  the base set `S₀` near `y₀`.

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
  by_cases hI : f (P (0, s, v₀)).1 ∈ Icc (f q) (f p)
  swap
  · exact Eventually.of_forall fun _ h ↦ absurd h hI
  have hτ := hb.followsFlow.entrance_zero
  have hfeI : f ((P (0, s, v₀)).2.2 0).1 ∈ Icc (f q) (f p) :=
    ⟨hb.le_entrance 0, (hb.entrance_zero_mem_Ioo hp).2.le⟩
  rcases lt_trichotomy (f ((P (0, s, v₀)).2.2 0).1) (f (P (0, s, v₀)).1) with hlt | heq | hgt
  · filter_upwards [IsGluingTower.eventually_brokenTrajectoryLevelPoint_flow_mem_orbit hb hisol
      (Or.inl hb.fst_mem_orbit) hI (by rwa [← hτ])] with u hu _
    rw [← hτ, ← Flow.orbit_eq_iff] at hu
    rw [hu]
    exact Flow.mem_orbit_self _ _
  · rw [heq]
    exact Eventually.of_forall fun _ _ ↦ Flow.mem_orbit_self _ _
  · have hx₁ : negGradientFlow g hf
        (-({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).T 0)
        ((P (0, s, v₀)).2.2 0).1 = (P (0, s, v₀)).1 := by
      rw [hτ, Flow.map_neg_apply_map]
    filter_upwards [IsGluingTower.eventually_brokenTrajectoryLevelPoint_flow_mem_orbit hb hisol
      (Or.inl hb.entrance_zero_mem_orbit) hfeI (by rwa [hx₁])] with u hu _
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

variable (ht) in
include ht in
/-- **The chain through box `0` from a point of box `0`, with its first point on an orbit of the
broken trajectory.** Let `ht` be a gluing tower whose entrance disc of box `0` is
`BoxChainData.baseDisc`, let `D'` be the data `D` with the fields `ρ₀`, `r`, `T` of the tower, let
`z` lie in the box of radius `D.r 0`, and let `((D.B 0).read z, y)` be a piece of box `0` for `D`
with parameter `b ∈ I` along the constant disc `z.1`. Let `(D.B 0).read z` lie on the orbit of
a point `w`, and let the point of `u` on the level of the first point of `P (0, s, v₀)` lie on the
orbit of `w` when that level is in `[f q, f p]`.

Then the chain through box `0` with first point `x₀ = negGradientFlow g hf (-T 0) ((D.B 0).read z)`,
box parameter `b` and that piece lies in `D'.paramChains Γ I 1`, and `x₀` lies on the orbit
of the point of `u` on the level of the first point of `P (0, s, v₀)` when that level is in
`[f q, f p]`: this is the clause `BoxChainData.RunsAlongBrokenTrajectory.fst_mem_orbit` for that
chain against the piece of box `0` of `P (0, s, v₀)`. -/
theorem IsGluingTower.mem_paramChains_one_and_fst_mem_orbit (hΓ : Γ 0 = D.baseDisc)
    {z : (D.B 0).stable × (D.B 0).unstable}
    (hzK : z ∈
      closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ closedBall (0 : (D.B 0).unstable) (D.r 0))
    {I : Set ℝ} {b : ℝ} (hbI : b ∈ I) {y : M}
    (hy : ((D.B 0).read z, y) ∈ D.boxPieces 0 (fun _ ↦ z.1) univ b)
    {u : lv ⁻¹' Ioo (f q) (f p) → M} {w : M}
    (hzo : (D.B 0).read z ∈ (negGradientFlow g hf).orbit w)
    (hfst : f (P (0, s, v₀)).1 ∈ Icc (f q) (f p) →
      (negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
          ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (P (0, s, v₀)).1) ∈
        (negGradientFlow g hf).orbit w) :
    ((negGradientFlow g hf (-T 0) ((D.B 0).read z), fun _ ↦ b, fun _ ↦ ((D.B 0).read z, y)) :
        Chains M 1) ∈
        ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).paramChains Γ I 1 ∧
      (f (P (0, s, v₀)).1 ∈ Icc (f q) (f p) →
        negGradientFlow g hf (-T 0) ((D.B 0).read z) ∈ (negGradientFlow g hf).orbit
          ((negGradientFlow g hf).brokenTrajectoryLevelPoint f p q
            ((lv ⁻¹' Ioo (f q) (f p)).domRestrict lv) u (f (P (0, s, v₀)).1))) := by
  have hread : MapsTo (D.B 0).addL
      (closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ closedBall (0 : (D.B 0).unstable) (D.r 0))
      (D.B 0).q.target :=
    ht.r_zero ▸ ht.mapsTo_addL (Nat.zero_le n)
  refine ⟨BoxChainData.mem_paramChains_one_of_eq_baseDisc
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf)
      (hΓ.trans (D.baseDisc_eq_of_T_eq ht.T_zero).symm) (hread hzK) hbI
      ((ht.boxPieces_zero _ _ _).symm ▸ hy), fun hI ↦ ?_⟩
  -- The orbit of `x₀` is that of `(D.B 0).read z`, hence that of `w`.
  have h1 := hfst hI
  rw [← Flow.orbit_eq_iff] at h1
  rw [h1, ← (Flow.orbit_eq_iff _).2 hzo]
  exact (Flow.mem_orbit_iff _).2 ⟨_, rfl⟩

/-- **Near the broken chain, a chain through box `0` along a broken trajectory that starts above
box `0`.** Let the critical points of `f` be isolated, let `P (0, s, v₀)` be the chain broken
along the trajectory of a gluing tower `ht`, whose points on the levels `lv` record a broken
trajectory `u₀` from `p` to `q` (`BoxChainData.IsGluingTower.IsBrokenChainRecord`), and let
`D'` be the data `D` with the fields `ρ₀`, `r`, `T` of the tower. Assume:
* `p ≠ D.c 1`, and the entrance point `e` of `P (0, s, v₀)` into box `0` is
  `(D.B 0).read (y₀, 0)`, as `BoxChainData.exists_isParamChart_of_brokenChain` gives it;
* the chain passes through more than one box, or `q ≠ D.c 1`; the case `n = 0`, `q = D.c 1`,
  where the exit point of `P (0, s, v₀)` lies on or below the level of `q`, is
  `IsGluingTower.eventually_exists_mem_paramChains_one_runsAlongBrokenTrajectory_of_end_eq_c`;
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
  have hr : 0 < D.r 0 := hρ₀.trans_le hρ₀r
  have hread : MapsTo (D.B 0).addL
      (closedBall (0 : (D.B 0).stable) (D.r 0) ×ˢ closedBall (0 : (D.B 0).unstable) (D.r 0))
      (D.B 0).q.target :=
    ht.r_zero ▸ ht.mapsTo_addL (Nat.zero_le n)
  have hy₀r : ‖y₀‖ ≤ D.r 0 :=
    mem_closedBall_zero_iff.1 (hS₀r (mem_of_mem_nhdsWithin (by simp) hS₀))
  -- The broken chain leaves box `0` at a point read on the unstable factor.
  obtain ⟨v₁, hv₁, hP0⟩ := hb.exists_exit_eq_read 0
  have hfe := hb.entrance_zero_mem_Ioo hp
  have hoq := hb.exit_zero_mem_Ioo hnq
  have hc : f (D.c 1) ∈ Ioo (f ((P (0, s, v₀)).2.2 0).2) (f ((P (0, s, v₀)).2.2 0).1) :=
    ⟨hoq.2, hfe.1⟩
  obtain ⟨N', hN', hpiece⟩ := ht.exists_nhds_eventually_exists_mem_boxPieces hb hisol hΦ 0 hr
    le_rfl
    (ht.r_zero ▸ ht.isBoxFlow (Nat.zero_le n)) hread hnd hSt hUn hfe.2.le hoq.1.le hc hy₀r he₀
    (hb.entrance_mem_stableSet 0) ((mem_closedBall_zero_iff.1 hv₁).trans (ht.r_le 0))
    hP0 (hb.exit_mem_unstableSet 0) (D.ρ₀ 0) (D.T 0) (lt_min ha hδ) hV
  filter_upwards [ht.eventually_exists_read_mem_orbit_entrance_zero hb hisol hp he₀ hd hH₀ hS₀
      hS₀r hρ₀ hρ₀r hN' hN, hpiece,
    IsGluingTower.eventually_brokenTrajectoryTransitTime_entrance_exit_eq_top_iff hb hisol 0
      hfe.2.le hoq.1.le hc,
    IsGluingTower.eventually_brokenTrajectoryLevelPoint_fst_mem_orbit hb hisol hp]
    with u ⟨z, hzK, hzρ, hzN, hzo, hzS⟩ hpiece hiff hfst
  obtain ⟨b, y, hb0, hbδ, hbT, hyV, hyo, hb0S, hp'⟩ := hpiece z hzK hzρ hzN hzo (fun _ ↦ z.1) rfl
  replace hp' := (D.boxPieces_updateBox_self _ _ _ _ _).subset hp'
  -- The chain with first point `negGradientFlow g hf (-T 0) ((D.B 0).read z)`, whose entrance
  -- disc of box `0` is the constant disc `z.1`.
  obtain ⟨hmem, hx₀⟩ := ht.mem_paramChains_one_and_fst_mem_orbit hΓ hzK
    (I := Icc 0 a) ⟨hb0, (hbδ.trans_le (min_le_left _ _)).le⟩ hp' hzo hfst
  refine ⟨_, hmem, hbδ.trans_le (min_le_right _ _),
      by rwa [(D.B 0).readStable_read (hread hzK)], hyV,
      ⟨hx₀, fun _ _ ↦ hzo, fun _ _ ↦ hyo, fun j _ _ hT ↦ ?_⟩⟩
  obtain rfl := Subsingleton.elim j 0
  exact ⟨(hb0S (hbT.2 hT)).1, (hb0S (hbT.2 hT)).2, hiff.1 hT⟩

end BoxChainData

end SymplecticGeometry

end
