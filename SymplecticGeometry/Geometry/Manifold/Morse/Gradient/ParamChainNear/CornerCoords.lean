/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRecords
public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Level
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.BrokenTrajectory.Basic
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.ParamChainRestPoints
import TauCeti.Topology.Closure

/-!
# The gluing through several boxes: the broken trajectory recorded by any chain of a chart

Let `c` be a chain through `n + 1` boxes of `SymplecticGeometry.BoxChainData` that follows the
negative gradient flow and runs along a broken trajectory between its ends
(`SymplecticGeometry.BoxChainData.RunsAlongBroken`), and put `xs' = cond bs (D.c 1) xs` and
`ye' = cond be (D.c (n + 1)) ye`. On levels `lv` that are dense in `Ioo (f ye') (f xs')` and none
of which is a critical value of `f`, its points `BoxChainData.chainLevelPoints c lv (f ye') (f xs')`
record a broken trajectory from `xs'` to `ye'`
(`BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_runsAlongBroken`). This file shows
that this broken trajectory passes through the points of the chain: its point on the level of a
point `z` of `BoxChainData.chainOrbits c` that the flow moves, with `f z` strictly between `f ye'`
and `f xs'`, is `z`, and its point on the level of the critical point `D.c (j + 1)` of a box `j`
of box parameter `0`, with that level in `[f ye', f xs']`, is `D.c (j + 1)`.

The critical point of a box of nonzero box parameter lies in `chainOrbits c` too, but the chain
only passes near it, so the broken trajectory need not go through it; and above `f (D.c 1)` at a
broken start, or below `f (D.c (n + 1))` at a broken end, the orbits of the chain are not part of
the record. Hence the two hypotheses on `z`.

The proof is that of `BoxChainData.IsGluingTower.brokenTrajectoryLevelPoint_chainLevelPoints_eq`,
for the broken chain, now for any box parameters. Take the broken trajectory along the orbits of
`D.replaceEnds bs be c` that `BoxChainData.exists_brokenTrajectory_chainOrbits` gives, with rest
points `x 0 = xs', …, x k = ye'` and components `w j`, and apply
`Flow.brokenTrajectoryLevelPoint_eq_of_forall_mem_orbit` to it, with the rest points `x 0` and
`x k` for the half-orbits at the ends. The record is the point of these orbits on each of its
levels, since they meet such a level once (`BoxChainData.eq_of_mem_chainOrbits_of_apply_eq`). A
moved point `z` lies on the orbits of `D.replaceEnds bs be c`
(`BoxChainData.mem_chainOrbits_replaceEnds_of_followsFlow`), hence on the orbit of some `w j`;
the critical point of a box of box parameter `0` is one of the rest points `x l`
(`BoxChainData.range_eq_of_brokenTrajectory_replaceEnds`).

## Main results

* `SymplecticGeometry.BoxChainData.RunsAlongBroken.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_eq_of_mem_or_eq_c`: the common step, for a moved
  point of the orbits of `D.replaceEnds bs be c` or the critical point of a box of box parameter
  `0`, on a level in `[f ye', f xs']`.
* `SymplecticGeometry.BoxChainData.RunsAlongBroken.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_eq` and
  `SymplecticGeometry.BoxChainData.RunsAlongBroken.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_c_eq`: the two statements for a chain that runs
  along a broken trajectory.
* `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_eq` and
  `SymplecticGeometry.BoxChainData.IsBrokenEndChainsChart.`
  `brokenTrajectoryLevelPoint_chainLevelPoints_c_eq`:
  the same for every chain `e q` of a chart of the chains of the ends
  (`BoxChainData.IsBrokenEndChainsChart`) over the chart of the induction
  (`BoxChainData.IsGluingTower`), under the hypotheses of
  `BoxChainData.IsGluingTower.chainLevelPoints_mem_brokenTrajectorySpace`.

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

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}
  {ι : Type*} {lv : ι → ℝ}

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
  -- The orbit of a rest point is that point.
  have horbit : ∀ l (m : M), m ∈ φ.orbit (x l) → m = x l := fun l m hm ↦ by
    obtain ⟨t, rfl⟩ := (Flow.mem_orbit_iff _).1 hm
    exact hxrest l t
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
      · exact absurd hfm (horbit 0 m hm ▸ hrest _ i (hxrest 0))
      · obtain ⟨t, ht⟩ := (Flow.mem_orbit_iff _).1 hm
        exact ⟨j, t, ht⟩
      · exact absurd hfm (horbit _ m hm ▸ hrest _ i (hxrest _))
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

section GluingTower

open Topology

variable {Γ : ∀ j : ℕ, M → (Fin j → ℝ) → (Fin j → M × M) → ℝ → (D.B j).unstable → (D.B j).stable}
  {x : ℕ → M} {S₀ : Set (D.B 0).stable} {w : ℕ → M} {ρ₀ r T : ℕ → ℝ} {a₀ : ℝ} {Y : Type _}
  [TopologicalSpace Y] {S : Set Y} {G : Set (Chains M (n + 1))}
  {P : (Fin (n + 1) → ℝ) × Y × (D.B n).unstable → Chains M (n + 1)} {X : Type _}
  [TopologicalSpace X] {A : Set X} {m : (Fin (n + 1) → ℝ) × Y → X} {μ : Chains M (n + 1) → X}
  {γ : X → (D.B n).unstable → (D.B n).stable} {h : X → ℝ → (D.B n).unstable → (D.B n).stable}
  {T₀ : ℝ}

/-- **The broken trajectory recorded by a chain of a chart passes through its moved points.** Let
`P` be the chart through `n + 1` boxes of the induction (`BoxChainData.IsGluingTower`), where the
maps `Φ j` of `D` read the flow in their boxes and the points `D.c (j + 1)`, `j ≤ n`, are
critical, and let `e` be a chart of the chains of the ends of the data `D'` of `D` with the fields
`ρ₀`, `r` and `T` of the tower (`BoxChainData.IsBrokenEndChainsChart`). Put `xs' = D.c 1` if
`bs` and `xs' = xs` otherwise, and `ye' = D.c (n + 1)` if `be` and `ye' = ye` otherwise, with
`xs' ≠ ye'`, and let the levels `lv` be dense in `Ioo (f ye') (f xs')`, and none of them in
between a critical value of `f`. Then for every point `q` of the cube and every point `z` of the
orbits of the chain `e q` that the flow moves, with `f z` strictly between `f ye'` and `f xs'`,
the point on the level `f z` of the broken trajectory that the points of `e q` on the levels `lv`
record is `z`. -/
theorem IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) {z : M}
    (hz : z ∈ D.chainOrbits (e q : Chains M (n + 1)))
    (hmove : ∃ s, negGradientFlow g hf s z ≠ z)
    (hfz : f z ∈ Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)
        ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
        (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)))
        (f z) = z := by
  -- The orbits and the points of a chain depend on the data only through `D.c`.
  have hc : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).c = D.c := rfl
  rw [← D.chainOrbits_eq_of_c_eq hc] at hz
  rw [← D.chainLevelPoints_eq_of_c_eq hc]
  have hrun := he.runsAlongBroken ht.isGluingChart.le_one q
  exact hrun.brokenTrajectoryLevelPoint_chainLevelPoints_eq (hΦ.of_le ht.r_le)
    (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q))
    (fun j ↦ hcrit j (by omega)) hne hdense hlv hz hmove hfz

/-- **The broken trajectory recorded by a chain of a chart passes through its broken critical
points.** Under the hypotheses of
`BoxChainData.IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_eq`, let `j` be
a box of box parameter `0` of the chain `e q`, with `f (D.c (j + 1))` in `[f ye', f xs']`. Then
the point on the level `f (D.c (j + 1))` of the broken trajectory that the points of `e q` on the
levels `lv` record is `D.c (j + 1)`. -/
theorem IsBrokenEndChainsChart.brokenTrajectoryLevelPoint_chainLevelPoints_c_eq
    (ht : D.IsGluingTower x S₀ w ρ₀ r T Γ n a₀ S G P A m μ γ h T₀)
    (hΦ : D.ReadsFlow)
    (hcrit : ∀ j ≤ n, D.c (j + 1) ∈ criticalPoints 𝓘(ℝ, E) f) {bs be : Bool} {k : ℕ}
    {hk : n + 1 = bs.toNat + k + be.toNat} {a : ℝ} {K : Set (D.B n).unstable} {xs ye : M}
    {e : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _) →
      ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).brokenEndChains G bs be a K}
    (he : ({ D with ρ₀ := ρ₀, r := r, T := T } : BoxChainData g hf).IsBrokenEndChainsChart Γ P hk
      a₀ xs ye e)
    (hne : cond bs (D.c 1) xs ≠ cond be (D.c (n + 1)) ye)
    (hdense : Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)) ⊆ closure (range lv))
    (hlv : ∀ i : lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs)),
      ∀ y ∈ criticalPoints 𝓘(ℝ, E) f, f y ≠ lv i)
    (q : ((univ.pi fun _ : Fin k ↦ Icc 0 a) ×ˢ (S ×ˢ K) : Set _)) {j : Fin (n + 1)}
    (hj : (e q : Chains M (n + 1)).2.1 j = 0)
    (hfj : f (D.c (j + 1)) ∈ Icc (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))) :
    (negGradientFlow g hf).brokenTrajectoryLevelPoint f (cond bs (D.c 1) xs)
        (cond be (D.c (n + 1)) ye)
        ((lv ⁻¹' Ioo (f (cond be (D.c (n + 1)) ye)) (f (cond bs (D.c 1) xs))).domRestrict lv)
        (D.chainLevelPoints (e q : Chains M (n + 1)) lv (f (cond be (D.c (n + 1)) ye))
          (f (cond bs (D.c 1) xs)))
        (f (D.c (j + 1))) = D.c (j + 1) := by
  -- The points of a chain depend on the data only through `D.c`.
  rw [← D.chainLevelPoints_eq_of_c_eq (D' := { D with ρ₀ := ρ₀, r := r, T := T }) rfl]
  have hrun := he.runsAlongBroken ht.isGluingChart.le_one q
  exact hrun.brokenTrajectoryLevelPoint_chainLevelPoints_c_eq (hΦ.of_le ht.r_le)
    (BoxChainData.followsFlow_of_mem_pieceChains _
      (ht.mem_paramChains_of_isBrokenEndChainsChart he q))
    (fun j ↦ hcrit j (by omega)) hne hdense hlv hj hfj

end GluingTower

end BoxChainData

end SymplecticGeometry

end
