/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Basic
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import TauCeti.Data.Fin.Basic
import TauCeti.Dynamics.Flow.LevelCrossing

/-!
# Convergence of level crossings and of records of broken trajectories

Let `φ` be a flow of `ℝ` on a topological space `M` and `f : M → ℝ` a continuous function that
never increases along the orbits. If `f` decreases strictly along the orbit of a point `y`, the
time at which an orbit meets a level depends continuously on the point near `y`: if `w i → y` and
the orbit of `w i` meets the level `f y` at the time `σ i`, then `σ i → 0`. So the points where
orbits passing near `y` meet a level converge to the point where the orbit of `y` meets it.

For a continuous strict Lyapunov function `f`, in the convention of
`SymplecticGeometry/Dynamics/Flow/StrictLyapunov/Basic.lean` (`f` decreases strictly along the
orbit of each point that `φ` moves), this applies to every point of a trajectory between distinct
points `a` and `b`, and to every level strictly between `f b` and `f a`. Applied component by
component, it shows that if orbits converge to a broken trajectory, their records on levels that
are not values of the rest points of the chain converge to a record of that broken trajectory, in
the sense of `Flow.brokenTrajectoryRecords`.

These statements generalize Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.tendsto_zero_of_flow_eq_of_mem_unstableSet_inter_stableSet`,
`TauCeti.IsAdaptedPseudoGradient.tendsto_flow_of_flow_eq_of_mem_unstableSet_inter_stableSet`,
`TauCeti.IsAdaptedPseudoGradient.tendsto_flow_of_tendsto_flow_of_mem_unstableSet_inter_stableSet`
and `TauCeti.IsAdaptedPseudoGradient.exists_tendsto_flow_of_tendsto`
(`TauCeti/Geometry/Manifold/Morse/Stable/LevelSlice.lean`), and
`TauCeti.IsAdaptedPseudoGradient.exists_tendsto_mem_morseBrokenTrajectoryRecords`
(`TauCeti/Geometry/Manifold/Morse/Stable/Compactification.lean`), from the flow of an adapted
pseudo-gradient of a Morse function to any flow with a continuous strict Lyapunov function. Their
proofs follow Tau Ceti's, with `Flow.strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet` in
place of the strict decrease along trajectories of an adapted pseudo-gradient, and the condition
that no level is the value of a rest point of the chain in place of regular levels.

## Main results

In the namespace `Flow`:

* `tendsto_zero_of_apply_flow_eq`: crossing times of a level converge.
* `tendsto_apply_flow_of_tendsto_apply_flow`: crossing points of a level converge, along orbits
  passing near a point along whose orbit `f` decreases strictly.
* `exists_tendsto_apply_flow_of_mem_unstableSet_inter_stableSet`: the same along orbits passing
  near a point of a trajectory, for a level strictly between the values at its ends.
* `exists_tendsto_mem_brokenTrajectoryRecords`: convergence to a broken trajectory gives
  convergence of the records.

## References

* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §3 (convergence to broken trajectories).
* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
-/

public section

open Filter Set Topology

namespace Flow

variable {M : Type*} [TopologicalSpace M] {φ : Flow ℝ M} {f : M → ℝ} {ι : Type*} {l : Filter ι}
  {y : M}

/-- **Crossing times converge.** Let `f` be continuous and antitone along the orbits, and strictly
decreasing along the orbit of `y`. If `w i → y` and the orbit of `w i` meets the level `f y` at the
time `σ i`, then `σ i → 0`. -/
theorem tendsto_zero_of_apply_flow_eq (hf : Continuous f)
    (hanti : ∀ x, Antitone fun t ↦ f (φ t x)) (hy : StrictAnti fun t ↦ f (φ t y)) {w : ι → M}
    (hw : Tendsto w l (𝓝 y)) {σ : ι → ℝ} (hσ : ∀ i, f (φ (σ i) (w i)) = f y) :
    Tendsto σ l (𝓝 0) := by
  have hfw (t : ℝ) : Tendsto (fun i ↦ f (φ t (w i))) l (𝓝 (f (φ t y))) :=
    ((hf.comp (φ.continuous continuous_const continuous_id)).tendsto y).comp hw
  -- For `t ≠ 0`, the orbit of `w i` is eventually on the same side of the level at the time `t` as
  -- the orbit of `y`; since `f` decreases along the orbits, it crosses the level between `0`
  -- and `t`.
  refine tendsto_order.2 ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hlt : f y < f (φ t y) := by simpa only [map_zero_apply] using hy ht
    filter_upwards [(hfw t).eventually (lt_mem_nhds hlt)] with i hi
    by_contra! hle
    exact (hanti (w i) hle).not_gt ((hσ i).trans_lt hi)
  · have hlt : f (φ t y) < f y := by simpa only [map_zero_apply] using hy ht
    filter_upwards [(hfw t).eventually (gt_mem_nhds hlt)] with i hi
    by_contra! hle
    exact (hanti (w i) hle).not_gt (hi.trans_eq (hσ i).symm)

/-- **Crossing points converge.** Let `f` be continuous and antitone along the orbits, and strictly
decreasing along the orbit of `y`, which meets the level `c` at the time `σ`. If the orbits of the
points `w i` pass, at the times `s i`, through points tending to `y`, and meet the level `c` at the
times `τ i`, then the points `φ (τ i) (w i)` tend to `φ σ y`. -/
theorem tendsto_apply_flow_of_tendsto_apply_flow (hf : Continuous f)
    (hanti : ∀ x, Antitone fun t ↦ f (φ t x)) (hy : StrictAnti fun t ↦ f (φ t y)) {σ c : ℝ}
    (hσ : f (φ σ y) = c) {w : ι → M} {s τ : ι → ℝ}
    (hw : Tendsto (fun i ↦ φ (s i) (w i)) l (𝓝 y)) (hτ : ∀ i, f (φ (τ i) (w i)) = c) :
    Tendsto (fun i ↦ φ (τ i) (w i)) l (𝓝 (φ σ y)) := by
  have hv : Tendsto (fun i ↦ φ σ (φ (s i) (w i))) l (𝓝 (φ σ y)) :=
    ((φ.continuous continuous_const continuous_id).tendsto y).comp hw
  have hy' : StrictAnti fun t ↦ f (φ t (φ σ y)) := fun a b hab ↦ by
    simpa only [← map_add] using hy (add_lt_add_left hab σ)
  have hshift (i : ι) : φ (τ i - s i - σ) (φ σ (φ (s i) (w i))) = φ (τ i) (w i) := by
    simp only [← map_add]
    rw [show τ i - s i - σ + (σ + s i) = τ i by ring]
  -- Measured from the crossing point of `y`, the crossing times tend to `0`.
  have h0 := tendsto_zero_of_apply_flow_eq hf hanti hy' hv (σ := fun i ↦ τ i - s i - σ)
    fun i ↦ by rw [hshift, hτ, hσ]
  have hlim := ((φ.continuous continuous_fst continuous_snd).tendsto ((0 : ℝ), φ σ y)).comp
    (h0.prodMk_nhds hv)
  rw [Function.comp_def, map_zero_apply] at hlim
  exact hlim.congr hshift

/-- **Level crossings converge along orbits converging to a point of a trajectory.** Let `M` be
`T₁`, `f` continuous and strictly decreasing along the orbit of each point that `φ` moves, `y` a
point of `Wᵘ(a) ∩ Wˢ(b)` and `c` a level strictly between `f b` and `f a`. If the orbits of the
points `w i` pass, at the times `s i`, through points tending to `y`, and meet the level `c` at the
times `τ i`, then the points `φ (τ i) (w i)` tend to a point where the orbit of `y` meets the level
`c`.

This is Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.exists_tendsto_flow_of_tendsto` for any flow
with a continuous strict Lyapunov function, with points of orbits tending to `y` in place of points
tending to `y`. -/
theorem exists_tendsto_apply_flow_of_mem_unstableSet_inter_stableSet [T1Space M]
    (hf : Continuous f) (hstrict : ∀ x, (∃ t, φ t x ≠ x) → StrictAnti fun t ↦ f (φ t x))
    {a b : M} (hy : y ∈ unstableSet φ a ∩ stableSet φ b) {c : ℝ} (hc : c ∈ Ioo (f b) (f a))
    {w : ι → M} {s τ : ι → ℝ} (hw : Tendsto (fun i ↦ φ (s i) (w i)) l (𝓝 y))
    (hτ : ∀ i, f (φ (τ i) (w i)) = c) :
    ∃ σ : ℝ, f (φ σ y) = c ∧ Tendsto (fun i ↦ φ (τ i) (w i)) l (𝓝 (φ σ y)) := by
  have hab : a ≠ b := by
    rintro rfl
    exact (hc.1.trans hc.2).false
  obtain ⟨σ, hσ⟩ := exists_apply_flow_eq_of_mem_unstableSet_inter_stableSet
    (hf.comp (φ.continuous continuous_id continuous_const)) hf.continuousAt hf.continuousAt hy
    ⟨hc.1, hc.2⟩
  exact ⟨σ, hσ, tendsto_apply_flow_of_tendsto_apply_flow hf (antitone_apply_of_strictAnti hstrict)
    (strictAnti_apply_flow_of_mem_unstableSet_inter_stableSet hstrict hab hy) hσ hw hτ⟩

/-- **Convergence to a broken trajectory gives convergence of the records.** Let `M` be `T₁`, and
`f` continuous and strictly decreasing along the orbit of each point that `φ` moves. Let `x`, `z`
be a broken trajectory from `p` to `r`, and `u a` points converging to it in the sense that for
each component `j` the points of their orbits at the times `s j a` converge to `z j`. If `w a`
records the orbit of `u a` on levels `c i` strictly between `f r` and `f p`, none of which is a
value of `f` at a point of the chain `x`, then the records `w a` converge to a record of the broken
trajectory: the point of `w a` on the level `c i` converges to the point where the component
crossing that level meets it.

This is Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.exists_tendsto_mem_morseBrokenTrajectoryRecords`
for any flow with a continuous strict Lyapunov function, with levels that avoid the values at the
points of the chain in place of regular levels. -/
theorem exists_tendsto_mem_brokenTrajectoryRecords [T1Space M] (hf : Continuous f)
    (hstrict : ∀ y, (∃ t, φ t y ≠ y) → StrictAnti fun t ↦ f (φ t y)) {κ : Type*} {p r : M}
    {c : κ → ℝ} (hc : ∀ i, c i ∈ Ioo (f r) (f p)) {k : ℕ} {x : Fin (k + 1) → M} {z : Fin k → M}
    (hx0 : x 0 = p) (hxk : x (Fin.last k) = r) (hxc : ∀ j t, φ t (x j) = x j)
    (hxne : ∀ j : Fin k, x j.castSucc ≠ x j.succ)
    (hz : ∀ j : Fin k, z j ∈ φ.unstableSet (x j.castSucc) ∩ φ.stableSet (x j.succ))
    (hcx : ∀ i j, f (x j) ≠ c i) {u : ι → M} {s : Fin k → ι → ℝ}
    (hlim : ∀ j, Tendsto (fun a ↦ φ (s j a) (u a)) l (𝓝 (z j)))
    {w : ι → κ → M} (hw : ∀ a i, f (w a i) = c i ∧ ∃ t, φ t (u a) = w a i) :
    ∃ w₀ ∈ φ.brokenTrajectoryRecords f p r c, Tendsto w l (𝓝 w₀) := by
  choose hwc t ht using hw
  -- For each level, the component crossing it, the time at which it does, and the convergence of
  -- the points of the records on that level.
  have key (i : κ) : ∃ (j : Fin k) (σ : ℝ), f (φ σ (z j)) = c i ∧
      Tendsto (fun a ↦ w a i) l (𝓝 (φ σ (z j))) := by
    obtain ⟨j, hlo, hhi⟩ := Fin.exists_succ_lt_lt_castSucc (g := fun j ↦ f (x j))
      (fun j ↦ hcx i j) (by rw [hx0]; exact (hc i).2) (by rw [hxk]; exact (hc i).1)
    obtain ⟨σ, hσ, hlimσ⟩ := exists_tendsto_apply_flow_of_mem_unstableSet_inter_stableSet hf
      hstrict (hz j) ⟨hlo, hhi⟩ (hlim j) (τ := fun a ↦ t a i) fun a ↦ by rw [ht]; exact hwc a i
    exact ⟨j, σ, hσ, hlimσ.congr fun a ↦ ht a i⟩
  choose j σ hσ hlimσ using key
  exact ⟨fun i ↦ φ (σ i) (z (j i)),
    mem_brokenTrajectoryRecords.2 ⟨k, x, z, hx0, hxk, hxc, hxne, hz, fun i ↦ ⟨hσ i, j i, σ i, rfl⟩⟩,
    tendsto_pi_nhds.2 hlimσ⟩

end Flow

end
