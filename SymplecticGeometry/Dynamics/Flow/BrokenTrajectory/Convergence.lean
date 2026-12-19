/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.Flow.BrokenTrajectory.Basic
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import TauCeti.Data.Fin.Basic

/-!
# Convergence of records of broken trajectories

Let `φ` be a flow of `ℝ` on a topological space `M` and `f : M → ℝ` a continuous strict Lyapunov
function, in the convention of `SymplecticGeometry/Dynamics/Flow/StrictLyapunov/Basic.lean` (`f`
decreases strictly along the orbit of each point that `φ` moves). If orbits converge to a broken
trajectory, their records on levels that are not values of the rest points of the chain converge to
a record of that broken trajectory, in the sense of `Flow.brokenTrajectoryRecords`. The proof
applies, component by component, the convergence of level crossings along orbits converging to a
point of a connecting orbit, `Flow.exists_tendsto_flow_of_mem_unstableSet_inter_stableSet`.

This generalizes Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.exists_tendsto_mem_morseBrokenTrajectoryRecords`
(`TauCeti/Geometry/Manifold/Morse/Stable/Compactification.lean`) from the flow of an adapted
pseudo-gradient of a Morse function to any flow with a continuous strict Lyapunov function. Its
proof follows Tau Ceti's, with the condition that no level is the value of a rest point of the
chain in place of regular levels.

## Main results

* `Flow.exists_tendsto_mem_brokenTrajectoryRecords`: convergence to a broken trajectory gives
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

/-- **Convergence to a broken trajectory gives convergence of the records.** Let `f` be
continuous and strictly decreasing along the orbit of each point that `φ` moves. Let `x`, `z`
be a broken trajectory from `p` to `r`, and `u a` points converging to it in the sense that for
each component `j` the points of their orbits at the times `s j a` converge to `z j`. If `w a`
records the orbit of `u a` on levels `c i` strictly between `f r` and `f p`, none of which is a
value of `f` at a point of the chain `x`, then the records `w a` converge to a record of the broken
trajectory: the point of `w a` on the level `c i` converges to the point where the component
crossing that level meets it.

This is Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.exists_tendsto_mem_morseBrokenTrajectoryRecords`
for any flow with a continuous strict Lyapunov function, with levels that avoid the values at the
points of the chain in place of regular levels. -/
theorem exists_tendsto_mem_brokenTrajectoryRecords (hf : Continuous f)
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
    obtain ⟨σ, hσ, hlimσ⟩ := exists_tendsto_flow_of_mem_unstableSet_inter_stableSet hf
      hstrict (hz j) ⟨hlo, hhi⟩ (hlim j) (τ := fun a ↦ t a i) fun a ↦ by rw [ht]; exact hwc a i
    exact ⟨j, σ, hσ, hlimσ.congr fun a ↦ ht a i⟩
  choose j σ hσ hlimσ using key
  exact ⟨fun i ↦ φ (σ i) (z (j i)),
    mem_brokenTrajectoryRecords.2 ⟨k, x, z, hx0, hxk, hxc, hxne, hz, fun i ↦ ⟨hσ i, j i, σ i, rfl⟩⟩,
    tendsto_pi_nhds.2 hlimσ⟩

end Flow

end
