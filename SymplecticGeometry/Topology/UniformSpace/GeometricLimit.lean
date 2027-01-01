/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform limits of sequences with geometrically small steps

Let `u n` be functions into a complete metric space and `s n` an increasing sequence of sets,
and suppose that on `s n` the step from `u n` to `u (n + 1)` is at most `C / 2 / 2 ^ n`. Then
the `u n` have a limit `f` that is within `C / 2 ^ n` of `u n` on `s n`, and the convergence is
uniform on each `s k` (`Metric.exists_tendstoUniformlyOn_of_dist_le_geometric_two`).

At each point this is Mathlib's `cauchySeq_of_le_geometric_two` and
`dist_le_of_le_geometric_two_of_tendsto₀`, applied to the tail of the sequence from the first
index whose set contains the point.
-/

public section

open Filter Topology

namespace Metric

/-- If on an increasing sequence of sets `s n` the functions `u n` into a complete metric space
move by at most `C / 2 / 2 ^ n` from `u n` to `u (n + 1)`, then they have a limit `f` with
`dist (u n x) (f x) ≤ C / 2 ^ n` for `x ∈ s n`, to which they converge uniformly on each
`s k`. -/
theorem exists_tendstoUniformlyOn_of_dist_le_geometric_two {X F : Type*} [MetricSpace F]
    [CompleteSpace F] {u : ℕ → X → F} {s : ℕ → Set X} (hs : Monotone s) {C : ℝ}
    (hu : ∀ n, ∀ x ∈ s n, dist (u n x) (u (n + 1) x) ≤ C / 2 / 2 ^ n) :
    ∃ f : X → F, (∀ n, ∀ x ∈ s n, dist (u n x) (f x) ≤ C / 2 ^ n) ∧
      ∀ k, TendstoUniformlyOn u f atTop (s k) := by
  -- `F` is nonempty wherever `X` is, since `u 0 : X → F`; `limUnder` needs a default value.
  set f : X → F := fun x ↦ @limUnder _ _ _ ⟨u 0 x⟩ atTop fun n ↦ u n x
  have hf (n : ℕ) (x : X) (hx : x ∈ s n) : dist (u n x) (f x) ≤ C / 2 ^ n := by
    have hb (m : ℕ) : dist (u (m + n) x) (u (m + 1 + n) x) ≤ C / 2 ^ n / 2 / 2 ^ m := by
      rw [add_right_comm]
      refine (hu (m + n) x (hs (Nat.le_add_left n m) hx)).trans (le_of_eq ?_)
      rw [pow_add]
      ring
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hb)
    have : Nonempty F := ⟨u 0 x⟩
    have hfa : f x = a := ((tendsto_add_atTop_iff_nat (f := fun m ↦ u m x) n).1 ha).limUnder_eq
    simpa [hfa] using dist_le_of_le_geometric_two_of_tendsto₀ hb ha
  refine ⟨f, hf, fun k ↦ Metric.tendstoUniformlyOn_iff.2 fun δ hδ ↦ ?_⟩
  have hC : Tendsto (fun n : ℕ ↦ C / 2 ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [hC.eventually (gt_mem_nhds hδ), eventually_ge_atTop k] with n hn hkn y hy
  rw [dist_comm]
  exact (hf n y (hs hkn hy)).trans_lt hn

end Metric

end
