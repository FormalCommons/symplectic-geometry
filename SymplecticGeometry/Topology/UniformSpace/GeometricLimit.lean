/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.UniformSpace.UniformConvergence.Summable

/-!
# Uniform limits of sequences with geometrically small steps

Let `u n` be functions into a complete pseudometric space and `s n` an increasing sequence of
sets, and suppose that on `s n` the step from `u n` to `u (n + 1)` is at most `C / 2 / 2 ^ n`.
Then the `u n` have a limit `f` that is within `C / 2 ^ n` of `u n` on `s n`, and the convergence
is uniform on each `s k` (`Metric.exists_tendstoUniformlyOn_of_dist_le_geometric_two`).

The uniform convergence is Tau Ceti's `Summable.tendstoUniformlyOn_limUnder` with Mathlib's
summable bound `summable_geometric_two'`. The bound at each point is Mathlib's
`dist_le_of_le_geometric_two_of_tendsto₀`, applied to the tail of the sequence from the first
index whose set contains the point.
-/

public section

open Filter Topology

namespace Metric

/-- If on an increasing sequence of sets `s n` the functions `u n` into a complete pseudometric
space move by at most `C / 2 / 2 ^ n` from `u n` to `u (n + 1)`, then they have a limit `f` with
`dist (u n x) (f x) ≤ C / 2 ^ n` for `x ∈ s n`, to which they converge uniformly on each
`s k`. -/
theorem exists_tendstoUniformlyOn_of_dist_le_geometric_two {X F : Type*} [PseudoMetricSpace F]
    [CompleteSpace F] {u : ℕ → X → F} {s : ℕ → Set X} (hs : Monotone s) {C : ℝ}
    (hu : ∀ n, ∀ x ∈ s n, dist (u n x) (u (n + 1) x) ≤ C / 2 / 2 ^ n) :
    ∃ f : X → F, (∀ n, ∀ x ∈ s n, dist (u n x) (f x) ≤ C / 2 ^ n) ∧
      ∀ k, TendstoUniformlyOn u f atTop (s k) := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · refine ⟨isEmptyElim, fun _ x ↦ isEmptyElim x, fun k ↦ ?_⟩
    rw [Set.eq_empty_of_isEmpty (s k)]
    exact tendstoUniformlyOn_empty
  -- `F` is nonempty since `u 0 : X → F`; Tau Ceti's lemma needs this for `limUnder`.
  have : Nonempty F := ⟨u 0 x₀⟩
  have hunif (k : ℕ) : TendstoUniformlyOn u (fun x ↦ limUnder atTop (u · x)) atTop (s k) :=
    (summable_geometric_two' C).tendstoUniformlyOn_limUnder <|
      (eventually_ge_atTop k).mono fun n hn x hx ↦ hu n x (hs hn hx)
  refine ⟨_, fun n x hx ↦ ?_, hunif⟩
  have hb (m : ℕ) : dist (u (m + n) x) (u (m + 1 + n) x) ≤ C / 2 ^ n / 2 / 2 ^ m := by
    rw [add_right_comm]
    refine (hu (m + n) x (hs (Nat.le_add_left n m) hx)).trans (le_of_eq ?_)
    rw [pow_add]
    ring
  simpa using dist_le_of_le_geometric_two_of_tendsto₀ hb
    (((hunif n).tendsto_at hx).comp (tendsto_add_atTop_nat n))

end Metric

end
