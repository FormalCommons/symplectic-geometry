/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Uniform smallness on shrinking regions, from limits along subsequences

Let `f k : X → G` be maps into a pseudometric space, and let the regions
`{y | dist (r k y) p ≤ ρ ∧ C ≤ s k y}` shrink as `ρ → 0` and `C → ∞`, for maps `r k : X → P` into
a pseudometric space and `s k : X → ℝ`. If, along every subsequence `φ`, points `yₘ` with
`r (φ m) yₘ → p` and `s (φ m) yₘ → ∞` have `f (φ m) yₘ → q`, then for every `ε > 0` the maps
`f k` send the region for small `ρ` and large `C` into the `ε`-ball about `q`, for all large `k`
(`Metric.eventually_nhdsGT_eventually_atTop_eventually_forall_dist_lt`).

This is how a statement about moving points in a neck of a bubble tree becomes one that is
uniform on an annulus of the neck.

## Proof

By contradiction: if not, then for each `m` there are infinitely many `k` with a point of the
region for `ρ = 1 / (m + 1)` and `C = m` that `f k` sends at least `ε` away from `q`. Mathlib's
`Filter.extraction_forall_of_frequently` picks a strictly increasing sequence `φ` of such `k`,
and the points picked there form a sequence that contradicts the hypothesis along `φ`.
-/

public section

open Filter Topology

namespace Metric

variable {X P G : Type*} [PseudoMetricSpace P] [PseudoMetricSpace G]

/-- **Uniform smallness on shrinking regions, from limits along subsequences.** Let
`f k : X → G`, `r k : X → P` and `s k : X → ℝ`, and points `p : P` and `q : G`. Suppose that,
along every strictly increasing `φ`, every sequence `yₘ` with `r (φ m) yₘ → p` and
`s (φ m) yₘ → ∞` has `f (φ m) yₘ → q`. Then, for every `ε > 0`, every small enough `ρ > 0` and
every large enough `C`, for all large `k`, every `y` with `dist (r k y) p ≤ ρ` and `C ≤ s k y`
has `dist (f k y) q < ε`. -/
theorem eventually_nhdsGT_eventually_atTop_eventually_forall_dist_lt {r : ℕ → X → P}
    {s : ℕ → X → ℝ} {f : ℕ → X → G} {p : P} {q : G}
    (h : ∀ ⦃φ : ℕ → ℕ⦄, StrictMono φ → ∀ ⦃y : ℕ → X⦄,
      Tendsto (fun m ↦ r (φ m) (y m)) atTop (𝓝 p) →
      Tendsto (fun m ↦ s (φ m) (y m)) atTop atTop →
      Tendsto (fun m ↦ f (φ m) (y m)) atTop (𝓝 q))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ k in atTop, ∀ y,
      dist (r k y) p ≤ ρ → C ≤ s k y → dist (f k y) q < ε := by
  -- Some `ρ` and `C` work; smaller `ρ` and larger `C` then work too.
  suffices hex : ∃ ρ > 0, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ y,
      dist (r k y) p ≤ ρ → C ≤ s k y → dist (f k y) q < ε by
    obtain ⟨ρ, hρ, C, hC⟩ := hex
    filter_upwards [Ioc_mem_nhdsGT hρ] with ρ' hρ'
    filter_upwards [eventually_ge_atTop C] with C' hC'
    filter_upwards [hC] with k hk y hy hy'
    exact hk y (hy.trans hρ'.2) (hC'.trans hy')
  by_contra! hne
  have hfr (m : ℕ) : ∃ᶠ k in atTop, ∃ y,
      dist (r k y) p ≤ 1 / (m + 1) ∧ (m : ℝ) ≤ s k y ∧ ε ≤ dist (f k y) q := by
    simpa [Filter.not_eventually] using hne (1 / (m + 1)) Nat.one_div_pos_of_nat m
  obtain ⟨φ, hφ, hφy⟩ := extraction_forall_of_frequently hfr
  choose y hy using hφy
  have hr : Tendsto (fun m ↦ r (φ m) (y m)) atTop (𝓝 p) :=
    tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ (hy m).1)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : Tendsto (fun m ↦ s (φ m) (y m)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ (hy m).2.1) tendsto_natCast_atTop_atTop
  obtain ⟨m, hm⟩ := (tendsto_nhds.1 (h hφ hr hs) ε hε).exists
  exact (hy m).2.2.not_gt hm

end Metric

end
