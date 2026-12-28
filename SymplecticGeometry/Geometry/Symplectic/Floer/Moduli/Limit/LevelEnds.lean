/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.MetricSpace.CylinderStrip

/-!
# The ends of the limit cylinders of a chain of levels

Let `u k : ℝ × ℝ → M` be a sequence of cylinders, such as the cylinder maps of a sequence of Floer
trajectories, with a chain of `K + 1` levels: shifts `c j k`, for `j = 0, …, K`, such that the
shifted cylinders `(s, t) ↦ u k (c j k + s, t)` converge through `e` to limits `v j`, locally
uniformly off the translates of finite sets `Z j`. Suppose, as a breaking analysis gives, that
consecutive shifts drift apart, that over the neck between the levels `j` and `j + 1` the loops of
`u k` are uniformly close to a loop `γ (j + 1)`, and that over the two ends they are uniformly
close to `γ 0` and to `γ (K + 1)`. This file shows that `v j` then tends to `γ j` at `-∞` and to
`γ (j + 1)` at `+∞`, jointly in `(s, t)`. These are the hypotheses `hv₀` and `hv₁` of
`exists_pos_forall_eventually_coe_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass`
(`Limit/ChainClass.lean`), derived from the other hypotheses of that theorem.

## Proof

For a fixed height `s` far below the level `j`, the point `c j k + s` lies in the neck below the
level for all large `k`, since the shifts drift apart, or in the lower end when `j = 0`; there
`u k` is close to the loop `γ j`. Off the translates of `Z j` the limit `v j` is the pointwise
limit, so it is close to `γ j` there too, and `e` is a closed embedding since `M` is compact
(`SymplecticGeometry.tendsto_prod_nhds_of_tendsto_of_eventually_dist_lt`).

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_eventually_forall_dist_lt_of_le_sub_of_chain`: below a level `j`, down to the level
  `j - 1` if there is one, the loops of `u k` are uniformly close to `γ j`.
* `exists_eventually_forall_dist_lt_of_add_le_of_chain`: above a level `j`, up to the level
  `j + 1` if there is one, the loops of `u k` are uniformly close to `γ (j + 1)`.
* `tendsto_atBot_prod_nhds_toLoop_of_chain`: the limit `v j` tends to `γ j` at `-∞`.
* `tendsto_atTop_prod_nhds_toLoop_of_chain`: the limit `v j` tends to `γ (j + 1)` at `+∞`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Filter Function Topology

namespace SymplecticGeometry.Floer.Trajectory

variable {M F : Type*} [TopologicalSpace M] {e : M → F} {u : ℕ → ℝ × ℝ → M} {K : ℕ}
  {c : Fin (K + 1) → ℕ → ℝ} {γ : Fin (K + 2) → C(AddCircle (1 : ℝ), M)}

section Dist

variable [Dist F]

/-- **The cylinders of a chain below a level.** Suppose that, measured through `e`, the loops of
`u k` are close to `γ (j + 1)` over the neck between the levels `j` and `j + 1`, uniformly in `k`
(`hneck`), and to `γ 0` below the level `0` (`hend₀`). Then for every level `j` and `ε > 0` there
is `R` such that, for all large `k`, `u k (s, t)` is `ε`-close to `γ j t` through `e` at every
height `s ≤ c j k - R` that lies at least `R` above `c (j - 1) k` when `j ≠ 0`. -/
theorem exists_eventually_forall_dist_lt_of_le_sub_of_chain
    (hneck : ∀ j : Fin K, ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s, c j.castSucc k + R ≤ s →
      s ≤ c j.succ k - R → ∀ t : ℝ, dist (e (u k (s, t))) (e (γ j.succ.castSucc t)) < ε)
    (hend₀ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≤ c 0 k - R, ∀ t : ℝ,
      dist (e (u k (s, t))) (e (γ 0 t)) < ε)
    (j : Fin (K + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ᶠ k in atTop, ∀ s ≤ c j k - R, (∀ i : Fin K, i.succ = j → c i.castSucc k + R ≤ s) →
      ∀ t : ℝ, dist (e (u k (s, t))) (e (γ j.castSucc t)) < ε := by
  induction j using Fin.cases with
  | zero =>
    obtain ⟨R, hR⟩ := hend₀ ε hε
    refine ⟨R, hR.mono fun k hk s hs _ t ↦ ?_⟩
    rw [Fin.castSucc_zero]
    exact hk s hs t
  | succ j =>
    obtain ⟨R, hR⟩ := hneck j ε hε
    exact ⟨R, hR.mono fun k hk s hs hlo t ↦ hk s (hlo j rfl) hs t⟩

/-- **The cylinders of a chain above a level.** Suppose that, measured through `e`, the loops of
`u k` are close to `γ (j + 1)` over the neck between the levels `j` and `j + 1`, uniformly in `k`
(`hneck`), and to `γ (K + 1)` above the level `K` (`hend₁`). Then for every level `j` and
`ε > 0` there is `R` such that, for all large `k`, `u k (s, t)` is `ε`-close to `γ (j + 1) t`
through `e` at every height `s ≥ c j k + R` that lies at least `R` below `c (j + 1) k` when
`j ≠ K`. -/
theorem exists_eventually_forall_dist_lt_of_add_le_of_chain
    (hneck : ∀ j : Fin K, ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s, c j.castSucc k + R ≤ s →
      s ≤ c j.succ k - R → ∀ t : ℝ, dist (e (u k (s, t))) (e (γ j.succ.castSucc t)) < ε)
    (hend₁ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≥ c (Fin.last K) k + R, ∀ t : ℝ,
      dist (e (u k (s, t))) (e (γ (Fin.last (K + 1)) t)) < ε)
    (j : Fin (K + 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ᶠ k in atTop, ∀ s ≥ c j k + R, (∀ i : Fin K, i.castSucc = j → s ≤ c i.succ k - R) →
      ∀ t : ℝ, dist (e (u k (s, t))) (e (γ j.succ t)) < ε := by
  induction j using Fin.lastCases with
  | last =>
    obtain ⟨R, hR⟩ := hend₁ ε hε
    refine ⟨R, hR.mono fun k hk s hs _ t ↦ ?_⟩
    rw [Fin.succ_last]
    exact hk s hs t
  | cast j =>
    obtain ⟨R, hR⟩ := hneck j ε hε
    refine ⟨R, hR.mono fun k hk s hs hhi t ↦ ?_⟩
    rw [Fin.succ_castSucc]
    exact hk s hs (hhi j rfl) t

end Dist

variable [CompactSpace M] [MetricSpace F] {Z : Fin (K + 1) → Finset (ℝ × ℝ)}
  {v : Fin (K + 1) → ℝ × ℝ → M}

/-- **The limit cylinders of a chain of levels converge to the loops below them.** Let `u k` be
cylinders with a chain of levels: shifts `c j k`, for `j = 0, …, K`, with
`c (j + 1) k - c j k → +∞` (`hc`), such that `(s, t) ↦ u k (c j k + s, t)` converges to `v j`
through a continuous injective map `e` of the compact space `M`, locally uniformly at the points
`y` with `(y.1, Int.fract y.2) ∉ Z j` (`hconv`). Suppose that, measured through `e`, the loops of
`u k` converge to `γ (j + 1)` over the neck between the levels `j` and `j + 1`, uniformly in `k`
(`hneck`), and to `γ 0` below the level `0` (`hend₀`). Then `v j (s, t')` tends to the loop
`γ j` at `t` as `s → -∞` and `t' → t` together. -/
theorem tendsto_atBot_prod_nhds_toLoop_of_chain (he : Continuous e) (he_inj : Injective e)
    (hconv : ∀ j, TendstoLocallyUniformlyOn (fun k y ↦ e (u k (c j k + y.1, y.2)))
      (fun y ↦ e (v j y)) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j})
    (hc : ∀ j : Fin K, Tendsto (fun k ↦ c j.succ k - c j.castSucc k) atTop atTop)
    (hneck : ∀ j : Fin K, ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s, c j.castSucc k + R ≤ s →
      s ≤ c j.succ k - R → ∀ t : ℝ, dist (e (u k (s, t))) (e (γ j.succ.castSucc t)) < ε)
    (hend₀ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≤ c 0 k - R, ∀ t : ℝ,
      dist (e (u k (s, t))) (e (γ 0 t)) < ε)
    (j : Fin (K + 1)) (t : unitInterval) :
    Tendsto (v j) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 ((γ j.castSucc).toLoop t)) := by
  -- Far below the level `j`, the shifted cylinders are eventually close to `γ j`.
  have hclose : ∀ ε > 0, ∀ᶠ s in atBot, ∀ t : ℝ, ∀ᶠ k in atTop,
      dist (e (u k (c j k + s, t))) (e (γ j.castSucc t)) < ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := exists_eventually_forall_dist_lt_of_le_sub_of_chain hneck hend₀ j hε
    filter_upwards [eventually_le_atBot (-R)] with s hs t
    filter_upwards [hR, eventually_all.2 fun i ↦ (hc i).eventually_ge_atTop (R - s)]
      with k hk hck
    exact hk _ (by linarith) (fun i hi ↦ by subst hi; linarith [hck i]) t
  have h := tendsto_prod_nhds_of_tendsto_of_eventually_dist_lt (t := t)
    (he.isClosedEmbedding he_inj).isInducing (fun y hy ↦ (hconv j).tendsto_at hy) atBot_le_cofinite
    ((γ j.castSucc).continuous.comp continuous_quotient_mk').continuousAt hclose
  rwa [ContinuousMap.toLoop_apply, mul_one]

/-- **The limit cylinders of a chain of levels converge to the loops above them.** Let `u k` be
cylinders with a chain of levels: shifts `c j k`, for `j = 0, …, K`, with
`c (j + 1) k - c j k → +∞` (`hc`), such that `(s, t) ↦ u k (c j k + s, t)` converges to `v j`
through a continuous injective map `e` of the compact space `M`, locally uniformly at the points
`y` with `(y.1, Int.fract y.2) ∉ Z j` (`hconv`). Suppose that, measured through `e`, the loops of
`u k` converge to `γ (j + 1)` over the neck between the levels `j` and `j + 1`, uniformly in `k`
(`hneck`), and to `γ (K + 1)` above the level `K` (`hend₁`). Then `v j (s, t')` tends to the loop
`γ (j + 1)` at `t` as `s → +∞` and `t' → t` together. -/
theorem tendsto_atTop_prod_nhds_toLoop_of_chain (he : Continuous e) (he_inj : Injective e)
    (hconv : ∀ j, TendstoLocallyUniformlyOn (fun k y ↦ e (u k (c j k + y.1, y.2)))
      (fun y ↦ e (v j y)) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j})
    (hc : ∀ j : Fin K, Tendsto (fun k ↦ c j.succ k - c j.castSucc k) atTop atTop)
    (hneck : ∀ j : Fin K, ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s, c j.castSucc k + R ≤ s →
      s ≤ c j.succ k - R → ∀ t : ℝ, dist (e (u k (s, t))) (e (γ j.succ.castSucc t)) < ε)
    (hend₁ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≥ c (Fin.last K) k + R, ∀ t : ℝ,
      dist (e (u k (s, t))) (e (γ (Fin.last (K + 1)) t)) < ε)
    (j : Fin (K + 1)) (t : unitInterval) :
    Tendsto (v j) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ((γ j.succ).toLoop t)) := by
  -- Far above the level `j`, the shifted cylinders are eventually close to `γ (j + 1)`.
  have hclose : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t : ℝ, ∀ᶠ k in atTop,
      dist (e (u k (c j k + s, t))) (e (γ j.succ t)) < ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := exists_eventually_forall_dist_lt_of_add_le_of_chain hneck hend₁ j hε
    filter_upwards [eventually_ge_atTop R] with s hs t
    filter_upwards [hR, eventually_all.2 fun i ↦ (hc i).eventually_ge_atTop (R + s)]
      with k hk hck
    exact hk _ (by linarith) (fun i hi ↦ by subst hi; linarith [hck i]) t
  have h := tendsto_prod_nhds_of_tendsto_of_eventually_dist_lt (t := t)
    (he.isClosedEmbedding he_inj).isInducing (fun y hy ↦ (hconv j).tendsto_at hy) atTop_le_cofinite
    ((γ j.succ).continuous.comp continuous_quotient_mk').continuousAt hclose
  rwa [ContinuousMap.toLoop_apply, mul_one]

end SymplecticGeometry.Floer.Trajectory

end
