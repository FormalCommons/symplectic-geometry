/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.MetricSpace.CylinderStrip

/-!
# Chains of levels and the ends of their limit cylinders

Let `u k : ℝ × ℝ → M` be a sequence of cylinders, such as the cylinder maps of a sequence of Floer
trajectories. A chain of `K + 1` levels on them is given by shifts `c j k`, for `j = 0, …, K`,
and loops `γ j`, for `j = 0, …, K + 1`, such that, as a breaking analysis gives, consecutive
shifts drift apart, over the neck between the levels `j` and `j + 1` the loops of `u k` are
uniformly close to `γ (j + 1)`, and over the two ends they are uniformly close to `γ 0` and to
`γ (K + 1)`. The structure `SymplecticGeometry.IsLevelChain` bundles these conditions.

Suppose moreover that the shifted cylinders `(s, t) ↦ u k (c j k + s, t)` converge through `e` to
limits `v j`, locally uniformly off the translates of finite sets `Z j`. This file shows that
`v j` then tends to `γ j` at `-∞` and to `γ (j + 1)` at `+∞`, jointly in `(s, t)`. The theorem
`exists_pos_forall_eventually_coe_cylinderClass_vsub_chain_eq_neg_sum_sphericalClass`
(`Limit/ChainClass.lean`) takes these ends of the limits from here, to define their classes.

## Proof

For a fixed height `s` far below the level `j`, the point `c j k + s` lies in the neck below the
level for all large `k`, since the shifts drift apart, or in the lower end when `j = 0`; there
`u k` is close to the loop `γ j`. Off the translates of `Z j` the limit `v j` is the pointwise
limit, so it is close to `γ j` there too, and `e` is a closed embedding since `M` is compact
(`SymplecticGeometry.tendsto_prod_nhds_of_tendsto_of_eventually_dist_lt`).

## Main definitions

* `SymplecticGeometry.IsLevelChain e u c γ`: the shifts `c` form a chain of levels on the
  cylinders `u`, with the loops `γ`, measured through `e`.

## Main results

In the namespace `SymplecticGeometry`:

* `eventually_lt_abs_sub_of_tendsto_sub`: shifts that drift apart are eventually more than any `R`
  apart; `eventually_lt_abs_sub_of_tendsto_sub_of_fst_eq` says the same of two shifts of one
  family, for shifts given in families.

In the namespace `SymplecticGeometry.IsLevelChain`:

* `tendsto_sub_of_lt`: any two levels `j < j'` drift apart, not only consecutive ones.
* `eventually_lt_abs_sub`: two distinct levels eventually have shifts more than any `R` apart.
* `comp_tendsto`: a chain of levels stays one along every subsequence.
* `exists_eventually_forall_dist_lt_of_le_sub`: below a level `j`, down to the level `j - 1` if
  there is one, the loops of `u k` are uniformly close to `γ j`.
* `exists_eventually_forall_dist_lt_of_add_le`: above a level `j`, up to the level `j + 1` if
  there is one, the loops of `u k` are uniformly close to `γ (j + 1)`.
* `tendsto_atBot_prod_nhds_toLoop`: the limit `v j` tends to `γ j` at `-∞`.
* `tendsto_atTop_prod_nhds_toLoop`: the limit `v j` tends to `γ (j + 1)` at `+∞`.

The proofs of `eventually_lt_abs_sub_of_tendsto_sub` and
`eventually_lt_abs_sub_of_tendsto_sub_of_fst_eq` adapt that of the private lemma
`tendsto_abs_sub_atTop` of Tau Ceti's
`TauCeti/Geometry/Symplectic/Floer/PairOfPants/Compactness/TotalEnergy.lean`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Filter Function Topology

namespace SymplecticGeometry

variable {M F : Type*} [TopologicalSpace M] {K : ℕ}

/-- **Drifting shifts are eventually far apart.** If the shifts `c j` drift apart along `l`, in
the sense that `c j' k - c j k → +∞` for all `j < j'`, then two distinct `j ≠ j'` eventually have
shifts more than any given `R` apart. -/
theorem eventually_lt_abs_sub_of_tendsto_sub {ι α : Type*} [LinearOrder ι] {l : Filter α}
    {c : ι → α → ℝ} (hc : ∀ j j', j < j' → Tendsto (fun k ↦ c j' k - c j k) l atTop)
    {j j' : ι} (hjj' : j ≠ j') (R : ℝ) : ∀ᶠ k in l, R < |c j k - c j' k| := by
  refine Tendsto.eventually_gt_atTop ?_ R
  rcases hjj'.lt_or_gt with hlt | hlt
  · simp only [abs_sub_comm (c j _)]
    exact tendsto_abs_atTop_atTop.comp (hc j j' hlt)
  · exact tendsto_abs_atTop_atTop.comp (hc j' j hlt)

/-- **Drifting shifts of one family are eventually far apart.** Let shifts `c r j` be given in
families indexed by `r`, those of each family drifting apart along `l`: `c r j' k - c r j k → +∞`
for all `j < j'`. Then two distinct indices `a ≠ b` of the same family, `a.1 = b.1`, eventually
have shifts more than any given `R` apart. -/
theorem eventually_lt_abs_sub_of_tendsto_sub_of_fst_eq {ι α : Type*} {κ : ι → Type*}
    [∀ r, LinearOrder (κ r)] {l : Filter α} {c : ∀ r, κ r → α → ℝ}
    (hc : ∀ r j j', j < j' → Tendsto (fun k ↦ c r j' k - c r j k) l atTop)
    {a b : Σ r, κ r} (hab : a ≠ b) (hr : a.1 = b.1) (R : ℝ) :
    ∀ᶠ k in l, R < |c a.1 a.2 k - c b.1 b.2 k| := by
  obtain ⟨r, j⟩ := a
  obtain ⟨r', j'⟩ := b
  obtain rfl : r = r' := hr
  exact eventually_lt_abs_sub_of_tendsto_sub (hc r) (fun h : j = j' ↦ hab (h ▸ rfl)) R

/-- **A chain of levels.** The shifts `c j k`, for `j = 0, …, K`, form a chain of `K + 1` levels
on the cylinders `u k`, with the loops `γ j`, for `j = 0, …, K + 1`, measured through `e`, when:

* consecutive shifts drift apart, `c (j + 1) k - c j k → +∞` (`tendsto_sub`);
* over the neck between the levels `j` and `j + 1`, the loops of `u k` converge to `γ (j + 1)`
  uniformly in `k`: for every `ε > 0` there is `R` such that, for all large `k`, `u k (s, t)` is
  `ε`-close to `γ (j + 1) t` through `e` for `c j k + R ≤ s ≤ c (j + 1) k - R` (`neck`);
* over the two ends the loops of `u k` converge in the same way to `γ 0`, for `s ≤ c 0 k - R`
  (`end₀`), and to `γ (K + 1)`, for `s ≥ c K k + R` (`end₁`).

Unlike `TauCeti.SmoothTwoForm.IsLevelChain`, this asks nothing of the limits at the levels and
nothing of the energy: it only says how the cylinders behave between and beyond the levels. -/
structure IsLevelChain [Dist F] (e : M → F) (u : ℕ → ℝ × ℝ → M) (c : Fin (K + 1) → ℕ → ℝ)
    (γ : Fin (K + 2) → C(AddCircle (1 : ℝ), M)) : Prop where
  /-- Consecutive shifts drift apart. -/
  tendsto_sub : ∀ j : Fin K, Tendsto (fun k ↦ c j.succ k - c j.castSucc k) atTop atTop
  /-- Over the neck between the levels `j` and `j + 1`, the loops of `u k` are uniformly close
  to `γ (j + 1)`. -/
  neck : ∀ j : Fin K, ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s, c j.castSucc k + R ≤ s →
    s ≤ c j.succ k - R → ∀ t : ℝ, dist (e (u k (s, t))) (e (γ j.succ.castSucc t)) < ε
  /-- Below the level `0`, the loops of `u k` are uniformly close to `γ 0`. -/
  end₀ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≤ c 0 k - R, ∀ t : ℝ,
    dist (e (u k (s, t))) (e (γ 0 t)) < ε
  /-- Above the level `K`, the loops of `u k` are uniformly close to `γ (K + 1)`. -/
  end₁ : ∀ ε > 0, ∃ R, ∀ᶠ k in atTop, ∀ s ≥ c (Fin.last K) k + R, ∀ t : ℝ,
    dist (e (u k (s, t))) (e (γ (Fin.last (K + 1)) t)) < ε

namespace IsLevelChain

variable {e : M → F} {u : ℕ → ℝ × ℝ → M} {c : Fin (K + 1) → ℕ → ℝ}
  {γ : Fin (K + 2) → C(AddCircle (1 : ℝ), M)}

section Dist

variable [Dist F]

/-- **Any two levels of a chain drift apart.** On a chain of levels, `c j' k - c j k → +∞` for
all levels `j < j'`, not only for consecutive ones. -/
theorem tendsto_sub_of_lt (h : IsLevelChain e u c γ) {j j' : Fin (K + 1)} (hjj' : j < j') :
    Tendsto (fun k ↦ c j' k - c j k) atTop atTop := by
  induction j' using Fin.induction with
  | zero => exact absurd hjj' (Fin.not_lt_zero j)
  | succ i ih =>
    rcases (Fin.le_castSucc_iff.2 hjj').lt_or_eq with hlt | rfl
    · exact ((h.tendsto_sub i).atTop_add_atTop (ih hlt)).congr fun k ↦ sub_add_sub_cancel _ _ _
    · exact h.tendsto_sub i

/-- **Distinct levels of a chain are eventually far apart.** On a chain of levels, two distinct
levels `j ≠ j'` eventually have shifts more than any given `R` apart. -/
theorem eventually_lt_abs_sub (h : IsLevelChain e u c γ) {j j' : Fin (K + 1)} (hjj' : j ≠ j')
    (R : ℝ) : ∀ᶠ k in atTop, R < |c j k - c j' k| :=
  eventually_lt_abs_sub_of_tendsto_sub (fun _ _ ↦ h.tendsto_sub_of_lt) hjj' R

/-- A chain of levels stays a chain of levels along every reindexing `χ` that tends to infinity,
in particular along every subsequence. -/
theorem comp_tendsto (h : IsLevelChain e u c γ) {χ : ℕ → ℕ} (hχ : Tendsto χ atTop atTop) :
    IsLevelChain e (fun k ↦ u (χ k)) (fun j k ↦ c j (χ k)) γ where
  tendsto_sub j := (h.tendsto_sub j).comp hχ
  neck j ε hε := (h.neck j ε hε).imp fun _ hR ↦ hχ.eventually hR
  end₀ ε hε := (h.end₀ ε hε).imp fun _ hR ↦ hχ.eventually hR
  end₁ ε hε := (h.end₁ ε hε).imp fun _ hR ↦ hχ.eventually hR

/-- **The cylinders of a chain below a level.** On a chain of levels, for every level `j` and
`ε > 0` there is `R` such that, for all large `k`, `u k (s, t)` is `ε`-close to `γ j t` through
`e` at every height `s ≤ c j k - R` that lies at least `R` above `c (j - 1) k` when `j ≠ 0`. -/
theorem exists_eventually_forall_dist_lt_of_le_sub (h : IsLevelChain e u c γ) (j : Fin (K + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ᶠ k in atTop, ∀ s ≤ c j k - R, (∀ i : Fin K, i.succ = j → c i.castSucc k + R ≤ s) →
      ∀ t : ℝ, dist (e (u k (s, t))) (e (γ j.castSucc t)) < ε := by
  induction j using Fin.cases with
  | zero =>
    obtain ⟨R, hR⟩ := h.end₀ ε hε
    refine ⟨R, hR.mono fun k hk s hs _ t ↦ ?_⟩
    rw [Fin.castSucc_zero]
    exact hk s hs t
  | succ j =>
    obtain ⟨R, hR⟩ := h.neck j ε hε
    exact ⟨R, hR.mono fun k hk s hs hlo t ↦ hk s (hlo j rfl) hs t⟩

/-- **The cylinders of a chain above a level.** On a chain of levels, for every level `j` and
`ε > 0` there is `R` such that, for all large `k`, `u k (s, t)` is `ε`-close to `γ (j + 1) t`
through `e` at every height `s ≥ c j k + R` that lies at least `R` below `c (j + 1) k` when
`j ≠ K`. -/
theorem exists_eventually_forall_dist_lt_of_add_le (h : IsLevelChain e u c γ) (j : Fin (K + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R, ∀ᶠ k in atTop, ∀ s ≥ c j k + R, (∀ i : Fin K, i.castSucc = j → s ≤ c i.succ k - R) →
      ∀ t : ℝ, dist (e (u k (s, t))) (e (γ j.succ t)) < ε := by
  induction j using Fin.lastCases with
  | last =>
    obtain ⟨R, hR⟩ := h.end₁ ε hε
    refine ⟨R, hR.mono fun k hk s hs _ t ↦ ?_⟩
    rw [Fin.succ_last]
    exact hk s hs t
  | cast j =>
    obtain ⟨R, hR⟩ := h.neck j ε hε
    refine ⟨R, hR.mono fun k hk s hs hhi t ↦ ?_⟩
    rw [Fin.succ_castSucc]
    exact hk s hs (hhi j rfl) t

end Dist

variable [CompactSpace M] [MetricSpace F] {Z : Fin (K + 1) → Finset (ℝ × ℝ)}
  {v : Fin (K + 1) → ℝ × ℝ → M}

/-- **The limit cylinders of a chain of levels converge to the loops below them.** Let the shifts
`c j k` form a chain of levels on the cylinders `u k`, with the loops `γ j`, measured through a
continuous injective map `e` of the compact space `M`, and suppose that
`(s, t) ↦ u k (c j k + s, t)` converges to `v j` through `e`, locally uniformly at the points `y`
with `(y.1, Int.fract y.2) ∉ Z j` (`hconv`). Then `v j (s, t')` tends to the loop `γ j` at `t`
as `s → -∞` and `t' → t` together. -/
theorem tendsto_atBot_prod_nhds_toLoop (h : IsLevelChain e u c γ) (he : Continuous e)
    (he_inj : Injective e)
    (hconv : ∀ j, TendstoLocallyUniformlyOn (fun k y ↦ e (u k (c j k + y.1, y.2)))
      (fun y ↦ e (v j y)) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j})
    (j : Fin (K + 1)) (t : unitInterval) :
    Tendsto (v j) (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 ((γ j.castSucc).toLoop t)) := by
  -- Far below the level `j`, the shifted cylinders are eventually close to `γ j`.
  have hclose : ∀ ε > 0, ∀ᶠ s in atBot, ∀ t : ℝ, ∀ᶠ k in atTop,
      dist (e (u k (c j k + s, t))) (e (γ j.castSucc t)) < ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := h.exists_eventually_forall_dist_lt_of_le_sub j hε
    filter_upwards [eventually_le_atBot (-R)] with s hs t
    filter_upwards [hR, eventually_all.2 fun i ↦ (h.tendsto_sub i).eventually_ge_atTop (R - s)]
      with k hk hck
    exact hk _ (by linarith) (fun i hi ↦ by subst hi; linarith [hck i]) t
  have hlim := tendsto_prod_nhds_of_tendsto_of_eventually_dist_lt (t := t)
    (he.isClosedEmbedding he_inj).isInducing (fun y hy ↦ (hconv j).tendsto_at hy) atBot_le_cofinite
    ((γ j.castSucc).continuous.comp continuous_quotient_mk').continuousAt hclose
  rwa [ContinuousMap.toLoop_apply, mul_one]

/-- **The limit cylinders of a chain of levels converge to the loops above them.** Let the shifts
`c j k` form a chain of levels on the cylinders `u k`, with the loops `γ j`, measured through a
continuous injective map `e` of the compact space `M`, and suppose that
`(s, t) ↦ u k (c j k + s, t)` converges to `v j` through `e`, locally uniformly at the points `y`
with `(y.1, Int.fract y.2) ∉ Z j` (`hconv`). Then `v j (s, t')` tends to the loop `γ (j + 1)` at
`t` as `s → +∞` and `t' → t` together. -/
theorem tendsto_atTop_prod_nhds_toLoop (h : IsLevelChain e u c γ) (he : Continuous e)
    (he_inj : Injective e)
    (hconv : ∀ j, TendstoLocallyUniformlyOn (fun k y ↦ e (u k (c j k + y.1, y.2)))
      (fun y ↦ e (v j y)) atTop {y : ℝ × ℝ | (y.1, Int.fract y.2) ∉ Z j})
    (j : Fin (K + 1)) (t : unitInterval) :
    Tendsto (v j) (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 ((γ j.succ).toLoop t)) := by
  -- Far above the level `j`, the shifted cylinders are eventually close to `γ (j + 1)`.
  have hclose : ∀ ε > 0, ∀ᶠ s in atTop, ∀ t : ℝ, ∀ᶠ k in atTop,
      dist (e (u k (c j k + s, t))) (e (γ j.succ t)) < ε := by
    intro ε hε
    obtain ⟨R, hR⟩ := h.exists_eventually_forall_dist_lt_of_add_le j hε
    filter_upwards [eventually_ge_atTop R] with s hs t
    filter_upwards [hR, eventually_all.2 fun i ↦ (h.tendsto_sub i).eventually_ge_atTop (R + s)]
      with k hk hck
    exact hk _ (by linarith) (fun i hi ↦ by subst hi; linarith [hck i]) t
  have hlim := tendsto_prod_nhds_of_tendsto_of_eventually_dist_lt (t := t)
    (he.isClosedEmbedding he_inj).isInducing (fun y hy ↦ (hconv j).tendsto_at hy) atTop_le_cofinite
    ((γ j.succ).continuous.comp continuous_quotient_mk').continuousAt hclose
  rwa [ContinuousMap.toLoop_apply, mul_one]

end IsLevelChain

end SymplecticGeometry

end
