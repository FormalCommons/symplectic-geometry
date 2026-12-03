/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import TauCeti.Analysis.ODE.UniformTime

/-!
# Local solutions of a time-dependent equation on a uniform time interval

Let `W : E → (V →L[ℝ] E)` be `C¹` at `x₀` and let `ξ : ℝ → V` be continuous. This file shows that
the time-dependent equation `y' = W y (ξ t)` has, for every initial time `t₀` in a compact
interval `[a, b]`, a solution with `y t₀ = x₀` on `(t₀ - ε, t₀ + ε)`, for one `ε > 0` that does
not depend on `t₀`, and that these solutions stay in any given neighbourhood of `x₀`.

The proof follows from Tau Ceti's
`TauCeti.exists_forall_mem_Ioo_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem`
by compactness of `[a, b]`. Around each time `c`, applied to the field `(t, y) ↦ W y (ξ t)`,
which is Lipschitz in `y` near `(c, x₀)` because `W` is `C¹` at `x₀` and `ξ` is bounded near
`c`, that theorem gives one interval of existence for all initial times near `c`. A Lebesgue
number of the resulting cover of `[a, b]` is then a length `ε` that serves every initial time of
`[a, b]`. Tau Ceti's theorem gives a common interval only for initial times near a single time;
the result here gives one for all initial times of a compact interval.
Tau Ceti's `ContDiffAt.exists_forall_mem_ball_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem` is the
autonomous counterpart, for a field `y ↦ g y` that does not depend on time.

## Main results

* `ContDiffAt.exists_pos_forall_mem_Icc_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem`: the uniform
  local existence above.
-/

public section

open Set Metric
open scoped NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

open TauCeti in
/-- If `W : E → (V →L[ℝ] E)` is `C¹` at `x₀` and `ξ : ℝ → V` is continuous, then for every compact
interval `[a, b]` and every neighbourhood `s` of `x₀` there is `ε > 0` such that, for each
`t₀ ∈ [a, b]`, the equation `y' = W y (ξ t)` has a solution `y` with `y t₀ = x₀` that stays in `s`
on `(t₀ - ε, t₀ + ε)`. -/
theorem ContDiffAt.exists_pos_forall_mem_Icc_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem
    {W : E → V →L[ℝ] E} {x₀ : E} (hW : ContDiffAt ℝ 1 W x₀) {ξ : ℝ → V} (hξ : Continuous ξ)
    (a b : ℝ) {s : Set E} (hs : s ∈ 𝓝 x₀) :
    ∃ ε > 0, ∀ t₀ ∈ Icc a b, ∃ y : ℝ → E, y t₀ = x₀ ∧
      ∀ t ∈ Ioo (t₀ - ε) (t₀ + ε), HasDerivAt y (W (y t) (ξ t)) t ∧ y t ∈ s := by
  obtain ⟨K, U, hU, hK⟩ := hW.exists_lipschitzOnWith
  -- Around each time `c`, Tau Ceti's uniform-time theorem gives a radius `τ c` that works for
  -- every initial time within `τ c` of `c`.
  have hloc (c : ℝ) : ∃ τ > (0 : ℝ), ∀ t₁ ∈ Ioo (c - τ) (c + τ), ∃ y : ℝ → E, y t₁ = x₀ ∧
      ∀ t ∈ Ioo (c - τ) (c + τ), HasDerivAt y (W (y t) (ξ t)) t ∧ y t ∈ s := by
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := c - 1) (b := c + 1)).exists_bound_of_continuousOn
      hξ.continuousOn
    have hVc : ∀ᶠ p in 𝓝 (c, x₀), ContinuousAt (fun p : ℝ × E ↦ W p.2 (ξ p.1)) p := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hW.eventually (by simp))] with p (hp : ContDiffAt ℝ 1 W p.2)
      exact (hp.continuousAt.comp continuous_snd.continuousAt).clm_apply
        (hξ.comp continuous_fst).continuousAt
    have hVL : ∃ (K' : ℝ≥0) (s' : Set (ℝ × E)), s' ∈ 𝓝 (c, x₀) ∧
        ∀ r, LipschitzOnWith K' (fun x ↦ W x (ξ r)) {x | (r, x) ∈ s'} := by
      refine ⟨K * B.toNNReal, Icc (c - 1) (c + 1) ×ˢ U,
        prod_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)) hU, fun r ↦
        LipschitzOnWith.of_dist_le_mul fun x hx x' hx' ↦ ?_⟩
      rw [dist_eq_norm, ← sub_apply]
      calc ‖(W x - W x') (ξ r)‖ ≤ (K * dist x x') * B.toNNReal :=
            (W x - W x').le_of_opNorm_le_of_le
              (by rw [← dist_eq_norm]; exact hK.dist_le_mul x hx.2 x' hx'.2)
              ((hB r hx.1).trans (Real.le_coe_toNNReal B))
        _ = ↑(K * B.toNNReal) * dist x x' := by push_cast; ring
    obtain ⟨r, hr, τ, hτ, h⟩ :=
      exists_forall_mem_Ioo_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt_and_mem
        hVc hVL (prod_mem_nhds Filter.univ_mem hs)
    refine ⟨τ, hτ, fun t₁ ht₁ ↦ ?_⟩
    obtain ⟨y, hy₀, hy⟩ := h t₁ ht₁ x₀ (mem_closedBall_self hr.le)
    exact ⟨y, hy₀, fun t ht ↦ ⟨(hy t ht).1, (hy t ht).2.2⟩⟩
  -- A Lebesgue number of the cover of `[a, b]` by these intervals is one length for all of it.
  choose τ hτ hsol using hloc
  obtain ⟨ε, hε, hετ⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := a) (b := b))
    (c := fun c ↦ ball c (τ c)) (fun _ ↦ isOpen_ball)
    (fun t _ ↦ mem_iUnion.2 ⟨t, mem_ball_self (hτ t)⟩)
  refine ⟨ε, hε, fun t₀ ht₀ ↦ ?_⟩
  obtain ⟨c, hc⟩ := hετ t₀ ht₀
  rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo] at hc
  obtain ⟨y, hy₀, hy⟩ := hsol c t₀ (hc ⟨by linarith, by linarith⟩)
  exact ⟨y, hy₀, fun t ht ↦ hy t (hc ht)⟩

end
