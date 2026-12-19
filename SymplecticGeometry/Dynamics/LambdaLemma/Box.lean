/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
import SymplecticGeometry.Analysis.Calculus.ContDiff.Lipschitz
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The box estimates of a `C¹` map at a hyperbolic fixed point

Let `F` be a map of `Eₛ × Eᵤ`, `C¹` near the origin, with `Eᵤ` proper, which keeps the stable axis
`y = 0` and the unstable axis `x = 0` near the origin and whose derivative at the origin is
`S × T`, with `‖S‖ < 1` and `‖T⁻¹‖⁻¹ > 1`. This file shows that on every small enough box
`‖x‖, ‖y‖ ≤ r`, `F` satisfies the box estimates of the λ-lemma in Lipschitz form: those of Tau
Ceti's `TauCeti.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`, and of the
library's `SymplecticGeometry.exists_forall_graphIter_lipschitzOnWith` and
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`, with constants chosen from the
derivative and a slope bound.

## Main results

* `ContDiffAt.exists_box_estimates_of_hasFDerivAt_prodMap`: for every `ε > 0` there is `R > 0`
  such that on every box of radius `r < R`, `F` keeps both axes, its stable component contracts
  with constant `‖S‖₊ + ε` up to an error `ε` in `y` (an arbitrarily small error near the unstable
  axis), and its unstable component is `T` up to an error `ε`.
* `ContDiffAt.exists_box_estimates`: given a slope bound `σ`, there are constants `k < 1 < m`, `ε`
  and `L ≥ σ` with `m + ε (1 + L) ≤ ‖T⁻¹‖₊⁻¹` and `k L + ε ≤ m L` such that every box of radius
  `r ≤ r₀` satisfies the hypotheses of `SymplecticGeometry.exists_forall_graphIter_lipschitzOnWith`
  with `B = T`.

## Implementation notes

Tau Ceti proves these estimates inside
`ContDiffAt.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`
(`TauCeti/Dynamics/LambdaLemma/ContDiff.lean`), through its `private` theorems `exists_slab` and
`exists_box`, and chooses the constants at the start of that proof. The results here are those
estimates and that choice of constants (`k = ‖S‖₊ + ε`, `L = σ + 1`), proved again in a public
form. The slab estimate is the general fact
`ContDiffOn.exists_lipschitzOnWith_snd_of_apply_zero_eq_zero`, whose proof goes through
`IsCompact.eventually_forall_of_forall_eventually` rather than a thickening of a compact set; one
radius is taken for all the conditions near the origin at once; and the estimates are stated for
every box of radius less than that radius.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal

namespace ContDiffAt

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ]
  [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ] [ProperSpace Eᵤ]
  {F : Eₛ × Eᵤ → Eₛ × Eᵤ} {S : Eₛ →L[ℝ] Eₛ} {T : Eᵤ ≃L[ℝ] Eᵤ}

/-- **The box estimates for a given error.** Let `F` be `C¹` at the origin of `Eₛ × Eᵤ`, with `Eᵤ`
proper, with derivative `S × T` there, and keep the unstable axis `x = 0` and the stable axis
`y = 0` near the origin. Then for every `ε > 0` there is `R > 0` such that on every box
`‖x‖, ‖y‖ ≤ r` with `r < R`, `F` keeps both axes, its stable component satisfies
`‖(F p).1 - (F q).1‖ ≤ (‖S‖₊ + ε) ‖p.1 - q.1‖ + ε ‖p.2 - q.2‖`, and also, for every `η > 0`, the
same bound with `η` in place of the second `ε` for `p` and `q` in a thin slab `‖x‖ ≤ δ`, and its
unstable component is `T` up to an `ε`-Lipschitz error. -/
theorem exists_box_estimates_of_hasFDerivAt_prodMap (hF : ContDiffAt ℝ 1 F 0)
    (hF' : HasFDerivAt F (S.prodMap (T : Eᵤ →L[ℝ] Eᵤ)) 0)
    (hFs : ∀ᶠ y in 𝓝 (0 : Eᵤ), (F (0, y)).1 = 0) (hFu : ∀ᶠ x in 𝓝 (0 : Eₛ), (F (x, 0)).2 = 0)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ R > 0, ∀ r < R, (∀ y ∈ closedBall (0 : Eᵤ) r, (F (0, y)).1 = 0) ∧
      (∀ x ∈ closedBall (0 : Eₛ) r, (F (x, 0)).2 = 0) ∧
      (∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
          ‖(F p).1 - (F q).1‖ ≤ (‖S‖₊ + ε : ℝ≥0) * ‖p.1 - q.1‖ + ε * ‖p.2 - q.2‖) ∧
      (∀ η : ℝ≥0, 0 < η → ∃ δ > 0, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ‖p.1‖ ≤ δ → ‖q.1‖ ≤ δ →
          ‖(F p).1 - (F q).1‖ ≤ (‖S‖₊ + ε : ℝ≥0) * ‖p.1 - q.1‖ + η * ‖p.2 - q.2‖) ∧
      (∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
        ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
          ‖(F p).2 - (F q).2 - T (p.2 - q.2)‖ ≤ ε * (‖p.1 - q.1‖ + ‖p.2 - q.2‖)) := by
  obtain ⟨s, hs, happrox⟩ :=
    (hF.hasStrictFDerivAt hF' one_ne_zero).approximates_deriv_on_nhds (Or.inr hε)
  -- One ball around the origin on which `F` approximates `S × T`, is `C¹` and keeps both axes.
  have hnear : ∀ᶠ p : Eₛ × Eᵤ in 𝓝 0, p ∈ s ∧ ContDiffAt ℝ 1 F p ∧
      (F (0, p.2)).1 = 0 ∧ (F (p.1, 0)).2 = 0 :=
    (eventually_mem_set.2 hs).and <| (hF.eventually (by simp)).and <|
      ((continuous_snd.tendsto' 0 0 rfl).eventually hFs).and
        ((continuous_fst.tendsto' 0 0 rfl).eventually hFu)
  obtain ⟨R, hR, hRp⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  refine ⟨R, hR, fun r hr ↦ ?_⟩
  have hball (x : Eₛ) (y : Eᵤ) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : (x, y) ∈ ball (0 : Eₛ × Eᵤ) R :=
    mem_ball_zero_iff.2 (by rw [Prod.norm_def]; exact (max_le hx hy).trans_lt hr)
  have hbox : closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ⊆ s := fun p hp ↦
    (hRp p (hball p.1 p.2 (mem_closedBall_zero_iff.1 hp.1) (mem_closedBall_zero_iff.1 hp.2))).1
  have happrox' := happrox.mono_set hbox
  refine ⟨fun y hy ↦ ?_, fun x hx ↦ ?_, fun p hp q hq ↦ happrox'.norm_fst_sub_le hp hq,
    fun η hη ↦ ?_, fun p hp q hq ↦ happrox'.norm_snd_sub_sub_le hp hq⟩
  · have hy' := mem_closedBall_zero_iff.1 hy
    exact (hRp _ (hball 0 y (by simpa using (norm_nonneg y).trans hy') hy')).2.2.1
  · have hx' := mem_closedBall_zero_iff.1 hx
    exact (hRp _ (hball x 0 hx' (by simpa using (norm_nonneg x).trans hx'))).2.2.2
  -- Near the unstable axis the stable component is `η`-Lipschitz in `y`; split the difference at
  -- `(p.1, q.2)`, where the `y`-step is small and the `x`-step contracts.
  obtain ⟨δ, hδ, hslab⟩ := ContDiffOn.exists_lipschitzOnWith_snd_of_apply_zero_eq_zero
    (f := fun p ↦ (F p).1) hr
    (contDiff_fst.comp_contDiffOn fun p hp ↦ (hRp p hp).2.1.contDiffWithinAt)
    (fun y hy ↦ (hRp ((0 : Eₛ), y) (by simpa using hy)).2.2.1) hη
  refine ⟨δ, hδ, fun p hp q hq hp₁ _ ↦ ?_⟩
  have hmid : ((p.1, q.2) : Eₛ × Eᵤ) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    ⟨hp.1, hq.2⟩
  have hy : ‖(F p).1 - (F (p.1, q.2)).1‖ ≤ η * ‖p.2 - q.2‖ :=
    (hslab p.1 hp₁).norm_sub_le hp.2 hq.2
  have hx : ‖(F (p.1, q.2)).1 - (F q).1‖ ≤ (‖S‖₊ + ε : ℝ≥0) * ‖p.1 - q.1‖ := by
    simpa using happrox'.norm_fst_sub_le hmid hq
  calc ‖(F p).1 - (F q).1‖
      ≤ ‖(F p).1 - (F (p.1, q.2)).1‖ + ‖(F (p.1, q.2)).1 - (F q).1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (‖S‖₊ + ε : ℝ≥0) * ‖p.1 - q.1‖ + η * ‖p.2 - q.2‖ := by linarith

/-- **The box estimates of the λ-lemma for a `C¹` map at a hyperbolic fixed point.** Let `F` be
`C¹` at the origin of `Eₛ × Eᵤ`, with `Eᵤ` proper, with derivative `S × T` there, `‖S‖₊ < 1` and
`1 < ‖T⁻¹‖₊⁻¹`, and keep the unstable axis `x = 0` and the stable axis `y = 0` near the origin.
Then for every slope bound `σ` there are constants `k < 1 < m`, `ε` and `L ≥ σ` with
`m + ε (1 + L) ≤ ‖T⁻¹‖₊⁻¹` and `k L + ε ≤ m L`, and `r₀ > 0`, such that on every box
`‖x‖, ‖y‖ ≤ r` with `0 < r ≤ r₀`, `F` keeps both axes, its stable component contracts with
constant `k` up to an error `ε` in `y`, and up to an arbitrarily small error `η` on a thin slab
`‖x‖ ≤ δ`, and its unstable component is `T` up to an `ε`-Lipschitz error. These are the
hypotheses of `SymplecticGeometry.exists_forall_graphIter_lipschitzOnWith` with `B = T` and slope
bound `L`. -/
theorem exists_box_estimates (hF : ContDiffAt ℝ 1 F 0)
    (hF' : HasFDerivAt F (S.prodMap (T : Eᵤ →L[ℝ] Eᵤ)) 0)
    (hFs : ∀ᶠ y in 𝓝 (0 : Eᵤ), (F (0, y)).1 = 0) (hFu : ∀ᶠ x in 𝓝 (0 : Eₛ), (F (x, 0)).2 = 0)
    (hS : ‖S‖₊ < 1) (hT : 1 < ‖(T.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (σ : ℝ≥0) :
    ∃ k m ε L : ℝ≥0, k < 1 ∧ 1 < m ∧ σ ≤ L ∧
      m + ε * (1 + L) ≤ ‖(T.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ ∧ k * L + ε ≤ m * L ∧
      ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, (∀ y ∈ closedBall (0 : Eᵤ) r, (F (0, y)).1 = 0) ∧
        (∀ x ∈ closedBall (0 : Eₛ) r, (F (x, 0)).2 = 0) ∧
        (∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
          ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
            ‖(F p).1 - (F q).1‖ ≤ k * ‖p.1 - q.1‖ + ε * ‖p.2 - q.2‖) ∧
        (∀ η : ℝ≥0, 0 < η → ∃ δ > 0, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
          ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ‖p.1‖ ≤ δ → ‖q.1‖ ≤ δ →
            ‖(F p).1 - (F q).1‖ ≤ k * ‖p.1 - q.1‖ + η * ‖p.2 - q.2‖) ∧
        (∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
          ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
            ‖(F p).2 - (F q).2 - T (p.2 - q.2)‖ ≤ ε * (‖p.1 - q.1‖ + ‖p.2 - q.2‖)) := by
  set b := ‖(T.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹
  obtain ⟨m, hm, hmb⟩ := exists_between hT
  -- Every small enough error `ε` satisfies `‖S‖₊ + 2 ε < 1` and `m + (σ + 2) ε < b`.
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ≥0), ‖S‖₊ + 2 * ε < 1 ∧ m + (σ + 2) * ε < b :=
    (((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 _
        (by simp)).eventually (gt_mem_nhds hS)).and
      (((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 _
        (by simp)).eventually (gt_mem_nhds hmb))
  obtain ⟨ρ, hρ, hρε⟩ := Metric.eventually_nhds_iff.1 hsmall
  set ε : ℝ≥0 := (ρ / 2).toNNReal
  have hε : 0 < ε := Real.toNNReal_pos.2 (half_pos hρ)
  obtain ⟨hεS, hεT⟩ := hρε (y := ε) (by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.abs_eq,
      Real.coe_toNNReal _ (half_pos hρ).le]
    exact half_lt_self hρ)
  obtain ⟨R, hR, hbox⟩ := exists_box_estimates_of_hasFDerivAt_prodMap hF hF' hFs hFu hε
  refine ⟨‖S‖₊ + ε, m, ε, σ + 1, ?_, hm, le_self_add, ?_, ?_, R / 2, half_pos hR,
    fun r hr ↦ hbox r (hr.2.trans_lt (half_lt_self hR))⟩
  · calc ‖S‖₊ + ε ≤ ‖S‖₊ + 2 * ε := by gcongr; exact le_mul_of_one_le_left' one_le_two
      _ < 1 := hεS
  · calc m + ε * (1 + (σ + 1)) = m + (σ + 2) * ε := by ring
      _ ≤ b := hεT.le
  · -- `(‖S‖₊ + ε) (σ + 1) + ε ≤ (‖S‖₊ + 2 ε) (σ + 1) ≤ σ + 1 ≤ m (σ + 1)`.
    have hεσ : ε ≤ ε * (σ + 1) := le_mul_of_one_le_right' le_add_self
    calc (‖S‖₊ + ε) * (σ + 1) + ε ≤ (‖S‖₊ + ε) * (σ + 1) + ε * (σ + 1) := by
          gcongr
      _ = (‖S‖₊ + 2 * ε) * (σ + 1) := by ring
      _ ≤ 1 * (σ + 1) := mul_le_mul_of_nonneg_right hεS.le (by positivity)
      _ ≤ m * (σ + 1) := mul_le_mul_of_nonneg_right hm.le (by positivity)

end ContDiffAt

end
