/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import SymplecticGeometry.Dynamics.LambdaLemma.GraphTransform
import SymplecticGeometry.Analysis.Calculus.ContDiff.Lipschitz
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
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
derivative and a slope bound. The estimates are stated as `SymplecticGeometry.SlabBoxEstimates`.

## Main results

* `SymplecticGeometry.BoxEstimates.of_approximatesLinearOn`: a map that keeps both axes of the box
  and approximates `A × B` on it with constant `ε` satisfies the box estimates with constants
  `‖A‖₊ + ε` and `ε`.
* `ContDiffAt.exists_box_estimates_of_hasFDerivAt_prodMap`: for every `ε > 0` there is `R > 0`
  such that on every box of radius `r < R`, `F` keeps both axes, its stable component contracts
  with constant `‖S‖₊ + ε` up to an error `ε` in `y` (an arbitrarily small error near the unstable
  axis), and its unstable component is `T` up to an error `ε`.
* `ContDiffAt.exists_box_estimates`: given a slope bound `σ` and `ε₀ > 0`, there are constants
  `k < 1 < m`, `ε ≤ ε₀` with `ε ≤ ε₀ (m - k)`, and `L ≥ σ` with `m + ε (1 + L) ≤ ‖T⁻¹‖₊⁻¹` and
  `k L + ε ≤ m L` such that every box of radius `r ≤ r₀` satisfies the hypotheses of
  `SymplecticGeometry.exists_forall_graphIter_lipschitzOnWith` with `B = T`.
* `SymplecticGeometry.exists_boxEstimates_of_approximatesLinearOn_prodMap`: the constants for a
  map `F` that keeps both axes of the box and approximates `L × B` with error `η s`, where
  `‖L‖ ≤ exp (-α s)` and `exp (α s) ≤ ‖B⁻¹‖₊⁻¹`, as the time-`s` map of a flow near a hyperbolic
  rest point does: there is `η₀ > 0`, which does not depend on `s`, `F` or the box, such that for
  `η ≤ η₀` and every `s ∈ (0, 1]` the box estimates hold with constants satisfying the conditions
  of `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`.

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

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ]
  [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]

/-- A map of `Eₛ × Eᵤ` that keeps the unstable axis `x = 0` and the stable axis `y = 0` of the box
`‖x‖, ‖y‖ ≤ r` and approximates `A × B` on it with constant `ε` satisfies the box estimates
`SymplecticGeometry.BoxEstimates F r (‖A‖₊ + ε) ε B`. -/
theorem BoxEstimates.of_approximatesLinearOn {F : Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}
    {A : Eₛ →L[ℝ] Eₛ} {B : Eᵤ ≃L[ℝ] Eᵤ} {ε : ℝ≥0}
    (hF : ApproximatesLinearOn F (A.prodMap (B : Eᵤ →L[ℝ] Eᵤ))
      (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ε)
    (hFs : ∀ y ∈ closedBall (0 : Eᵤ) r, (F (0, y)).1 = 0)
    (hFu : ∀ x ∈ closedBall (0 : Eₛ) r, (F (x, 0)).2 = 0) :
    BoxEstimates F r (‖A‖₊ + ε) ε B :=
  ⟨hFs, hFu, fun _ hp _ hq ↦ hF.norm_fst_sub_le hp hq,
    fun _ hp _ hq ↦ hF.norm_snd_sub_sub_le hp hq⟩

end SymplecticGeometry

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
unstable component is `T` up to an `ε`-Lipschitz error: these are the box estimates
`SymplecticGeometry.SlabBoxEstimates F r (‖S‖₊ + ε) ε T`. -/
theorem exists_box_estimates_of_hasFDerivAt_prodMap (hF : ContDiffAt ℝ 1 F 0)
    (hF' : HasFDerivAt F (S.prodMap (T : Eᵤ →L[ℝ] Eᵤ)) 0)
    (hFs : ∀ᶠ y in 𝓝 (0 : Eᵤ), (F (0, y)).1 = 0) (hFu : ∀ᶠ x in 𝓝 (0 : Eₛ), (F (x, 0)).2 = 0)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ R > 0, ∀ r < R, SymplecticGeometry.SlabBoxEstimates F r (‖S‖₊ + ε) ε T := by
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
  refine ⟨.of_approximatesLinearOn happrox' (fun y hy ↦ ?_) (fun x hx ↦ ?_), fun η hη ↦ ?_⟩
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
Then for every slope bound `σ` and every `ε₀ > 0` there are constants `k < 1 < m`, `ε ≤ ε₀` with
`ε ≤ ε₀ (m - k)`, and `L ≥ σ` with `m + ε (1 + L) ≤ ‖T⁻¹‖₊⁻¹` and `k L + ε ≤ m L`, and `r₀ > 0`,
such that on every box `‖x‖, ‖y‖ ≤ r` with `0 < r ≤ r₀`, `F` keeps both axes, its stable
component contracts with constant `k` up to an error `ε` in `y`, and up to an arbitrarily small
error `η` on a thin slab `‖x‖ ≤ δ`, and its unstable component is `T` up to an `ε`-Lipschitz error
(`SymplecticGeometry.SlabBoxEstimates F r k ε T`). The bound `ε ≤ ε₀ (m - k)` makes the error
small against the gap `m - k`, not only small. These are the hypotheses on `F` of
`SymplecticGeometry.exists_forall_graphIter_lipschitzOnWith` with `B = T` and slope bound `L`. -/
theorem exists_box_estimates (hF : ContDiffAt ℝ 1 F 0)
    (hF' : HasFDerivAt F (S.prodMap (T : Eᵤ →L[ℝ] Eᵤ)) 0)
    (hFs : ∀ᶠ y in 𝓝 (0 : Eᵤ), (F (0, y)).1 = 0) (hFu : ∀ᶠ x in 𝓝 (0 : Eₛ), (F (x, 0)).2 = 0)
    (hS : ‖S‖₊ < 1) (hT : 1 < ‖(T.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (σ : ℝ≥0) {ε₀ : ℝ≥0}
    (hε₀ : 0 < ε₀) :
    ∃ k m ε L : ℝ≥0, k < 1 ∧ 1 < m ∧ σ ≤ L ∧ ε ≤ ε₀ ∧ ε ≤ ε₀ * (m - k) ∧
      m + ε * (1 + L) ≤ ‖(T.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ ∧ k * L + ε ≤ m * L ∧
      ∃ r₀ > 0, ∀ r ∈ Ioc 0 r₀, SymplecticGeometry.SlabBoxEstimates F r k ε T := by
  set b := ‖(T.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹
  obtain ⟨m, hm, hmb⟩ := exists_between hT
  -- Every small enough error `ε` satisfies `‖S‖₊ + 2 ε < 1`, `m + (σ + 2) ε < b`, `ε < ε₀` and
  -- `ε < ε₀ (m - 1)`; the last gives `ε ≤ ε₀ (m - k)`, since `k < 1`.
  have hε₀m : 0 < min ε₀ (ε₀ * (m - 1)) := lt_min hε₀ (mul_pos hε₀ (tsub_pos_of_lt hm))
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ≥0),
      (‖S‖₊ + 2 * ε < 1 ∧ m + (σ + 2) * ε < b) ∧ ε < min ε₀ (ε₀ * (m - 1)) :=
    ((((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 _
        (by simp)).eventually (gt_mem_nhds hS)).and
      (((continuous_const.add (continuous_const.mul continuous_id)).tendsto' 0 _
        (by simp)).eventually (gt_mem_nhds hmb))).and (gt_mem_nhds hε₀m)
  obtain ⟨ρ, hρ, hρε⟩ := Metric.eventually_nhds_iff.1 hsmall
  set ε : ℝ≥0 := (ρ / 2).toNNReal
  have hε : 0 < ε := Real.toNNReal_pos.2 (half_pos hρ)
  obtain ⟨⟨hεS, hεT⟩, hεε₀⟩ := hρε (y := ε) (by
    rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, NNReal.abs_eq,
      Real.coe_toNNReal _ (half_pos hρ).le]
    exact half_lt_self hρ)
  obtain ⟨R, hR, hbox⟩ := exists_box_estimates_of_hasFDerivAt_prodMap hF hF' hFs hFu hε
  have hk : ‖S‖₊ + ε < 1 :=
    calc ‖S‖₊ + ε ≤ ‖S‖₊ + 2 * ε := by gcongr; exact le_mul_of_one_le_left' one_le_two
      _ < 1 := hεS
  refine ⟨‖S‖₊ + ε, m, ε, σ + 1, hk, hm, le_self_add, (hεε₀.trans_le (min_le_left _ _)).le, ?_,
    ?_, ?_, R / 2, half_pos hR, fun r hr ↦ hbox r (hr.2.trans_lt (half_lt_self hR))⟩
  · calc ε ≤ ε₀ * (m - 1) := (hεε₀.trans_le (min_le_right _ _)).le
      _ ≤ ε₀ * (m - (‖S‖₊ + ε)) := by gcongr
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

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ]
  [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]

/-- **The box estimates at time `s`, uniformly in `s`.** Let `α > 0` and let `S > 0` be a slope
bound. There is `η₀ > 0`, which does not depend on `s`, `r`, `F`, `L` or `B`, with the following
property. Let `η ≤ η₀`, `s ∈ (0, 1]`, and let `F` be a map of `Eₛ × Eᵤ` that keeps the unstable
axis `x = 0` and the stable axis `y = 0` of the box `‖x‖, ‖y‖ ≤ r` and approximates `L × B` on it
with constant `η s`, where `‖L‖ ≤ exp (-α s)` and `exp (α s) ≤ ‖B⁻¹‖₊⁻¹`. Then there are constants
`k' ≤ 1 < m'` and `ε'` with `m' + ε' (1 + S) ≤ ‖B⁻¹‖₊⁻¹` and `k' S + ε' ≤ m' S` for which `F`
satisfies the box estimates `SymplecticGeometry.BoxEstimates F r k' ε' B`: these are the
conditions on the time-`s` maps in `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`.

Exchanging the roles of `Eₛ` and `Eᵤ` gives the conditions of
`SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith` on the reversed flow, read through
`Prod.swap`. -/
theorem exists_boxEstimates_of_approximatesLinearOn_prodMap {α : ℝ≥0} (hα : 0 < α)
    {S : ℝ≥0} (hS : 0 < S) :
    ∃ η₀ : ℝ≥0, 0 < η₀ ∧ ∀ η ≤ η₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (r : ℝ) (F : Eₛ × Eᵤ → Eₛ × Eᵤ)
      (L : Eₛ →L[ℝ] Eₛ) (B : Eᵤ ≃L[ℝ] Eᵤ), ‖L‖ ≤ Real.exp (-(α * s)) →
      Real.exp (α * s) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ →
      ApproximatesLinearOn F (L.prodMap (B : Eᵤ →L[ℝ] Eᵤ))
        (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) (η * s.toNNReal) →
      (∀ y ∈ closedBall (0 : Eᵤ) r, (F (0, y)).1 = 0) →
      (∀ x ∈ closedBall (0 : Eₛ) r, (F (x, 0)).2 = 0) →
      ∃ k' m' ε' : ℝ≥0, k' ≤ 1 ∧ 1 < m' ∧
        m' + ε' * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ ∧ k' * S + ε' ≤ m' * S ∧
        BoxEstimates F r k' ε' B := by
  replace hα : (0 : ℝ) < α := NNReal.coe_pos.2 hα
  -- On `(0, 1]`, `1 - exp (-α s) ≥ c s` with `c = α exp (-α)`, and `exp (α s) ≥ 1 + α s`.
  set c := α * Real.exp (-α)
  have hc0 : 0 < c := by positivity
  set η₁ := min (c * S / (1 + S)) (α / (2 * (1 + S)))
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  refine ⟨η₁.toNNReal, Real.toNNReal_pos.2 hη₁, fun η hη s hs r F L B hL hB hF hFs hFu ↦ ?_⟩
  have hη' : (η : ℝ) ≤ η₁ := by
    simpa [Real.coe_toNNReal _ hη₁.le] using NNReal.coe_le_coe.2 hη
  have hs0 : 0 < s := hs.1
  have hS1 : (0 : ℝ) < 1 + S := by positivity
  -- The error `η s` is small against `c s` and `α s`, with room for the slope `S`.
  have huc : η * s * (1 + S) ≤ S * (c * s) := by
    have := (le_div_iff₀ hS1).1 (hη'.trans (min_le_left _ _))
    calc η * s * (1 + S) = η * (1 + S) * s := by ring
      _ ≤ c * S * s := mul_le_mul_of_nonneg_right this hs.1.le
      _ = S * (c * s) := by ring
  have huα : η * s * (1 + S) ≤ α * s / 2 := by
    have := (le_div_iff₀ (by positivity)).1 (hη'.trans (min_le_right _ _))
    calc η * s * (1 + S) = η * (2 * (1 + S)) * s / 2 := by ring
      _ ≤ α * s / 2 := by gcongr
  have hexp : c * s ≤ 1 - Real.exp (-(α * s)) := by
    have h1 : Real.exp (-α) ≤ Real.exp (-(α * s)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_of_le_one_right hα.le hs.2))
    have h2 := Real.add_one_le_exp (α * s)
    have h3 : Real.exp (-(α * s)) * Real.exp (α * s) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_pos hα hs.1, Real.exp_pos (-α)]
  have hb : 1 + α * s ≤ (‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ : ℝ≥0) := by
    linarith [Real.add_one_le_exp (α * s)]
  have hm0 : (0 : ℝ) < 1 + α * s / 2 := by positivity
  refine ⟨‖L‖₊ + η * s.toNNReal, (1 + α * s / 2).toNNReal, η * s.toNNReal, ?_, ?_, ?_, ?_,
    .of_approximatesLinearOn hF hFs hFu⟩
  · rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hs0.le,
      coe_nnNorm, NNReal.coe_one]
    have : η * s ≤ c * s := le_of_mul_le_mul_right (huc.trans (by nlinarith)) hS1
    linarith
  · rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ hm0.le]
    linarith [mul_pos hα hs.1]
  · rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hs0.le, NNReal.coe_one,
      Real.coe_toNNReal _ hm0.le]
    linarith
  · rw [← NNReal.coe_le_coe]
    simp only [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ hs0.le, coe_nnNorm,
      Real.coe_toNNReal _ hm0.le]
    have h1 : ‖L‖ * S ≤ Real.exp (-(α * s)) * S :=
      mul_le_mul_of_nonneg_right hL S.coe_nonneg
    have h2 : (S : ℝ) * (c * s) ≤ S * (1 - Real.exp (-(α * s))) :=
      mul_le_mul_of_nonneg_left hexp S.coe_nonneg
    have h3 : (S : ℝ) ≤ (1 + α * s / 2) * S :=
      le_mul_of_one_le_left S.coe_nonneg (by linarith [mul_pos hα hs0])
    nlinarith

/-- **The box estimates at time `s` for the reversed flow, in swapped form.** Let `α > 0` and let
`S > 0` be a slope bound. There is `η₀ > 0`, which does not depend on `s`, `r`, `F`, `B` or `L`,
with the following property. Let `η ≤ η₀`, `s ∈ (0, 1]`, and let `F` be a map of `Eₛ × Eᵤ` that
keeps the axis `y = 0` and the axis `x = 0` of the box `‖x‖, ‖y‖ ≤ r` and approximates `B × L`
on it with constant `η s`, where now `B` expands `Eₛ`, `exp (α s) ≤ ‖B⁻¹‖₊⁻¹`, and `L` contracts
`Eᵤ`, `‖L‖ ≤ exp (-α s)`. Then there are constants `k' ≤ 1 < m'` and `ε'` with
`m' + ε' (1 + S) ≤ ‖B⁻¹‖₊⁻¹` and `k' S + ε' ≤ m' S` for which the map
`(y, x) ↦ (F (x, y)).swap` of `Eᵤ × Eₛ` satisfies the box estimates
`SymplecticGeometry.BoxEstimates _ r k' ε' B`.

This is `SymplecticGeometry.exists_boxEstimates_of_approximatesLinearOn_prodMap` for the
conjugate of `F` by `Prod.swap`: these are the conditions on the time-`s` maps of a reversed flow
in `SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`. -/
theorem exists_boxEstimates_swap_of_approximatesLinearOn_prodMap {α : ℝ≥0} (hα : 0 < α)
    {S : ℝ≥0} (hS : 0 < S) :
    ∃ η₀ : ℝ≥0, 0 < η₀ ∧ ∀ η ≤ η₀, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ (r : ℝ) (F : Eₛ × Eᵤ → Eₛ × Eᵤ)
      (B : Eₛ ≃L[ℝ] Eₛ) (L : Eᵤ →L[ℝ] Eᵤ), ‖L‖ ≤ Real.exp (-(α * s)) →
      Real.exp (α * s) ≤ ‖(B.symm : Eₛ →L[ℝ] Eₛ)‖₊⁻¹ →
      ApproximatesLinearOn F ((B : Eₛ →L[ℝ] Eₛ).prodMap L)
        (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) (η * s.toNNReal) →
      (∀ x ∈ closedBall (0 : Eₛ) r, (F (x, 0)).2 = 0) →
      (∀ y ∈ closedBall (0 : Eᵤ) r, (F (0, y)).1 = 0) →
      ∃ k' m' ε' : ℝ≥0, k' ≤ 1 ∧ 1 < m' ∧
        m' + ε' * (1 + S) ≤ ‖(B.symm : Eₛ →L[ℝ] Eₛ)‖₊⁻¹ ∧ k' * S + ε' ≤ m' * S ∧
        BoxEstimates (fun p : Eᵤ × Eₛ ↦ (F p.swap).swap) r k' ε' B := by
  obtain ⟨η₀, hη₀, hbox⟩ := exists_boxEstimates_of_approximatesLinearOn_prodMap
    (Eₛ := Eᵤ) (Eᵤ := Eₛ) hα hS
  refine ⟨η₀, hη₀, fun η hη s hs r F B L hL hB hF hFs hFu ↦ hbox η hη s hs r _ L B hL hB ?_
    (fun y hy ↦ by simpa using hFs y hy) (fun x hx ↦ by simpa using hFu x hx)⟩
  -- Conjugate the estimate by the isometry `Prod.swap`.
  have hF' := (hF.comp_linearIsometry (LinearIsometryEquiv.prodComm ℝ Eᵤ Eₛ).toLinearIsometry
    ).linearIsometry_comp (LinearIsometryEquiv.prodComm ℝ Eₛ Eᵤ).toLinearIsometry
  have hf : (LinearIsometryEquiv.prodComm ℝ Eₛ Eᵤ).toLinearIsometry ∘ F ∘
      (LinearIsometryEquiv.prodComm ℝ Eᵤ Eₛ).toLinearIsometry = fun p ↦ (F p.swap).swap := by
    ext p <;> simp
  have hf' : (LinearIsometryEquiv.prodComm ℝ Eₛ Eᵤ).toLinearIsometry.toContinuousLinearMap.comp
      (((B : Eₛ →L[ℝ] Eₛ).prodMap L).comp
        (LinearIsometryEquiv.prodComm ℝ Eᵤ Eₛ).toLinearIsometry.toContinuousLinearMap) =
      L.prodMap (B : Eₛ →L[ℝ] Eₛ) := by
    ext p <;> simp
  have hs' : (LinearIsometryEquiv.prodComm ℝ Eᵤ Eₛ).toLinearIsometry ⁻¹'
      (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) =
      closedBall (0 : Eᵤ) r ×ˢ closedBall (0 : Eₛ) r := by
    ext p
    simp [and_comm]
  rwa [hf, hf', hs'] at hF'

end SymplecticGeometry

end
