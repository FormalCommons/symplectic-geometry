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
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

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

* `ContDiffOn.exists_norm_fst_sub_le_of_fst_eq_zero`: if the stable component of a `C¹` map
  vanishes on the unstable axis, then for every `η > 0` it is `η`-Lipschitz in `y` on a thin slab
  `‖x‖ ≤ δ`, `‖y‖ ≤ r` around a compact segment of that axis.
* `ContDiffAt.exists_box_estimates_of_hasFDerivAt_prodMap`: for every `ε > 0`, on a small box `F`
  keeps both axes, its stable component contracts with constant `‖S‖₊ + ε` up to an error `ε` in
  `y` (an arbitrarily small error near the unstable axis), and its unstable component is `T` up to
  an error `ε`.
* `ContDiffAt.exists_box_estimates`: given a slope bound `σ`, there are constants `k < 1 < m`, `ε`
  and `L ≥ σ` with `m + ε (1 + L) ≤ ‖T⁻¹‖₊⁻¹` and `k L + ε ≤ m L` such that every box of radius
  `r ≤ r₀` satisfies the hypotheses of `SymplecticGeometry.exists_forall_graphIter_lipschitzOnWith`
  with `B = T`.

## Implementation notes

Tau Ceti proves these steps inside
`ContDiffAt.exists_graph_mem_image_iterate_lipschitzOnWith_tendstoUniformlyOn`
(`TauCeti/Dynamics/LambdaLemma/ContDiff.lean`), through the `private` theorems `exists_slab` and
`exists_box`, and chooses the constants at the start of its proof. The proofs here follow those
of `exists_slab`, `exists_box` and of that theorem, with the same steps; the conclusions are the
same, the box estimates for a radius `r ≤ r₀` being stated for every such box rather than for the
box of radius `r₀` only.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedSpace ℝ Eₛ]
  [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ] [ProperSpace Eᵤ]
  {F : Eₛ × Eᵤ → Eₛ × Eᵤ}

/-- Let `F` be `C¹` on the ball of radius `R` of `Eₛ × Eᵤ`, with `Eᵤ` proper, and let its stable
component vanish on the unstable axis there. Then for `r < R` and every `η > 0` there is `δ > 0`
such that the stable component is `η`-Lipschitz in `y` on the slab `‖x‖ ≤ δ`, `‖y‖ ≤ r`. -/
theorem ContDiffOn.exists_norm_fst_sub_le_of_fst_eq_zero {R r : ℝ} (hrR : r < R)
    (hcd : ContDiffOn ℝ 1 F (ball 0 R)) (hFs : ∀ y : Eᵤ, ‖y‖ < R → (F (0, y)).1 = 0)
    {η : ℝ≥0} (hη : 0 < η) :
    ∃ δ > 0, ∀ x : Eₛ, ‖x‖ ≤ δ → ∀ y ∈ closedBall (0 : Eᵤ) r, ∀ y' ∈ closedBall (0 : Eᵤ) r,
      ‖(F (x, y)).1 - (F (x, y')).1‖ ≤ η * ‖y - y'‖ := by
  -- The partial derivative `φ` of the stable component in `y`, continuous on the ball.
  set φ : Eₛ × Eᵤ → Eᵤ →L[ℝ] Eₛ := fun p ↦
    (ContinuousLinearMap.fst ℝ Eₛ Eᵤ).comp ((fderiv ℝ F p).comp (ContinuousLinearMap.inr ℝ Eₛ Eᵤ))
  have hφ (x : Eₛ) (y : Eᵤ) (hxy : (x, y) ∈ ball (0 : Eₛ × Eᵤ) R) :
      HasFDerivAt (fun y' ↦ (F (x, y')).1) (φ (x, y)) y :=
    (((hcd.differentiableOn one_ne_zero _ hxy).differentiableAt
      (isOpen_ball.mem_nhds hxy)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right x y)).fst
  have hO : IsOpen (ball (0 : Eₛ × Eᵤ) R ∩ φ ⁻¹' ball 0 η) :=
    (continuousOn_const.clm_comp ((hcd.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).clm_comp
      continuousOn_const)).isOpen_inter_preimage isOpen_ball isOpen_ball
  -- `φ` vanishes on the compact segment `{0} × closedBall 0 r` of the unstable axis.
  have hK : ({0} : Set Eₛ) ×ˢ closedBall (0 : Eᵤ) r ⊆ ball (0 : Eₛ × Eᵤ) R ∩ φ ⁻¹' ball 0 η := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain rfl : x = 0 := hx
    have hy' : ‖y‖ < R := (mem_closedBall_zero_iff.1 hy).trans_lt hrR
    have hmem : ((0 : Eₛ), y) ∈ ball (0 : Eₛ × Eᵤ) R := by simpa [mem_ball_zero_iff] using hy'
    have hzero : (fun y' ↦ (F (0, y')).1) =ᶠ[𝓝 y] fun _ ↦ 0 := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy')] with y' hy'
      exact hFs y' (mem_ball_zero_iff.1 hy')
    have h0 : φ (0, y) = 0 :=
      ((hφ 0 y hmem).congr_of_eventuallyEq hzero.symm).unique (hasFDerivAt_const 0 y)
    exact ⟨hmem, by simpa [h0] using hη⟩
  obtain ⟨δ, hδ, hδK⟩ :=
    (isCompact_singleton.prod (isCompact_closedBall _ _)).exists_thickening_subset_open hO hK
  refine ⟨δ / 2, half_pos hδ, fun x hx y hy y' hy' ↦ ?_⟩
  -- On the slice through `x`, `‖φ‖ < η`: apply the mean value inequality.
  have hslice (z : Eᵤ) (hz : z ∈ closedBall (0 : Eᵤ) r) :
      (x, z) ∈ ball (0 : Eₛ × Eᵤ) R ∩ φ ⁻¹' ball 0 η := by
    refine hδK (mem_thickening_iff.2 ⟨(0, z), ⟨mem_singleton _, hz⟩, ?_⟩)
    rw [Prod.dist_eq, dist_self, dist_zero_right, max_eq_left (norm_nonneg _)]
    exact hx.trans_lt (half_lt_self hδ)
  exact (convex_closedBall (0 : Eᵤ) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun z ↦ (F (x, z)).1) (f' := fun z ↦ φ (x, z)) (C := η)
    (fun z hz ↦ (hφ x z (hslice z hz).1).hasFDerivWithinAt)
    (fun z hz ↦ (mem_ball_zero_iff.1 (hslice z hz).2).le) hy' hy

namespace ContDiffAt

variable {S : Eₛ →L[ℝ] Eₛ} {T : Eᵤ ≃L[ℝ] Eᵤ}

/-- **The box estimates for a given error.** Let `F` be `C¹` at the origin of `Eₛ × Eᵤ`, with `Eᵤ`
proper, with derivative `S × T` there, and keep the unstable axis `x = 0` and the stable axis
`y = 0` near the origin. Then for every `ε > 0` there is `r₀ > 0` such that on the box
`‖x‖, ‖y‖ ≤ r₀`, `F` keeps both axes, its stable component satisfies
`‖(F p).1 - (F q).1‖ ≤ (‖S‖₊ + ε) ‖p.1 - q.1‖ + ε ‖p.2 - q.2‖`, and also, for every `η > 0`, the
same bound with `η` in place of the second `ε` for `p` and `q` in a thin slab `‖x‖ ≤ δ`, and its
unstable component is `T` up to an `ε`-Lipschitz error. -/
theorem exists_box_estimates_of_hasFDerivAt_prodMap (hF : ContDiffAt ℝ 1 F 0)
    (hF' : HasFDerivAt F (S.prodMap (T : Eᵤ →L[ℝ] Eᵤ)) 0)
    (hFs : ∀ᶠ y in 𝓝 (0 : Eᵤ), (F (0, y)).1 = 0) (hFu : ∀ᶠ x in 𝓝 (0 : Eₛ), (F (x, 0)).2 = 0)
    {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ r₀ > 0, (∀ y ∈ closedBall (0 : Eᵤ) r₀, (F (0, y)).1 = 0) ∧
      (∀ x ∈ closedBall (0 : Eₛ) r₀, (F (x, 0)).2 = 0) ∧
      (∀ p ∈ closedBall (0 : Eₛ) r₀ ×ˢ closedBall (0 : Eᵤ) r₀,
        ∀ q ∈ closedBall (0 : Eₛ) r₀ ×ˢ closedBall (0 : Eᵤ) r₀,
          ‖(F p).1 - (F q).1‖ ≤ (‖S‖₊ + ε : ℝ≥0) * ‖p.1 - q.1‖ + ε * ‖p.2 - q.2‖) ∧
      (∀ η : ℝ≥0, 0 < η → ∃ δ > 0, ∀ p ∈ closedBall (0 : Eₛ) r₀ ×ˢ closedBall (0 : Eᵤ) r₀,
        ∀ q ∈ closedBall (0 : Eₛ) r₀ ×ˢ closedBall (0 : Eᵤ) r₀, ‖p.1‖ ≤ δ → ‖q.1‖ ≤ δ →
          ‖(F p).1 - (F q).1‖ ≤ (‖S‖₊ + ε : ℝ≥0) * ‖p.1 - q.1‖ + η * ‖p.2 - q.2‖) ∧
      (∀ p ∈ closedBall (0 : Eₛ) r₀ ×ˢ closedBall (0 : Eᵤ) r₀,
        ∀ q ∈ closedBall (0 : Eₛ) r₀ ×ˢ closedBall (0 : Eᵤ) r₀,
          ‖(F p).2 - (F q).2 - T (p.2 - q.2)‖ ≤ ε * (‖p.1 - q.1‖ + ‖p.2 - q.2‖)) := by
  obtain ⟨s, hs, happrox⟩ := HasStrictFDerivAt.approximates_deriv_on_nhds
    (hF.hasStrictFDerivAt hF' one_ne_zero) (Or.inr hε)
  obtain ⟨u, hu, hFu'⟩ := hF.contDiffOn le_rfl (by simp)
  -- A radius `R` on whose ball `F` is `C¹`, approximates `S × T` and keeps the axes.
  obtain ⟨R₁, hR₁, hR₁su⟩ := Metric.mem_nhds_iff.1 (inter_mem hs hu)
  obtain ⟨R₂, hR₂, hR₂s⟩ := Metric.eventually_nhds_iff_ball.1 hFs
  obtain ⟨R₃, hR₃, hR₃u⟩ := Metric.eventually_nhds_iff_ball.1 hFu
  set R := min R₁ (min R₂ R₃)
  have hR₀ : 0 < R := lt_min hR₁ (lt_min hR₂ hR₃)
  have hball : ball (0 : Eₛ × Eᵤ) R ⊆ s ∩ u := (ball_subset_ball (min_le_left _ _)).trans hR₁su
  have hFs' (y : Eᵤ) (hy : ‖y‖ < R) : (F (0, y)).1 = 0 :=
    hR₂s y (mem_ball_zero_iff.2 (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
  have hFu'' (x : Eₛ) (hx : ‖x‖ < R) : (F (x, 0)).2 = 0 :=
    hR₃u x (mem_ball_zero_iff.2 (hx.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  -- The box of radius `R / 2` lies in the ball of radius `R`.
  have hR2 : R / 2 < R := half_lt_self hR₀
  have hbox : closedBall (0 : Eₛ) (R / 2) ×ˢ closedBall (0 : Eᵤ) (R / 2) ⊆ s := by
    rw [closedBall_prod_same, Prod.mk_zero_zero]
    exact fun p hp ↦ (hball (closedBall_subset_ball hR2 hp)).1
  have hF₁ (p) (hp : p ∈ closedBall (0 : Eₛ) (R / 2) ×ˢ closedBall (0 : Eᵤ) (R / 2)) (q)
      (hq : q ∈ closedBall (0 : Eₛ) (R / 2) ×ˢ closedBall (0 : Eᵤ) (R / 2)) :=
    (happrox.mono_set hbox).norm_fst_sub_le hp hq
  refine ⟨R / 2, half_pos hR₀, fun y hy ↦ hFs' y ((mem_closedBall_zero_iff.1 hy).trans_lt hR2),
    fun x hx ↦ hFu'' x ((mem_closedBall_zero_iff.1 hx).trans_lt hR2), hF₁,
    fun η hη ↦ ?_, fun p hp q hq ↦ (happrox.mono_set hbox).norm_snd_sub_sub_le hp hq⟩
  -- Split the difference at `(q.1, p.2)`: the `x`-part contracts and the `y`-part is small on the
  -- slab.
  obtain ⟨δ, hδ, hslab⟩ := ContDiffOn.exists_norm_fst_sub_le_of_fst_eq_zero hR2
    (hFu'.mono fun p hp ↦ (hball hp).2) hFs' hη
  refine ⟨δ, hδ, fun p hp q hq _ hq₁ ↦ ?_⟩
  calc ‖(F p).1 - (F q).1‖
      ≤ ‖(F p).1 - (F (q.1, p.2)).1‖ + ‖(F (q.1, p.2)).1 - (F q).1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (‖S‖₊ + ε : ℝ≥0) * ‖p.1 - q.1‖ + η * ‖p.2 - q.2‖ :=
        add_le_add (by simpa using hF₁ p hp (q.1, p.2) ⟨hq.1, hp.2⟩)
          (hslab q.1 hq₁ p.2 hp.2 q.2 hq.2)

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
  -- An expansion rate `1 < m < ‖T⁻¹‖⁻¹`, and an error `ε` small enough for the slope bound
  -- `σ + 1`.
  obtain ⟨m, hm, hmT⟩ := exists_between hT
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ≥0),
      ‖S‖₊ + ε + ε < 1 ∧ m + ε * (1 + (σ + 1)) < ‖(T.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ := by
    have h₁ : Tendsto (fun ε : ℝ≥0 ↦ ‖S‖₊ + ε + ε) (𝓝 0) (𝓝 (‖S‖₊ + 0 + 0)) :=
      (tendsto_const_nhds.add tendsto_id).add tendsto_id
    have h₂ : Tendsto (fun ε : ℝ≥0 ↦ m + ε * (1 + (σ + 1))) (𝓝 0) (𝓝 (m + 0 * (1 + (σ + 1)))) :=
      tendsto_const_nhds.add (tendsto_id.mul_const _)
    rw [add_zero, add_zero] at h₁
    rw [zero_mul, add_zero] at h₂
    exact (h₁.eventually (gt_mem_nhds hS)).and (h₂.eventually (gt_mem_nhds hmT))
  obtain ⟨ε, ⟨hε₁, hε₂⟩, hε⟩ :=
    ((hsmall.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  have hε : 0 < ε := hε
  -- The slope bound `σ + 1` is preserved: `k (σ + 1) + ε ≤ m (σ + 1)`.
  have hslope : (‖S‖₊ + ε) * (σ + 1) + ε ≤ m * (σ + 1) := by
    calc (‖S‖₊ + ε) * (σ + 1) + ε ≤ (‖S‖₊ + ε) * (σ + 1) + ε * (σ + 1) := by
          gcongr
          exact le_mul_of_one_le_right' le_add_self
      _ = (‖S‖₊ + ε + ε) * (σ + 1) := by ring
      _ ≤ 1 * (σ + 1) := by gcongr
      _ ≤ m * (σ + 1) := by gcongr
  obtain ⟨r₀, hr₀, hF₁₀, hF₂₀, hF₁, hF₁', hF₂⟩ :=
    exists_box_estimates_of_hasFDerivAt_prodMap hF hF' hFs hFu hε
  refine ⟨‖S‖₊ + ε, m, ε, σ + 1, (lt_add_of_pos_right _ hε).trans hε₁, hm, le_self_add, hε₂.le,
    hslope, r₀, hr₀, fun r hr ↦ ?_⟩
  have hsub : closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r ⊆
      closedBall (0 : Eₛ) r₀ ×ˢ closedBall (0 : Eᵤ) r₀ :=
    prod_mono (closedBall_subset_closedBall hr.2) (closedBall_subset_closedBall hr.2)
  exact ⟨fun y hy ↦ hF₁₀ y (closedBall_subset_closedBall hr.2 hy),
    fun x hx ↦ hF₂₀ x (closedBall_subset_closedBall hr.2 hx),
    fun p hp q hq ↦ hF₁ p (hsub hp) q (hsub hq),
    fun η hη ↦ (hF₁' η hη).imp fun δ ⟨hδ, h⟩ ↦
      ⟨hδ, fun p hp q hq hp₁ hq₁ ↦ h p (hsub hp) q (hsub hq) hp₁ hq₁⟩,
    fun p hp q hq ↦ hF₂ p (hsub hp) q (hsub hq)⟩

end ContDiffAt

end
