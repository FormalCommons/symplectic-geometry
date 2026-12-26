/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.OrbitDifference
import SymplecticGeometry.Analysis.Normed.Group.Prod

/-!
# Boundary data in one box at equal transit times

Let `Φ` be a flow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ` over the times `[-1, 1]`
(`SymplecticGeometry.IsBoxLocalFlow`). Assume that `Φ` satisfies the hypotheses of the forward
cone half `SymplecticGeometry.exists_forall_norm_fst_flow_sub_le_and_norm_snd_sub_le`, with the
slope bound `S`, and that the reversed flow `t ↦ Φ (-t)`, conjugated by `Prod.swap`, satisfies
those of the backward cone half
`SymplecticGeometry.exists_forall_norm_snd_flow_neg_sub_le_and_norm_fst_sub_le`, with the slope
bound `S'`, where `1 ≤ S S'`. Both cone halves are in
`SymplecticGeometry.Dynamics.LambdaLemma.OrbitDifference`; they need the difference of the two
starting points, or of the two end points, to lie in a cone.

This file removes that condition when the two orbit segments have the same transit time `t`: for
`t` large, uniformly in the segments, the stable coordinate at the entrance and the unstable one at
the exit control the unstable coordinate at the entrance and the stable one at the exit, with a
constant as small as wanted. This is the estimate of the orbit segments through the box in their
boundary data, for equal transit times.

## Main results

* `SymplecticGeometry.exists_forall_norm_snd_sub_le_of_forall_flow_mem`: for every `θ > 0` there
  is `T₀` such that, for `t ≥ T₀` and any two orbit segments over `[0, t]` in the box, from `p`
  and `q`, `‖p.2 - q.2‖ ≤ θ (‖p.1 - q.1‖ + ‖(Φ t p).2 - (Φ t q).2‖)`.
* `SymplecticGeometry.exists_forall_norm_fst_flow_sub_le_of_forall_flow_mem`: the same for
  `‖(Φ t p).1 - (Φ t q).1‖`, at the exit.
* `SymplecticGeometry.exists_forall_norm_snd_sub_add_norm_fst_flow_sub_le`: the sum of the two.

## Implementation notes

For the estimate at the entrance, let `n` be a whole number of units of time beyond the threshold
of the backward cone half. Since `1 ≤ S S'`, the difference of the two points at the time `n` lies
in the forward cone or in the backward cone. In the backward cone, the backward cone half over
`[0, n]` gives the estimate. In the forward cone, the forward cone half over `[n, t]` makes the
difference at the time `n` small against the unstable part at the exit, and `n` steps of the
time-one map of the reversed flow, which is Lipschitz on the box
(`SymplecticGeometry.BoxEstimates.lipschitzOnWith`,
`SymplecticGeometry.norm_flow_natCast_add_sub_le`), carry this back to the entrance. Only whole
numbers of steps of the time-one maps are used, whose constants do not depend on `t`. The estimate
at the exit is the one at the entrance for the reversed flow, conjugated by `Prod.swap`
(`SymplecticGeometry.IsBoxLocalFlow.swap_neg`).

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Metric Set
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- **The boundary estimate at the entrance.** Let `Φ` be a flow on the box `‖x‖, ‖y‖ ≤ r` of
`Eₛ × Eᵤ` over the times `[-1, 1]` that satisfies the hypotheses of
`SymplecticGeometry.exists_forall_norm_fst_flow_sub_le_and_norm_snd_sub_le`, with the slope
bound `S`, and whose reversed flow satisfies those of
`SymplecticGeometry.exists_forall_norm_snd_flow_neg_sub_le_and_norm_fst_sub_le`, with the slope
bound `S'`, where `1 ≤ S S'`. Then for every `θ > 0` there is `T₀` such that, for every `t ≥ T₀`
and all points `p`, `q` of the box whose orbit segments over `[0, t]` stay in the box,
`‖p.2 - q.2‖ ≤ θ (‖p.1 - q.1‖ + ‖(Φ t p).2 - (Φ t q).2‖)`. -/
theorem exists_forall_norm_snd_sub_le_of_forall_flow_mem
    [NormedSpace ℝ Eₛ] [NormedSpace ℝ Eᵤ] (hΦ : IsBoxLocalFlow Φ r)
    {S : ℝ≥0} (hΦs : FlowConeEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {S' : ℝ≥0} (hΨs : FlowConeEstimates (fun t (p : Eᵤ × Eₛ) ↦ (Φ (-t) p.swap).swap) r S')
    {k' ε' : ℝ≥0} {B' : Eₛ ≃L[ℝ] Eₛ}
    (hΨ₁ : SlabBoxEstimates (fun p : Eᵤ × Eₛ ↦ (Φ (-1) p.swap).swap) r k' ε' B')
    {m' : ℝ≥0} (hk' : k' < 1) (hm' : 1 < m')
    (hmS' : m' + ε' * (1 + S') ≤ ‖(B'.symm : Eₛ →L[ℝ] Eₛ)‖₊⁻¹) (hS' : k' * S' + ε' ≤ m' * S')
    (hSS : 1 ≤ S * S') {θ : ℝ≥0} (hθ : 0 < θ) :
    ∃ T₀ : ℝ, ∀ t ≥ T₀, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      (∀ u ∈ Icc 0 t, Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
      (∀ u ∈ Icc 0 t, Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
        ‖p.2 - q.2‖ ≤ θ * (‖p.1 - q.1‖ + ‖(Φ t p).2 - (Φ t q).2‖) := by
  set K := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  -- The threshold of the backward cone half for `θ`, rounded up to a whole number `n` of units.
  obtain ⟨Tb, hTb⟩ := exists_forall_norm_snd_flow_neg_sub_le_and_norm_fst_sub_le
    hΦ.isBoxSemiflow_neg hΨs hΨ₁ hk' hm' hmS' hS' hθ
  set n := ⌈Tb⌉₊
  -- Over `n` units of time, the reversed flow multiplies distances by at most `L ^ n`.
  set L : ℝ≥0 := k' + ‖(B' : Eₛ →L[ℝ] Eₛ)‖₊ + 2 * ε'
  set C : ℝ≥0 := (L + 1) ^ n * (1 + S)
  have hC : 0 < C := mul_pos (pow_pos (add_pos_of_nonneg_of_pos L.coe_nonneg one_pos) n)
    (add_pos_of_pos_of_nonneg one_pos S.coe_nonneg)
  -- The threshold of the forward cone half for `θ / C`.
  obtain ⟨Tf, hTf⟩ := exists_forall_norm_fst_flow_sub_le_and_norm_snd_sub_le hΦ.isBoxSemiflow
    hΦs hΦ₁ hk hm hmS hS (div_pos hθ hC)
  refine ⟨n + max Tf 0, fun t ht p hp q hq hpt hqt ↦ ?_⟩
  have hnt : (n : ℝ) ≤ t := by linarith [le_max_right Tf 0]
  have hn : (n : ℝ) ∈ Icc 0 t := ⟨n.cast_nonneg, hnt⟩
  -- The orbit segments seen from the time `n`, forward and backward.
  have hfwd : ∀ x ∈ K, (∀ u ∈ Icc 0 t, Φ u x ∈ K) →
      (∀ u ∈ Icc 0 (t - n), Φ u (Φ n x) ∈ K) ∧ Φ (t - n) (Φ n x) = Φ t x := by
    intro x hx hxt
    refine ⟨fun u hu ↦ ?_, by rw [← hΦ.map_add _ _ x hx (hxt _ hn), sub_add_cancel]⟩
    rw [← hΦ.map_add _ _ x hx (hxt _ hn)]
    exact hxt _ ⟨by linarith [hu.1, n.cast_nonneg (α := ℝ)], by linarith [hu.2]⟩
  have hbwd : ∀ x ∈ K, (∀ u ∈ Icc 0 t, Φ u x ∈ K) →
      (∀ u ∈ Icc 0 (n : ℝ), Φ (-u) (Φ n x) ∈ K) ∧ Φ (-n) (Φ n x) = x := fun x hx hxt ↦
    hΦ.forall_apply_neg_apply_mem_and_apply_neg_apply hx n.cast_nonneg fun u hu ↦
      hxt u ⟨hu.1, hu.2.trans hnt⟩
  obtain ⟨hpb, hpn⟩ := hbwd p hp hpt
  obtain ⟨hqb, hqn⟩ := hbwd q hq hqt
  by_cases hcone : ‖(Φ n p).1 - (Φ n q).1‖ ≤ S * ‖(Φ n p).2 - (Φ n q).2‖
  · -- The difference at the time `n` lies in the forward cone: the forward cone half bounds it
    -- by the unstable part at the exit, and `n` steps of `Φ (-1)` carry it back to the entrance.
    obtain ⟨hpf, hpe⟩ := hfwd p hp hpt
    obtain ⟨hqf, hqe⟩ := hfwd q hq hqt
    have h := (hTf (t - n) (by linarith [le_max_left Tf 0]) _ (hpt _ hn) _ (hqt _ hn) hpf hqf
      hcone).2
    rw [hpe, hqe] at h
    have hlip := norm_flow_natCast_add_sub_le (Φ := fun t (p : Eᵤ × Eₛ) ↦ (Φ (-t) p.swap).swap)
      hΦ.isBoxSemiflow_neg.swap hΨ₁.toBoxEstimates.lipschitzOnWith (p := (Φ n p).swap)
      (q := (Φ n q).swap)
      ⟨(hpt _ hn).2, (hpt _ hn).1⟩ ⟨(hqt _ hn).2, (hqt _ hn).1⟩ le_rfl (n := n)
      (fun u hu ↦ ⟨(hpb u (by simpa using hu)).2, (hpb u (by simpa using hu)).1⟩)
      (fun u hu ↦ ⟨(hqb u (by simpa using hu)).2, (hqb u (by simpa using hu)).1⟩)
    simp only [add_zero, Prod.swap_swap, hpn, hqn, neg_zero, hΦ.map_zero _ (hpt _ hn),
      hΦ.map_zero _ (hqt _ hn), ← Prod.swap_sub, Prod.norm_swap] at hlip
    have hΔ : ‖Φ n p - Φ n q‖ ≤ (1 + S) * ‖(Φ n p).2 - (Φ n q).2‖ := by
      refine norm_prod_le_iff.2 ⟨?_, ?_⟩ <;> simp only [Prod.fst_sub, Prod.snd_sub]
      · nlinarith [norm_nonneg ((Φ n p).2 - (Φ n q).2)]
      · nlinarith [norm_nonneg ((Φ n p).2 - (Φ n q).2), S.coe_nonneg]
    have hL : (L : ℝ) ^ n ≤ ((L + 1 : ℝ≥0) : ℝ) ^ n := by
      gcongr
      exact_mod_cast (le_add_of_nonneg_right zero_le_one : L ≤ L + 1)
    have hCθ : (C : ℝ) * ((θ / C : ℝ≥0) : ℝ) = θ := by
      push_cast
      field_simp
    calc ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
      _ ≤ (L : ℝ) ^ n * ‖Φ n p - Φ n q‖ := hlip
      _ ≤ ((L + 1 : ℝ≥0) : ℝ) ^ n * ((1 + S) * ‖(Φ n p).2 - (Φ n q).2‖) := by gcongr
      _ ≤ ((L + 1 : ℝ≥0) : ℝ) ^ n * ((1 + S) * (((θ / C : ℝ≥0) : ℝ) *
          ‖(Φ t p).2 - (Φ t q).2‖)) := by gcongr
      _ = θ * ‖(Φ t p).2 - (Φ t q).2‖ := by
          rw [← hCθ, show (C : ℝ) = ((L + 1 : ℝ≥0) : ℝ) ^ n * (1 + S) by simp [C]]
          ring
      _ ≤ θ * (‖p.1 - q.1‖ + ‖(Φ t p).2 - (Φ t q).2‖) := by
          gcongr
          exact le_add_of_nonneg_left (norm_nonneg _)
  · -- Otherwise the difference at the time `n` lies in the backward cone, since `1 ≤ S S'`, and
    -- the backward cone half over `[0, n]` gives the estimate.
    have hcone' : ‖(Φ n p).2 - (Φ n q).2‖ ≤ S' * ‖(Φ n p).1 - (Φ n q).1‖ := by
      have hSS' : (1 : ℝ) ≤ S * S' := by exact_mod_cast hSS
      have hlt := (not_le.1 hcone).le
      calc ‖(Φ n p).2 - (Φ n q).2‖ = 1 * ‖(Φ n p).2 - (Φ n q).2‖ := (one_mul _).symm
        _ ≤ (S * S') * ‖(Φ n p).2 - (Φ n q).2‖ := by gcongr
        _ = S' * (S * ‖(Φ n p).2 - (Φ n q).2‖) := by ring
        _ ≤ S' * ‖(Φ n p).1 - (Φ n q).1‖ := by gcongr
    have h := (hTb n (Nat.le_ceil Tb) _ (hpt _ hn) _ (hqt _ hn) hpb hqb hcone').1
    rw [hpn, hqn] at h
    exact h.trans (by gcongr; exact le_add_of_nonneg_right (norm_nonneg _))

/-- **The boundary estimate at the exit.** Under the hypotheses of
`SymplecticGeometry.exists_forall_norm_snd_sub_le_of_forall_flow_mem`, for every `θ > 0` there is
`T₀` such that, for every `t ≥ T₀` and all points `p`, `q` of the box whose orbit segments over
`[0, t]` stay in the box, `‖(Φ t p).1 - (Φ t q).1‖ ≤ θ (‖p.1 - q.1‖ + ‖(Φ t p).2 - (Φ t q).2‖)`.
It is that theorem for the reversed flow, conjugated by `Prod.swap`. -/
theorem exists_forall_norm_fst_flow_sub_le_of_forall_flow_mem
    [NormedSpace ℝ Eₛ] [NormedSpace ℝ Eᵤ] (hΦ : IsBoxLocalFlow Φ r)
    {S : ℝ≥0} (hΦs : FlowConeEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {S' : ℝ≥0} (hΨs : FlowConeEstimates (fun t (p : Eᵤ × Eₛ) ↦ (Φ (-t) p.swap).swap) r S')
    {k' ε' : ℝ≥0} {B' : Eₛ ≃L[ℝ] Eₛ}
    (hΨ₁ : SlabBoxEstimates (fun p : Eᵤ × Eₛ ↦ (Φ (-1) p.swap).swap) r k' ε' B')
    {m' : ℝ≥0} (hk' : k' < 1) (hm' : 1 < m')
    (hmS' : m' + ε' * (1 + S') ≤ ‖(B'.symm : Eₛ →L[ℝ] Eₛ)‖₊⁻¹) (hS' : k' * S' + ε' ≤ m' * S')
    (hSS : 1 ≤ S * S') {θ : ℝ≥0} (hθ : 0 < θ) :
    ∃ T₀ : ℝ, ∀ t ≥ T₀, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      (∀ u ∈ Icc 0 t, Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
      (∀ u ∈ Icc 0 t, Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
        ‖(Φ t p).1 - (Φ t q).1‖ ≤ θ * (‖p.1 - q.1‖ + ‖(Φ t p).2 - (Φ t q).2‖) := by
  obtain ⟨T₀, hT₀⟩ := exists_forall_norm_snd_sub_le_of_forall_flow_mem
    (Φ := fun t (p : Eᵤ × Eₛ) ↦ (Φ (-t) p.swap).swap) hΦ.swap_neg hΨs hΨ₁ hk' hm' hmS' hS'
    (by simpa using hΦs) (by simpa using hΦ₁) hk hm hmS hS (by rwa [mul_comm]) hθ
  refine ⟨max T₀ 0, fun t ht p hp q hq hpt hqt ↦ ?_⟩
  have ht0 : t ∈ Icc 0 t := ⟨le_trans (le_max_right _ _) ht, le_rfl⟩
  -- The orbit segment of `Φ t x` under the reversed flow is that of `x`, read backward.
  obtain ⟨hpb, hpr⟩ := hΦ.forall_apply_neg_apply_mem_and_apply_neg_apply hp ht0.1 hpt
  obtain ⟨hqb, hqr⟩ := hΦ.forall_apply_neg_apply_mem_and_apply_neg_apply hq ht0.1 hqt
  have h := hT₀ t (le_trans (le_max_left _ _) ht) (Φ t p).swap ⟨(hpt t ht0).2, (hpt t ht0).1⟩
    (Φ t q).swap ⟨(hqt t ht0).2, (hqt t ht0).1⟩
    (fun u hu ↦ by rw [Prod.swap_swap]; exact ⟨(hpb u hu).2, (hpb u hu).1⟩)
    (fun u hu ↦ by rw [Prod.swap_swap]; exact ⟨(hqb u hu).2, (hqb u hu).1⟩)
  simp only [Prod.swap_swap, Prod.fst_swap, Prod.snd_swap, hpr, hqr] at h
  rwa [add_comm (‖p.1 - q.1‖)]

/-- **The boundary estimate in one box at equal transit times.** Let `Φ` be a flow on the box
`‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ` over the times `[-1, 1]` whose time-`s` maps, `0 < s ≤ 1`, keep the
unstable cone `‖Δx‖ ≤ S ‖Δy‖` and whose time-one map has the box and slab estimates with
`k < 1 < m`, `m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹` and `k S + ε ≤ m S`; and the same for the reversed flow
`t ↦ Φ (-t)`, conjugated by `Prod.swap`, with the constants `S'`, `k'`, `m'`, `ε'`, `B'`, where
`1 ≤ S S'`. Then for every `θ > 0` there is `T₀` such that, for every `t ≥ T₀` and all points
`p`, `q` of the box whose orbit segments over `[0, t]` stay in the box,
`‖p.2 - q.2‖ + ‖(Φ t p).1 - (Φ t q).1‖ ≤ θ (‖p.1 - q.1‖ + ‖(Φ t p).2 - (Φ t q).2‖)`: the stable
coordinate at the entrance and the unstable one at the exit control the other two. -/
theorem exists_forall_norm_snd_sub_add_norm_fst_flow_sub_le
    [NormedSpace ℝ Eₛ] [NormedSpace ℝ Eᵤ] (hΦ : IsBoxLocalFlow Φ r)
    {S : ℝ≥0} (hΦs : FlowConeEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {S' : ℝ≥0} (hΨs : FlowConeEstimates (fun t (p : Eᵤ × Eₛ) ↦ (Φ (-t) p.swap).swap) r S')
    {k' ε' : ℝ≥0} {B' : Eₛ ≃L[ℝ] Eₛ}
    (hΨ₁ : SlabBoxEstimates (fun p : Eᵤ × Eₛ ↦ (Φ (-1) p.swap).swap) r k' ε' B')
    {m' : ℝ≥0} (hk' : k' < 1) (hm' : 1 < m')
    (hmS' : m' + ε' * (1 + S') ≤ ‖(B'.symm : Eₛ →L[ℝ] Eₛ)‖₊⁻¹) (hS' : k' * S' + ε' ≤ m' * S')
    (hSS : 1 ≤ S * S') {θ : ℝ≥0} (hθ : 0 < θ) :
    ∃ T₀ : ℝ, ∀ t ≥ T₀, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      (∀ u ∈ Icc 0 t, Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
      (∀ u ∈ Icc 0 t, Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
        ‖p.2 - q.2‖ + ‖(Φ t p).1 - (Φ t q).1‖ ≤
          θ * (‖p.1 - q.1‖ + ‖(Φ t p).2 - (Φ t q).2‖) := by
  obtain ⟨T₁, hT₁⟩ := exists_forall_norm_snd_sub_le_of_forall_flow_mem hΦ hΦs hΦ₁ hk hm hmS hS
    hΨs hΨ₁ hk' hm' hmS' hS' hSS (half_pos hθ)
  obtain ⟨T₂, hT₂⟩ := exists_forall_norm_fst_flow_sub_le_of_forall_flow_mem hΦ hΦs hΦ₁ hk hm hmS
    hS hΨs hΨ₁ hk' hm' hmS' hS' hSS (half_pos hθ)
  refine ⟨max T₁ T₂, fun t ht p hp q hq hpt hqt ↦ ?_⟩
  have h₁ := hT₁ t (le_trans (le_max_left _ _) ht) p hp q hq hpt hqt
  have h₂ := hT₂ t (le_trans (le_max_right _ _) ht) p hp q hq hpt hqt
  have : ((θ / 2 : ℝ≥0) : ℝ) = θ / 2 := by rw [NNReal.coe_div, NNReal.coe_ofNat]
  rw [this] at h₁ h₂
  linarith

end SymplecticGeometry

end
