/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.OrbitDifference
import SymplecticGeometry.Analysis.Normed.Group.Prod

/-!
# Boundary data in one box

Let `Φ` be a flow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ` over the times `[-1, 1]`
(`SymplecticGeometry.IsBoxLocalFlow`). Assume that `Φ` satisfies the hypotheses of the forward
cone half `SymplecticGeometry.exists_forall_norm_fst_flow_sub_le_and_norm_snd_sub_le`, with the
slope bound `S`, and that the reversed flow `t ↦ Φ (-t)`, conjugated by `Prod.swap`, satisfies
those of the backward cone half
`SymplecticGeometry.exists_forall_norm_snd_flow_neg_sub_le_and_norm_fst_sub_le`, with the slope
bound `S'`, where `1 ≤ S S'`. Both cone halves are in
`SymplecticGeometry.Dynamics.LambdaLemma.OrbitDifference`; they need the difference of the two
starting points, or of the two end points, to lie in a cone.

This file removes that condition. First for two orbit segments with the same transit time `t`:
for `t` large, uniformly in the segments, the stable coordinate at the entrance and the unstable
one at the exit control the unstable coordinate at the entrance and the stable one at the exit,
with a constant as small as wanted. Then, when the time-`h` maps, `0 ≤ h ≤ 1`, move a point
`(x, y)` of the box by `O(h)` in `Eᵤ` and by `O(h ‖x‖)` in `Eₛ`, as in
`SymplecticGeometry.Analysis.Calculus.Morse.Gluing.TransitTime`, for two segments with transit
times `t` and `t'`, with the term `|t - t'|` added to the data. This is the estimate of the
orbit segments through the box in their boundary data.

## Main results

* `SymplecticGeometry.exists_forall_norm_snd_sub_le_of_forall_flow_mem`: for every `θ > 0` there
  is `T₀` such that, for `t ≥ T₀` and any two orbit segments over `[0, t]` in the box, from `p`
  and `q`, `‖p.2 - q.2‖ ≤ θ (‖p.1 - q.1‖ + ‖(Φ t p).2 - (Φ t q).2‖)`.
* `SymplecticGeometry.exists_forall_norm_fst_flow_sub_le_of_forall_flow_mem`: the same for
  `‖(Φ t p).1 - (Φ t q).1‖`, at the exit.
* `SymplecticGeometry.exists_forall_norm_snd_sub_add_norm_fst_flow_sub_le`: the sum of the two.
* `SymplecticGeometry.exists_forall_norm_snd_add_norm_fst_flow_le`: the case `q = 0`; long orbit
  segments in the box start near the stable axis and end near the unstable one.
* `SymplecticGeometry.exists_forall_norm_sub_le_of_flow_mem_box`: for transit times `t, t' ≥ T₀`,
  `‖p.2 - p'.2‖ + ‖(Φ t p).1 - (Φ t' p').1‖ ≤
  θ (‖p.1 - p'.1‖ + ‖(Φ t p).2 - (Φ t' p').2‖ + |t - t'|)`.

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

For different transit times `t ≤ t'`, compare the segment from `p'` over `[0, t']` with its piece
over `[0, t]`, to which the estimate at equal times applies. If `t' - t ≤ 1`, the time-`(t' - t)`
map moves `Φ t p'` by at most `K (t' - t)` in `Eᵤ` and by at most `K (t' - t) ‖(Φ t p').1‖` in
`Eₛ`, and `‖(Φ t p').1‖` is small since `Φ` fixes the origin
(`SymplecticGeometry.IsBoxLocalFlow.apply_zero`): the estimate at equal times with `q = 0`. If
`t' - t > 1`, all four coordinates on the left are small by that same case, so the term
`θ |t - t'|` alone bounds them.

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

/-- **The entrance and exit points of long orbit segments lie near the axes.** Under the
hypotheses of `SymplecticGeometry.exists_forall_norm_snd_sub_le_of_forall_flow_mem`, for every
`θ > 0` there is `T₀` such that, for every `t ≥ T₀` and every point `p` of the box whose orbit
segment over `[0, t]` stays in the box, `‖p.2‖ + ‖(Φ t p).1‖ ≤ θ (‖p.1‖ + ‖(Φ t p).2‖)`. It is
`SymplecticGeometry.exists_forall_norm_snd_sub_add_norm_fst_flow_sub_le` with the origin, which
`Φ` fixes, as the second point. -/
theorem exists_forall_norm_snd_add_norm_fst_flow_le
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
      (∀ u ∈ Icc 0 t, Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
        ‖p.2‖ + ‖(Φ t p).1‖ ≤ θ * (‖p.1‖ + ‖(Φ t p).2‖) := by
  obtain ⟨T₀, hT₀⟩ := exists_forall_norm_snd_sub_add_norm_fst_flow_sub_le hΦ hΦs hΦ₁ hk hm hmS
    hS hΨs hΨ₁ hk' hm' hmS' hS' hSS hθ
  refine ⟨max T₀ 0, fun t ht p hp hpt ↦ ?_⟩
  have hr : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hp.1)
  have h0 : (0 : Eₛ × Eᵤ) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    ⟨mem_closedBall_self hr, mem_closedBall_self hr⟩
  have h := hT₀ t (le_of_max_le_left ht) p hp 0 h0 hpt
    (fun u hu ↦ by rw [hΦ.apply_zero hr hu.1]; exact h0)
  rwa [hΦ.apply_zero hr (le_of_max_le_right ht), Prod.fst_zero, Prod.snd_zero, sub_zero,
    sub_zero, sub_zero, sub_zero] at h

/-- **The boundary estimate in one box.** Let `Φ` satisfy the hypotheses of
`SymplecticGeometry.exists_forall_norm_snd_sub_add_norm_fst_flow_sub_le`, and suppose that for
`0 ≤ h ≤ 1` the time-`h` map moves a point `(x, y)` of the box by at most `K * h` in the unstable
factor and by at most `K * h * ‖x‖` in the stable factor. Then for every `θ > 0` there is `T₀` such
that, for all times `t, t' ≥ T₀` and all points `p`, `p'` of the box whose orbit segments over
`[0, t]` and over `[0, t']` respectively stay in the box,
`‖p.2 - p'.2‖ + ‖(Φ t p).1 - (Φ t' p').1‖ ≤
θ (‖p.1 - p'.1‖ + ‖(Φ t p).2 - (Φ t' p').2‖ + |t - t'|)`: the stable coordinate at the entrance,
the unstable one at the exit and the transit time control the other two coordinates. -/
theorem exists_forall_norm_sub_le_of_flow_mem_box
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
    (hSS : 1 ≤ S * S') {K : ℝ≥0}
    (hKu : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ∀ h ∈ Icc (0 : ℝ) 1,
      ‖(Φ h p).2 - p.2‖ ≤ K * h)
    (hKs : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ∀ h ∈ Icc (0 : ℝ) 1,
      ‖(Φ h p).1 - p.1‖ ≤ K * h * ‖p.1‖)
    {θ : ℝ≥0} (hθ : 0 < θ) :
    ∃ T₀ : ℝ, ∀ t ≥ T₀, ∀ t' ≥ T₀, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ p' ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      (∀ u ∈ Icc 0 t, Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
      (∀ u ∈ Icc 0 t', Φ u p' ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
        ‖p.2 - p'.2‖ + ‖(Φ t p).1 - (Φ t' p').1‖ ≤
          θ * (‖p.1 - p'.1‖ + ‖(Φ t p).2 - (Φ t' p').2‖ + |t - t'|) := by
  set box := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  -- The constant `θ₁` of the estimate at equal times, and `θ₂` of the distance to the axes.
  set R : ℝ≥0 := r.toNNReal
  set θ₁ : ℝ≥0 := θ / (2 * (K + 1))
  set θ₂ : ℝ≥0 := θ / (4 * (K + 1) * (R + 1))
  have hθ₁ : (θ₁ : ℝ) * (2 * (K + 1)) = θ := by
    simp only [θ₁, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_ofNat]
    field_simp
  have hθ₂ : (θ₂ : ℝ) * (4 * (K + 1) * (R + 1)) = θ := by
    simp only [θ₂, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one,
      NNReal.coe_ofNat]
    field_simp
  obtain ⟨T₁, hT₁⟩ := exists_forall_norm_snd_sub_add_norm_fst_flow_sub_le hΦ hΦs hΦ₁ hk hm hmS
    hS hΨs hΨ₁ hk' hm' hmS' hS' hSS (θ := θ₁) (by positivity)
  obtain ⟨T₂, hT₂⟩ := exists_forall_norm_snd_add_norm_fst_flow_le hΦ hΦs hΦ₁ hk hm hmS
    hS hΨs hΨ₁ hk' hm' hmS' hS' hSS (θ := θ₂) (by positivity)
  refine ⟨max (max T₁ T₂) 0, fun t ht t' ht' p hp p' hp' hpt hp't ↦ ?_⟩
  wlog htt' : t ≤ t' generalizing t t' p p'
  · have h := this t' ht' t ht p' hp' p hp hp't hpt (le_of_not_ge htt')
    rwa [norm_sub_rev p'.2, norm_sub_rev (Φ t' p').1, norm_sub_rev p'.1,
      norm_sub_rev (Φ t' p').2, abs_sub_comm] at h
  simp only [ge_iff_le, max_le_iff] at ht ht'
  obtain ⟨⟨hT₁t, hT₂t⟩, ht0⟩ := ht
  have hr : 0 ≤ r := (norm_nonneg _).trans (mem_closedBall_zero_iff.1 hp.1)
  have hrR : r ≤ R := Real.le_coe_toNNReal r
  -- Points whose orbit segments are long lie near the axes at both ends.
  have hnear : ∀ s, T₂ ≤ s → 0 ≤ s → ∀ x ∈ box, (∀ u ∈ Icc 0 s, Φ u x ∈ box) →
      ‖x.2‖ + ‖(Φ s x).1‖ ≤ θ₂ * (2 * R) := by
    intro s hs hs0 x hx hxs
    have h1 : ‖x.1‖ ≤ R := (mem_closedBall_zero_iff.1 hx.1).trans hrR
    have h2 : ‖(Φ s x).2‖ ≤ R := (mem_closedBall_zero_iff.1 (hxs s ⟨hs0, le_rfl⟩).2).trans hrR
    exact (hT₂ s hs x hx hxs).trans (by gcongr; linarith)
  have hp't' : ∀ u ∈ Icc 0 t, Φ u p' ∈ box := fun u hu ↦ hp't u ⟨hu.1, hu.2.trans htt'⟩
  have hnp := hnear t hT₂t ht0 p hp hpt
  have hnp' := hnear t' (hT₂t.trans htt') (ht0.trans htt') p' hp' hp't
  have hnp't := hnear t hT₂t ht0 p' hp' hp't'
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 htt')]
  have hθ0 : (0 : ℝ) ≤ θ := θ.coe_nonneg
  have ha := norm_nonneg (p.1 - p'.1)
  have hb := norm_nonneg ((Φ t p).2 - (Φ t' p').2)
  rcases le_or_gt (t' - t) 1 with hd | hd
  · -- Short differences of time: the estimate at the time `t`, and one short step of `Φ`.
    set q' := Φ t p'
    have hq' : q' ∈ box := hp't t ⟨ht0, htt'⟩
    have hd' : t' - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.2 htt', hd⟩
    have he : Φ t' p' = Φ (t' - t) q' := by
      rw [← hΦ.map_add (t' - t) t p' hp' hq', sub_add_cancel]
    have hu := hKu q' hq' _ hd'
    have hs := hKs q' hq' _ hd'
    rw [← he] at hu hs
    have heq := hT₁ t hT₁t p hp p' hp' hpt hp't'
    have hq'1 : ‖q'.1‖ ≤ θ₂ * (2 * R) := by linarith [norm_nonneg p'.2]
    have h₁ : ‖(Φ t p).1 - (Φ t' p').1‖ ≤ ‖(Φ t p).1 - q'.1‖ + K * (t' - t) * ‖q'.1‖ := by
      rw [norm_sub_rev (Φ t' p').1] at hs
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by gcongr)
    have h₂ : ‖(Φ t p).2 - q'.2‖ ≤ ‖(Φ t p).2 - (Φ t' p').2‖ + K * (t' - t) :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by gcongr)
    have hK : (0 : ℝ) ≤ K := K.coe_nonneg
    have hR : (0 : ℝ) ≤ R := R.coe_nonneg
    have hθ₁0 : (0 : ℝ) ≤ θ₁ := θ₁.coe_nonneg
    have hθ₂0 : (0 : ℝ) ≤ θ₂ := θ₂.coe_nonneg
    -- The coefficients: `θ₁ ≤ θ`, `θ₁ K ≤ θ / 2` and `2 θ₂ R K ≤ θ / 2`.
    have c₁ : (θ₁ : ℝ) ≤ θ := by nlinarith
    have c₂ : (θ₁ : ℝ) * K ≤ θ / 2 := by nlinarith
    have c₃ : (θ₂ : ℝ) * (2 * R) * K ≤ θ / 2 := by nlinarith [mul_nonneg hR hK]
    have e₁ : (θ₁ : ℝ) * ‖(Φ t p).2 - q'.2‖ ≤
        θ * ‖(Φ t p).2 - (Φ t' p').2‖ + θ / 2 * (t' - t) := by
      calc (θ₁ : ℝ) * ‖(Φ t p).2 - q'.2‖
          ≤ θ₁ * ‖(Φ t p).2 - (Φ t' p').2‖ + θ₁ * K * (t' - t) := by nlinarith
        _ ≤ θ * ‖(Φ t p).2 - (Φ t' p').2‖ + θ / 2 * (t' - t) := by gcongr
    have e₂ : (K : ℝ) * (t' - t) * ‖q'.1‖ ≤ θ / 2 * (t' - t) := by
      calc (K : ℝ) * (t' - t) * ‖q'.1‖ ≤ K * (t' - t) * (θ₂ * (2 * R)) := by gcongr
        _ = θ₂ * (2 * R) * K * (t' - t) := by ring
        _ ≤ θ / 2 * (t' - t) := by gcongr
    have e₃ : (θ₁ : ℝ) * ‖p.1 - p'.1‖ ≤ θ * ‖p.1 - p'.1‖ := by gcongr
    linarith
  · -- Long differences of time: all four points lie near the axes.
    have c : (θ₂ : ℝ) * (4 * R) ≤ θ :=
      calc (θ₂ : ℝ) * (4 * R) ≤ θ₂ * (4 * (K + 1) * (R + 1)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [R.coe_nonneg, K.coe_nonneg]) θ₂.coe_nonneg
        _ = θ := hθ₂
    have h₁ : ‖p.2 - p'.2‖ ≤ ‖p.2‖ + ‖p'.2‖ := norm_sub_le _ _
    have h₂ : ‖(Φ t p).1 - (Φ t' p').1‖ ≤ ‖(Φ t p).1‖ + ‖(Φ t' p').1‖ := norm_sub_le _ _
    have hθd : (θ : ℝ) ≤ θ * (t' - t) := le_mul_of_one_le_right hθ0 hd.le
    have hθa := mul_nonneg hθ0 ha
    have hθb := mul_nonneg hθ0 hb
    linarith

end SymplecticGeometry

end
