/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.Flow
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Boundary data in one box at equal transit times

Let `Φ` be a semiflow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ` whose time-`s` maps, `0 < s ≤ 1`,
keep the unstable cone `‖Δx‖ ≤ S ‖Δy‖` of differences (`SymplecticGeometry.FlowConeEstimates`)
and whose time-one map satisfies the box and slab estimates
(`SymplecticGeometry.SlabBoxEstimates`) with `k < 1 < m`. Consider two orbit segments over
`[0, t]` that stay in the box and whose starting points differ by a vector of that cone. This file
first shows that, for `t` large, uniformly in the segments, the unstable part of the difference at
the end controls both the stable part of the difference at the end and the unstable part of the
difference at the start, with a constant as small as wanted. The same holds for the reversed flow
`t ↦ Φ (-t)`, with the two factors exchanged.

These are the cone halves, one for each direction of time, of the estimate of a long orbit segment
through the box in its boundary data: the stable coordinate at the entrance and the unstable one at
the exit. When `Φ` is a flow on the box (`SymplecticGeometry.IsBoxLocalFlow`) that satisfies both
sets of hypotheses, with slope bounds `S` and `S'` such that `1 ≤ S S'`, the two halves give that
estimate for two orbit segments with the same transit time, with no condition on the starting
points.

## Main results

* `SymplecticGeometry.norm_fst_flow_sub_le_of_forall_norm_fst_le`: the slope recursion. While two
  orbit segments run in the slab `‖x‖ ≤ δ` where the stable component of `Φ 1` has the small error
  `η` in `y`, each unit of time sends the slope bound `σ` of their difference to `(k σ + η) / m`,
  so after `n` units it is at most `S * (k / m) ^ n + c` whenever `k c + η ≤ m c`.
* `SymplecticGeometry.exists_forall_norm_fst_flow_sub_le_and_norm_snd_sub_le`: for every `θ > 0`
  there is `T₀` such that, for `t ≥ T₀` and two orbit segments over `[0, t]` in the box starting
  at points `p`, `q` with `‖p.1 - q.1‖ ≤ S ‖p.2 - q.2‖`, both `‖(Φ t p).1 - (Φ t q).1‖` and
  `‖p.2 - q.2‖` are at most `θ ‖(Φ t p).2 - (Φ t q).2‖`.
* `SymplecticGeometry.exists_forall_norm_snd_flow_neg_sub_le_and_norm_fst_sub_le`: the same for
  the reversed flow, with the factors exchanged, by conjugating with `Prod.swap`.
* `SymplecticGeometry.exists_forall_norm_snd_sub_le_of_forall_flow_mem`,
  `SymplecticGeometry.exists_forall_norm_fst_flow_sub_le_of_forall_flow_mem`: for every `θ > 0`
  there is `T₀` such that, for `t ≥ T₀` and any two orbit segments over `[0, t]` in the box, from
  `p` and `q`, the unstable part `‖p.2 - q.2‖` at the entrance, and the stable part
  `‖(Φ t p).1 - (Φ t q).1‖` at the exit, are at most
  `θ (‖p.1 - q.1‖ + ‖(Φ t p).2 - (Φ t q).2‖)`.
* `SymplecticGeometry.exists_forall_norm_snd_sub_add_norm_fst_flow_sub_le`: the sum of the two,
  the estimate of the orbit segments through the box in their boundary data at equal transit
  times.

## Implementation notes

An orbit segment that stays in the box for a long time ends near the unstable axis
(`SymplecticGeometry.eventually_norm_fst_flow_le_of_forall_flow_mem`), so over its last `n` units
of time it runs in the slab of the slab estimate. The slope recursion there follows the steps of
the proof of Tau Ceti's `TauCeti.graphIter_lipschitzOnWith`, which runs the same recursion for the
Lipschitz constants of the iterated graph transform, here for the difference of two points instead.
The cone at the start of those `n` units, and the growth of the unstable part of the difference,
come from `SymplecticGeometry.norm_fst_flow_sub_le_and_norm_snd_sub_le` and
`SymplecticGeometry.norm_fst_flow_sub_le_and_pow_mul_norm_snd_sub_le`. The reversed statement is
the forward one for the conjugate of `t ↦ Φ (-t)` by `Prod.swap`, as in
`SymplecticGeometry.exists_forall_flow_neg_lipschitzOnWith`.

For the estimate at the entrance, let `n` be a whole number of units of time beyond the threshold
of the backward cone half. Since `1 ≤ S S'`, the difference of the two points at the time `n` lies
in the forward cone or in the backward cone. In the backward cone, the backward cone half over
`[0, n]` gives the estimate. In the forward cone, the forward cone half over `[n, t]` makes the
difference at the time `n` small against the unstable part at the exit, and `n` steps of the
time-one map of the reversed flow, which is Lipschitz on the box
(`SymplecticGeometry.BoxEstimates.lipschitzOnWith`), carry this back to the entrance. Only whole
numbers of steps of the time-one maps are used, whose constants do not depend on `t`. The estimate
at the exit is the one at the entrance for the reversed flow, conjugated by `Prod.swap`
(`SymplecticGeometry.IsBoxLocalFlow.swap_neg`).

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- **The slope recursion in the slab.** Let `Φ` be a semiflow on the box whose time-`s` maps,
`0 < s ≤ 1`, keep the unstable cone `‖Δx‖ ≤ S ‖Δy‖`, and whose time-one map satisfies the box
estimates with `0 < m`, `m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹` and `k S + ε ≤ m S`, and, on the points of the
box in the slab `‖x‖ ≤ δ`, the estimate of the stable component with the error `η` in `y`. Let
`k c + η ≤ m c`. If two orbit segments over `[0, n + b]`, `b ≥ 0`, stay in the box, start at
points `p`, `q` that differ by a vector of the cone, and lie in the slab at the times `j + b`,
`j < n`, then `‖(Φ (n + b) p).1 - (Φ (n + b) q).1‖` is at most
`(S * (k / m) ^ n + c) * ‖(Φ (n + b) p).2 - (Φ (n + b) q).2‖`. -/
theorem norm_fst_flow_sub_le_of_forall_norm_fst_le [NormedSpace ℝ Eᵤ]
    (hΦ : IsBoxSemiflow Φ r) {S : ℝ≥0} (hΦs : FlowConeEstimates Φ r S)
    {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B) (hm : 0 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {η c : ℝ≥0} {δ : ℝ}
    (hη : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ‖p.1‖ ≤ δ → ‖q.1‖ ≤ δ →
        ‖(Φ 1 p).1 - (Φ 1 q).1‖ ≤ k * ‖p.1 - q.1‖ + η * ‖p.2 - q.2‖)
    (hc : k * c + η ≤ m * c)
    {p q : Eₛ × Eᵤ} (hp : p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hq : q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hpq : ‖p.1 - q.1‖ ≤ S * ‖p.2 - q.2‖) {b : ℝ} (hb : 0 ≤ b) {n : ℕ}
    (hpt : ∀ u ∈ Icc 0 (n + b), Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hqt : ∀ u ∈ Icc 0 (n + b), Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hpδ : ∀ j < n, ‖(Φ (j + b) p).1‖ ≤ δ) (hqδ : ∀ j < n, ‖(Φ (j + b) q).1‖ ≤ δ) :
    ‖(Φ (n + b) p).1 - (Φ (n + b) q).1‖ ≤
      ((S * (k / m) ^ n + c : ℝ≥0) : ℝ) * ‖(Φ (n + b) p).2 - (Φ (n + b) q).2‖ := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one] at hpt hqt ⊢
    refine (norm_fst_flow_sub_le_and_norm_snd_sub_le hΦ hΦs hp hq hpq hb hpt hqt).1.trans ?_
    gcongr
    exact le_add_of_nonneg_right c.coe_nonneg
  | succ n ih =>
    have hsub : Icc 0 ((n : ℝ) + b) ⊆ Icc 0 ((n + 1 : ℕ) + b) :=
      Icc_subset_Icc_right (by push_cast; linarith)
    have hmem : (n : ℝ) + b ∈ Icc 0 ((n + 1 : ℕ) + b) :=
      ⟨add_nonneg n.cast_nonneg hb, by push_cast; linarith⟩
    have hpt' : ∀ u ∈ Icc 0 ((n : ℝ) + b), Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall 0 r :=
      fun u hu ↦ hpt u (hsub hu)
    have hqt' : ∀ u ∈ Icc 0 ((n : ℝ) + b), Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall 0 r :=
      fun u hu ↦ hqt u (hsub hu)
    have ih' := ih hpt' hqt' (fun j hj ↦ hpδ j (by omega)) fun j hj ↦ hqδ j (by omega)
    have hcone := (norm_fst_flow_sub_le_and_norm_snd_sub_le hΦ hΦs hp hq hpq
      (add_nonneg n.cast_nonneg hb) hpt' hqt').1
    -- One more unit of time is one step of the time-one map, inside the slab.
    rw [flow_natCast_succ_add_eq hΦ hp hb (hpt _ hmem),
      flow_natCast_succ_add_eq hΦ hq hb (hqt _ hmem)]
    obtain ⟨hy, -⟩ :=
      hΦ₁.mul_norm_snd_sub_le_and_norm_fst_sub_le hmS hS (hpt _ hmem) (hqt _ hmem) hcone
    have hx := hη _ (hpt _ hmem) _ (hqt _ hmem) (hpδ n n.lt_succ_self) (hqδ n n.lt_succ_self)
    -- The new slope bound: `k (S (k / m) ^ n + c) + η ≤ m (S (k / m) ^ (n + 1) + c)`.
    have hkey : k * (S * (k / m) ^ n + c) + η ≤ m * (S * (k / m) ^ (n + 1) + c) := by
      have : m * (S * (k / m) ^ (n + 1)) = k * (S * (k / m) ^ n) := by
        rw [pow_succ]
        field_simp
      rw [mul_add m, this, mul_add, add_assoc]
      gcongr
    exact norm_fst_le_of_mul_norm_snd_le (v := Φ (n + b) p - Φ (n + b) q)
      (w := Φ 1 (Φ (n + b) p) - Φ 1 (Φ (n + b) q)) hkey (by simpa using hx) (by simpa using hy)
      (by simpa using ih')

/-- **The cone half of the boundary estimate, forward in time.** Let `Φ` be a semiflow on the box
`‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ` whose time-`s` maps, `0 < s ≤ 1`, keep the unstable cone
`‖Δx‖ ≤ S ‖Δy‖` (`SymplecticGeometry.FlowConeEstimates`), and whose time-one map satisfies the box
and slab estimates (`SymplecticGeometry.SlabBoxEstimates`) with `k < 1 < m`,
`m + ε (1 + S) ≤ ‖B⁻¹‖⁻¹` and `k S + ε ≤ m S`. Then for every `θ > 0` there is `T₀` such that, for
every `t ≥ T₀` and all points `p`, `q` of the box whose orbit segments over `[0, t]` stay in the
box and with `‖p.1 - q.1‖ ≤ S ‖p.2 - q.2‖`, both `‖(Φ t p).1 - (Φ t q).1‖` and `‖p.2 - q.2‖` are
at most `θ ‖(Φ t p).2 - (Φ t q).2‖`. -/
theorem exists_forall_norm_fst_flow_sub_le_and_norm_snd_sub_le [NormedSpace ℝ Eᵤ]
    (hΦ : IsBoxSemiflow Φ r) {S : ℝ≥0} (hΦs : FlowConeEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {θ : ℝ≥0} (hθ : 0 < θ) :
    ∃ T₀ : ℝ, ∀ t ≥ T₀, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      (∀ u ∈ Icc 0 t, Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
      (∀ u ∈ Icc 0 t, Φ u q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
      ‖p.1 - q.1‖ ≤ S * ‖p.2 - q.2‖ →
        ‖(Φ t p).1 - (Φ t q).1‖ ≤ θ * ‖(Φ t p).2 - (Φ t q).2‖ ∧
          ‖p.2 - q.2‖ ≤ θ * ‖(Φ t p).2 - (Φ t q).2‖ := by
  have hkm : k < m := hk.trans hm
  have hm0 : 0 < m := zero_lt_one.trans hm
  -- The number `N₁` of units of time after which the unstable part has grown by `θ⁻¹`.
  obtain ⟨N₁, hN₁⟩ := pow_unbounded_of_one_lt (θ⁻¹ : ℝ) (show (1 : ℝ) < m by exact_mod_cast hm)
  -- The slab where the stable component of `Φ 1` has the error `η` in `y`.
  set η : ℝ≥0 := (m - k) * (θ / 2) with hη_def
  have hη : 0 < η := mul_pos (tsub_pos_of_lt hkm) (half_pos hθ)
  have hc : k * (θ / 2) + η ≤ m * (θ / 2) := by
    rw [hη_def, ← add_mul, add_tsub_cancel_of_le hkm.le]
  obtain ⟨δ, hδ, hδη⟩ := hΦ₁.exists_norm_fst_sub_le η hη
  -- The number `J` of units of time in the slab after which the slope is at most `θ`.
  have hgeom : Tendsto (fun j : ℕ ↦ S * (k / m) ^ j) atTop (𝓝 0) := by
    simpa using (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      ((div_lt_one hm0).2 hkm)).const_mul S
  obtain ⟨J, hJ⟩ := (hgeom.eventually (ge_mem_nhds (half_pos hθ))).exists
  -- The time `T₁` after which every orbit segment in the box ends in the slab.
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1
    (eventually_norm_fst_flow_le_of_forall_flow_mem hΦ hΦ₁.toBoxEstimates hk hδ)
  refine ⟨max (max T₁ 0 + J) N₁, fun t ht p hp q hq hpt hqt hpq ↦ ⟨?_, ?_⟩⟩
  · -- Over the last `J` units of time, both segments run in the slab.
    have hb : max T₁ 0 ≤ t - J := by linarith [le_max_left (max T₁ 0 + J) N₁]
    have hb0 : 0 ≤ t - J := (le_max_right _ _).trans hb
    have hJt : (J : ℝ) + (t - J) = t := add_sub_cancel _ _
    have hslab : ∀ x : Eₛ × Eᵤ, x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r →
        (∀ u ∈ Icc 0 t, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
        ∀ j < J, ‖(Φ (j + (t - J)) x).1‖ ≤ δ := fun x hx hxt j hj ↦ by
      have hjJ : (j : ℝ) ≤ J := by exact_mod_cast hj.le
      exact hT₁ _ (by linarith [le_max_left T₁ 0, j.cast_nonneg (α := ℝ)]) x hx
        fun u hu ↦ hxt u ⟨hu.1, hu.2.trans (by linarith)⟩
    have h := norm_fst_flow_sub_le_of_forall_norm_fst_le hΦ hΦs hΦ₁.toBoxEstimates hm0 hmS hS
      hδη hc hp hq hpq hb0 (n := J) (by rwa [hJt]) (by rwa [hJt]) (hslab p hp hpt)
      (hslab q hq hqt)
    rw [hJt] at h
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have : ((S * (k / m) ^ J : ℝ≥0) : ℝ) ≤ θ / 2 := by exact_mod_cast hJ
    push_cast at this ⊢
    linarith
  · -- The unstable part grows by `m ^ ⌊t⌋₊ ≥ θ⁻¹`.
    have ht0 : 0 ≤ t := le_trans (by positivity) ((le_max_left _ _).trans ht)
    set n := ⌊t⌋₊
    have hnt : (n : ℝ) + (t - n) = t := add_sub_cancel _ _
    have h := (norm_fst_flow_sub_le_and_pow_mul_norm_snd_sub_le hΦ hΦs hΦ₁.toBoxEstimates hmS hS
      hp hq hpq (sub_nonneg.2 (Nat.floor_le ht0)) (n := n) (by rwa [hnt]) (by rwa [hnt])).2
    rw [hnt] at h
    have hNn : N₁ ≤ n := Nat.le_floor ((le_max_right _ _).trans ht)
    have hpow : (θ : ℝ)⁻¹ ≤ (m : ℝ) ^ n :=
      hN₁.le.trans (pow_le_pow_right₀ (by exact_mod_cast hm.le) hNn)
    have hθ' : (0 : ℝ) < θ := by exact_mod_cast hθ
    calc ‖p.2 - q.2‖ = (θ : ℝ) * ((θ : ℝ)⁻¹ * ‖p.2 - q.2‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hθ'.ne', one_mul]
      _ ≤ (θ : ℝ) * ((m : ℝ) ^ n * ‖p.2 - q.2‖) := by gcongr
      _ ≤ θ * ‖(Φ t p).2 - (Φ t q).2‖ := by gcongr

/-- **The cone half of the boundary estimate, backward in time.** This is
`SymplecticGeometry.exists_forall_norm_fst_flow_sub_le_and_norm_snd_sub_le` for the reversed flow
`t ↦ Φ (-t)`, with the roles of the two factors exchanged: its hypotheses are those of that
theorem for the map `p ↦ (Φ (-t) p.swap).swap` of `Eᵤ × Eₛ`, the conjugate of `Φ (-t)` by
`Prod.swap`. Then for every `θ > 0` there is `T₀` such that, for every `t ≥ T₀` and all points
`p`, `q` of the box whose backward orbit segments over `[-t, 0]` stay in the box and with
`‖p.2 - q.2‖ ≤ S ‖p.1 - q.1‖`, both `‖(Φ (-t) p).2 - (Φ (-t) q).2‖` and `‖p.1 - q.1‖` are at most
`θ ‖(Φ (-t) p).1 - (Φ (-t) q).1‖`. It is proved by conjugating with `Prod.swap`. -/
theorem exists_forall_norm_snd_flow_neg_sub_le_and_norm_fst_sub_le [NormedSpace ℝ Eₛ]
    (hΦ : IsBoxSemiflow (fun t ↦ Φ (-t)) r) {S : ℝ≥0}
    (hΦs : FlowConeEstimates (fun t (p : Eᵤ × Eₛ) ↦ (Φ (-t) p.swap).swap) r S)
    {k ε : ℝ≥0} {B : Eₛ ≃L[ℝ] Eₛ}
    (hΦ₁ : SlabBoxEstimates (fun p : Eᵤ × Eₛ ↦ (Φ (-1) p.swap).swap) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eₛ →L[ℝ] Eₛ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {θ : ℝ≥0} (hθ : 0 < θ) :
    ∃ T₀ : ℝ, ∀ t ≥ T₀, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ∀ q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      (∀ u ∈ Icc 0 t, Φ (-u) p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
      (∀ u ∈ Icc 0 t, Φ (-u) q ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
      ‖p.2 - q.2‖ ≤ S * ‖p.1 - q.1‖ →
        ‖(Φ (-t) p).2 - (Φ (-t) q).2‖ ≤ θ * ‖(Φ (-t) p).1 - (Φ (-t) q).1‖ ∧
          ‖p.1 - q.1‖ ≤ θ * ‖(Φ (-t) p).1 - (Φ (-t) q).1‖ := by
  obtain ⟨T₀, hT₀⟩ := exists_forall_norm_fst_flow_sub_le_and_norm_snd_sub_le
    (Φ := fun t p ↦ (Φ (-t) p.swap).swap) hΦ.swap hΦs hΦ₁ hk hm hmS hS hθ
  refine ⟨T₀, fun t ht p hp q hq hpt hqt hpq ↦ ?_⟩
  simpa using hT₀ t ht p.swap ⟨hp.2, hp.1⟩ q.swap ⟨hq.2, hq.1⟩
    (fun u hu ↦ ⟨(hpt u hu).2, (hpt u hu).1⟩) (fun u hu ↦ ⟨(hqt u hu).2, (hqt u hu).1⟩) hpq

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
      (∀ u ∈ Icc 0 (n : ℝ), Φ (-u) (Φ n x) ∈ K) ∧ Φ (-n) (Φ n x) = x := by
    intro x hx hxt
    refine ⟨fun u hu ↦ ?_, by rw [← hΦ.map_add _ _ x hx (hxt _ hn), neg_add_cancel,
      hΦ.map_zero x hx]⟩
    rw [← hΦ.map_add _ _ x hx (hxt _ hn)]
    exact hxt _ ⟨by linarith [hu.2], by linarith [hu.1]⟩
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
      hΦ.isBoxSemiflow_neg.swap hΨ₁.toBoxEstimates (p := (Φ n p).swap) (q := (Φ n q).swap)
      ⟨(hpt _ hn).2, (hpt _ hn).1⟩ ⟨(hqt _ hn).2, (hqt _ hn).1⟩ le_rfl (n := n)
      (fun u hu ↦ ⟨(hpb u (by simpa using hu)).2, (hpb u (by simpa using hu)).1⟩)
      (fun u hu ↦ ⟨(hqb u (by simpa using hu)).2, (hqb u (by simpa using hu)).1⟩)
    simp only [add_zero, Prod.swap_swap, hpn, hqn, neg_zero, hΦ.map_zero _ (hpt _ hn),
      hΦ.map_zero _ (hqt _ hn), ← Prod.swap_sub, Prod.norm_def, Prod.fst_swap,
      Prod.snd_swap] at hlip
    rw [max_comm ‖(p - q).2‖, max_comm ‖(Φ n p - Φ n q).2‖, ← Prod.norm_def,
      ← Prod.norm_def] at hlip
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
  have hrev : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      (∀ u ∈ Icc 0 t, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
      ∀ u, Φ (-u) (Φ t x) = Φ (t - u) x := fun x hx hxt u ↦ by
    rw [← hΦ.map_add _ _ x hx (hxt t ht0), neg_add_eq_sub]
  have hseg : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      (∀ u ∈ Icc 0 t, Φ u x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
      ∀ u ∈ Icc 0 t, (Φ (-u) (Φ t x).swap.swap).swap ∈
        closedBall (0 : Eᵤ) r ×ˢ closedBall (0 : Eₛ) r := fun x hx hxt u hu ↦ by
    rw [Prod.swap_swap, hrev x hx hxt u]
    have := hxt (t - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact ⟨this.2, this.1⟩
  have h := hT₀ t (le_trans (le_max_left _ _) ht) (Φ t p).swap ⟨(hpt t ht0).2, (hpt t ht0).1⟩
    (Φ t q).swap ⟨(hqt t ht0).2, (hqt t ht0).1⟩ (hseg p hp hpt) (hseg q hq hqt)
  simp only [Prod.swap_swap, Prod.fst_swap, Prod.snd_swap, hrev p hp hpt, hrev q hq hqt,
    sub_self, hΦ.map_zero p hp, hΦ.map_zero q hq] at h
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
