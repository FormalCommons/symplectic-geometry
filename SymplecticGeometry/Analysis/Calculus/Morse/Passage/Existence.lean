/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.Flow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Orbit segments through a box for long transit times

Let `Φ` be a semiflow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ` around a hyperbolic fixed point, as
in the continuous-time λ-lemma `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`. An
entrance disc is the graph `{(g₀ w, w)}` of a Lipschitz map `g₀` over a ball of `Eᵤ`, and an exit
disc is the graph `{(z, h₀ z)}` of a Lipschitz map `h₀` over a ball of `Eₛ`. This file proves the
existence half of the gluing through one box for a flow that is not linear: for every long enough
transit time `t` there is an orbit segment of time `t` in the box from the entrance disc to the
exit disc, with a threshold that is uniform over the discs; and every such segment tends to the
broken pair `(g₀ 0, 0)`, `(0, h₀ 0)` as `t → ∞`, uniformly over the discs.

## Main results

* `SymplecticGeometry.norm_fst_flow_le_and_pow_mul_norm_snd_le`: along an orbit segment in the
  box, `n` steps of the time-one map multiply the stable coordinate by at most `k ^ n` and the
  unstable one by at least `m ^ n`.
* `SymplecticGeometry.eventually_norm_snd_le_and_norm_fst_flow_le`: an orbit segment over
  `[0, t]` in the box starts with a small unstable coordinate and ends with a small stable
  coordinate, uniformly in the segment, as `t → ∞`.
* `SymplecticGeometry.exists_forall_flow_mem_box_and_flow_mem_graph`: for every long enough `t`,
  some point of each entrance disc has its orbit segment over `[0, t]` in the box and `Φ t` of it
  on the exit disc.
* `SymplecticGeometry.eventually_dist_le_of_flow_mem_graph`: such points tend to `(g₀ 0, 0)` and
  their images to `(0, h₀ 0)` as `t → ∞`, uniformly over the discs.

## Implementation notes

For the existence, the λ-lemma gives a `τ`-Lipschitz map `g` over the whole ball of `Eᵤ` whose
graph lies in the time-`t` image of the entrance disc; a point of the exit disc on that graph is
a fixed point of `y ↦ h₀ (g y)`, a contraction once `S' * τ < 1`, so Banach's fixed point theorem
(`ContractingWith.exists_fixedPoint'`) provides it. This keeps the contraction of the proof of
Tau Ceti's `TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs`, with the explicit
passage map `TauCeti.splitPassage_toLp_smul` of the linear box replaced by the λ-lemma.

The limit does not use the λ-lemma, which only describes a part of the time-`t` image of a disc:
it follows from the estimates of the time-one map on the two axes of the box, at the integer
times of the segment.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- Along an orbit segment of a semiflow on the box `‖x‖, ‖y‖ ≤ r`, whose points at the times
`j + b`, `j ≤ n`, lie in the box, the time-one map multiplies the stable coordinate by at most `k`
and the unstable one by at least `m` at each step, when it keeps both axes and satisfies the box
estimates (`SymplecticGeometry.BoxEstimates`) with `m + ε ≤ ‖B⁻¹‖⁻¹`. So
`‖(Φ (n + b) p).1‖ ≤ k ^ n ‖(Φ b p).1‖` and `m ^ n ‖(Φ b p).2‖ ≤ ‖(Φ (n + b) p).2‖`. -/
theorem norm_fst_flow_le_and_pow_mul_norm_snd_le [NormedSpace ℝ Eᵤ] [CompleteSpace Eᵤ]
    (hadd : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x))
    {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B) (hm : 0 < m)
    (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹)
    {p : Eₛ × Eᵤ} (hp : p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) {b : ℝ} (hb : 0 ≤ b)
    {n : ℕ} (h : ∀ j ≤ n, Φ (j + b) p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) :
    ‖(Φ (n + b) p).1‖ ≤ k ^ n * ‖(Φ b p).1‖ ∧ m ^ n * ‖(Φ b p).2‖ ≤ ‖(Φ (n + b) p).2‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun j hj ↦ h j (by omega)
    have hn := h n (by omega)
    have heq : Φ ((n + 1 : ℕ) + b) p = Φ 1 (Φ (n + b) p) := by
      rw [Nat.cast_succ, add_comm (n : ℝ) 1, add_assoc,
        hadd 1 zero_le_one _ (add_nonneg n.cast_nonneg hb) p hp hn]
    rw [heq, pow_succ, pow_succ]
    constructor
    · calc ‖(Φ 1 (Φ (n + b) p)).1‖ ≤ k * ‖(Φ (n + b) p).1‖ :=
            norm_fst_apply_le_mul_norm_fst hΦ₁.fst_apply_zero_left hΦ₁.norm_fst_sub_le hn
        _ ≤ k * (k ^ n * ‖(Φ b p).1‖) := by gcongr
        _ = k ^ n * k * ‖(Φ b p).1‖ := by ring
    · calc (m : ℝ) ^ n * m * ‖(Φ b p).2‖ = m * (m ^ n * ‖(Φ b p).2‖) := by ring
        _ ≤ m * ‖(Φ (n + b) p).2‖ := by gcongr
        _ ≤ ‖(Φ 1 (Φ (n + b) p)).2‖ :=
            mul_norm_snd_le_norm_snd_apply hΦ₁.snd_apply_zero_right hΦ₁.norm_snd_sub_sub_le hm
              hmε hn

/-- **Orbit segments through the box tend to the two axes.** Let `Φ` be a semiflow on the box
`‖x‖, ‖y‖ ≤ r` whose time-one map keeps both axes and satisfies the box estimates
(`SymplecticGeometry.BoxEstimates`) with `k < 1 < m` and `m + ε ≤ ‖B⁻¹‖⁻¹`. Then for every
`δ > 0`, for all large enough `t`, every orbit segment over `[0, t]` that starts at a point of
the box and lies in the box starts at a point whose unstable coordinate has norm at most `δ` and
ends at a point whose stable coordinate has norm at most `δ`. -/
theorem eventually_norm_snd_le_and_norm_fst_flow_le [NormedSpace ℝ Eᵤ] [CompleteSpace Eᵤ]
    (hΦ₀ : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 x = x)
    (hadd : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x))
    {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B) (hk : k < 1)
    (hm : 1 < m) (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      (∀ u ∈ Icc 0 t, Φ u p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
        ‖p.2‖ ≤ δ ∧ ‖(Φ t p).1‖ ≤ δ := by
  -- For all large `n`, `r ≤ m ^ n * δ` and `k ^ n * r < δ`.
  have hmn : ∀ᶠ n : ℕ in atTop, r / δ ≤ (m : ℝ) ^ n :=
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hm)).eventually_ge_atTop _
  have hkn : ∀ᶠ n : ℕ in atTop, (k : ℝ) ^ n * r < δ :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one k.coe_nonneg (by exact_mod_cast hk)).mul_const
      r).eventually (gt_mem_nhds (by simpa using hδ))
  filter_upwards [tendsto_nat_floor_atTop.eventually (hmn.and hkn), eventually_ge_atTop 0]
    with t ⟨hmt, hkt⟩ ht p hp hseg
  set n := ⌊t⌋₊
  have hnt : (n : ℝ) ≤ t := Nat.floor_le ht
  have hmpos : (0 : ℝ) < (m : ℝ) ^ n := pow_pos (zero_lt_one.trans (by exact_mod_cast hm)) n
  constructor
  · -- The unstable coordinate grows by `m` at each of the `n` integer times of the segment.
    have hseg₀ : ∀ j ≤ n, Φ (j + 0) p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
      fun j hj ↦ hseg _ ⟨by positivity, by
        rw [add_zero]; exact (Nat.cast_le.2 hj).trans hnt⟩
    have h₂ := (norm_fst_flow_le_and_pow_mul_norm_snd_le hadd hΦ₁ (zero_lt_one.trans hm) hmε hp
      le_rfl hseg₀).2
    rw [hΦ₀ p hp, add_zero] at h₂
    have hr : ‖(Φ n p).2‖ ≤ r := mem_closedBall_zero_iff.1 (hseg _ ⟨by positivity, hnt⟩).2
    rw [div_le_iff₀ hδ] at hmt
    exact le_of_mul_le_mul_left (by linarith) hmpos
  · -- The stable coordinate shrinks by `k` at each of the last `n` integer times.
    have hb : 0 ≤ t - n := sub_nonneg.2 hnt
    have hsegb : ∀ j ≤ n, Φ (j + (t - n)) p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
      fun j hj ↦ hseg _ ⟨by positivity, by linarith [(Nat.cast_le (α := ℝ)).2 hj]⟩
    have h₁ := (norm_fst_flow_le_and_pow_mul_norm_snd_le hadd hΦ₁ (zero_lt_one.trans hm) hmε hp
      hb hsegb).1
    rw [add_sub_cancel] at h₁
    have hr : ‖(Φ (t - n) p).1‖ ≤ r :=
      mem_closedBall_zero_iff.1 (hseg _ ⟨hb, by linarith [n.cast_nonneg (α := ℝ)]⟩).1
    calc ‖(Φ t p).1‖ ≤ k ^ n * ‖(Φ (t - n) p).1‖ := h₁
      _ ≤ k ^ n * r := by gcongr
      _ ≤ δ := hkt.le

/-- **Existence of orbit segments through the box for every long transit time.** Under the
hypotheses of the continuous-time λ-lemma `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`,
for every `S' ≥ 0` and `ρ₀' > 0` there is `T` such that for every entrance disc, the graph
`{(g₀ w, w)}` of an `S`-Lipschitz map `g₀` over the ball of radius `ρ₀` of `Eᵤ` with values in the
ball of radius `r`, every exit disc, the graph `{(z, h₀ z)}` of an `S'`-Lipschitz map `h₀` over
the ball of radius `ρ₀'` of `Eₛ` with values in the ball of radius `r`, and every `t ≥ T`, some
point of the entrance disc has its orbit segment over `[0, t]` in the box and its image by `Φ t`
on the exit disc.

This is the existence part of Tau Ceti's
`TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs` for a flow that is not linear; the
transit time `t` stands for the gluing parameter `e ^ (-t)`. -/
theorem exists_forall_flow_mem_box_and_flow_mem_graph [NormedSpace ℝ Eᵤ] [CompleteSpace Eᵤ]
    (hΦ₀ : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 x = x)
    (hadd : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x))
    (hcont : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ContinuousOn (fun t ↦ Φ t x) (Icc 0 1))
    {S : ℝ≥0}
    (hΦs : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ (k' m' ε' : ℝ≥0) (B' : Eᵤ ≃L[ℝ] Eᵤ), k' ≤ 1 ∧ 1 < m' ∧
      m' + ε' * (1 + S) ≤ ‖(B'.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ ∧ k' * S + ε' ≤ m' * S ∧
      BoxEstimates (Φ s) r k' ε' B')
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) (S' : ℝ≥0) {ρ₀' : ℝ} (hρ₀' : 0 < ρ₀') :
    ∃ T : ℝ, ∀ g₀ : Eᵤ → Eₛ, LipschitzOnWith S g₀ (closedBall 0 ρ₀) →
      MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r) → ∀ h₀ : Eₛ → Eᵤ,
        LipschitzOnWith S' h₀ (closedBall 0 ρ₀') → MapsTo h₀ (closedBall 0 ρ₀') (closedBall 0 r) →
          ∀ t ≥ T, ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
            (∀ u ∈ Icc 0 t, Φ u (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
              ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ t (g₀ w, w) = (z, h₀ z) := by
  have hr : 0 ≤ r := hρ₀.le.trans hρ₀r
  -- A slope `τ ≤ ρ₀'` of the λ-lemma small enough that `S' * τ < 1`.
  set τ : ℝ≥0 := min ρ₀'.toNNReal (S' + 1)⁻¹
  have hτ : 0 < τ := lt_min (Real.toNNReal_pos.2 hρ₀') (by positivity)
  have hτρ : (τ : ℝ) ≤ ρ₀' := (NNReal.coe_le_coe.2 (min_le_left _ _)).trans_eq
    (Real.coe_toNNReal _ hρ₀'.le)
  have hS'τ : S' * τ < 1 :=
    calc S' * τ ≤ S' * (S' + 1)⁻¹ := by gcongr; exact min_le_right _ _
      _ < (S' + 1) * (S' + 1)⁻¹ := by gcongr; exact lt_add_one _
      _ = 1 := mul_inv_cancel₀ (by positivity)
  obtain ⟨T, hT⟩ := exists_forall_flow_lipschitzOnWith hΦ₀ hadd hcont hΦs hΦ₁ hk hm hmS hS hρ₀
    hρ₀r hτ
  refine ⟨T, fun g₀ hg₀ hg₀r h₀ hh₀ hh₀r t ht ↦ ?_⟩
  obtain ⟨g, horb, hlip, hsup⟩ := hT g₀ hg₀ hg₀r t ht
  -- A point of the exit disc on the graph of `g` is a fixed point of the contraction `h₀ ∘ g`.
  have hgρ : MapsTo g (closedBall 0 r) (closedBall 0 ρ₀') := fun y hy ↦
    mem_closedBall_zero_iff.2 ((hsup y hy).trans hτρ)
  have hmaps : MapsTo (h₀ ∘ g) (closedBall 0 r) (closedBall 0 r) := hh₀r.comp hgρ
  have hcontr : ContractingWith (S' * τ) (hmaps.restrict _ _ _) :=
    ⟨hS'τ, (hh₀.comp hlip hgρ).mapsToRestrict hmaps⟩
  obtain ⟨y, hy, hfix, -⟩ := hcontr.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (mem_closedBall_self hr) (edist_ne_top _ _)
  obtain ⟨w, hw, hseg, heq⟩ := horb y hy
  refine ⟨w, hw, hseg, g y, hgρ hy, ?_⟩
  rw [heq, Prod.mk.injEq]
  exact ⟨rfl, (comp_apply ▸ hfix.eq).symm⟩

/-- **The orbit segments through the box tend to the broken pair.** Let `Φ` be a semiflow on the
box `‖x‖, ‖y‖ ≤ r` whose time-one map keeps both axes and satisfies the box estimates
(`SymplecticGeometry.BoxEstimates`) with `k < 1 < m` and `m + ε ≤ ‖B⁻¹‖⁻¹`. Then for every
`δ > 0`, for all large enough `t`, for every entrance disc, the graph `{(g₀ w, w)}` of an
`S`-Lipschitz map `g₀` over the ball of radius `ρ₀ ≤ r` of `Eᵤ` with values in the ball of
radius `r`, and every exit disc, the graph
`{(z, h₀ z)}` of an `S'`-Lipschitz map `h₀` over the ball of radius `ρ₀'` of `Eₛ`, each point
`(g₀ w, w)` of the entrance disc whose orbit segment over `[0, t]` lies in the box and ends at a
point `(z, h₀ z)` of the exit disc lies within `δ` of `(g₀ 0, 0)`, and that end point lies within
`δ` of `(0, h₀ 0)`. These are the two ends of the broken trajectory through the box. -/
theorem eventually_dist_le_of_flow_mem_graph [NormedSpace ℝ Eᵤ] [CompleteSpace Eᵤ]
    (hΦ₀ : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 x = x)
    (hadd : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x))
    {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B) (hk : k < 1)
    (hm : 1 < m) (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (S S' : ℝ≥0) {ρ₀ : ℝ}
    (hρ₀r : ρ₀ ≤ r) (ρ₀' : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ t in atTop, ∀ g₀ : Eᵤ → Eₛ, LipschitzOnWith S g₀ (closedBall 0 ρ₀) →
      MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r) →
        ∀ h₀ : Eₛ → Eᵤ, LipschitzOnWith S' h₀ (closedBall 0 ρ₀') →
        ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ∀ z ∈ closedBall (0 : Eₛ) ρ₀',
          (∀ u ∈ Icc 0 t, Φ u (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
            Φ t (g₀ w, w) = (z, h₀ z) →
              dist (g₀ w, w) (g₀ 0, 0) ≤ δ ∧ dist (z, h₀ z) (0, h₀ 0) ≤ δ := by
  -- Both distances are at most `(S + S' + 1)` times `‖w‖` or `‖z‖`.
  set C : ℝ := S + S' + 1
  have hC : 0 < C := by positivity
  filter_upwards [eventually_norm_snd_le_and_norm_fst_flow_le hΦ₀ hadd hΦ₁ hk hm hmε
    (div_pos hδ hC)] with t ht g₀ hg₀ hg₀r h₀ hh₀ w hw z hz hseg heq
  obtain ⟨hw', hz'⟩ := ht _ ⟨hg₀r hw, closedBall_subset_closedBall hρ₀r hw⟩ hseg
  rw [heq] at hz'
  simp only at hw' hz'
  have hw0 : (0 : Eᵤ) ∈ closedBall 0 ρ₀ := mem_closedBall_self (nonneg_of_mem_closedBall hw)
  have hz0 : (0 : Eₛ) ∈ closedBall 0 ρ₀' := mem_closedBall_self (nonneg_of_mem_closedBall hz)
  have key : ∀ (L : ℝ≥0) (a : ℝ), 0 ≤ a → (L : ℝ) ≤ S + S' → a ≤ δ / C →
      max (L * a) a ≤ δ := fun L a ha hL haδ ↦ by
    rw [le_div_iff₀ hC] at haδ
    refine max_le ?_ ?_ <;> nlinarith [L.coe_nonneg, S.coe_nonneg, S'.coe_nonneg]
  constructor
  · rw [Prod.dist_eq, dist_zero_right]
    refine (max_le_max_right _ ((hg₀.dist_le_mul _ hw _ hw0).trans_eq ?_)).trans
      (key S _ (norm_nonneg _) (by simp) hw')
    rw [dist_zero_right]
  · have hh : dist (h₀ z) (h₀ 0) ≤ S' * ‖z‖ := by
      simpa using hh₀.dist_le_mul _ hz _ hz0
    rw [Prod.dist_eq, dist_zero_right, max_comm]
    exact (max_le_max_right _ hh).trans (key S' _ (norm_nonneg _) (by simp) hz')

end SymplecticGeometry

end
