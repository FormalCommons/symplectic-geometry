/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear
import SymplecticGeometry.Algebra.Order.Ring.Canonical
import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.ExitGraph
import SymplecticGeometry.Topology.MetricSpace.Lipschitz
import SymplecticGeometry.Topology.Homeomorph.GluingParameter
import Mathlib.Algebra.Order.Archimedean.Basic
import SymplecticGeometry.Analysis.SpecialFunctions.Log.ContinuousOn

/-!
# The one-box glued pair and its level transit time are Lipschitz in the transit time

Let `Φ` be a semiflow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ` with the hypotheses of the
continuous-time λ-lemma `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`, whose time-`h`
maps, `0 ≤ h ≤ 1`, move a point `(x, y)` of the box by at most `K * h` in the unstable factor and
by at most `K * h * ‖x‖` in the stable factor. For an entrance disc, the graph of an `S`-Lipschitz
map over the ball of radius `ρ₀` of `Eᵤ`, and an exit disc, the graph of an `S'`-Lipschitz map
over a ball of `Eₛ`, the glued pair of transit time `t` (`SymplecticGeometry.boxGluingPairs`)
consists of an entrance point `x_t` and an exit point `y_t = Φ t x_t`. This file shows that for
every `η > 0` there is `T₀` such that `‖x_t - x_s‖ ≤ η * |t - s|` and `‖y_t - y_s‖ ≤ η * |t - s|`
for all `s, t ≥ T₀`, uniformly over the discs.

It follows that the time between two levels along the glued orbit grows with slope near `1` in
the transit time. Let `ℓ` and `ℓ'` be real maps on `Eₛ × Eᵤ` that are Lipschitz near the two ends
of the broken pair, such as the times at which an orbit crosses a level before the box and a
level after it, so that `t + ℓ' y_t - ℓ x_t` is the time from the first level to the second along
the glued orbit of transit time `t`. Then for every `θ > 0` there is `T₀` such that this time
differs from `t` by a correction that is `θ`-Lipschitz in `t` on `[T₀, ∞)`, uniformly over the
discs whose broken pairs have balls of one radius on which `ℓ` and `ℓ'` are `C`-Lipschitz.
For a compact family of discs whose broken pairs vary continuously, the correction
`ℓ' y_t - ℓ x_t` is moreover continuous on the glued pairs of transit time at least `T₀`, and
bounded there. Together with a homeomorphism `e` that parametrizes the glued pairs by
`τ = e ^ (-t)`, these make the time between the levels a gluing coordinate in place of `t`: the
map `(τ, p) ↦ (e ^ (-(t + ℓ' y_t - ℓ x_t)), p)`, `t = -log τ`, is again a homeomorphism onto a
compact neighbourhood of `{0} × Q` in `[0, ∞) × Q`
(`SymplecticGeometry.exists_homeomorph_mul_exp_neg`).

## Main results

* `SymplecticGeometry.exists_forall_norm_sub_le_mul_abs_sub_of_mem_boxGluingPairs`: the entrance
  and exit points of the one-box glued pairs are `η`-Lipschitz functions of the transit time on
  `[T₀, ∞)`, uniformly over the discs.
* `SymplecticGeometry.exists_forall_abs_sub_sub_le_mul_abs_sub_of_mem_boxGluingPairs`: so, for
  maps `ℓ`, `ℓ'` that are Lipschitz near the two ends of the broken pair, standing for the times
  at which an orbit crosses a level before and a level after the box, the time
  `t + ℓ' y_t - ℓ x_t` between the two levels along the glued orbit differs from `t` by a
  correction that is `θ`-Lipschitz in `t` on `[T₀, ∞)`.
* `SymplecticGeometry.exists_forall_mem_closedBall_of_mem_boxGluingPairs`: the glued pairs of
  long transit time lie near their broken pair.
* `SymplecticGeometry.exists_continuousOn_sub_and_abs_le_of_mem_boxGluingPairs`: for a compact
  family of discs, the correction `ℓ' y_t - ℓ x_t` is continuous and bounded on the glued
  pairs of transit time at least `T₀`.
* `SymplecticGeometry.exists_homeomorph_exp_neg_of_mem_boxGluingPairs`: with a slope near `1`,
  the time between the levels, read as `e ^ (-(t + ℓ' y_t - ℓ x_t))`, is a gluing coordinate.

## Implementation notes

For `|t - s| ≥ 1` both glued pairs lie close to the broken pair
(`SymplecticGeometry.eventually_dist_le_of_flow_mem_graph`). For `t = s + h` with `0 ≤ h ≤ 1`, the
exits at time `s` of the entrance disc lie on the graph of a `δ`-Lipschitz map `g` with sup norm
at most `δ` over the ball of `Eᵤ`: the graph of the λ-lemma, which contains every exit by
`SymplecticGeometry.image_closedBall_eq_boxExits`. The point `Φ s x_t` is such an exit, and
the time-`h` map carries it to `y_t`, so `y_t` lies within `2 * K * δ * h` of that graph, as in
`SymplecticGeometry.norm_sub_le_of_image_closedBall_eq`. Since `y_t` and `y_s` both lie on the exit
disc, whose slope `S'` satisfies `δ * S' ≤ 1 / 2`, their stable coordinates differ by at most
`4 * K * δ * h`. The entrance points lie on the same entrance disc, so they differ by a vector of
the unstable cone `‖Δx‖ ≤ S ‖Δy‖`, whose unstable part is multiplied by at least `m ^ ⌊s⌋₊` on the
way to `Φ s x_t - y_s` (`SymplecticGeometry.norm_fst_flow_sub_le_and_pow_mul_norm_snd_sub_le`),
and that difference is `O(h)`.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
-/

public section

open Filter Metric Set Topology
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- The glued pairs of transit times `s` and `s + h`, `0 ≤ h ≤ 1`, when the exits at time `s` of
the entrance disc lie on the graph of a `δ`-Lipschitz map `g` with sup norm at most `δ`, and
`δ * S' ≤ 1 / 2`: `m ^ ⌊s⌋₊` times the distance of the entrance points is at most
`(1 + S) * (3 * K * h)`, and the exit points differ by at most `(1 + S') * (4 * K * δ * h)`. -/
private theorem norm_sub_le_of_mem_boxGluingPairs_add (hΦ : IsBoxSemiflow Φ r) {S : ℝ≥0}
    (hΦs : FlowConeEstimates Φ r S) {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ}
    (hΦ₁ : BoxEstimates (Φ 1) r k ε B)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀r : ρ₀ ≤ r) {S' : ℝ≥0} {ρ₀' : ℝ} {K : ℝ≥0}
    (hKu : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ∀ h ∈ Icc (0 : ℝ) 1,
      ‖(Φ h p).2 - p.2‖ ≤ K * h)
    (hKs : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ∀ h ∈ Icc (0 : ℝ) 1,
      ‖(Φ h p).1 - p.1‖ ≤ K * h * ‖p.1‖)
    {g₀ : Eᵤ → Eₛ} (hg₀ : LipschitzOnWith S g₀ (closedBall 0 ρ₀))
    (hg₀r : MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r))
    {h₀ : Eₛ → Eᵤ} (hh₀ : LipschitzOnWith S' h₀ (closedBall 0 ρ₀'))
    {s : ℝ} (hs : 0 ≤ s) {δ : ℝ≥0} (hδS' : (δ : ℝ) * S' ≤ 1 / 2) {g : Eᵤ → Eₛ}
    (hlip : LipschitzOnWith δ g (closedBall 0 r)) (hsup : ∀ z ∈ closedBall (0 : Eᵤ) r, ‖g z‖ ≤ δ)
    (hexit : ∀ x ∈ boxExits Φ r ρ₀ s g₀, x.1 = g x.2)
    {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) {x y : (Eₛ × Eᵤ) × (Eₛ × Eᵤ)}
    (hx : x ∈ boxGluingPairs Φ r ρ₀ ρ₀' {s} g₀ h₀)
    (hy : y ∈ boxGluingPairs Φ r ρ₀ ρ₀' {s + h} g₀ h₀) :
    m ^ ⌊s⌋₊ * ‖y.1 - x.1‖ ≤ (1 + S) * (3 * K * h) ∧
      ‖y.2 - x.2‖ ≤ (1 + S') * (4 * K * δ * h) := by
  set box := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  obtain ⟨s₁, hs₁, w, hw, hseg, z, hz, heq, rfl⟩ := mem_boxGluingPairs.1 hx
  obtain ⟨t₁, ht₁, w', hw', hseg', z', hz', heq', rfl⟩ := mem_boxGluingPairs.1 hy
  rw [mem_singleton_iff.1 hs₁] at hseg heq
  rw [mem_singleton_iff.1 ht₁] at hseg' heq'
  have hsh : s ≤ s + h := le_add_of_nonneg_right hh.1
  have hxt : (g₀ w', w') ∈ box := ⟨hg₀r hw', closedBall_subset_closedBall hρ₀r hw'⟩
  have hxs : (g₀ w, w) ∈ box := ⟨hg₀r hw, closedBall_subset_closedBall hρ₀r hw⟩
  -- `q = Φ s x_t` is an exit at time `s`, and the time-`h` map carries it to `y_t`.
  set q := Φ s (g₀ w', w') with hq_def
  have hseg's : ∀ u ∈ Icc 0 s, Φ u (g₀ w', w') ∈ box :=
    fun u hu ↦ hseg' u ⟨hu.1, hu.2.trans hsh⟩
  have hq : q ∈ box := hseg' s ⟨hs, hsh⟩
  have hflow : Φ h q = (z', h₀ z') := by
    rw [hq_def, ← heq', add_comm s h, hΦ.map_add h hh.1 s hs _ hxt hq]
  have hqg : q.1 = g q.2 := hexit q (mem_boxExits.2 ⟨w', hw', hseg's, rfl⟩)
  have hzg : z = g (h₀ z) := by simpa [heq] using hexit _ (mem_boxExits.2 ⟨w, hw, hseg, rfl⟩)
  have hu := hKu q hq h hh
  have hsK := hKs q hq h hh
  rw [hflow] at hu hsK
  dsimp only at hu hsK
  have hqδ : ‖q.1‖ ≤ δ := hqg ▸ hsup _ hq.2
  have hz'r : h₀ z' ∈ closedBall (0 : Eᵤ) r := by
    simpa [heq'] using (hseg' (s + h) ⟨hs.trans hsh, le_rfl⟩).2
  have hzr : h₀ z ∈ closedBall (0 : Eᵤ) r := by simpa [heq] using (hseg s ⟨hs, le_rfl⟩).2
  have hh₀z : ‖h₀ z' - h₀ z‖ ≤ S' * ‖z' - z‖ := lipschitzOnWith_iff_norm_sub_le.1 hh₀ hz' hz
  have h0 := hh.1
  -- The unstable coordinates of `q` and `y_s` differ by `O(h)` plus the slope of the exit disc.
  have hqz : ‖q.2 - h₀ z‖ ≤ K * h + S' * ‖z' - z‖ :=
    calc ‖q.2 - h₀ z‖ ≤ ‖q.2 - h₀ z'‖ + ‖h₀ z' - h₀ z‖ := norm_sub_le_norm_sub_add_norm_sub ..
      _ ≤ K * h + S' * ‖z' - z‖ := by rw [norm_sub_rev] at hu; gcongr
  -- The stable coordinates of the exit points.
  have ha : ‖z' - z‖ ≤ 4 * K * δ * h := by
    have hg : ‖g q.2 - g (h₀ z)‖ ≤ δ * ‖q.2 - h₀ z‖ :=
      lipschitzOnWith_iff_norm_sub_le.1 hlip hq.2 hzr
    have hδa : (δ : ℝ) * (S' * ‖z' - z‖) ≤ ‖z' - z‖ / 2 := by
      have := mul_le_mul_of_nonneg_right hδS' (norm_nonneg (z' - z))
      linarith
    have hqz' : ‖q.1 - z‖ ≤ δ * (K * h + S' * ‖z' - z‖) := by
      have hgq : q.1 - z = g q.2 - g (h₀ z) := by rw [← hzg, ← hqg]
      rw [hgq]
      exact hg.trans (by gcongr)
    have hz'q : ‖z' - q.1‖ ≤ K * h * δ := hsK.trans (by gcongr)
    have : ‖z' - z‖ ≤ K * h * δ + δ * (K * h + S' * ‖z' - z‖) :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hz'q hqz')
    nlinarith
  refine ⟨?_, ?_⟩
  · -- The entrance points: the unstable part of their difference grows by `m ^ ⌊s⌋₊`.
    have hcone : ‖(g₀ w', w').1 - (g₀ w, w).1‖ ≤ S * ‖(g₀ w', w').2 - (g₀ w, w).2‖ :=
      lipschitzOnWith_iff_norm_sub_le.1 hg₀ hw' hw
    have hnb : (⌊s⌋₊ : ℝ) + (s - ⌊s⌋₊) = s := by ring
    have hb : 0 ≤ s - ⌊s⌋₊ := sub_nonneg.2 (Nat.floor_le hs)
    have hgrow := (norm_fst_flow_sub_le_and_pow_mul_norm_snd_sub_le hΦ hΦs hΦ₁ hmS hS hxt hxs
      hcone hb (n := ⌊s⌋₊) (by rwa [hnb]) (by rwa [hnb])).2
    rw [hnb, heq] at hgrow
    dsimp only at hgrow hcone
    have hgw : ‖g₀ w' - g₀ w‖ ≤ S * ‖w' - w‖ := hcone
    have hS'a : (S' : ℝ) * ‖z' - z‖ ≤ 2 * K * h := by
      calc (S' : ℝ) * ‖z' - z‖ ≤ S' * (4 * K * δ * h) := by gcongr
        _ = 4 * K * h * (δ * S') := by ring
        _ ≤ 4 * K * h * (1 / 2) := by gcongr
        _ = 2 * K * h := by ring
    calc (m : ℝ) ^ ⌊s⌋₊ * ‖(g₀ w', w') - (g₀ w, w)‖
        ≤ m ^ ⌊s⌋₊ * ((1 + S) * ‖w' - w‖) := by
          gcongr
          rw [Prod.norm_def]
          exact max_le (by simpa using hgw.trans (by nlinarith [norm_nonneg (w' - w)]))
            (by simpa using le_mul_of_one_le_left (norm_nonneg _) (by simp))
      _ = (1 + S) * (m ^ ⌊s⌋₊ * ‖w' - w‖) := by ring
      _ ≤ (1 + S) * (3 * K * h) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · -- The exit points.
    have hS'4 : (S' : ℝ) * ‖z' - z‖ ≤ (1 + S') * (4 * K * δ * h) :=
      calc (S' : ℝ) * ‖z' - z‖ ≤ S' * (4 * K * δ * h) := by gcongr
        _ ≤ (1 + S') * (4 * K * δ * h) := by gcongr; simp
    rw [Prod.norm_def]
    exact max_le (by simpa using ha.trans (le_mul_of_one_le_left (by positivity) (by simp)))
      (by simpa using hh₀z.trans hS'4)

/-- **The one-box glued pairs of long transit time lie near the broken pair.** Under the hypotheses
of `SymplecticGeometry.eventually_dist_le_of_flow_mem_graph`, for every `δ > 0` there is `T₀` such
that for every entrance disc `g₀` and exit disc `h₀` as there, every glued pair of transit time at
least `T₀` (`SymplecticGeometry.boxGluingPairs`) has its entrance point within `δ` of `(g₀ 0, 0)`
and its exit point within `δ` of `(0, h₀ 0)`. -/
theorem exists_forall_mem_closedBall_of_mem_boxGluingPairs [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r) {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B)
    (hk : k < 1) (hm : 1 < m) (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (S S' : ℝ≥0)
    {ρ₀ : ℝ} (hρ₀r : ρ₀ ≤ r) (ρ₀' : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T₀ : ℝ, ∀ g₀ : Eᵤ → Eₛ, LipschitzOnWith S g₀ (closedBall 0 ρ₀) →
      MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r) → ∀ h₀ : Eₛ → Eᵤ,
        LipschitzOnWith S' h₀ (closedBall 0 ρ₀') →
        ∀ x ∈ boxGluingPairs Φ r ρ₀ ρ₀' (Ici T₀) g₀ h₀,
          x.1 ∈ closedBall (g₀ 0, 0) δ ∧ x.2 ∈ closedBall (0, h₀ 0) δ := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 (eventually_dist_le_of_flow_mem_graph hΦ hΦ₁ hk hm hmε
    S S' hρ₀r ρ₀' hδ)
  refine ⟨T₀, fun g₀ hg₀ hg₀r h₀ hh₀ x hx ↦ ?_⟩
  obtain ⟨u, hu, w, hw, hseg, z, hz, heq, rfl⟩ := mem_boxGluingPairs.1 hx
  exact hT₀ u hu g₀ hg₀ hg₀r h₀ hh₀ w hw z hz hseg heq

/-- **The one-box glued pair is Lipschitz in the transit time.** Let `Φ` satisfy the hypotheses
of the continuous-time λ-lemma `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`, and
suppose that for `0 ≤ h ≤ 1` the time-`h` map moves a point `(x, y)` of the box by at most `K * h`
in the unstable factor and by at most `K * h * ‖x‖` in the stable factor. Then for every `η > 0`
there is `T₀` such that for every entrance disc, the graph `{(g₀ w, w)}` of an `S`-Lipschitz map
`g₀` over the ball of radius `ρ₀` of `Eᵤ` with values in the ball of radius `r`, every exit disc,
the graph `{(z, h₀ z)}` of an `S'`-Lipschitz map `h₀` over the ball of radius `ρ₀'` of `Eₛ`, and
all transit times `s, t ≥ T₀`, a glued pair `x` of transit time `s` and a glued pair `y` of
transit time `t` (`SymplecticGeometry.boxGluingPairs`) have entrance points and exit points within
`η * |t - s|` of each other.

No condition `S * S' < 1` is needed here: it makes the glued pair of each transit time unique
(`SymplecticGeometry.eq_of_flow_eq_of_flow_eq`), and then this says that its entrance and exit
points are `η`-Lipschitz functions of the transit time on `[T₀, ∞)`. -/
theorem exists_forall_norm_sub_le_mul_abs_sub_of_mem_boxGluingPairs [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    (hcont : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ContinuousOn (fun t ↦ Φ t x) (Icc 0 1))
    {S : ℝ≥0} (hΦs : FlowBoxEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) (S' : ℝ≥0) (ρ₀' : ℝ) {K : ℝ≥0}
    (hKu : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ∀ h ∈ Icc (0 : ℝ) 1,
      ‖(Φ h p).2 - p.2‖ ≤ K * h)
    (hKs : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ∀ h ∈ Icc (0 : ℝ) 1,
      ‖(Φ h p).1 - p.1‖ ≤ K * h * ‖p.1‖)
    {η : ℝ} (hη : 0 < η) :
    ∃ T₀ : ℝ, ∀ g₀ : Eᵤ → Eₛ, LipschitzOnWith S g₀ (closedBall 0 ρ₀) →
      MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r) → ∀ h₀ : Eₛ → Eᵤ,
        LipschitzOnWith S' h₀ (closedBall 0 ρ₀') → ∀ s ≥ T₀, ∀ t ≥ T₀,
          ∀ x ∈ boxGluingPairs Φ r ρ₀ ρ₀' {s} g₀ h₀, ∀ y ∈ boxGluingPairs Φ r ρ₀ ρ₀' {t} g₀ h₀,
            ‖y.1 - x.1‖ ≤ η * |t - s| ∧ ‖y.2 - x.2‖ ≤ η * |t - s| := by
  have hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ := add_le_of_add_mul_one_add_le hmS
  -- The flatness `δ` of the graphs of exits: `δ * S' ≤ 1 / 2` and `(1 + S') * 4 * K * δ ≤ η`.
  set δr : ℝ := min (1 / (2 * (1 + S'))) (η / ((1 + S') * (4 * K + 1)))
  have hδr : 0 < δr := lt_min (by positivity) (by positivity)
  set δ : ℝ≥0 := ⟨δr, hδr.le⟩
  have hδδr : (δ : ℝ) = δr := NNReal.coe_mk _ _
  have hδ : 0 < δ := by rw [← NNReal.coe_pos, hδδr]; exact hδr
  have hδS' : (δ : ℝ) * S' ≤ 1 / 2 := by
    have h1 : δr * (2 * (1 + S')) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    rw [hδδr]
    nlinarith [hδr.le]
  have hδη : (1 + S' : ℝ) * (4 * K * δ) ≤ η := by
    have h1 : δr * ((1 + S') * (4 * K + 1)) ≤ η :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    rw [hδδr]
    nlinarith [hδr.le, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + S') hδr.le]
  -- The thresholds: the λ-lemma at `δ`, the growth `m ^ N`, and the limit at the broken pair.
  obtain ⟨T₁, hT₁⟩ := exists_forall_flow_lipschitzOnWith hΦ hcont ⟨hk, hm, hmS, hS, hΦs, hΦ₁⟩
    hρ₀ hρ₀r hδ
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((1 + S) * (3 * K) / η) (by exact_mod_cast hm :
    (1 : ℝ) < m)
  obtain ⟨T₂, hT₂⟩ := exists_forall_mem_closedBall_of_mem_boxGluingPairs hΦ hΦ₁.toBoxEstimates
    hk hm hmε S S' hρ₀r ρ₀' (half_pos hη)
  refine ⟨max (max T₁ T₂) N, fun g₀ hg₀ hg₀r h₀ hh₀ s hs t ht x hx y hy ↦ ?_⟩
  have hsT : T₁ ≤ s ∧ T₂ ≤ s ∧ (N : ℝ) ≤ s := by simp_all
  have htT : T₁ ≤ t ∧ T₂ ≤ t ∧ (N : ℝ) ≤ t := by simp_all
  clear hs ht
  wlog hst : s ≤ t generalizing s t x y
  · have := this t s y hy x hx htT hsT (le_of_not_ge hst)
    rwa [norm_sub_rev y.1, norm_sub_rev y.2, abs_sub_comm]
  have hs0 : 0 ≤ s := N.cast_nonneg.trans hsT.2.2
  rw [abs_of_nonneg (sub_nonneg.2 hst)]
  rcases le_or_gt (t - s) 1 with hts | hts
  · -- Short steps: the graph of exits at time `s`.
    obtain ⟨g, horb, hlip, hsup⟩ := hT₁ g₀ hg₀ hg₀r s hsT.1
    have hgraph := image_closedBall_eq_boxExits hΦ hΦs.flowConeEstimates hρ₀r hg₀ hg₀r hs0 horb
    have hexit : ∀ x ∈ boxExits Φ r ρ₀ s g₀, x.1 = g x.2 := by
      rw [← hgraph, forall_mem_image]
      exact fun _ _ ↦ rfl
    have hy' : y ∈ boxGluingPairs Φ r ρ₀ ρ₀' {s + (t - s)} g₀ h₀ := by
      rwa [add_sub_cancel]
    obtain ⟨hent, hex⟩ := norm_sub_le_of_mem_boxGluingPairs_add hΦ hΦs.flowConeEstimates
      hΦ₁.toBoxEstimates hmS hS hρ₀r hKu hKs hg₀ hg₀r hh₀ hs0 hδS' hlip hsup hexit
      ⟨sub_nonneg.2 hst, hts⟩ hx hy'
    have h0 : 0 ≤ t - s := sub_nonneg.2 hst
    refine ⟨?_, hex.trans ?_⟩
    · -- `(1 + S) * 3 * K ≤ η * m ^ N ≤ η * m ^ ⌊s⌋₊`.
      have hmN : (m : ℝ) ^ N ≤ m ^ ⌊s⌋₊ :=
        pow_le_pow_right₀ (by exact_mod_cast hm.le) (Nat.le_floor hsT.2.2)
      have hC : (1 + S) * (3 * K) ≤ η * m ^ ⌊s⌋₊ := by
        rw [div_lt_iff₀ hη] at hN
        nlinarith
      have hpos : (0 : ℝ) < m ^ ⌊s⌋₊ := by positivity
      refine le_of_mul_le_mul_left ?_ hpos
      calc (m : ℝ) ^ ⌊s⌋₊ * ‖y.1 - x.1‖ ≤ (1 + S) * (3 * K * (t - s)) := hent
        _ = (1 + S) * (3 * K) * (t - s) := by ring
        _ ≤ η * m ^ ⌊s⌋₊ * (t - s) := by gcongr
        _ = m ^ ⌊s⌋₊ * (η * (t - s)) := by ring
    · calc (1 + S' : ℝ) * (4 * K * δ * (t - s)) = (1 + S') * (4 * K * δ) * (t - s) := by ring
        _ ≤ η * (t - s) := by gcongr
  · -- Long steps: both glued pairs lie within `η / 2` of the broken pair.
    obtain ⟨hxs, hys⟩ := hT₂ g₀ hg₀ hg₀r h₀ hh₀ x
      (boxGluingPairs_mono (singleton_subset_iff.2 hsT.2.1) _ _ hx)
    obtain ⟨hxt, hyt⟩ := hT₂ g₀ hg₀ hg₀r h₀ hh₀ y
      (boxGluingPairs_mono (singleton_subset_iff.2 htT.2.1) _ _ hy)
    rw [mem_closedBall] at hxs hys hxt hyt
    have hη' : η ≤ η * (t - s) := le_mul_of_one_le_right hη.le hts.le
    simp only [← dist_eq_norm]
    exact ⟨(dist_triangle_right _ _ _).trans (by linarith),
      (dist_triangle_right _ _ _).trans (by linarith)⟩

/-- **The level transit time of the one-box glued pairs grows with slope near `1`.** Let `Φ`
satisfy the hypotheses of
`SymplecticGeometry.exists_forall_norm_sub_le_mul_abs_sub_of_mem_boxGluingPairs`, and let `ℓ` and
`ℓ'` be real functions on `Eₛ × Eᵤ`, which stand for the times at which the orbit of a point
crosses a level before and a level after the box. Then for every `θ > 0` there is
`T₀` such that for every entrance disc `g₀` and exit disc `h₀` as there, around whose broken pair
`((g₀ 0, 0), (0, h₀ 0))` the maps `ℓ` and `ℓ'` are `C`-Lipschitz on the closed balls of radius
`ρ`, and for all transit times `s, t ≥ T₀`, a glued pair `x` of transit time `s` and a glued pair
`y` of transit time `t` satisfy
`|(t + ℓ' y.2 - ℓ y.1) - (s + ℓ' x.2 - ℓ x.1) - (t - s)| ≤ θ * |t - s|`.

So the time `t + ℓ' y.2 - ℓ y.1` from the first level to the second along the glued orbit of
transit time `t` through the box differs from `t` by a correction that is `θ`-Lipschitz in `t`
on `[T₀, ∞)`. -/
theorem exists_forall_abs_sub_sub_le_mul_abs_sub_of_mem_boxGluingPairs [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r)
    (hcont : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      ContinuousOn (fun t ↦ Φ t x) (Icc 0 1))
    {S : ℝ≥0} (hΦs : FlowBoxEstimates Φ r S)
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) (S' : ℝ≥0) (ρ₀' : ℝ) {K : ℝ≥0}
    (hKu : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ∀ h ∈ Icc (0 : ℝ) 1,
      ‖(Φ h p).2 - p.2‖ ≤ K * h)
    (hKs : ∀ p ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, ∀ h ∈ Icc (0 : ℝ) 1,
      ‖(Φ h p).1 - p.1‖ ≤ K * h * ‖p.1‖)
    (ℓ ℓ' : Eₛ × Eᵤ → ℝ) (C : ℝ≥0) {ρ : ℝ} (hρ : 0 < ρ) {θ : ℝ} (hθ : 0 < θ) :
    ∃ T₀ : ℝ, ∀ g₀ : Eᵤ → Eₛ, LipschitzOnWith S g₀ (closedBall 0 ρ₀) →
      MapsTo g₀ (closedBall 0 ρ₀) (closedBall 0 r) → ∀ h₀ : Eₛ → Eᵤ,
        LipschitzOnWith S' h₀ (closedBall 0 ρ₀') →
        LipschitzOnWith C ℓ (closedBall (g₀ 0, 0) ρ) →
        LipschitzOnWith C ℓ' (closedBall (0, h₀ 0) ρ) → ∀ s ≥ T₀, ∀ t ≥ T₀,
          ∀ x ∈ boxGluingPairs Φ r ρ₀ ρ₀' {s} g₀ h₀, ∀ y ∈ boxGluingPairs Φ r ρ₀ ρ₀' {t} g₀ h₀,
            |(t + ℓ' y.2 - ℓ y.1) - (s + ℓ' x.2 - ℓ x.1) - (t - s)| ≤ θ * |t - s| := by
  have hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ := add_le_of_add_mul_one_add_le hmS
  -- The glued pairs move by at most `η * |t - s|`, with `2 * C * η ≤ θ`, and stay within `ρ` of
  -- the broken pair.
  set η : ℝ := θ / (2 * C + 1) with hη_def
  have hη : 0 < η := by positivity
  have hCη : 2 * C * η ≤ θ := by
    rw [hη_def, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨T₁, hT₁⟩ := exists_forall_norm_sub_le_mul_abs_sub_of_mem_boxGluingPairs hΦ hcont hΦs
    hΦ₁ hk hm hmS hS hρ₀ hρ₀r S' ρ₀' hKu hKs hη
  obtain ⟨T₂, hT₂⟩ := exists_forall_mem_closedBall_of_mem_boxGluingPairs hΦ hΦ₁.toBoxEstimates
    hk hm hmε S S' hρ₀r ρ₀' hρ
  refine ⟨max T₁ T₂, fun g₀ hg₀ hg₀r h₀ hh₀ hℓ hℓ' s hs t ht x hx y hy ↦ ?_⟩
  have hnear : ∀ u ≥ T₂, ∀ z ∈ boxGluingPairs Φ r ρ₀ ρ₀' {u} g₀ h₀,
      z.1 ∈ closedBall (g₀ 0, 0) ρ ∧ z.2 ∈ closedBall (0, h₀ 0) ρ := fun u hu z hz ↦
    hT₂ g₀ hg₀ hg₀r h₀ hh₀ z (boxGluingPairs_mono (singleton_subset_iff.2 hu) _ _ hz)
  obtain ⟨hx₁, hx₂⟩ := hnear s (le_of_max_le_right hs) x hx
  obtain ⟨hy₁, hy₂⟩ := hnear t (le_of_max_le_right ht) y hy
  obtain ⟨h₁, h₂⟩ := hT₁ g₀ hg₀ hg₀r h₀ hh₀ s (le_of_max_le_left hs) t (le_of_max_le_left ht) x
    hx y hy
  have e₁ : |ℓ y.1 - ℓ x.1| ≤ C * (η * |t - s|) := by
    rw [← Real.dist_eq]
    exact (hℓ.dist_le_mul _ hy₁ _ hx₁).trans (by rw [dist_eq_norm]; gcongr)
  have e₂ : |ℓ' y.2 - ℓ' x.2| ≤ C * (η * |t - s|) := by
    rw [← Real.dist_eq]
    exact (hℓ'.dist_le_mul _ hy₂ _ hx₂).trans (by rw [dist_eq_norm]; gcongr)
  calc |(t + ℓ' y.2 - ℓ y.1) - (s + ℓ' x.2 - ℓ x.1) - (t - s)|
      = |(ℓ' y.2 - ℓ' x.2) - (ℓ y.1 - ℓ x.1)| := by ring_nf
    _ ≤ |ℓ' y.2 - ℓ' x.2| + |ℓ y.1 - ℓ x.1| := abs_sub _ _
    _ ≤ 2 * C * η * |t - s| := by linarith
    _ ≤ θ * |t - s| := by gcongr

/-- **The crossing-time correction along the one-box glued pairs is continuous and bounded.**
Under the hypotheses of `SymplecticGeometry.eventually_dist_le_of_flow_mem_graph`, let `Q` be a
compact set of a topological space, and for `p ∈ Q` let `g p` be an `S`-Lipschitz map on the ball
of radius `ρ₀` of `Eᵤ` with values in the ball of radius `r` and `h p` an `S'`-Lipschitz map on
the ball of radius `ρ₀'` of `Eₛ`, such that the ends `g p 0` and `h p 0` of the broken pairs are
continuous in `p` on `Q`. Let `ℓ` and `ℓ'` be real functions on `Eₛ × Eᵤ` that are `C`-Lipschitz on
the closed balls of radius `ρ > 0` around `(g p 0, 0)` and `(0, h p 0)` respectively, for every
`p ∈ Q`. Then there are `T₀` and `R` such that `x ↦ ℓ' x.2 - ℓ x.1` is continuous on the glued
pairs of transit time at least `T₀` of all `p ∈ Q`, and bounded there by `R` in absolute value.

With `ℓ` and `ℓ'` the times at which an orbit crosses a level before and a level after the box,
`ℓ' x.2 - ℓ x.1` is the difference between the time from the first level to the second along the
glued orbit and its transit time through the box. -/
theorem exists_continuousOn_sub_and_abs_le_of_mem_boxGluingPairs [CompleteSpace Eᵤ]
    (hΦ : IsBoxSemiflow Φ r) {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B)
    (hk : k < 1) (hm : 1 < m) (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) {S S' : ℝ≥0}
    {ρ₀ : ℝ} (hρ₀r : ρ₀ ≤ r) {ρ₀' : ℝ} {X : Type*} [TopologicalSpace X] {Q : Set X}
    (hQ : IsCompact Q) {g : X → Eᵤ → Eₛ} {h : X → Eₛ → Eᵤ}
    (hg : ∀ p ∈ Q, LipschitzOnWith S (g p) (closedBall 0 ρ₀))
    (hgr : ∀ p ∈ Q, MapsTo (g p) (closedBall 0 ρ₀) (closedBall 0 r))
    (hh : ∀ p ∈ Q, LipschitzOnWith S' (h p) (closedBall 0 ρ₀'))
    (hgc : ContinuousOn (fun p ↦ g p 0) Q) (hhc : ContinuousOn (fun p ↦ h p 0) Q)
    {ℓ ℓ' : Eₛ × Eᵤ → ℝ} {C : ℝ≥0} {ρ : ℝ} (hρ : 0 < ρ)
    (hℓ : ∀ p ∈ Q, LipschitzOnWith C ℓ (closedBall (g p 0, 0) ρ))
    (hℓ' : ∀ p ∈ Q, LipschitzOnWith C ℓ' (closedBall (0, h p 0) ρ)) :
    ∃ T₀ R : ℝ,
      ContinuousOn (fun x : (Eₛ × Eᵤ) × (Eₛ × Eᵤ) ↦ ℓ' x.2 - ℓ x.1)
        (⋃ p ∈ Q, boxGluingPairs Φ r ρ₀ ρ₀' (Ici T₀) (g p) (h p)) ∧
      ∀ x ∈ ⋃ p ∈ Q, boxGluingPairs Φ r ρ₀ ρ₀' (Ici T₀) (g p) (h p), |ℓ' x.2 - ℓ x.1| ≤ R := by
  -- A map that is Lipschitz on the closed ball of radius `ρ` around `y` is continuous at every
  -- point within `ρ / 2` of `y`.
  have hcontAt : ∀ {f : Eₛ × Eᵤ → ℝ} {y x : Eₛ × Eᵤ}, LipschitzOnWith C f (closedBall y ρ) →
      x ∈ closedBall y (ρ / 2) → ContinuousAt f x := fun hf hx ↦
    hf.continuousOn.continuousAt (mem_of_superset (isOpen_ball.mem_nhds
      (closedBall_subset_ball (half_lt_self hρ) hx)) ball_subset_closedBall)
  -- The values of `ℓ` and `ℓ'` near the ends of the broken pairs are bounded, by compactness.
  have hKin : IsCompact ((fun p ↦ ((g p 0, 0) : Eₛ × Eᵤ)) '' Q) :=
    hQ.image_of_continuousOn (hgc.prodMk continuousOn_const)
  have hKout : IsCompact ((fun p ↦ ((0, h p 0) : Eₛ × Eᵤ)) '' Q) :=
    hQ.image_of_continuousOn (continuousOn_const.prodMk hhc)
  obtain ⟨R₁, hR₁⟩ := hKin.exists_bound_of_forall_lipschitzOnWith_closedBall hρ (f := ℓ) <| by
    rintro _ ⟨p, hp, rfl⟩
    exact hℓ p hp
  obtain ⟨R₂, hR₂⟩ := hKout.exists_bound_of_forall_lipschitzOnWith_closedBall hρ (f := ℓ') <| by
    rintro _ ⟨p, hp, rfl⟩
    exact hℓ' p hp
  -- The glued pairs of long transit time lie within `ρ / 2` of their broken pair.
  obtain ⟨T₀, hT₀⟩ := exists_forall_mem_closedBall_of_mem_boxGluingPairs hΦ hΦ₁ hk hm hmε S S'
    hρ₀r ρ₀' (half_pos hρ)
  refine ⟨T₀, R₁ + R₂, fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
  obtain ⟨p, hp, hx⟩ := mem_iUnion₂.1 hx <;>
  obtain ⟨hx₁, hx₂⟩ := hT₀ (g p) (hg p hp) (hgr p hp) (h p) (hh p hp) x hx
  · exact (((hcontAt (hℓ' p hp) hx₂).comp continuousAt_snd).sub
      ((hcontAt (hℓ p hp) hx₁).comp continuousAt_fst)).continuousWithinAt
  · have b₁ := hR₁ _ ⟨p, hp, rfl⟩ x.1 (closedBall_subset_closedBall (half_le_self hρ.le) hx₁)
    have b₂ := hR₂ _ ⟨p, hp, rfl⟩ x.2 (closedBall_subset_closedBall (half_le_self hρ.le) hx₂)
    exact (abs_sub _ _).trans (by linarith)

omit [NormedSpace ℝ Eᵤ] in
/-- **The level transit time as gluing coordinate.** Let `Q` be a compact Hausdorff subspace
of `X`, `T` a real number, and `e` a continuous map on `[0, e ^ (-T)] × Q` that sends each
`(τ, p)` with `τ > 0` to a glued pair of `p` of transit time `-log τ`
(`SymplecticGeometry.boxGluingPairs`). Let `ℓ` and `ℓ'` be real maps on `Eₛ × Eᵤ` such that the
correction `κ x = ℓ' x.2 - ℓ x.1` is continuous on the glued pairs of transit time at least
`T₃ ≤ T` of all `p ∈ Q` and bounded below by `-R` there, and such that, for some `θ < 1`, the time
`t + ℓ' y_t - ℓ x_t` along a glued pair `(x_t, y_t)` of transit time `t` satisfies
`|(t + ℓ' y_t - ℓ x_t) - (s + ℓ' y_s - ℓ x_s) - (t - s)| ≤ θ * |t - s|` for all transit times
`s, t ≥ T`. Then the map sending `(τ, p)`, `τ > 0`, to `(e ^ (-(-log τ + κ (e (τ, p)))), p)`, and
`(0, p)` to itself, is a homeomorphism of `[0, e ^ (-T)] × Q` onto the region under the graph of a
positive continuous function on `Q`, which is compact and a neighbourhood of each `(0, p)`,
`p ∈ Q`, within `[0, ∞) × Q`. -/
theorem exists_homeomorph_exp_neg_of_mem_boxGluingPairs {X : Type*} [TopologicalSpace X]
    {Q : Set X} [T2Space Q] (hQ : IsCompact Q) {ρ₀ ρ₀' T T₃ R θ : ℝ} {γ : X → Eᵤ → Eₛ}
    {η : X → Eₛ → Eᵤ} {ℓ ℓ' : Eₛ × Eᵤ → ℝ}
    {e : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)) → (Eₛ × Eᵤ) × (Eₛ × Eᵤ)} (hec : Continuous e)
    (he : ∀ x : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)), 0 < (x : ℝ × X).1 →
      e x ∈ boxGluingPairs Φ r ρ₀ ρ₀' {-Real.log (x : ℝ × X).1} (γ (x : ℝ × X).2)
        (η (x : ℝ × X).2))
    (hT₃ : T₃ ≤ T)
    (hκc : ContinuousOn (fun x : (Eₛ × Eᵤ) × (Eₛ × Eᵤ) ↦ ℓ' x.2 - ℓ x.1)
      (⋃ p ∈ Q, boxGluingPairs Φ r ρ₀ ρ₀' (Ici T₃) (γ p) (η p)))
    (hκR : ∀ x ∈ ⋃ p ∈ Q, boxGluingPairs Φ r ρ₀ ρ₀' (Ici T₃) (γ p) (η p), -R ≤ ℓ' x.2 - ℓ x.1)
    (hθ : θ < 1)
    (hslope : ∀ p ∈ Q, ∀ s ≥ T, ∀ t ≥ T, ∀ x ∈ boxGluingPairs Φ r ρ₀ ρ₀' {s} (γ p) (η p),
      ∀ y ∈ boxGluingPairs Φ r ρ₀ ρ₀' {t} (γ p) (η p),
        |(t + ℓ' y.2 - ℓ y.1) - (s + ℓ' x.2 - ℓ x.1) - (t - s)| ≤ θ * |t - s|) :
    ∃ r' : X → ℝ, ContinuousOn r' Q ∧ (∀ p ∈ Q, 0 < r' p) ∧
      IsCompact {y : ℝ × X | y.2 ∈ Q ∧ y.1 ∈ Icc 0 (r' y.2)} ∧
      (∀ p ∈ Q, {y : ℝ × X | y.2 ∈ Q ∧ y.1 ∈ Icc 0 (r' y.2)} ∈ 𝓝[Ici 0 ×ˢ Q] (0, p)) ∧
      ∃ G : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)) ≃ₜ
          {y : ℝ × X | y.2 ∈ Q ∧ y.1 ∈ Icc 0 (r' y.2)},
        (∀ x : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)), 0 < (x : ℝ × X).1 →
          (G x : ℝ × X) =
            (Real.exp (-(-Real.log (x : ℝ × X).1 + (ℓ' (e x).2 - ℓ (e x).1))), (x : ℝ × X).2)) ∧
        ∀ p (hp : p ∈ Q),
          (G ⟨(0, p), left_mem_Icc.2 (Real.exp_pos _).le, hp⟩ : ℝ × X) = (0, p) := by
  -- The points with `τ > 0` are sent to glued pairs of transit time `-log τ ≥ T`.
  have hlog : ∀ x : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)), 0 < (x : ℝ × X).1 →
      T ≤ -Real.log (x : ℝ × X).1 := fun x hx ↦
    Real.le_neg_log_of_le_exp_neg hx x.property.1.2
  have hU : ∀ x : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)), 0 < (x : ℝ × X).1 →
      e x ∈ ⋃ p ∈ Q, boxGluingPairs Φ r ρ₀ ρ₀' (Ici T₃) (γ p) (η p) := fun x hx ↦
    mem_biUnion x.property.2 (boxGluingPairs_mono
      (singleton_subset_iff.2 (mem_Ici.2 (hT₃.trans (hlog x hx)))) _ _ (he x hx))
  -- In each fibre the time between the levels grows strictly with the transit time.
  have hmono : ∀ x y : (Icc 0 (Real.exp (-T)) ×ˢ Q : Set (ℝ × X)),
      (x : ℝ × X).2 = (y : ℝ × X).2 → 0 < (x : ℝ × X).1 → (x : ℝ × X).1 < (y : ℝ × X).1 →
      -Real.log (y : ℝ × X).1 + (ℓ' (e y).2 - ℓ (e y).1) <
        -Real.log (x : ℝ × X).1 + (ℓ' (e x).2 - ℓ (e x).1) := by
    intro x y hxy hx hxy'
    have hy : 0 < (y : ℝ × X).1 := hx.trans hxy'
    have h := hslope (x : ℝ × X).2 x.property.2 (-Real.log (y : ℝ × X).1) (hlog y hy)
      (-Real.log (x : ℝ × X).1) (hlog x hx) (e y) (hxy ▸ he y hy) (e x) (he x hx)
    have hpos : 0 < -Real.log (x : ℝ × X).1 - -Real.log (y : ℝ × X).1 := by
      linarith [Real.log_lt_log hx hxy']
    rw [abs_of_pos hpos] at h
    nlinarith [(abs_le.1 h).1]
  obtain ⟨r', hr', hr'0, hr'c, hr'n, G, hG⟩ := exists_homeomorph_mul_exp_neg hQ (Real.exp_pos (-T))
    (k := fun x ↦ ℓ' (e x).2 - ℓ (e x).1) (hκc.comp hec.continuousOn fun x hx ↦ hU x hx)
    (fun x hx ↦ hκR _ (hU x hx)) hmono
  refine ⟨r', hr', hr'0, hr'c, hr'n, G, fun x hx ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hG, neg_add, neg_neg, Real.exp_add, Real.exp_log hx]
  · simp [hG]

end SymplecticGeometry

end
