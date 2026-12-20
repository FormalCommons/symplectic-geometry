/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.Nonlinear
import SymplecticGeometry.Algebra.Order.Ring.Canonical
import SymplecticGeometry.Analysis.Calculus.Morse.Gluing.ExitGraph
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# The one-box glued pair is Lipschitz in the transit time

Let `Φ` be a semiflow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ` with the hypotheses of the
continuous-time λ-lemma `SymplecticGeometry.exists_forall_flow_lipschitzOnWith`, whose time-`h`
maps, `0 ≤ h ≤ 1`, move a point `(x, y)` of the box by at most `K * h` in the unstable factor and
by at most `K * h * ‖x‖` in the stable factor. For an entrance disc, the graph of an `S`-Lipschitz
map over the ball of radius `ρ₀` of `Eᵤ`, and an exit disc, the graph of an `S'`-Lipschitz map
over a ball of `Eₛ`, the glued pair of transit time `t` (`SymplecticGeometry.boxGluingPairs`)
consists of an entrance point `x_t` and an exit point `y_t = Φ t x_t`. This file shows that for
every `η > 0` there is `T₀` such that `‖x_t - x_s‖ ≤ η * |t - s|` and `‖y_t - y_s‖ ≤ η * |t - s|`
for all `s, t ≥ T₀`, uniformly over the discs.

## Main results

* `SymplecticGeometry.exists_forall_norm_sub_le_mul_abs_sub_of_mem_boxGluingPairs`: the entrance
  and exit points of the one-box glued pairs are `η`-Lipschitz functions of the transit time on
  `[T₀, ∞)`, uniformly over the discs.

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

open Filter Metric Set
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
    (hexit : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀,
      (∀ u ∈ Icc 0 s, Φ u (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
        (Φ s (g₀ w, w)).1 = g (Φ s (g₀ w, w)).2)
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
  have hqg : q.1 = g q.2 := hexit w' hw' hseg's
  have hzg : z = g (h₀ z) := by simpa [heq] using hexit w hw hseg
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
  obtain ⟨T₁, hT₁⟩ := exists_forall_flow_lipschitzOnWith hΦ hcont hΦs hΦ₁ hk hm hmS hS hρ₀ hρ₀r hδ
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((1 + S) * (3 * K) / η) (by exact_mod_cast hm :
    (1 : ℝ) < m)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (eventually_dist_le_of_flow_mem_graph hΦ
    hΦ₁.toBoxEstimates hk hm hmε S S' hρ₀r ρ₀' (half_pos hη))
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
    have hgraph := image_closedBall_eq_boxExits hΦ hΦs.flowConeEstimates hρ₀r hg₀ hg₀r hs0
      fun z hz ↦ mem_boxExits.2 (horb z hz)
    have hexit : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀,
        (∀ u ∈ Icc 0 s, Φ u (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) →
          (Φ s (g₀ w, w)).1 = g (Φ s (g₀ w, w)).2 := fun w hw hseg ↦ by
      have hmem : Φ s (g₀ w, w) ∈ (fun z ↦ (g z, z)) '' closedBall 0 r :=
        hgraph ▸ mem_boxExits.2 ⟨w, hw, hseg, rfl⟩
      obtain ⟨z, -, hz⟩ := hmem
      rw [← hz]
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
    obtain ⟨s₁, hs₁, w, hw, hseg, z, hz, heq, rfl⟩ := mem_boxGluingPairs.1 hx
    obtain ⟨t₁, ht₁, w', hw', hseg', z', hz', heq', rfl⟩ := mem_boxGluingPairs.1 hy
    rw [mem_singleton_iff.1 hs₁] at hseg heq
    rw [mem_singleton_iff.1 ht₁] at hseg' heq'
    obtain ⟨hxs, hys⟩ := hT₂ s hsT.2.1 g₀ hg₀ hg₀r h₀ hh₀ w hw z hz hseg heq
    obtain ⟨hxt, hyt⟩ := hT₂ t htT.2.1 g₀ hg₀ hg₀r h₀ hh₀ w' hw' z' hz' hseg' heq'
    have hη' : η ≤ η * (t - s) := le_mul_of_one_le_right hη.le hts.le
    simp only [← dist_eq_norm]
    exact ⟨(dist_triangle_right _ _ _).trans (by linarith),
      (dist_triangle_right _ _ _).trans (by linarith)⟩

end SymplecticGeometry

end
