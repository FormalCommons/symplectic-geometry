/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Dynamics.LambdaLemma.Flow
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Gluing through one box for a flow that is not linear

Let `Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ` be a semiflow on the box `‖x‖ ≤ r`, `‖y‖ ≤ r` around a hyperbolic
fixed point, whose time-`s` maps, `0 < s ≤ 1`, satisfy the box estimates of the λ-lemma
(`SymplecticGeometry.BoxEstimates`), as in the continuous-time λ-lemma
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`. An entrance disc is the graph
`{(g₀ w, w)}` of an `S`-Lipschitz map over a part of `Eᵤ`, and an exit disc the graph
`{(z, h₀ z)}` of an `S'`-Lipschitz map over a part of `Eₛ`. This file is about the orbit segments
of `Φ` through the box from an entrance disc to an exit disc: for every long enough transit time
there is one, with a threshold uniform over the discs (existence), there is at most one
(uniqueness), and as the transit time tends to infinity they tend to the broken pair
`(g₀ 0, 0)`, `(0, h₀ 0)`, uniformly over the discs.

## Main results

* `SymplecticGeometry.eq_of_flow_eq_of_flow_eq`: when `S * S' < 1`, for every transit time
  `t ≥ 0`, at most one point of the entrance disc has its orbit segment over `[0, t]` in the box
  and its image under `Φ t` on the exit disc.
* `SymplecticGeometry.exists_forall_flow_mem_box_and_flow_mem_graph`: for every long enough `t`,
  some point of each entrance disc has its orbit segment over `[0, t]` in the box and `Φ t` of it
  on the exit disc.
* `SymplecticGeometry.eventually_dist_le_of_flow_mem_graph`: such points tend to `(g₀ 0, 0)` and
  their images to `(0, h₀ 0)` as `t → ∞`, uniformly over the discs.

## Implementation notes

The uniqueness is a cone argument. Two points of the entrance disc differ by a vector of the
unstable cone `‖Δx‖ ≤ S ‖Δy‖`; each time-`s` map keeps that cone and does not shrink `‖Δy‖`
(`SymplecticGeometry.BoxEstimates.mul_norm_snd_sub_le_and_norm_fst_sub_le`), and writing `t` as a
sum of steps of length at most one carries this to time `t`
(`SymplecticGeometry.norm_fst_flow_sub_le_and_norm_snd_sub_le`). Two points of the exit disc
differ by a vector of the stable cone `‖Δy‖ ≤ S' ‖Δx‖`, which meets the unstable cone only in `0`
when `S * S' < 1`. For the linear flow of a split box, Tau Ceti's
`TauCeti.exists_setOf_mem_splitPassage_source_graph_eq_image` is the corresponding result for the
passage map to the exit face: it describes all such orbits as one family indexed by the gluing
parameter.

For the existence, the λ-lemma gives a `τ`-Lipschitz map `g` over the whole ball of `Eᵤ` whose
graph lies in the time-`t` image of the entrance disc; a point of the exit disc on that graph is
a fixed point of `y ↦ h₀ (g y)`, a contraction once `S' * τ < 1`, so Banach's fixed point theorem
(`ContractingWith.exists_fixedPoint'`) provides it. This keeps the contraction of the proofs of
Tau Ceti's `TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs` and
`TauCeti.exists_setOf_mem_splitPassage_source_graph_eq_image`, with the explicit
passage map `TauCeti.splitPassage_toLp_smul` of the linear box replaced by the λ-lemma.

The limit does not use the λ-lemma, which only describes a part of the time-`t` image of a disc:
it follows from `SymplecticGeometry.eventually_norm_snd_le_of_forall_flow_mem` and
`SymplecticGeometry.eventually_norm_fst_flow_le_of_forall_flow_mem`, which use the estimates of the
time-one map on the two axes of the box at the integer times of the segment.

## References

* [J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*][PalisdeMelo1982], Chapter 2,
  §7.
* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal

namespace SymplecticGeometry

variable {Eₛ Eᵤ : Type*} [NormedAddCommGroup Eₛ] [NormedAddCommGroup Eᵤ] [NormedSpace ℝ Eᵤ]
  {Φ : ℝ → Eₛ × Eᵤ → Eₛ × Eᵤ} {r : ℝ}

/-- **At most one orbit segment through the box from an entrance disc to an exit disc.** Let `Φ`
be a semiflow on the box `‖x‖, ‖y‖ ≤ r` of `Eₛ × Eᵤ` whose time-`s` maps, `0 < s ≤ 1`, satisfy
the box estimates of the λ-lemma with a slope bound `S` (as they do under the hypotheses of
`SymplecticGeometry.exists_forall_flow_lipschitzOnWith`). Let the entrance disc be the graph
`{(g₀ w, w)}` of an `S`-Lipschitz map `g₀` on a set `D ⊆ closedBall 0 r` of `Eᵤ`, with values in
the ball of radius `r`, and the exit disc the graph `{(z, h₀ z)}` of an `S'`-Lipschitz map `h₀`
on a set `D'` of `Eₛ`, with `S * S' < 1`. If for some `t ≥ 0` two points `(g₀ w, w)` and
`(g₀ w', w')` of the entrance disc have their orbit segments over `[0, t]` in the box and their
images under `Φ t` on the exit disc, then `w = w'`.

For the linear flow of a split box, the corresponding result is Tau Ceti's
`TauCeti.exists_setOf_mem_splitPassage_source_graph_eq_image`, about the passage map to the exit
face rather than a fixed transit time: it describes all such orbits as one family indexed by the
gluing parameter. -/
theorem eq_of_flow_eq_of_flow_eq
    (hΦ₀ : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 x = x)
    (hadd : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x))
    {S S' : ℝ≥0}
    (hΦs : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ (k' m' ε' : ℝ≥0) (B' : Eᵤ ≃L[ℝ] Eᵤ), 1 ≤ m' ∧
      m' + ε' * (1 + S) ≤ ‖(B'.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ ∧ k' * S + ε' ≤ m' * S ∧
      BoxEstimates (Φ s) r k' ε' B')
    (hSS' : S * S' < 1) {D : Set Eᵤ} (hDr : D ⊆ closedBall 0 r) {g₀ : Eᵤ → Eₛ}
    (hg₀ : LipschitzOnWith S g₀ D) (hg₀r : MapsTo g₀ D (closedBall 0 r))
    {D' : Set Eₛ} {h₀ : Eₛ → Eᵤ} (hh₀ : LipschitzOnWith S' h₀ D') {t : ℝ} (ht : 0 ≤ t)
    {w w' : Eᵤ} (hw : w ∈ D) (hw' : w' ∈ D)
    (hwt : ∀ u ∈ Icc 0 t, Φ u (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    (hwt' : ∀ u ∈ Icc 0 t, Φ u (g₀ w', w') ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)
    {z z' : Eₛ} (hz : z ∈ D') (hz' : z' ∈ D')
    (hwz : Φ t (g₀ w, w) = (z, h₀ z)) (hwz' : Φ t (g₀ w', w') = (z', h₀ z')) :
    w = w' := by
  have hp : (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := ⟨hg₀r hw, hDr hw⟩
  have hq : (g₀ w', w') ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r := ⟨hg₀r hw', hDr hw'⟩
  obtain ⟨hcone, hmono⟩ := norm_fst_flow_sub_le_and_norm_snd_sub_le hΦ₀ hadd hΦs hp hq
    (lipschitzOnWith_iff_norm_sub_le.1 hg₀ hw hw') ht hwt hwt'
  rw [hwz, hwz'] at hcone hmono
  -- The difference of the two exit points lies in both cones, so it is zero.
  have hSS'r : (S : ℝ) * S' < 1 := by exact_mod_cast hSS'
  have hh : ‖h₀ z - h₀ z'‖ ≤ S' * ‖z - z'‖ := lipschitzOnWith_iff_norm_sub_le.1 hh₀ hz hz'
  have h0 : ‖h₀ z - h₀ z'‖ ≤ 0 := by
    have : ‖h₀ z - h₀ z'‖ ≤ (S * S' : ℝ) * ‖h₀ z - h₀ z'‖ := by
      calc ‖h₀ z - h₀ z'‖ ≤ S' * (S * ‖h₀ z - h₀ z'‖) := hh.trans (by gcongr)
        _ = (S * S' : ℝ) * ‖h₀ z - h₀ z'‖ := by ring
    nlinarith [norm_nonneg (h₀ z - h₀ z')]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (hmono.trans h0))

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
theorem exists_forall_flow_mem_box_and_flow_mem_graph [CompleteSpace Eᵤ]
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
theorem eventually_dist_le_of_flow_mem_graph [CompleteSpace Eᵤ]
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
  filter_upwards [eventually_norm_snd_le_of_forall_flow_mem hΦ₀ hadd hΦ₁ hm hmε (div_pos hδ hC),
    eventually_norm_fst_flow_le_of_forall_flow_mem hadd hΦ₁ hk (div_pos hδ hC)]
    with t hst hun g₀ hg₀ hg₀r h₀ hh₀ w hw z hz hseg heq
  have hp : (g₀ w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r :=
    ⟨hg₀r hw, closedBall_subset_closedBall hρ₀r hw⟩
  have hw' := hst _ hp hseg
  have hz' := hun _ hp hseg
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
