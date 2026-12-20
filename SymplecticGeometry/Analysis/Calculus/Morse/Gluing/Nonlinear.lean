/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import SymplecticGeometry.Dynamics.LambdaLemma.Flow
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Ultrafilter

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
`(g₀ 0, 0)`, `(0, h₀ 0)`, uniformly over the discs. For a family of pairs of discs depending
continuously on a parameter, these orbit segments then depend continuously on the transit time and
the parameter, and extend continuously by the broken pairs at infinite transit time.

## Main results

* `SymplecticGeometry.eq_of_flow_eq_of_flow_eq`: when `S * S' < 1`, for every transit time
  `t ≥ 0`, at most one point of the entrance disc has its orbit segment over `[0, t]` in the box
  and its image under `Φ t` on the exit disc.
* `SymplecticGeometry.exists_forall_flow_mem_box_and_flow_mem_graph`: for every long enough `t`,
  some point of each entrance disc has its orbit segment over `[0, t]` in the box and `Φ t` of it
  on the exit disc.
* `SymplecticGeometry.eventually_dist_le_of_flow_mem_graph`: such points tend to `(g₀ 0, 0)` and
  their images to `(0, h₀ 0)` as `t → ∞`, uniformly over the discs.
* `SymplecticGeometry.continuousOn_of_forall_flow_mem_box_and_flow_mem_graph`: for a family of
  pairs of discs continuous in a parameter `p`, any choice of these orbit segments is continuous
  in the transit time and `p`.
* `SymplecticGeometry.tendsto_atTop_of_forall_flow_mem_box_and_flow_mem_graph`: as the transit
  time tends to infinity and `p` to `p₀`, they tend to the broken pair of `p₀`.
* `SymplecticGeometry.exists_continuousOn_flow_mem_box_and_flow_mem_graph`: for a family of pairs
  of discs continuous in a parameter `p`, the entrance and exit points of the orbit segments,
  written in terms of `τ = e ^ (-t)`, form a map continuous on `[0, e ^ (-T)] × A` whose value at
  `τ = 0` is the broken pair.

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

The continuous parametrization follows the plan of the private
`TauCeti.exists_splitGluingPairs_family_parametrization` of Tau Ceti, which proves continuity in the
linear case from an explicit formula. Here the solution is chosen pointwise, and its continuity
for `τ > 0` comes from compactness of the ball of `Eᵤ` and uniqueness: every cluster value of
the solutions near `(τ₀, p₀)` is again a solution for `(τ₀, p₀)`, by continuity of the flow and
of the discs (`IsCompact.tendsto_nhds_of_unique_mapClusterPt`). At `τ = 0`, continuity comes
from the uniform limit `SymplecticGeometry.eventually_dist_le_of_flow_mem_graph`, through the
change of variables `SymplecticGeometry.continuousOn_ite_neg_log` from `[T, ∞)` to
`(0, e ^ (-T)]`.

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

omit [NormedSpace ℝ Eᵤ] in
/-- **The flow along a family of entrance discs is continuous.** If `(t, x) ↦ Φ t x` is continuous
on `[0, ∞) × box`, and `g p`, for `p` in a set `A` of a topological space, are `S`-Lipschitz maps
on the ball of radius `ρ₀ ≤ r` of `Eᵤ` with values in the ball of radius `r`, continuous in `p` on
`A` at each point of that ball, then `(t, p, w) ↦ Φ t (g p w, w)` is continuous on
`[0, ∞) × A × closedBall 0 ρ₀`. -/
theorem continuousOn_flow_graph
    (hΦc : ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
      (Ici 0 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)))
    {S : ℝ≥0} {ρ₀ : ℝ} (hρ₀r : ρ₀ ≤ r) {P : Type*} [TopologicalSpace P] {A : Set P}
    {g : P → Eᵤ → Eₛ} (hg : ∀ p ∈ A, LipschitzOnWith S (g p) (closedBall 0 ρ₀))
    (hgr : ∀ p ∈ A, MapsTo (g p) (closedBall 0 ρ₀) (closedBall 0 r))
    (hgc : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ContinuousOn (fun p ↦ g p w) A) :
    ContinuousOn (fun x : ℝ × P × Eᵤ ↦ Φ x.1 (g x.2.1 x.2.2, x.2.2))
      (Ici 0 ×ˢ (A ×ˢ closedBall 0 ρ₀)) := by
  have hgj : ContinuousOn (fun x : P × Eᵤ ↦ g x.1 x.2) (A ×ˢ closedBall 0 ρ₀) :=
    continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun x : P × Eᵤ ↦ g x.1 x.2) S hg hgc
  exact hΦc.comp (continuousOn_fst.prodMk ((hgj.comp continuousOn_snd
    fun x (hx : x ∈ Ici (0 : ℝ) ×ˢ (A ×ˢ closedBall 0 ρ₀)) ↦ hx.2).prodMk
    (continuous_snd.comp continuous_snd).continuousOn)) fun x hx ↦
      ⟨hx.1, hgr _ hx.2.1 hx.2.2, closedBall_subset_closedBall hρ₀r hx.2.2⟩

omit [NormedSpace ℝ Eᵤ] in
/-- A limit of solutions of the gluing problem through the box, along a filter on which the
transit times, the parameters and the points of the entrance discs converge, is a solution. -/
private theorem flow_mem_box_and_flow_mem_graph_of_tendsto
    (hΦc : ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
      (Ici 0 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)))
    {S S' : ℝ≥0} {ρ₀ ρ₀' : ℝ} (hρ₀r : ρ₀ ≤ r) {P : Type*} [TopologicalSpace P] {A : Set P}
    {g : P → Eᵤ → Eₛ} {h : P → Eₛ → Eᵤ} (hg : ∀ p ∈ A, LipschitzOnWith S (g p) (closedBall 0 ρ₀))
    (hgr : ∀ p ∈ A, MapsTo (g p) (closedBall 0 ρ₀) (closedBall 0 r))
    (hh : ∀ p ∈ A, LipschitzOnWith S' (h p) (closedBall 0 ρ₀'))
    (hgc : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ContinuousOn (fun p ↦ g p w) A)
    (hhc : ∀ z ∈ closedBall (0 : Eₛ) ρ₀', ContinuousOn (fun p ↦ h p z) A)
    {ι : Type*} {U : Filter ι} [U.NeBot] {σ : ι → ℝ} {p : ι → P} {w : ι → Eᵤ} {t₀ : ℝ} {p₀ : P}
    {w₀ : Eᵤ} (ht₀ : 0 ≤ t₀) (hp₀ : p₀ ∈ A) (hw₀ : w₀ ∈ closedBall 0 ρ₀)
    (hσ : Tendsto σ U (𝓝 t₀)) (hp : Tendsto p U (𝓝 p₀)) (hw : Tendsto w U (𝓝 w₀))
    (hsol : ∀ᶠ i in U, 0 ≤ σ i ∧ p i ∈ A ∧ w i ∈ closedBall 0 ρ₀ ∧
      (∀ u ∈ Icc 0 (σ i),
        Φ u (g (p i) (w i), w i) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ (σ i) (g (p i) (w i), w i) = (z, h (p i) z)) :
    (∀ u ∈ Icc 0 t₀, Φ u (g p₀ w₀, w₀) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ t₀ (g p₀ w₀, w₀) = (z, h p₀ z) := by
  -- Along `U`, the flow at times tending to `u ≥ 0` tends to the flow of `(g p₀ w₀, w₀)` at `u`.
  have hlim : ∀ {τ : ι → ℝ} {u : ℝ}, 0 ≤ u → Tendsto τ U (𝓝 u) → (∀ᶠ i in U, 0 ≤ τ i) →
      Tendsto (fun i ↦ Φ (τ i) (g (p i) (w i), w i)) U (𝓝 (Φ u (g p₀ w₀, w₀))) :=
    fun {_ u} hu hτ hτ0 ↦ (continuousOn_flow_graph hΦc hρ₀r hg hgr hgc _
      (⟨hu, hp₀, hw₀⟩ : (u, p₀, w₀) ∈ Ici 0 ×ˢ (A ×ˢ closedBall 0 ρ₀))).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hτ.prodMk_nhds (hp.prodMk_nhds hw),
        (hτ0.and hsol).mono fun i hi ↦ ⟨hi.1, hi.2.2.1, hi.2.2.2.1⟩⟩)
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · have hτ : Tendsto (fun i ↦ min u (σ i)) U (𝓝 u) := by
      simpa [min_eq_left hu.2] using (tendsto_const_nhds (x := u)).min hσ
    exact (isClosed_closedBall.prod isClosed_closedBall).mem_of_tendsto
      (hlim hu.1 hτ (hsol.mono fun i hi ↦ le_min hu.1 hi.1))
      (hsol.mono fun i hi ↦ hi.2.2.2.1 _ ⟨le_min hu.1 hi.1, min_le_right _ _⟩)
  · have h1 := hlim ht₀ hσ (hsol.mono fun i hi ↦ hi.1)
    have hz : ∀ᶠ i in U, (Φ (σ i) (g (p i) (w i), w i)).1 ∈ closedBall (0 : Eₛ) ρ₀' ∧
        (Φ (σ i) (g (p i) (w i), w i)).2 = h (p i) (Φ (σ i) (g (p i) (w i), w i)).1 :=
      hsol.mono fun i ⟨_, _, _, _, z, hz, heq⟩ ↦ by rw [heq]; exact ⟨hz, rfl⟩
    have hy := isClosed_closedBall.mem_of_tendsto h1.fst_nhds (hz.mono fun _ hi ↦ hi.1)
    have hhj : ContinuousOn (fun x : P × Eₛ ↦ h x.1 x.2) (A ×ˢ closedBall 0 ρ₀') :=
      continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun x : P × Eₛ ↦ h x.1 x.2) S' hh hhc
    refine ⟨_, hy, Prod.ext rfl (tendsto_nhds_unique h1.snd_nhds
      (((hhj _ ⟨hp₀, hy⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨hp.prodMk_nhds h1.fst_nhds, (hsol.and hz).mono fun i hi ↦ ⟨hi.1.2.1, hi.2.1⟩⟩)).congr'
          (hz.mono fun i hi ↦ hi.2.symm)))⟩

/-- **The one-box gluing depends continuously on the transit time and the discs.** Under the
hypotheses of the uniqueness of orbit segments through the box
(`SymplecticGeometry.eq_of_flow_eq_of_flow_eq`), with closed balls of `Eᵤ` compact and
`(t, x) ↦ Φ t x` continuous on `[0, ∞) × box`, let `g p` and `h p`, for `p` in a set `A` of a
topological space, be entrance discs over the ball of radius `ρ₀` of `Eᵤ` and exit discs over
the ball of radius `ρ₀'` of `Eₛ`, continuous in `p` on `A` at each point. If `W (t, p)`, for
`(t, p)` in a set `C ⊆ [0, ∞) × A`, is a point of the entrance disc of `p` whose orbit segment over
`[0, t]` lies in the box and whose image by `Φ t` lies on the exit disc of `p`, then `W` is
continuous on `C`. -/
theorem continuousOn_of_forall_flow_mem_box_and_flow_mem_graph [ProperSpace Eᵤ]
    (hΦ₀ : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 x = x)
    (hadd : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x))
    (hΦc : ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
      (Ici 0 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)))
    {S S' : ℝ≥0}
    (hΦs : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ (k' m' ε' : ℝ≥0) (B' : Eᵤ ≃L[ℝ] Eᵤ), 1 ≤ m' ∧
      m' + ε' * (1 + S) ≤ ‖(B'.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ ∧ k' * S + ε' ≤ m' * S ∧
      BoxEstimates (Φ s) r k' ε' B')
    (hSS' : S * S' < 1) {ρ₀ ρ₀' : ℝ} (hρ₀r : ρ₀ ≤ r) {P : Type*} [TopologicalSpace P]
    {A : Set P} {g : P → Eᵤ → Eₛ} {h : P → Eₛ → Eᵤ}
    (hg : ∀ p ∈ A, LipschitzOnWith S (g p) (closedBall 0 ρ₀))
    (hgr : ∀ p ∈ A, MapsTo (g p) (closedBall 0 ρ₀) (closedBall 0 r))
    (hh : ∀ p ∈ A, LipschitzOnWith S' (h p) (closedBall 0 ρ₀'))
    (hgc : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ContinuousOn (fun p ↦ g p w) A)
    (hhc : ∀ z ∈ closedBall (0 : Eₛ) ρ₀', ContinuousOn (fun p ↦ h p z) A)
    {C : Set (ℝ × P)} (hC : C ⊆ Ici 0 ×ˢ A) {W : ℝ × P → Eᵤ}
    (hW : ∀ q ∈ C, W q ∈ closedBall 0 ρ₀ ∧
      (∀ u ∈ Icc 0 q.1,
        Φ u (g q.2 (W q), W q) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ q.1 (g q.2 (W q), W q) = (z, h q.2 z)) :
    ContinuousOn W C := by
  intro q₀ hq₀
  -- Every cluster value of `W` at `q₀` is a solution for `q₀`, hence equal to `W q₀`.
  refine (isCompact_closedBall (0 : Eᵤ) ρ₀).tendsto_nhds_of_unique_mapClusterPt
    (eventually_nhdsWithin_of_forall fun q hq ↦ (hW q hq).1) fun w hw hcl ↦ ?_
  obtain ⟨U, hU, hWU⟩ := mapClusterPt_iff_ultrafilter.1 hcl
  have hUq : Tendsto id (U : Filter (ℝ × P)) (𝓝 q₀) := hU.trans nhdsWithin_le_nhds
  obtain ⟨hseg, z, hz, heq⟩ := flow_mem_box_and_flow_mem_graph_of_tendsto hΦc hρ₀r hg hgr hh
    hgc hhc (hC hq₀).1 (hC hq₀).2 hw hUq.fst_nhds hUq.snd_nhds hWU
    (eventually_of_mem (hU self_mem_nhdsWithin) fun q hq ↦ ⟨(hC hq).1, (hC hq).2, hW q hq⟩)
  obtain ⟨hw₀, hseg₀, z₀, hz₀, heq₀⟩ := hW q₀ hq₀
  exact eq_of_flow_eq_of_flow_eq hΦ₀ hadd hΦs hSS' (closedBall_subset_closedBall hρ₀r)
    (hg _ (hC hq₀).2) (hgr _ (hC hq₀).2) (hh _ (hC hq₀).2) (hC hq₀).1 hw hw₀ hseg hseg₀ hz hz₀
    heq heq₀

/-- **The one-box gluing tends to the broken pair at infinite transit time.** Under the
hypotheses of `SymplecticGeometry.eventually_dist_le_of_flow_mem_graph`, let `g p` and `h p`, for
`p` in a set `A` of a topological space, be entrance discs over the ball of radius `ρ₀` of `Eᵤ`
and exit discs over the ball of radius `ρ₀'` of `Eₛ`, with `p ↦ g p 0` and `p ↦ h p 0`
continuous on `A`. If `W (t, p)`, for `t ≥ T` and `p ∈ A`, is a point of the entrance disc of
`p` whose orbit segment over `[0, t]` lies in the box and whose image by `Φ t` lies on the exit
disc of `p`, then the pair `((g p w, w), Φ t (g p w, w))`, with `w = W (t, p)`, tends to the
broken pair `((g p₀ 0, 0), (0, h p₀ 0))` as `t → ∞` and `p → p₀` in `A`. -/
theorem tendsto_atTop_of_forall_flow_mem_box_and_flow_mem_graph [CompleteSpace Eᵤ]
    (hΦ₀ : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 x = x)
    (hadd : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x))
    {k ε m : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : BoxEstimates (Φ 1) r k ε B) (hk : k < 1)
    (hm : 1 < m) (hmε : m + ε ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) {S S' : ℝ≥0} {ρ₀ ρ₀' : ℝ}
    (hρ₀r : ρ₀ ≤ r) {P : Type*} [TopologicalSpace P] {A : Set P} {g : P → Eᵤ → Eₛ}
    {h : P → Eₛ → Eᵤ} (hg : ∀ p ∈ A, LipschitzOnWith S (g p) (closedBall 0 ρ₀))
    (hgr : ∀ p ∈ A, MapsTo (g p) (closedBall 0 ρ₀) (closedBall 0 r))
    (hh : ∀ p ∈ A, LipschitzOnWith S' (h p) (closedBall 0 ρ₀'))
    (hg0 : ContinuousOn (fun p ↦ g p 0) A) (hh0 : ContinuousOn (fun p ↦ h p 0) A) {T : ℝ}
    {W : ℝ × P → Eᵤ}
    (hW : ∀ q ∈ Ici T ×ˢ A, W q ∈ closedBall 0 ρ₀ ∧
      (∀ u ∈ Icc 0 q.1,
        Φ u (g q.2 (W q), W q) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
      ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ q.1 (g q.2 (W q), W q) = (z, h q.2 z))
    {p₀ : P} (hp₀ : p₀ ∈ A) :
    Tendsto (fun q : ℝ × P ↦ ((g q.2 (W q), W q), Φ q.1 (g q.2 (W q), W q)))
      (atTop ×ˢ 𝓝[A] p₀) (𝓝 ((g p₀ 0, 0), (0, h p₀ 0))) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (eventually_dist_le_of_flow_mem_graph hΦ₀ hadd hΦ₁ hk
    hm hmε S S' hρ₀r ρ₀' (half_pos (half_pos hδ)))
  have hbk : ContinuousWithinAt (fun p ↦ ((g p 0, (0 : Eᵤ)), ((0 : Eₛ), h p 0))) A p₀ :=
    ((hg0.prodMk continuousOn_const).prodMk (continuousOn_const.prodMk hh0)) p₀ hp₀
  filter_upwards [prod_mem_prod (Ici_mem_atTop (max T T₁))
    (inter_mem self_mem_nhdsWithin (Metric.tendsto_nhds.1 hbk _ (half_pos hδ)))]
    with q ⟨hq₁, hq₂, hq₃⟩
  obtain ⟨hw, hseg, z, hz, heq⟩ := hW q ⟨le_of_max_le_left hq₁, hq₂⟩
  obtain ⟨h₁, h₂⟩ := hT₁ q.1 (le_of_max_le_right hq₁) (g q.2) (hg _ hq₂) (hgr _ hq₂) (h q.2)
    (hh _ hq₂) _ hw z hz hseg heq
  refine (dist_triangle _ ((g q.2 0, (0 : Eᵤ)), ((0 : Eₛ), h q.2 0)) _).trans_lt ?_
  have : dist ((g q.2 (W q), W q), Φ q.1 (g q.2 (W q), W q))
      ((g q.2 0, (0 : Eᵤ)), ((0 : Eₛ), h q.2 0)) ≤ δ / 2 / 2 := by
    rw [heq, Prod.dist_eq]
    exact max_le h₁ h₂
  linarith [show dist _ _ < δ / 2 from hq₃]

/-- **Compactifying a half-line of times by `τ = e ^ (-t)`.** Let `G` be continuous on
`[T, ∞) × A`, and for every `p ∈ A` let `G (t, p')` tend to `b p` as `t → ∞` and `p' → p` in `A`,
with `b` continuous on `A`. Then the map equal to `b p` at `(0, p)` and to `G (-log τ, p)` at
`(τ, p)` for `τ ≠ 0` is continuous on `[0, e ^ (-T)] × A`. -/
theorem continuousOn_ite_neg_log {P X : Type*} [TopologicalSpace P] [TopologicalSpace X]
    {A : Set P} {T : ℝ} {G : ℝ × P → X} {b : P → X} (hG : ContinuousOn G (Ici T ×ˢ A))
    (hb : ContinuousOn b A) (hGb : ∀ p ∈ A, Tendsto G (atTop ×ˢ 𝓝[A] p) (𝓝 (b p))) :
    ContinuousOn (fun q : ℝ × P ↦ if q.1 = 0 then b q.2 else G (-Real.log q.1, q.2))
      (Icc 0 (Real.exp (-T)) ×ˢ A) := by
  set F := fun q : ℝ × P ↦ if q.1 = 0 then b q.2 else G (-Real.log q.1, q.2)
  set D := Ioc 0 (Real.exp (-T)) ×ˢ A
  have hFD : ∀ q ∈ D, F q = G (-Real.log q.1, q.2) := fun q hq ↦ by
    simp only [F, hq.1.1.ne', ↓reduceIte]
  have he : MapsTo (fun q : ℝ × P ↦ (-Real.log q.1, q.2)) D (Ici T ×ˢ A) := fun q hq ↦
    ⟨le_neg.2 ((Real.log_le_iff_le_exp hq.1.1).2 hq.1.2), hq.2⟩
  have hFc : ContinuousOn F D := (hG.comp
    ((Real.continuousOn_log.comp continuousOn_fst fun q (hq : q ∈ D) ↦ hq.1.1.ne').neg.prodMk
      continuousOn_snd) he).congr hFD
  rintro ⟨τ₀, p₀⟩ ⟨hτ₀, hp₀⟩
  rcases hτ₀.1.eq_or_lt with rfl | hτ₀pos
  · -- Near `(0, p₀)`, the domain is the union of `{0} × A`, where `F` is `b`, and of `D`.
    have hF0 : F (0, p₀) = b p₀ := by simp [F]
    refine ContinuousWithinAt.mono (ContinuousWithinAt.union (s := {0} ×ˢ A) (t := D) ?_ ?_)
      fun q (hq : q ∈ Icc 0 (Real.exp (-T)) ×ˢ A) ↦
        (hq.1.1.eq_or_lt).imp (fun h0 ↦ ⟨h0.symm, hq.2⟩) fun hpos ↦ ⟨⟨hpos, hq.1.2⟩, hq.2⟩
    · exact ((hb.comp continuousOn_snd fun q (hq : q ∈ ({0} : Set ℝ) ×ˢ A) ↦ hq.2) _
        ⟨mem_singleton 0, hp₀⟩).congr (fun q hq ↦ by simp [F, mem_singleton_iff.1 hq.1]) hF0
    · -- As `τ → 0`, `-log τ` tends to infinity.
      have hfst : Tendsto (fun q : ℝ × P ↦ q.1) (𝓝[D] (0, p₀)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨(continuous_fst.tendsto _).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun q hq ↦ hq.1.1⟩
      have hsnd : Tendsto (fun q : ℝ × P ↦ q.2) (𝓝[D] (0, p₀)) (𝓝[A] p₀) :=
        tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun q hq ↦ hq.2⟩
      rw [ContinuousWithinAt, hF0]
      exact ((hGb p₀ hp₀).comp ((tendsto_neg_atBot_atTop.comp
        (Real.tendsto_log_nhdsGT_zero.comp hfst)).prodMk hsnd)).congr'
          (eventually_nhdsWithin_of_forall fun q hq ↦ (hFD q hq).symm)
  · -- For `τ₀ > 0`, `D` is a neighbourhood of `(τ₀, p₀)` in the domain.
    refine (hFc _ ⟨⟨hτ₀pos, hτ₀.2⟩, hp₀⟩).mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
      ((continuous_fst.tendsto ((τ₀, p₀) : ℝ × P)).eventually (Ioi_mem_nhds hτ₀pos))]
      with q hq hq'
    exact ⟨⟨hq', hq.1.2⟩, hq.2⟩

/-- **Continuity of the one-box gluing in the transit time and the discs.** Under the hypotheses
of the existence and uniqueness of orbit segments through the box
(`SymplecticGeometry.exists_forall_flow_mem_box_and_flow_mem_graph` and
`SymplecticGeometry.eq_of_flow_eq_of_flow_eq`), with `Eᵤ` finite-dimensional and
`(t, x) ↦ Φ t x` continuous on `[0, ∞) × box`, let `g p` and `h p`, for `p` in a set `A` of a
topological space, be entrance discs over the ball of radius `ρ₀` of `Eᵤ` and exit discs over
the ball of radius `ρ₀'` of `Eₛ`, with common Lipschitz constants `S` and `S'`, `S * S' < 1`,
continuous in `p` at each point. Then there are `T` and a map `F` continuous on
`[0, e ^ (-T)] × A` such that for `τ > 0`, `F (τ, p)` is a pair `((g p w, w), (z, h p z))` of a
point of the entrance disc of `p` whose orbit segment over `[0, -log τ]` lies in the box and of its
image by `Φ (-log τ)`, on the exit disc of `p`, and `F (0, p)` is the broken pair
`((g p 0, 0), (0, h p 0))`. By `SymplecticGeometry.eq_of_flow_eq_of_flow_eq`, `F (τ, p)` is the
only such pair.

This is the analogue, for a flow that is not linear, of the gluing parametrization in the proof of
Tau Ceti's `TauCeti.exists_homeomorph_closure_biUnion_splitGluingPairs`, with `e ^ (-t)` in
place of its gluing parameter; unlike that one, it does not recover the parameter from a norm. -/
theorem exists_continuousOn_flow_mem_box_and_flow_mem_graph [FiniteDimensional ℝ Eᵤ]
    (hΦ₀ : ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r, Φ 0 x = x)
    (hadd : ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ), ∀ x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r,
      Φ b x ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r → Φ (a + b) x = Φ a (Φ b x))
    (hΦc : ContinuousOn (fun q : ℝ × (Eₛ × Eᵤ) ↦ Φ q.1 q.2)
      (Ici 0 ×ˢ (closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r)))
    {S : ℝ≥0}
    (hΦs : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ (k' m' ε' : ℝ≥0) (B' : Eᵤ ≃L[ℝ] Eᵤ), k' ≤ 1 ∧ 1 < m' ∧
      m' + ε' * (1 + S) ≤ ‖(B'.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹ ∧ k' * S + ε' ≤ m' * S ∧
      BoxEstimates (Φ s) r k' ε' B')
    {k ε : ℝ≥0} {B : Eᵤ ≃L[ℝ] Eᵤ} (hΦ₁ : SlabBoxEstimates (Φ 1) r k ε B)
    {m : ℝ≥0} (hk : k < 1) (hm : 1 < m)
    (hmS : m + ε * (1 + S) ≤ ‖(B.symm : Eᵤ →L[ℝ] Eᵤ)‖₊⁻¹) (hS : k * S + ε ≤ m * S)
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hρ₀r : ρ₀ ≤ r) {S' : ℝ≥0} (hSS' : S * S' < 1) {ρ₀' : ℝ}
    (hρ₀' : 0 < ρ₀') {P : Type*} [TopologicalSpace P] {A : Set P} {g : P → Eᵤ → Eₛ}
    {h : P → Eₛ → Eᵤ} (hg : ∀ p ∈ A, LipschitzOnWith S (g p) (closedBall 0 ρ₀))
    (hgr : ∀ p ∈ A, MapsTo (g p) (closedBall 0 ρ₀) (closedBall 0 r))
    (hh : ∀ p ∈ A, LipschitzOnWith S' (h p) (closedBall 0 ρ₀'))
    (hhr : ∀ p ∈ A, MapsTo (h p) (closedBall 0 ρ₀') (closedBall 0 r))
    (hgc : ∀ w ∈ closedBall (0 : Eᵤ) ρ₀, ContinuousOn (fun p ↦ g p w) A)
    (hhc : ∀ z ∈ closedBall (0 : Eₛ) ρ₀', ContinuousOn (fun p ↦ h p z) A) :
    ∃ T : ℝ, ∃ F : ℝ × P → (Eₛ × Eᵤ) × (Eₛ × Eᵤ),
      ContinuousOn F (Icc 0 (Real.exp (-T)) ×ˢ A) ∧
      (∀ τ ∈ Ioc 0 (Real.exp (-T)), ∀ p ∈ A, ∃ w ∈ closedBall (0 : Eᵤ) ρ₀,
        (∀ u ∈ Icc 0 (-Real.log τ),
          Φ u (g p w, w) ∈ closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r) ∧
        ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ (-Real.log τ) (g p w, w) = (z, h p z) ∧
          F (τ, p) = ((g p w, w), (z, h p z))) ∧
      ∀ p ∈ A, F (0, p) = ((g p 0, 0), (0, h p 0)) := by
  set box := closedBall (0 : Eₛ) r ×ˢ closedBall (0 : Eᵤ) r
  obtain ⟨T₀, hT₀⟩ := exists_forall_flow_mem_box_and_flow_mem_graph hΦ₀ hadd
    (fun x hx ↦ hΦc.comp (continuous_id.prodMk continuous_const :
      Continuous fun t : ℝ ↦ (t, x)).continuousOn fun u (hu : u ∈ Icc (0 : ℝ) 1) ↦ ⟨hu.1, hx⟩)
    hΦs hΦ₁ hk hm hmS hS hρ₀ hρ₀r S' hρ₀'
  set T := max T₀ 0
  -- The solution of the gluing problem of transit time `q.1` for the member `q.2`, chosen where it
  -- exists, and the pair of points it gives.
  let Sol : ℝ × P → Eᵤ → Prop := fun q w ↦ w ∈ closedBall (0 : Eᵤ) ρ₀ ∧
    (∀ u ∈ Icc 0 q.1, Φ u (g q.2 w, w) ∈ box) ∧
      ∃ z ∈ closedBall (0 : Eₛ) ρ₀', Φ q.1 (g q.2 w, w) = (z, h q.2 z)
  classical
  let V : ℝ × P → Eᵤ := fun q ↦ if hq : ∃ w, Sol q w then hq.choose else 0
  have hV : ∀ q ∈ Ici T ×ˢ A, Sol q (V q) := fun q hq ↦ by
    have hq' : ∃ w, Sol q w := hT₀ (g q.2) (hg _ hq.2) (hgr _ hq.2) (h q.2) (hh _ hq.2)
      (hhr _ hq.2) q.1 (le_of_max_le_left hq.1)
    simpa only [V, hq', ↓reduceDIte] using hq'.choose_spec
  have hTA : Ici T ×ˢ A ⊆ Ici 0 ×ˢ A := prod_mono (Ici_subset_Ici.2 (le_max_right _ _)) le_rfl
  have hVc : ContinuousOn V (Ici T ×ˢ A) :=
    continuousOn_of_forall_flow_mem_box_and_flow_mem_graph hΦ₀ hadd hΦc (fun s hs ↦ by
        obtain ⟨k', m', ε', B', -, hm', h₁, h₂, h₃⟩ := hΦs s hs
        exact ⟨k', m', ε', B', hm'.le, h₁, h₂, h₃⟩) hSS' hρ₀r hg hgr hh hgc hhc hTA hV
  let G : ℝ × P → (Eₛ × Eᵤ) × (Eₛ × Eᵤ) := fun q ↦
    ((g q.2 (V q), V q), Φ q.1 (g q.2 (V q), V q))
  have hGc : ContinuousOn G (Ici T ×ˢ A) := by
    have hpw : MapsTo (fun q ↦ (q.2, V q)) (Ici T ×ˢ A) (A ×ˢ closedBall 0 ρ₀) :=
      fun q hq ↦ ⟨hq.2, (hV q hq).1⟩
    refine ((continuousOn_prod_of_continuousOn_lipschitzOnWith' (fun x : P × Eᵤ ↦ g x.1 x.2) S
      hg hgc |>.comp (continuousOn_snd.prodMk hVc) hpw).prodMk hVc).prodMk ?_
    exact (continuousOn_flow_graph hΦc hρ₀r hg hgr hgc).comp
      (continuousOn_fst.prodMk (continuousOn_snd.prodMk hVc)) fun q hq ↦ ⟨(hTA hq).1, hpw hq⟩
  have hg0 := hgc 0 (mem_closedBall_self hρ₀.le)
  have hh0 := hhc 0 (mem_closedBall_self hρ₀'.le)
  have hbk : ContinuousOn (fun p ↦ ((g p 0, (0 : Eᵤ)), ((0 : Eₛ), h p 0))) A :=
    (hg0.prodMk continuousOn_const).prodMk (continuousOn_const.prodMk hh0)
  refine ⟨T, _, continuousOn_ite_neg_log hGc hbk fun p hp ↦
    tendsto_atTop_of_forall_flow_mem_box_and_flow_mem_graph hΦ₀ hadd hΦ₁.toBoxEstimates hk hm
      (hmS.trans' (add_le_add_right
        (le_mul_of_one_le_right (zero_le : (0 : ℝ≥0) ≤ ε) le_self_add) _)) hρ₀r hg hgr hh
      hg0 hh0 hV hp,
    fun τ hτ p hp ↦ ?_, fun p _ ↦ by simp⟩
  obtain ⟨hw, hseg, z, hz, heq⟩ := hV (-Real.log τ, p)
    ⟨le_neg.2 ((Real.log_le_iff_le_exp hτ.1).2 hτ.2), hp⟩
  exact ⟨_, hw, hseg, z, hz, heq, by simp only [hτ.1.ne', ↓reduceIte, G, heq]⟩

end SymplecticGeometry

end
